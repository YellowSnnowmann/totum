"""What a checked statement says, in words, written from the checked data alone.

`in_words` makes the text that is printed for each theorem, so that what is printed is what was
checked, and not what the program meant. `_formula_in_words` writes a formula, naming each atom
by its role. The text is made here and not copied from the file.

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

from collections.abc import Iterable, Sequence

from .atoms import _ANALYTIC, _COMPLEX_GAMMA, Atom, _atoms_in
from .core import Claim, Polynomial
from .polynomials import _add, _atom, _number, _says
from .statements import Statement


def _witness_bound_claims(atom: Atom, term: Polynomial) -> Iterable[Claim]:
    if atom.above is not None:
        yield ">", _add(term, _number(atom.above), -1)
    if atom.below is not None:
        yield ">", _add(_number(atom.below), term, -1)
    if atom.range is not None:
        low, high = atom.range
        yield ">=", _add(term, _number(low), -1)
        yield ">=", _add(_number(high), term, -1)


def _atoms_in_all(*formulas: Polynomial) -> set[int]:
    return {atom for one in formulas for atom in _atoms_in(one)}


def _clocks(s: Statement) -> set[int]:
    """The unknowns that only tell the time: see `_check_comes_back`."""
    found = set()
    for atom, rate in s.rates.items():
        others = _atoms_in_all(*(of for one, of in s.rates.items() if one != atom))
        if (
            rate == _number(1)
            and atom not in others
            and _says(s.start, "==", _atom(atom))
            and _says(s.goal, ">", _atom(atom))
        ):
            found.add(atom)
    return found


def _shown_name(name: str) -> str:
    """A name as a formula shows it: in brackets if it is more than one word, as it is a factor."""
    return f"({name})" if " " in name else name


def _formula_in_words(atoms: Sequence[Atom], a: Polynomial) -> str:
    """A polynomial as it would be written in a program."""

    def name(atom: int, power: int) -> str:
        one = atoms[atom]
        inside = _formula_in_words(atoms, one.of)
        if one.kind == "integral" and one.wave and one.by is not None:
            ends = [
                _formula_in_words(atoms, f) for f in (*one.at_from.values(), *one.at_to.values())
            ]
            parameter = atoms[one.by].name
            word = (
                f"integral(({_formula_in_words(atoms, one.factor)}) * |{one.wave}({parameter})|, "
                f"{parameter}, from {ends[0]} to {ends[1]})"
            )
        elif one.kind in ("integral", "open"):
            assert one.by is not None
            by = _formula_in_words(atoms, _atom(one.by))
            start = _formula_in_words(atoms, one.at_from.get(one.by, {}))
            end = (
                _formula_in_words(atoms, one.at_to.get(one.by, {}))
                if one.at_to or one.kind == "open"
                else "positive infinity"
            )
            word = "open_integral" if one.kind == "open" else "integral"
            word += f"({inside} d{by} from {start} to {end}{_path_in_words(atoms, one)})"
        elif one.jet is not None:
            jet = one.jet
            args = ", ".join(_formula_in_words(atoms, arg) for arg in one.members)
            word = f"{_shown_name(one.name)}({args})"
            counts = ", ".join(
                f"{atoms[axis].name}={count}"
                for (axis, _), count in zip(jet.coordinates, jet.index, strict=True)
                if count
            )
            if counts:
                word += f" [jet {counts}]"
        elif one.kind == "box_root":
            word = _shown_name(one.name)
        elif one.kind == "least":
            word = "least(" + ", ".join(_formula_in_words(atoms, m) for m in one.members) + ")"
        elif one.kind == "pi":
            word = "pi"
        elif one.kind == "whole":
            word = _shown_name(one.name)
        elif one.kind == "whole_turn":
            word = f"whole_turn({inside})"
        elif one.kind in _COMPLEX_GAMMA:
            args = ", ".join(_formula_in_words(atoms, arg) for arg in one.members)
            mode = ", abel=True" if one.abel else ""
            word = f"{one.kind}({args}{mode})"
        elif one.kind in ("sin", "cos", "exp", "log", *_ANALYTIC):
            word = f"{one.kind}({inside})"
        else:
            word = {
                "unknown": _shown_name(one.name),
                "whole": _shown_name(one.name),
                "floor": f"floor({inside})",
                "root": f"sqrt({inside})",
                "inverse": f"(1 / ({inside}))",
            }[one.kind]
        return word + (f"**{power}" if power > 1 else "")

    text = ""
    for monomial, number in sorted(a.items(), key=lambda term: (not term[0], term[0])):
        parts = [name(atom, power) for atom, power in monomial]
        if abs(number) != 1 or not parts:
            size = abs(number)
            parts.insert(0, f"({size})" if size.denominator > 1 and parts else str(size))
        sign = ("-" if number < 0 else "") if not text else (" - " if number < 0 else " + ")
        text += sign + " * ".join(parts)
    return text or "0"


def _by_parts(one: Atom) -> bool:
    """Whether an integral is by parts: open, or one that closes an open one."""
    return one.kind == "open" or (one.kind == "integral" and one.against is not None)


def _path_in_words(atoms: Sequence[Atom], one: Atom) -> str:
    """For an integral by parts, how each unknown that changes along it goes, and else nothing.

    Its value depends on those ends, and two that differ only there would print the same.
    """
    if not _by_parts(one):
        return ""
    paths = [
        f"{atoms[atom].name} goes from {_formula_in_words(atoms, one.at_from[atom])} to "
        f"{_formula_in_words(atoms, one.at_to[atom])} at the rate "
        f"{_formula_in_words(atoms, rate)}"
        for atom, rate in sorted(one.rates.items())
        if atom != one.by
    ]
    return ", as " + " and ".join(paths) if paths else ""


def _free(atoms: Sequence[Atom], *formulas: Polynomial) -> set[int]:
    """The unknowns that the words of some formulas name, but not as a name inside an integral.

    The parameter of an integral is such a name, and so are, in one by parts, what changes along
    it and the rate of each. Each stands for a number at each point of the integral.
    """
    found: set[int] = set()
    for atom in _atoms_in_all(*formulas):
        one = atoms[atom]
        if one.kind in ("unknown", "whole"):
            found.add(atom)
        elif one.kind in ("integral", "open"):
            assert one.by is not None
            inside = [one.of, one.factor]
            bound = {one.by}
            if _by_parts(one):
                inside += one.rates.values()
                bound |= one.rates.keys() | _atoms_in_all(*one.rates.values())
            found |= _free(atoms, *inside) - bound
            found |= _free(atoms, *one.at_from.values(), *one.at_to.values())
        elif one.kind in ("least", *_COMPLEX_GAMMA, "jet"):
            found |= _free(atoms, *one.members)
        else:
            found |= _free(atoms, one.of)
    return found


def in_words(s: Statement) -> list[str]:
    """What a statement says, made from the formulas that were checked and from nothing else."""
    if s.explicit_words:
        return s.explicit_words

    def claims(found: Sequence[Claim]) -> str:
        texts = [f"{_formula_in_words(s.atoms, of)} {kind} 0" for kind, of in found]
        return " and ".join(dict.fromkeys(texts))

    if s.rule == "there_is_by":
        terms = s.witness_terms
        choices = ", ".join(
            f"{s.atoms[n].name} = {_formula_in_words(s.atoms, of)}" for n, of in terms.items()
        )
        assumptions: list[Claim] = []
        requirements: list[Claim] = []
        for claim in s.given:
            target = requirements if terms.keys() & set(_atoms_in(claim[1])) else assumptions
            target.append(claim)
        used = {n for _, of in [*s.given, *s.always] for n in _atoms_in(of)}
        used |= {n for of in terms.values() for n in _atoms_in(of)}
        for n in sorted(used):
            target = requirements if n in terms else assumptions
            target.extend(_witness_bound_claims(s.atoms[n], _atom(n)))
        requirements += s.always
        whole = [s.atoms[n].name for n in sorted(used) if s.atoms[n].kind == "whole"]
        lines = [f"whole numbers: {', '.join(whole)}"] if whole else []
        if assumptions:
            lines.append(f"given: {claims(assumptions)}")
        lines.append(
            f"there are values for {', '.join(s.atoms[n].name for n in terms)} with "
            f"{claims(requirements)}"
        )
        return [*lines, f"witness: {choices}"]

    if s.rule in ("there_is", "refutes"):
        assignments = ", ".join(f"{s.atoms[n].name} = {v}" for n, v in s.point_witness.items())
        givens = [f"the point meets: {claims(s.given)}"] if s.given else []
        result = "holds" if s.rule == "there_is" else "fails"
        return [f"at the point {assignments}", *givens, f"{claims(s.always)} {result}"]

    def names(found: Iterable[int]) -> str:
        return ", ".join(s.atoms[atom].name for atom in sorted(found))

    lines = []
    fields = {one.name: one.jet for one in s.atoms if one.jet is not None}
    for name, jet in fields.items():
        coordinates = ", ".join(s.atoms[axis].name for axis, _ in jet.coordinates)
        lines.append(f"field {_shown_name(name)} of ({coordinates}) through order {jet.order}")
    whole = [one.name for one in s.atoms if one.kind == "whole"]
    if whole:
        # Without this line a claim about a whole number reads as a claim about every real number.
        lines.append(
            f"{', '.join(whole)} {'is a whole number' if len(whole) == 1 else 'are whole numbers'}"
        )
    lines += [
        f"{s.atoms[atom].name} changes at the rate {_formula_in_words(s.atoms, rate)}"
        for atom, rate in sorted(s.rates.items())
    ]
    lines += s.handed
    if s.section is not None:
        axis, level, low, high = s.section
        along = 1 - axis
        result = "goes round for ever" if s.rule == "comes_back" else "returns to its exact start"
        return [
            *lines,
            f"a nonconstant motion from {s.atoms[axis].name} = {level} and "
            f"{low} < {s.atoms[along].name} < {high} {result}",
        ]
    said = [*s.rates.values(), *s.limits.values(), *([s.weight] if s.weight is not None else [])]
    said += [of for _, of in [*s.given, *s.always, *s.start, *s.throughout, *s.goal]]
    said += [of for _, of in [*s.each, *s.large]]
    said += [of for steps, when in s.events for of in [*steps.values(), *(f for _, f in when)]]
    said += [of for _, of in s.so_when]
    said += [of for pair in s.steps.values() for of in pair]
    said += [of for one in s.endings for part in one.says for _, of in [*part.goal, *part.always]]
    said += [_atom(atom) for atom in s.bounds]
    if s.matrix_rank is not None:
        source, _ = s.matrix_rank
        said += [entry for row in source for entry in row]
    # What never changes is said only of a name that stands for one number in what is printed.
    still = (s.fixed - s.limits.keys()) & _free(s.atoms, *said)
    if still and s.rule == "tells":
        lines.append(
            f"{names(still)} "
            + (
                "is an exact number, a fraction such as 3/7, and never changes"
                if len(still) == 1
                else "are exact numbers, fractions such as 3/7, and never change"
            )
        )
    elif still:
        lines.append(f"{names(still)} never change" + ("s" if len(still) == 1 else ""))
    for atom, of in s.limits.items():
        lines.append(f"{s.atoms[atom].name} is where {_formula_in_words(s.atoms, of)} settles")
    if s.grows is not None:
        lines.append(
            f"{names(s.varies - {s.grows})}{', ' if s.varies - {s.grows} else ''}and "
            f"{s.atoms[s.grows].name} may be other numbers for each n, and "
            f"{s.atoms[s.grows].name} grows past every number"
        )
        lines.append(f"for each n: {claims(s.each)}")
        lines.append(f"for n large enough: {claims(s.large)}")
    if s.indexed is not None:
        position, members, folds = s.indexed
        length = s.atoms[position].name
        if members:
            lines.append(f"{names(members)} are the indexed family values at {length}")
        for kind, total, term in folds:
            lines.append(
                f"{s.atoms[total].name} is the {kind} of {_formula_in_words(s.atoms, term)}"
                f" over indices from 0 up to {length} (exclusive)"
            )
    for number, (first, after) in sorted(s.steps.items()):
        lines.append(
            f"{s.atoms[number].name} starts at {_formula_in_words(s.atoms, first)}, and each step"
            f" makes it {_formula_in_words(s.atoms, after)}"
        )
    if s.fresh:
        lines.append(f"each step has another {names(s.fresh)}")
    for steps, when in s.events:
        made = [
            f"{s.atoms[atom].name} becomes {_formula_in_words(s.atoms, of)}"
            for atom, of in sorted(steps.items())
        ]
        if s.must is not None:
            # It has to happen, and `when` is what is then true, by the rule.
            lines.append(
                f"at the first moment after the start at which {claims([('>=', s.must)])}, and at"
                f" the first after each event, an event happens, and at no other: {', '.join(made)}"
            )
            lines.append("if events pile up at a moment, nothing is said from that moment on")
            continue
        before = f", if {claims(when)} just before it" if when else ""
        lines.append(f"at each event{before}: {', '.join(made)}")
    # A bound is taken for true as what is given is, so it is said also where no proof used it. Two
    # proofs of one statement then read the same. One on the start of what moves says nothing later.
    moves = s.rates.keys() | s.steps.keys() | {atom for steps, _ in s.events for atom in steps}
    held = {atom for atom in _free(s.atoms, *said) - moves if s.atoms[atom].above is not None}
    above = [
        (">", _add(_atom(atom), _number(s.atoms[atom].above or 0), -1))
        for atom in sorted(s.bounds | held)
    ]
    # A later moment comes only if the motion does not end first, unless that was shown.
    unless = "" if s.sure else ", unless the motion ends first"
    waits = bool(s.goal) and not s.at_once
    if s.rule == "no_closed_orbit" and s.weight is not None:
        lines.append(f"both rates are weighed by {_formula_in_words(s.atoms, s.weight)}")
    words = {
        "no_closed_orbit": "so, no path closes in the region, as their divergence, or minus it, is",
        "numbers": "so",
        "partials": "so",
        "cases": "so",
        "each_n": "so",
        "repeats": "so, after any number of steps",
        "lasts": "so, from then on",
        "settles": "so, from that moment on",
        "settles_at": "so, from that moment on",
        "eventually": "so, from that moment on",
        "joined": "so, from that moment on" if waits else "so, from then on",
    }
    encloses = s.rule == "encloses"
    if encloses:
        lines.append(f"there is one motion from the start, and it goes on for the time {s.time}")
        goal = f"so, at the moment {s.time}"
    elif s.rule == "emerges" and s.emergence is not None:
        e = s.emergence
        clock = s.atoms[e.clock].name
        for atom in sorted(e.series):
            low, high = e.boxes[atom]
            lines.append(
                f"{s.atoms[atom].name} is {_formula_in_words(s.atoms, e.series[atom])} plus "
                f"{clock}^{e.orders[atom]} times a number from {low} to {high}, "
                f"for {clock} from 0 to {e.until}"
            )
        lines.append(
            f"there is one motion with that, it is regular where {clock} is 0, and it goes on "
            f"until {clock} is {e.until}"
        )
        for atom, rest in sorted(e.remainders.items()):
            lines.append(
                f"{s.atoms[rest].name} is what is left of {s.atoms[atom].name} over its series, "
                f"at the moment {e.until}"
            )
        goal = f"so, at the moment {e.until}"
    elif s.rule == "root":
        goal = f"so, there is exactly one number {s.atoms[s.root_at].name} with"
    elif s.at_once:
        goal = "so, at that moment too"
    elif s.rule == "comes_back":
        # Its goal says that a clock is above 0, at which it was at first.
        goal = f"so, at some later moment{unless}"
    elif s.rule == "handover":
        goal = f"so, after the hand-over, at a later moment{unless}"
    else:
        goal = f"so, at the start or later{unless}"
    for word, found in (
        ("given", [*s.given, *above]),
        (
            "at every step"
            if s.rule == "repeats"
            else "at every place"
            if s.rule == "no_closed_orbit"
            else "at every moment",
            s.throughout,
        ),
        ("at first", [*s.start, *([(">", _add({}, s.must, -1))] if s.must is not None else [])]),
        (goal, s.goal),
        (
            f"so, at every moment up to {s.time}" if encloses else words.get(s.rule, "so"),
            s.always[: len(s.start)] if s.so_when else s.always if s.matrix_rank is None else [],
        ),
        (
            f"so, from then on, at each moment at which {claims(s.so_when)}",
            s.always[len(s.start) :] if s.so_when else [],
        ),
    ):
        if word == goal and s.rule == "settles_at":
            lines.append("the unique forward solution from each such start continues for all time")
        if found:
            text = (
                " and ".join(s.partial_words)
                if found is s.always and s.partial_words
                else claims(found)
            )
            if word == "given" and s.given_words:
                text = " and ".join([*s.given_words, *([claims(above)] if above else [])])
            lines.append(f"{word}: {text}")
    if s.matrix_rank is not None:
        source, rank = s.matrix_rank
        rows = [", ".join(_formula_in_words(s.atoms, entry) for entry in row) for row in source]
        matrix = ", ".join(f"[{row}]" for row in rows)
        lines.append(f"so, matrix({matrix}) has rank {rank}")
    if s.rule == "tells":
        lines.append(
            "there is one method of exact steps, the same for every such start, that always stops"
            " and gives one of these answers, which is then true of each motion from that start"
        )
        for ending in s.endings:
            some = ""
            if len(ending.some) == 1:
                some = f"there is a number {names(ending.some)} with which "
            elif ending.some:
                some = f"there are numbers {names(ending.some)} with which "
            lines.append(f"the answer '{ending.name}' says that {some}all of this is so")
            for part in ending.says:
                each = " and ".join(sorted(s.atoms[n].name for n in part.each))
                several = len(part.each) > 1
                every = f"for all numbers {each}" if several else f"for each number {each}"
                if part.goal:
                    # The moment is another one for another N, so neither line may say one for all.
                    moment = f"{every} there is a moment, " if part.each else ""
                    lines.append(
                        f"{moment}at the start or later, unless the motion ends first: "
                        f"{claims(part.goal)}"
                    )
                if part.always and part.goal:
                    those = f", for {'those' if several else 'that'} {each}" if part.each else ""
                    lines.append(f"from that moment on{those}: {claims(part.always)}")
                elif part.always:
                    before = f"{every}, " if part.each else ""
                    lines.append(f"{before}from the start on: {claims(part.always)}")
    if s.rule == "comes_back":
        clocks = _clocks(s)
        back = [s.atoms[atom].name for atom in sorted(s.rates.keys() - clocks)]
        clock = names(clocks)
        lines.append(
            f"{'so,' if s.sure else 'if it gets there, then'} from that moment on: "
            f"{' and '.join(back)} "
            f"{'is what it was' if len(back) == 1 else 'are what they were'} one turn before, "
            f"where a turn is as long as it took to that moment by the clock {clock}"
        )
        lines.append(
            f"and {'then' if s.sure else 'if it gets there,'} nothing ends it: one motion from that"
            " start goes on for ever"
        )
    return lines

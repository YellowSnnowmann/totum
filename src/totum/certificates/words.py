"""What a checked statement says, in words, written from the checked data alone.

`in_words` makes the text that is printed for each theorem, so that what is printed is what was
checked, and not what the program meant. `_formula_in_words` writes a formula, naming each atom
by its role. The text is made here and not copied from the file.

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

from collections.abc import Container, Iterable, Sequence
from dataclasses import replace

from .atoms import _ANALYTIC, _COMPLEX_GAMMA, Atom, _atoms_in
from .core import Claim, Polynomial
from .formulas import _reachable
from .polynomials import _add, _atom, _number, _says
from .statements import Ending, Premise, Says, Statement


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
        elif one.follow is not None:
            args = ", ".join(_formula_in_words(atoms, arg) for arg in one.members)
            word = f"{one.name}({args})"
            if one.follow.by is not None:
                word += f" [jet {one.follow.by_name}=1]"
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
        elif one.kind in ("least", *_COMPLEX_GAMMA, "jet", "follow"):
            found |= _free(atoms, *one.members)
        else:
            found |= _free(atoms, one.of)
    return found


def _in_start_in_words(s: Statement) -> str:
    """What the derivatives in the start are, as `_check_in_start` showed: a line after the start.

    The moment is held, and not moved with the start: "at the same time after a start". With a
    moved number, the start that is moved is printed outright, from the one claim of each tracked
    unknown at first, so that no other reading of "at first" can be taken for it.
    """
    found = s.in_start
    assert found is not None
    atoms = s.atoms
    letter = _unused_letter(s)
    many = len(found.moves) > 1
    hs = [f"{letter}{i + 1}" if many else letter for i in range(len(found.moves))]
    xs = ", ".join(atoms[x].name for x in found.tracked)

    def direction(d: tuple[Polynomial, ...]) -> str:
        text = ", ".join(_formula_in_words(atoms, one) for one in d)
        return text if len(d) == 1 else f"({text})"

    turns = [
        f"by {h} times {direction(move.direction)}"
        for h, move in zip(hs, found.moves, strict=True)
        if move.direction is not None
    ]
    numbers = [
        f"{atoms[move.parameter].name} moved by {h}"
        for h, move in zip(hs, found.moves, strict=True)
        if move.parameter is not None
    ]
    if numbers:
        # The check kept the start that is moved, so that the words never work it out again.
        moved = found.moved_start
        assert moved is not None
        at = ", ".join(
            f"{atoms[x].name} = {_formula_in_words(atoms, start)}"
            for x, start in zip(found.tracked, moved, strict=True)
        )
        start = f"a start {at} with {' and '.join(numbers)}, in the rates and in that start" + (
            f", and then moved {' and '.join(turns)}" if turns else ""
        )
    else:
        start = f"a start moved {' and '.join(turns)} from where it is"
    blocks = []
    for index, ws in found.blocks:
        times = " and ".join(f"{_times_in(n)} in {h}" for n, h in zip(index, hs, strict=True) if n)
        blocks.append(f"{', '.join(atoms[w].name for w in ws)} {times}")
    return (
        f"so, at each moment, these are derivatives at {' = '.join(hs)}"
        f" = 0 of {xs} at the same time after {start}, with all else as it was: "
        + "; ".join(blocks)
    )


def _derivative_rates_in_words(s: Statement) -> str:
    """The one line that stands for the rates of the derivatives in the start, which are not
    printed: `_check_in_start` showed that they are what the line after the start says."""
    found = s.in_start
    assert found is not None
    ws = [s.atoms[w].name for w in found.derivatives()]
    if len(ws) == 1:
        return (
            f"{ws[0]} changes at the rate that makes it the derivative that the line after the "
            "start says (the checker works it out from the rates above)"
        )
    return (
        f"{', '.join(ws)} change at the rates that make them the derivatives that the line after "
        "the start says (the checker works them out from the rates above)"
    )


def _times_in(count: int) -> str:
    """How many times a block is differentiated in one h: once, twice, 3 times."""
    return {1: "once", 2: "twice"}.get(count, f"{count} times")


def _unused_letter(s: Statement) -> str:
    """The letter of the numbers by which the start is moved: h, unless an atom, a field or a
    motion that defines numbers (ADR 119) is named h, or h and digits; then hh, and so on, so that
    the line names nothing else of the statement."""
    names = {one.name for one in s.atoms if one.name} | {one.name for one in s.follows}
    letter = "h"
    while any(
        name == letter or (name.startswith(letter) and name[len(letter) :].isdigit())
        for name in names
    ):
        letter += "h"
    return letter


def _definitions_in_words(s: Statement) -> list[str]:
    """Each motion that defines numbers, whole, before the claims that speak of them (ADR 119).

    Every part of what makes two definitions one is in the words: the name, each unknown with its
    rate and start, the clock, where it ends, and the derivatives in the arguments. So two that
    differ print two texts.
    """
    # Imported here: `follows.py` imports this module.
    from .follows import _time, _values_needed

    lines = []
    atoms = s.atoms

    def named(found: Iterable[int]) -> str:
        return ", ".join(atoms[atom].name for atom in found)

    for definition in s.follows:
        rates = ", ".join(
            f"{atoms[x].name} changes at the rate {_formula_in_words(atoms, rate)}"
            + (" (its clock)" if x == definition.clock else "")
            for x, rate in zip(definition.unknowns, definition.rates, strict=True)
        )
        start = " and ".join(
            f"{_formula_in_words(atoms, _add(_atom(x), at, -1))} == 0"
            for x, at in zip(definition.unknowns, definition.start, strict=True)
        )
        clock = atoms[definition.clock].name
        level = _formula_in_words(atoms, definition.until)
        if definition.timed:
            time = _formula_in_words(atoms, _time(definition))
            end = f"it ends at the moment {clock} is {time}"
            where = f"{time} is above 0, and the motion goes on until that moment"
        else:
            end = f"it ends at the first moment at which {level} >= 0"
            where = (
                f"{level} is below 0 at the start, the motion goes on until that moment, and the "
                f"rate of {level} is above 0 then"
            )
        if _values_needed(atoms, definition):
            # Decision 3 of ADR 126: the start, or the time, has a value only somewhere.
            parts = "the start and the time" if definition.timed else "the start"
            if definition.tangents:
                parts += ", and in their derivatives in the arguments with tangents,"
            where = (
                f"each root and log in {parts} is of what is above 0, each one over something "
                f"there of what is not 0, {where}"
            )
        arguments = named(definition.arguments)
        lines.append(
            f"motion {definition.name} of ({arguments}): {rates}; at first: {start}; {end}"
        )
        for i in sorted({i for _, i, _ in definition.tangents}):
            pairs = [(x, w) for x, j, w in definition.tangents if j == i]
            moved = named(x for x, _ in pairs)
            along = atoms[definition.arguments[i]].name
            lines.append(
                f"{named(w for _, w in pairs)} {'is' if len(pairs) == 1 else 'are'} how {moved} "
                f"change{'s' if len(pairs) == 1 else ''} with {along}: the derivative"
                f"{'' if len(pairs) == 1 else 's'} of {moved}, at the same time after the start, "
                f"as {along} moves from where it is, with all else as it was"
            )
        numbers = ", ".join(f"{definition.name}.{atoms[x].name}" for x in definition.unknowns)
        lines.append(
            f"{numbers} of ({arguments}) are {named(definition.unknowns)} at that moment; each has "
            f"a value only where {where}"
        )
        index = s.follows.index(definition)
        jets = sorted(
            {
                one.follow.by
                for one in atoms
                if one.follow is not None
                and one.follow.definition == index
                and one.follow.by is not None
            }
        )
        for by in jets:
            name = atoms[definition.arguments[by]].name
            lines.append(
                f"[jet {name}=1] after a number of {definition.name} is its derivative in its "
                f"argument {name}, with the moment at which the motion ends moving too, and it has "
                "a value wherever the number does"
            )
    return lines


def _said(s: Statement) -> list[Polynomial]:
    """Every formula that the words of a statement may name, but for those of a method's proof."""
    said = [*s.rates.values(), *s.limits.values(), *([s.weight] if s.weight is not None else [])]
    said += [of for _, of in [*s.given, *s.always, *s.start, *s.throughout, *s.goal]]
    said += [of for _, of in [*s.each, *s.large]]
    said += [of for steps, when in s.events for of in [*steps.values(), *(f for _, f in when)]]
    said += [of for _, of in s.so_when]
    said += [of for pair in s.steps.values() for of in pair]
    said += [of for one in s.endings for part in one.says for _, of in [*part.goal, *part.always]]
    said += [of for one in s.assumed for part in one.says for _, of in [*part.goal, *part.always]]
    # The words of a part with a deadline, or with a first moment, name these.
    said += [of for one in s.endings for part in one.says for of in _moment_of(part)]
    said += [_atom(atom) for atom in s.bounds]
    said += [of for premise in s.everywhere for _, of in (*premise.where, *premise.claims)]
    if s.rule == "joined":
        # The words of a moment by a deadline, or of the first moment of something, name these.
        said += [*(s.by or ()), *([s.first[1]] if s.first is not None else [])]
    if s.matrix_rank is not None:
        source, _ = s.matrix_rank
        said += [entry for row in source for entry in row]
    if s.in_start is not None:
        # The words of the derivatives in the start name the moves: each direction, and each
        # number that is moved, so that a whole number or a fixed one there is asked and listed.
        for move in s.in_start.moves:
            said += [
                *(move.direction or ()),
                *([_atom(move.parameter)] if move.parameter is not None else []),
            ]
    return said


def _moment_of(part: Says) -> list[Polynomial]:
    """The clock and the deadline of a part with `by`, or the formula of its `first`."""
    return [*(part.by or ()), *([part.first[1]] if part.first is not None else [])]


def _numbers_givens(s: Statement) -> tuple[list[Claim], list[Claim], list[Claim]]:
    """For "same_for_all": what is given of the lists alone, what is said of the numbers, and the
    rest of what the statement inside is given, each in its order.

    A given that names no number, and nothing but what the lists hold, is about the lists. It is
    said before the numbers, and their formulas may rest on it. One that names numbers, and
    nothing outside their lists, is said of the numbers: it is claimed, and shown. Any other is
    taken for true with the rest. The formula of each number is in none of the three.
    """
    inner = s.inner
    assert inner is not None
    listed = _all_listed(s)
    lists: list[Claim] = []
    claimed: list[Claim] = []
    rest: list[Claim] = []
    for index, claim in enumerate(inner.given):
        if index in s.witnessed:
            continue
        names = _free(inner.atoms, claim[1])
        numbers = names & s.chosen.keys()
        others = names - numbers
        if not numbers:
            (lists if others <= listed else rest).append(claim)
        elif others <= {member for number in numbers for member in s.chosen[number]}:
            claimed.append(claim)
        else:
            rest.append(claim)
    return lists, claimed, rest


def _all_listed(s: Statement) -> set[int]:
    """For "same_for_all": all that the lists of its numbers and of its fields hold."""
    found = {member for members in s.chosen.values() for member in members}
    return found | {member for members in s.fields_chosen.values() for member in members}


def _fields_named(atoms: Sequence[Atom], *formulas: Polynomial) -> set[str]:
    """The fields that some formulas name, as a jet of each, also inside an argument."""
    return {atoms[n].name for n in _reachable(atoms, *formulas) if atoms[n].jet is not None}


def _premises_split(s: Statement) -> tuple[list[int], list[int]]:
    """For "same_for_all": the premises at every point of the statement inside that are claimed of
    what it says there is, and the rest, each by its place, in order (ADR 121).

    A premise that names a field or a number that is chosen is claimed: it is part of what is said
    to be there, and is shown with the witnesses put in. `_ask_premises_claimed` asks that it
    names nothing else but their lists and its own points. Any other premise is taken for true
    with the rest, and needs its example, as for one with no field chosen. The witness of a field
    is in neither.
    """
    inner = s.inner
    assert inner is not None
    claimed: list[int] = []
    rest: list[int] = []
    for index, premise in enumerate(inner.everywhere):
        if index in s.field_witnessed:
            continue
        formulas = [of for _, of in (*premise.where, *premise.claims)]
        chosen = _fields_named(inner.atoms, *formulas) & s.fields_chosen.keys()
        numbers = _free(inner.atoms, *formulas) & s.chosen.keys()
        (claimed if chosen or numbers else rest).append(index)
    return claimed, rest


def _premise_in_words(atoms: Sequence[Atom], premise: Premise) -> str:
    """At every point, where it holds: what holds there."""

    def claims(found: Sequence[Claim]) -> str:
        texts = [f"{_formula_in_words(atoms, of)} {kind} 0" for kind, of in found]
        return " and ".join(dict.fromkeys(texts))

    at = ", ".join(atoms[point].name for point in premise.at)
    at = at if len(premise.at) == 1 else f"({at})"
    where = f" with {claims(premise.where)}" if premise.where else ""
    return f"at every point {at}{where}: {claims(premise.claims)}"


def _same_for_all_words(s: Statement) -> list[str]:
    """What numbers the same for all say: first what is given of their lists alone, then the
    numbers with what is claimed of them, then all the rest that the statement inside says.

    No formula of a number is in the words, so two proofs with two formulas print one text, and
    a statement with no proof prints it too. The bounds of what a list holds are said as given,
    and those of a number as claimed, whether or not a proof used them.
    """
    inner = s.inner
    assert inner is not None
    atoms = inner.atoms

    def claims(found: Sequence[Claim]) -> str:
        texts = [f"{_formula_in_words(atoms, of)} {kind} 0" for kind, of in found]
        return " and ".join(dict.fromkeys(texts))

    def names(found: Iterable[int]) -> str:
        return ", ".join(atoms[atom].name for atom in found)

    lists, claimed, rest = _numbers_givens(s)
    listed = sorted(_all_listed(s))
    # A number may be made of a whole number of its list, and the words say so before they say
    # what it is made of. Where no list holds one, the line stays where it was, inside.
    first = any(atoms[atom].kind == "whole" for atom in listed)
    lines = _wholes_in_words(atoms) if first else []
    # A motion that defines numbers is closed, and reads no number that is chosen: it prints once,
    # first, and not again with the rest (ADR 126).
    lines += _definitions_in_words(inner)
    if listed and inner.rates:
        # Each of them is fixed in the motion: `_check_same_for_all` asks for that.
        if inner.rule == "tells" or inner.exact:
            lines.append(
                f"{names(listed)} "
                + (
                    "is an exact number, a fraction such as 3/7, and never changes"
                    if len(listed) == 1
                    else "are exact numbers, fractions such as 3/7, and never change"
                )
            )
        else:
            lines.append(f"{names(listed)} never change" + ("s" if len(listed) == 1 else ""))
    bounds = [claim for atom in listed for claim in _witness_bound_claims(atoms[atom], _atom(atom))]
    if lists or bounds:
        lines.append(f"given: {claims([*lists, *bounds])}")
    groups = [sorted(members) for members in s.chosen.values()]
    made = [
        f"made of {names(members)} alone" if members else "the same for all of this"
        for members in groups
    ]
    numbers = list(s.chosen)
    if not s.fields_chosen and len(numbers) == 1:
        chosen = f"there is a number {names(numbers)}, {made[0]}"
    elif not s.fields_chosen and all(group == groups[0] for group in groups):
        chosen = f"there are numbers {names(numbers)}, {made[0]}"
    elif not s.fields_chosen:
        each = [f"{atoms[number].name}, {one}" for number, one in zip(numbers, made, strict=True)]
        chosen = "there are numbers " + ", and ".join(each)
    else:
        each = [
            f"a number {atoms[number].name}, {one}"
            for number, one in zip(numbers, made, strict=True)
        ]
        each += [_field_in_words(inner, name, members) for name, members in s.fields_chosen.items()]
        chosen = ("there is " if len(each) == 1 else "there are ") + ", and ".join(each)
    said = [
        *(
            claim
            for number in numbers
            for claim in _witness_bound_claims(atoms[number], _atom(number))
        ),
        *claimed,
    ]
    held, others = _premises_split(s)
    parts = [claims(said)] if said else []
    parts += [_premise_in_words(atoms, inner.everywhere[index]) for index in held]
    which = "".join(f"{part}, and " for part in parts)
    lines.append(f"{chosen}, with which {which}all that follows is so")
    rest_of = replace(
        inner, given=rest, everywhere=[inner.everywhere[n] for n in others], follows=[]
    )
    return lines + _words(rest_of, {*listed, *numbers}, first, set(s.fields_chosen))


def _field_in_words(inner: Statement, name: str, members: Sequence[int]) -> str:
    """A field that "same_for_all" says there is: its coordinates, its order, and its list."""
    atoms = inner.atoms
    jet = next(one.jet for one in atoms if one.jet is not None and one.name == name)
    coordinates = ", ".join(atoms[axis].name for axis, _ in jet.coordinates)
    listed = ", ".join(atoms[member].name for member in sorted(members))
    made = (
        f"made of {listed} alone besides ({coordinates})"
        if members
        else f"made of ({coordinates}) alone"
    )
    return (
        f"a field {_shown_name(name)} of ({coordinates}) through order {jet.order}, {made}, "
        "defined at every point"
    )


def _side_in_words(side: Statement, yes: bool, given: bool) -> str:
    """The last line of a question: which side the statement `side` shows, and, for no, where."""
    if yes:
        return "answer: yes, in every case"
    point = ", ".join(
        f"{_shown_name(side.atoms[n].name)} = {value}"
        for n, value in sorted(side.point_witness.items())
    )
    meets = ", which meets all that is given" if given else ""
    return f"answer: no, as it fails at the point {point}{meets}"


def in_words(s: Statement) -> list[str]:
    """What a statement says, made from the formulas that were checked and from nothing else."""
    if s.inner is not None:
        return _same_for_all_words(s)
    return _words(s, set())


def _wholes_in_words(atoms: Sequence[Atom]) -> list[str]:
    """The line that says which unknowns are whole numbers, if any are.

    Without it a claim about a whole number reads as a claim about every real number.
    """
    whole = [one.name for one in atoms if one.kind == "whole"]
    if not whole:
        return []
    return [f"{', '.join(whole)} {'is a whole number' if len(whole) == 1 else 'are whole numbers'}"]


def _words(
    s: Statement, leave: set[int], wholes_said: bool = False, fields: Container[str] = ()
) -> list[str]:
    """What a statement says. Nothing is said here of what never changes in `leave`, nor of its
    bound, nor of the declaration of a field in `fields`: the words around it say that (see
    `_same_for_all_words`)."""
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
    declared = {one.name: one.jet for one in s.atoms if one.jet is not None}
    for name, jet in declared.items():
        if name in fields:
            continue
        coordinates = ", ".join(s.atoms[axis].name for axis, _ in jet.coordinates)
        # In a motion it is at every point that the motion goes through, and so it says so.
        everywhere = ", defined at every point" if s.rates else ""
        lines.append(
            f"field {_shown_name(name)} of ({coordinates}) through order {jet.order}{everywhere}"
        )
    lines += _definitions_in_words(s)
    lines += [_premise_in_words(s.atoms, premise) for premise in s.everywhere]
    if not wholes_said:
        lines += _wholes_in_words(s.atoms)
    # The rates of derivatives in the start are not printed (ADR 125): one line stands for them.
    hidden = set(s.in_start.derivatives()) if s.in_start is not None else set()
    lines += [
        f"{s.atoms[atom].name} changes at the rate {_formula_in_words(s.atoms, rate)}"
        for atom, rate in sorted(s.rates.items())
        if atom not in hidden
    ]
    if s.in_start is not None:
        lines.append(_derivative_rates_in_words(s))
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
    said = _said(s)
    # What never changes is said only of a name that stands for one number in what is printed.
    still = (s.fixed - s.limits.keys() - leave) & _free(s.atoms, *said)
    if still and (s.rule == "tells" or s.exact):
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
        for atom in sorted((s.bounds | held) - leave)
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
        "whether": "the question, whether in every case",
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
    elif s.rule == "lasts_for" and s.stretch is not None:
        tick, until = s.stretch
        goal = (
            f"so, the motion goes on at least until {s.atoms[tick].name} is "
            f"{_formula_in_words(s.atoms, until)}, and at that moment"
        )
    elif s.rule == "root":
        goal = f"so, there is exactly one number {s.atoms[s.root_at].name} with"
    elif s.rule == "joined" and s.by is not None:
        # The moment may be the one at which the clock is at the deadline. A motion that ends
        # before then, or is cut before then by `throughout`, is not still going on then.
        clock, deadline = (_formula_in_words(s.atoms, one) for one in s.by)
        goal = (
            f"so, if the motion is still going on at the moment {clock} is {deadline}, then at a "
            "moment, at the start or later"
        )
    elif s.rule == "joined" and s.first is not None:
        # Nothing shows that the moment comes, so the words say what is so if it does.
        kind, of = s.first
        goal = (
            f"so, if at some moment, at the start or later, {_formula_in_words(s.atoms, of)} "
            f"{kind} 0, then at the first such moment"
        )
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
        if word == "at first" and s.in_start is not None:
            lines.append(_in_start_in_words(s))
    if s.matrix_rank is not None:
        source, rank = s.matrix_rank
        rows = [", ".join(_formula_in_words(s.atoms, entry) for entry in row) for row in source]
        matrix = ", ".join(f"[{row}]" for row in rows)
        lines.append(f"so, matrix({matrix}) has rank {rank}")

    def told(head: str, ending: Ending) -> None:
        """An ending, in a line that `head` begins, and each thing that it says."""
        some = ""
        if len(ending.some) == 1:
            some = f"there is a number {names(ending.some)} with which "
        elif ending.some:
            some = f"there are numbers {names(ending.some)} with which "
        lines.append(f"{head}{some}all of this is so")
        for part in ending.says:
            each = " and ".join(sorted(s.atoms[n].name for n in part.each))
            several = len(part.each) > 1
            every = f"for all numbers {each}" if several else f"for each number {each}"
            if part.goal and part.by is not None:
                # As for a "joined" with `by`: the moment may be the one at the deadline.
                clock, deadline = (_formula_in_words(s.atoms, one) for one in part.by)
                before = f"{every}, " if part.each else ""
                lines.append(
                    f"{before}if the motion is still going on at the moment {clock} is {deadline}, "
                    f"then at a moment, at the start or later: {claims(part.goal)}"
                )
            elif part.goal and part.first is not None:
                # As for a "joined" with `first`: nothing shows that the moment comes.
                kind, of = part.first
                before = f"{every}, " if part.each else ""
                lines.append(
                    f"{before}if at some moment, at the start or later, "
                    f"{_formula_in_words(s.atoms, of)} {kind} 0, then at the first such moment: "
                    f"{claims(part.goal)}"
                )
            elif part.goal:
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

    if s.rule == "tells":
        lines.append(
            "there is one method of exact steps, the same for every such start, that always stops"
            " and gives one of these answers, which is then true of each motion from that start"
        )
        for ending in s.endings:
            told(f"the answer '{ending.name}' says that ", ending)
    if s.rule == "goes":
        if s.assumed:
            lines.append("for each motion from such a start that goes as follows:")
            for one in s.assumed:
                told("assumed: ", one)
            lines.append("each such motion goes one of these ways, which is then true of it:")
        else:
            lines.append(
                "for each motion from such a start, it goes one of these ways, which is then true "
                "of it:"
            )
        for ending in s.endings:
            told(f"the way '{ending.name}' says that ", ending)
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
    if s.answer:
        # A question's words are the same whichever side is shown; the side is this last line.
        lines.append(s.answer)
    return lines

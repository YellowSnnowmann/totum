"""When two formulas are the same, how one changes, and what it is at an end.

`_vanishes` decides whether a polynomial in atoms is zero, wherever it has a value, by breaking up
waves and by reducing atoms that can be reduced. `_change` is the rate of a formula along a motion,
`_at` is a formula at a time or an end, and `_reachable` is what must have a value for a claim to
mean anything. These are the checker's decision procedures, so every rule leans on them.

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

from collections.abc import Sequence
from fractions import Fraction
from math import comb, isqrt

from .atoms import _ANALYTIC, _COMPLEX_GAMMA, Atom, _atoms_in, _jet_dependencies
from .core import Monomial, Polynomial, Refused, _ask
from .polynomials import _add, _atom, _by_power, _number, _power, _put_atoms, _square_root, _times


class _Budget:
    """How much work a check may still do, and what to say past that.

    `_change` and `_vanishes` spend from it before each product of two polynomials, each sum that
    copies one, and each pass over a polynomial, so that a check that is given one is refused,
    and not held, by a file that asks for much work: a high order of a large motion, or a high
    power of a root in a rate (ADR 125). They spend nothing when no budget is given, as every other
    rule calls them.

    It also holds an index of the statement's atoms, by kind and what each is made of, so that
    `_change` finds the other wave of an angle and one over a root, a log, or what atan, erf and
    Gamma need without a pass over the whole list for each of them: that is work it would not
    count. The index is of a tuple of the atoms that it is given, which nothing can change in
    place, and it is read only for that tuple: a check that wants it passes `atoms`, the tuple, to
    `_change`. For any other list, even the one that the tuple was made from, a pass finds the
    atom, so the index cannot be read for atoms that are no longer the ones it was made of.
    """

    def __init__(self, left: int, why: str, atoms: Sequence[Atom] | None = None) -> None:
        self.left, self.why = left, why
        self.atoms: tuple[Atom, ...] | None = None if atoms is None else tuple(atoms)
        self.first: dict[tuple[str, frozenset[tuple[Monomial, Fraction]]], int] = {}
        for number, one in enumerate(self.atoms or ()):
            self.first.setdefault((one.kind, frozenset(one.of.items())), number)

    def spend(self, work: int) -> None:
        """Take this much work from what is left, and refuse if it is more."""
        self.left -= work
        _ask(self.left >= 0, self.why)


def _first_atom(
    atoms: Sequence[Atom], kind: str, of: Polynomial, budget: _Budget | None
) -> int | None:
    """The first atom of this kind made of exactly this, as a pass over the list finds it: from the
    index of a budget when `atoms` is the budget's own tuple of them, and else by that pass."""
    if budget is not None and budget.atoms is not None and atoms is budget.atoms:
        return budget.first.get((kind, frozenset(of.items())))
    return next((n for n, b in enumerate(atoms) if b.kind == kind and b.of == of), None)


def _times_within(a: Polynomial, b: Polynomial, budget: _Budget | None) -> Polynomial:
    """`_times`, after spending the products of its terms from a budget, if there is one."""
    if budget is not None:
        budget.spend(len(a) * len(b))
    return _times(a, b)


def _add_within(
    a: Polynomial, b: Polynomial, budget: _Budget | None, scale: Fraction | int = 1
) -> Polynomial:
    """`_add`, after spending the terms that it copies from a budget, if there is one."""
    if budget is not None:
        budget.spend(len(a) + len(b))
    return _add(a, b, scale)


def _power_within(a: Polynomial, power: int, budget: _Budget | None) -> Polynomial:
    """`_power`, one product at a time, each spent from a budget, if there is one."""
    if budget is None:
        return _power(a, power)
    total = _number(1)
    for _ in range(power):
        total = _times_within(total, a, budget)
    return total


def _window_parts(one: Atom) -> list[int]:
    """What a window is made of: its ends and its fixed coefficients, as it has no value."""
    found = [
        atom for end in (*one.at_from.values(), *one.at_to.values()) for atom in _atoms_in(end)
    ]
    return found + [atom for atom in _atoms_in(one.factor) if atom != one.by]


def _unknowns(atoms: Sequence[Atom], *formulas: Polynomial) -> set[int]:
    """Every unknown in some formulas, also in a root, below a line, or in an integral's value."""
    return {atom for atom in _reachable(atoms, *formulas) if atoms[atom].kind == "unknown"}


def _unknowns_and_wholes(atoms: Sequence[Atom], *formulas: Polynomial) -> set[int]:
    """Every unknown and every whole number in some formulas, found as `_unknowns` finds them.

    A step that puts formulas in for what a statement speaks of, as an event or a method does, has
    to leave a whole number that never changes where it is, as it does a plain one.
    """
    return {
        atom for atom in _reachable(atoms, *formulas) if atoms[atom].kind in ("unknown", "whole")
    }


def _reachable(atoms: Sequence[Atom], *formulas: Polynomial) -> set[int]:
    """Every atom in some formulas, and in what each of them is made of, all the way down."""
    found, waiting = set(), [atom for one in formulas for atom in _atoms_in(one)]
    while waiting:
        atom = waiting.pop()
        if atom not in found:
            found.add(atom)
            if atoms[atom].kind == "open" or (
                atoms[atom].kind == "integral" and atoms[atom].against is not None
            ):
                # Its value is not known, so it depends on all it is made of: the integrand, the
                # antiderivative and the ends, except what it binds. A moving end moves it.
                waiting += _open_free_all(atoms, atoms[atom])
            elif atoms[atom].kind == "integral" and atoms[atom].between:
                # Its value may not hold, so it depends on all that it is made of. Its parameter
                # is counted too, which only refuses more.
                waiting += _between_parts(atoms[atom])
            elif atoms[atom].kind == "integral":
                # Only the value is a formula in the state; the rest is how it was checked.
                waiting += _atoms_in(atoms[atom].value)
                if atoms[atom].opaque:
                    waiting += _window_parts(atoms[atom])
            elif atoms[atom].kind in ("least", *_COMPLEX_GAMMA, "jet", "follow"):
                waiting += [a for one in atoms[atom].members for a in _atoms_in(one)]
            else:
                waiting += _atoms_in(atoms[atom].of)
    return found


def _vanishes(atoms: Sequence[Atom], a: Polynomial, budget: _Budget | None = None) -> bool:
    """Whether a formula is zero wherever all its atoms have a value. A "no" can be wrong.

    Atoms are taken out from the last one on, so that what each is made of is still to come.

    - Let i be one over D. Times a power of D, which is not zero, each power of i is one of D.
    - Let r be the root of p. Then r^2 is p, so what is left is A + B r. It is zero if A and B are.
    - A sine squared and its cosine squared are one, and a wave of a whole turn is known.
    - What is left is a polynomial in unknowns, and in e's and logs, which are only names here.
      It is zero if it has no terms. That e^x e^y and e^(x + y) are one is not seen: a "no" is safe.
      A least is taken for an unknown here: a formula that is zero for any number in its place is
      zero for it.
    """
    a = _settle_waves(atoms, a, budget)
    while a:
        if budget is not None:
            budget.spend(len(a))
        last = max(_atoms_in(a), default=None)
        if last is None or _is_opaque(atoms[last]):
            # All that are left are unknowns, e, and logs, which are only themselves. Another atom
            # may be below them in the order, as each is after what it is made of.
            others = [atom for atom in _atoms_in(a) if not _is_opaque(atoms[atom])]
            if not others:
                return False
            last = max(others)
        parts, of = _by_power(a, last), atoms[last].of
        if atoms[last].kind == "integral":
            # The fundamental theorem makes the atom its value at the ends.
            a = {}
            for power, part in parts.items():
                a = _add_within(
                    a,
                    _times_within(part, _power_within(atoms[last].value, power, budget), budget),
                    budget,
                )
            continue
        if atoms[last].kind == "inverse":
            highest, a = max(parts), {}
            for power, part in parts.items():
                a = _add_within(
                    a,
                    _times_within(part, _power_within(of, highest - power, budget), budget),
                    budget,
                )
        else:
            _ask(atoms[last].kind == "root", "an atom of an unknown kind")
            even: Polynomial = {}
            odd: Polynomial = {}
            for power, part in parts.items():
                whole = _times_within(part, _power_within(of, power // 2, budget), budget)
                even, odd = (
                    (even, _add_within(odd, whole, budget))
                    if power % 2
                    else (_add_within(even, whole, budget), odd)
                )
            if odd and not _vanishes(atoms, odd, budget):
                return False
            a = even
    return True


_OPAQUE = frozenset(
    (
        "unknown",
        "jet",
        "follow",
        "least",
        "exp",
        "log",
        "pi",
        "whole",
        "whole_turn",
        "sin",
        "cos",
        "floor",
        "open",
        *_ANALYTIC,
    )
)
"""Atoms that `_vanishes` leaves alone: what they are made of does not make two formulas equal."""


def _is_opaque(one: Atom) -> bool:
    """Whether an atom is left as it is, and not rewritten as what it is made of.

    An integral by parts is, as its value holds only once its ends are shown to differ. That is a
    fact that a step adds, and not a rewrite that every formula may use. A window is too, as it has
    no value to rewrite it as. So is an integral with a log, a root, or one over something: its
    value holds only once all of it is shown to have a value between its ends.
    """
    return one.kind in _OPAQUE or (
        one.kind == "integral" and (one.against is not None or one.opaque or one.between)
    )


def _between_parts(one: Atom) -> list[int]:
    """The atoms that an integral with a proof between its ends is written with."""
    found = _atoms_in(one.of) | _atoms_in(one.antiderivative)
    for ends in (one.at_from, one.at_to):
        found |= {atom for end in ends.values() for atom in _atoms_in(end)}
    return sorted(found)


def _exact_angle_wave(atoms: Sequence[Atom], kind: str, angle: Polynomial) -> Fraction | None:
    """The exact value of a sine or cosine at an angle, when it is a known one."""
    if not angle:
        return Fraction(0 if kind == "sin" else 1)
    if len(angle) != 1:
        return None
    [(monomial, number)] = angle.items()
    powers = dict(monomial)
    if len(powers) != 1:
        return None
    ((base, power),) = powers.items()
    if power != 1:
        return None
    if atoms[base].kind == "whole_turn" and number.denominator == 1:
        return Fraction(0 if kind == "sin" else 1)
    if atoms[base].kind != "pi" or number.denominator not in (1, 2):
        return None
    quarter = number % 2
    if quarter == 0:
        return Fraction(0 if kind == "sin" else 1)
    if quarter == 1:
        return Fraction(0 if kind == "sin" else -1)
    if quarter == Fraction(1, 2):
        return Fraction(1 if kind == "sin" else 0)
    if quarter == Fraction(3, 2):
        return Fraction(-1 if kind == "sin" else 0)
    return None


def _exact_wave(atoms: Sequence[Atom], atom: int) -> Fraction | None:
    """The exact value of a sine or cosine, when its angle is a known one, or `None`."""
    one = atoms[atom]
    return _exact_angle_wave(atoms, one.kind, one.of)


def _settle_waves(
    atoms: Sequence[Atom], a: Polynomial, budget: _Budget | None = None
) -> Polynomial:
    """Find what the circle and the whole turns make of a formula, and take every sine down.

    A sine squared is one less the cosine squared, so a sine that is left has power zero or one.
    A wave of a whole turn is 0 or 1, and a wave of a whole or half number of pi is known too.
    """
    pairs: dict[object, dict[str, int]] = {}
    for atom, one in enumerate(atoms):
        if one.kind in ("sin", "cos"):
            pairs.setdefault(frozenset(one.of.items()), {})[one.kind] = atom
    while True:
        if budget is not None:
            budget.spend(len(a))
        present = _atoms_in(a)
        for atom in sorted(present):
            if atoms[atom].kind not in ("sin", "cos"):
                continue
            value = _exact_wave(atoms, atom)
            if value is not None:
                a = _put_atoms(a, {atom: _number(value)}, keep=True)
                break
        else:
            # The highest power of each atom, in one pass, for each sine to be asked of.
            highest: dict[int, int] = {}
            for monomial in a:
                for atom, power in monomial:
                    highest[atom] = max(highest.get(atom, 0), power)
            for pair in pairs.values():
                sine, cosine = pair.get("sin"), pair.get("cos")
                if sine is None or cosine is None or sine not in present:
                    continue
                if highest[sine] < 2:
                    continue
                if budget is not None:
                    budget.spend(sum(dict(m).get(sine, 0) // 2 + 1 for m in a))
                a = _take_down_sines(a, sine, cosine)
                break
            else:
                return a


def _take_down_sines(a: Polynomial, sine: int, cosine: int) -> Polynomial:
    """Replace `sin^2` by `1 - cos^2` wherever it appears."""
    total: Polynomial = {}
    for monomial, number in a.items():
        powers = dict(monomial)
        power = powers.pop(sine, 0)
        if power < 2:
            total[monomial] = total.get(monomial, Fraction(0)) + number
            continue
        for taken in range(power // 2 + 1):
            made = dict(powers)
            if power % 2:
                made[sine] = 1
            if taken:
                made[cosine] = made.get(cosine, 0) + 2 * taken
            key = tuple(sorted(made.items()))
            size = number * comb(power // 2, taken) * (-1) ** taken
            total[key] = total.get(key, Fraction(0)) + size
    return {monomial: number for monomial, number in total.items() if number}


def _wave_partner(atoms: Sequence[Atom], atom: int, budget: _Budget | None = None) -> int | None:
    """The cosine of the same angle as a sine, or the sine of the same angle as a cosine."""
    one = atoms[atom]
    return _first_atom(atoms, "cos" if one.kind == "sin" else "sin", one.of, budget)


def _open_free_all(atoms: Sequence[Atom], one: Atom) -> set[int]:
    """What an integral by parts is made of, waves and all, but not the names it runs over.

    A name that drives a rate stays in: it may be a free name that moves.
    """
    assert one.by is not None
    bound = {one.by, *one.rates}
    found = _atoms_in(one.of) | _atoms_in(one.antiderivative)
    for ends in (one.at_from, one.at_to):
        found |= {atom for end in ends.values() for atom in _atoms_in(end)}
    return found - bound


def _open_free(atoms: Sequence[Atom], one: Atom) -> set[int]:
    """The atoms that an integral by parts depends on: all but those that it binds."""
    assert one.by is not None
    bound = {one.by, *one.rates, *(atom for rate in one.rates.values() for atom in _atoms_in(rate))}
    found = _atoms_in(one.of) | _atoms_in(one.antiderivative)
    for ends in (one.at_from, one.at_to):
        found |= {atom for end in ends.values() for atom in _atoms_in(end)}
    return {atom for atom in found - bound if atoms[atom].kind not in ("sin", "cos")}


def _jet_change(
    atoms: Sequence[Atom],
    one: Atom,
    rates: dict[int, Polynomial],
    needed: set[int],
    budget: _Budget | None = None,
    changes: dict[int, Polynomial] | None = None,
) -> Polynomial:
    """Replay the multi-index chain rule at exactly the recorded argument formulas."""
    jet = one.jet
    assert jet is not None
    total: Polynomial = {}
    for slot, argument in enumerate(one.members):
        slope = _change(atoms, argument, rates, needed, budget, changes=changes)
        if not slope or _vanishes(atoms, slope, budget):
            continue
        index = tuple(count + (i == slot) for i, count in enumerate(jet.index))
        _ask(sum(index) <= jet.order, "a partial derivative exceeds the field's declared order")
        higher = next(
            (
                n
                for n, part in enumerate(atoms)
                if part.jet is not None
                and part.name == one.name
                and part.jet.index == index
                and part.members == one.members
            ),
            None,
        )
        _ask(higher is not None, "a field derivative needs the next jet at the same arguments")
        assert higher is not None
        needed.add(higher)
        total = _add_within(total, _times_within(_atom(higher), slope, budget), budget)
    return total


def _follow_change(
    atoms: Sequence[Atom],
    one: Atom,
    rates: dict[int, Polynomial],
    needed: set[int],
    budget: _Budget | None = None,
    changes: dict[int, Polynomial] | None = None,
) -> Polynomial:
    """The chain rule for a number that a motion defines, as its arguments move (ADR 126, 2b).

    F is a function of its arguments alone (ADR 119), C^1 where it has a value. So its rate is the
    sum, over each argument slot i whose formula moves, of J_i times the change of that formula,
    where J_i is the derivative of the same number of the same definition in argument i, with the
    moment at which it ends moving too (`follows._jet`), at the same argument formulas as
    polynomials. Each J_i used is added to `needed`, so a proof that uses the rate shows that it
    has a value. A derivative J has no rate here: its change is a second derivative, and a
    definition has order 1. Nor has a number of a derivative of the motion (a tangent), whose
    derivative in an argument is not given.
    """
    follow = one.follow
    assert follow is not None
    total: Polynomial = {}
    for slot, argument in enumerate(one.members):
        slope = _change(atoms, argument, rates, needed, budget, changes=changes)
        if not slope or _vanishes(atoms, slope, budget):
            continue
        _ask(
            follow.by is None,
            "the change of a derivative of a number that a motion defines is a second "
            "derivative, and a definition has order 1, so far",
        )
        # Its key is the whole definition (`follows._key`): the reader gives it one before any
        # claim is differentiated, and the prover's writer gives it the same one.
        _ask(bool(follow.key), "a number that a motion defines has no definition yet")
        tangents: tuple[tuple[int, int, int], ...] = follow.key[-1]  # type: ignore[assignment]
        jet = next(
            (
                n
                for n, part in enumerate(atoms)
                if part.follow is not None
                and part.follow.definition == follow.definition
                and part.follow.key == follow.key
                and (part.follow.unknown, part.follow.by) == (follow.unknown, slot)
                and part.members == one.members
            ),
            None,
        )
        if jet is None:
            # The reader asks that a jet is of the motion itself, and has its tangents
            # (`follows._check_definitions`), so a jet that is there is the derivative. Without
            # one, this says why.
            _ask(
                all(w != follow.unknown for _, _, w in tangents),
                "a number of a derivative of a motion that defines numbers changes by a second "
                "derivative, and a definition has order 1, so far",
            )
            _ask(
                any(i == slot for _, i, _ in tangents),
                "the change of a number that a motion defines needs its derivative in each "
                "argument that moves: give the definition its derivatives along it",
            )
            _ask(
                False,
                "the change of a number that a motion defines needs its derivative in each "
                "argument that moves, at the same arguments, among the atoms",
            )
        assert jet is not None
        needed.add(jet)
        total = _add_within(total, _times_within(_atom(jet), slope, budget), budget)
    return total


def _change(
    atoms: Sequence[Atom],
    a: Polynomial,
    rates: dict[int, Polynomial],
    needed: set[int],
    budget: _Budget | None = None,
    *,
    changes: dict[int, Polynomial] | None = None,
) -> Polynomial:
    """How fast a formula changes, if each unknown changes at its rate, and others not at all.

    This is only so where every atom in `needed` has a value, which this adds to. Some of them may
    cancel, and are then not in the result.

    Below, r' is p' / (2 r) for the root r of p, i' is -i^2 D' for i = 1 / D, (e^p)' is e^p p', and
    (log p)' is p' / p, where p is above zero and one over p is an atom. An integral changes as the
    formula of its value does.

    The rate of each atom is worked out once in a call (`changes`), as atoms may share parts: a
    wave of a wave of two waves, or a root of the square of two roots, is reached by many ways, and
    each would else be worked out again for each, with nothing spent when the rate is 0.
    """
    changes = {} if changes is None else changes
    total: Polynomial = {}
    for atom in _atoms_in(a):
        if atom in changes:
            rate = changes[atom]
        else:
            one = atoms[atom]
            _ask(one.kind != "floor", "a floor does not move")
            if one.kind in ("pi", "whole", "whole_turn"):
                changes[atom] = {}
                continue
            if one.kind in ("sin", "cos"):
                rate = _change(atoms, one.of, rates, needed, budget, changes=changes)
                if rate:
                    partner = _wave_partner(atoms, atom, budget)
                    _ask(partner is not None, "the change of a wave needs the other one")
                    assert partner is not None
                    rate = _times_within(_atom(partner), rate, budget)
                    if one.kind == "cos":
                        rate = _times(_number(-1), rate)
                    needed.add(partner)
            elif one.kind == "unknown":
                rate = rates.get(atom, {})
            elif one.kind == "jet":
                rate = _jet_change(atoms, one, rates, needed, budget, changes)
            elif one.kind == "follow":
                rate = _follow_change(atoms, one, rates, needed, budget, changes)
            elif one.kind == "integral" and one.opaque:
                # A window has no value to differentiate, so none of its ends may move.
                for end in (*one.at_from.values(), *one.at_to.values(), one.factor):
                    _ask(
                        not _change(atoms, end, rates, needed, changes=changes),
                        "a window cannot move with its ends or its factor",
                    )
                rate = {}
            elif one.kind in _COMPLEX_GAMMA:
                _ask(
                    all(
                        not _change(atoms, arg, rates, needed, changes=changes)
                        for arg in one.members
                    ),
                    "rates of complex Gamma and its integrals are not supported",
                )
                rate = {}
            elif one.kind == "least":
                raise Refused("the least of some numbers has no rate")
            elif one.kind == "integral" and one.between:
                # Its value was shown for the ends as they are, so nothing that it is made of may
                # move.
                assert one.by is not None
                free = _unknowns(atoms, *(_atom(part) for part in _between_parts(one))) - {one.by}
                _ask(
                    all(not rates.get(part) for part in free),
                    "an integral with a log, a root, or one over something depends on a name that "
                    "changes in this motion",
                )
                rate = {}
            elif one.kind == "integral" and one.against is None:
                # Its value may still depend on names that move in this motion.
                rate = _change(atoms, one.value, rates, needed, budget, changes=changes)
            elif one.kind in ("open", "integral"):
                # Nothing is known of how it changes, so it may only be in a motion that leaves it
                # be.
                _ask(
                    all(not rates.get(free) for free in _open_free(atoms, one)),
                    "an open integral depends on a name that changes in this motion",
                )
                rate = {}
            else:
                rate = _change(atoms, one.of, rates, needed, budget, changes=changes)
                if rate and one.kind == "inverse":
                    rate = _times(_number(-1), _times_within(_power(_atom(atom), 2), rate, budget))
                elif rate and one.kind == "exp":
                    rate = _times_within(_atom(atom), rate, budget)
                elif rate and one.kind in _ANALYTIC:
                    if one.kind == "atan":
                        kind = "inverse"
                        of = _add(_number(1), _power_within(one.of, 2, budget))
                    elif one.kind == "erf_integral":
                        kind = "exp"
                        of = _times(_number(-1), _power_within(one.of, 2, budget))
                        if not of:
                            kind = ""
                    else:
                        _ask(one.kind == "gamma", "higher derivatives of gamma are not supported")
                        kind, of = "gamma_prime", one.of
                    if kind:
                        sibling = _first_atom(atoms, kind, of, budget)
                        _ask(
                            sibling is not None,
                            "the derivative needs an atom which was not written",
                        )
                        assert sibling is not None
                        rate = _times_within(_atom(sibling), rate, budget)
                        needed.add(sibling)
                elif rate and one.kind == "log":
                    over = _first_atom(atoms, "inverse", one.of, budget)
                    _ask(
                        over is not None, "the change of a log needs one over what it is the log of"
                    )
                    assert over is not None
                    rate = _times_within(_atom(over), rate, budget)
                    needed.add(over)
                elif rate:
                    _ask(one.kind == "root", "an atom of an unknown kind")
                    over = _first_atom(atoms, "inverse", _atom(atom), budget)
                    _ask(over is not None, "the change of a root needs one over that root")
                    assert over is not None
                    rate = _times_within(_times(_number(Fraction(1, 2)), _atom(over)), rate, budget)
                    needed.add(over)
            changes[atom] = rate
        if rate:
            if budget is not None:
                budget.spend(len(a))
            slope: Polynomial = {}
            for power, part in _by_power(a, atom).items():
                if power:
                    rest = _times_within(part, _power(_atom(atom), power - 1), budget)
                    slope = _add_within(slope, rest, budget, power)
            total = _add_within(total, _times_within(slope, rate, budget), budget)
    needed |= _atoms_in(a) | _atoms_in(total)
    return total


def _ask_held_still(
    atoms: Sequence[Atom], rates: dict[int, Polynomial], *formulas: Polynomial
) -> None:
    """No integral whose value is not known, in these formulas or in what they are made of, moves.

    Such an integral is a number for each state, but nothing says that it changes without a jump
    as the state does: an open integral over a path from 0 to z may be any number for each z. So
    it may be in what has to change without a jump only if the motion leaves it be. That is what
    `_change` asks of it, and so this asks it there. An integral whose value is known moves as its
    value does, and is not asked.
    """
    for atom in sorted(_reachable(atoms, *formulas)):
        one = atoms[atom]
        if one.kind in ("open", *_COMPLEX_GAMMA) or (
            one.kind == "integral" and (one.opaque or one.between or one.against is not None)
        ):
            _change(atoms, _atom(atom), rates, set())


_VALUED = ("unknown", "pi", "whole", "whole_turn", "open", "box_root")
"""The kinds of atom that have a value with nothing known: an open integral is any number."""


def _has_a_value(
    atoms: Sequence[Atom],
    atom: int,
    known: dict[int, bool] | None = None,
    budget: _Budget | None = None,
) -> bool:
    """Whether an atom has a value whatever is true: one of `_VALUED`, or a wave or e of those.

    So has the root of what is written as the square of a polynomial q, |q| as `abs` writes it,
    wherever the atoms of q have one (`_square_root`, ADR 126). That is all that this says of an
    atom: each caller that needs its derivative asks for what the derivative needs apart, such as
    one over the root, which has no value where q is 0.

    Each atom is worked out once, from the answers for the atoms that it is made of, which come
    before it in the list, and with no call in a call: atoms that share parts, as waves of waves
    or roots of roots may, are not asked again for each way down to them. `known` keeps the
    answers of one list of atoms. A statement keeps one for all that ask of its atoms
    (`Statement.values`); without it, one call keeps its own. With a budget, the work of
    `_square_root` is spent from it.
    """
    known = {} if known is None else known
    parts: dict[int, list[int]] = {}
    waiting = [atom]
    while waiting:
        one = waiting[-1]
        if one in known:
            waiting.pop()
            continue
        if one not in parts:
            found = _parts_for_a_value(atoms, one, budget)
            if isinstance(found, bool):
                known[one] = found
                waiting.pop()
                continue
            # The first part last, to be taken off first.
            parts[one] = sorted(found, reverse=True)
        left = parts[one]
        # As `all` asks them: in turn, and the first part with no value decides.
        while left and known.get(left[-1]) is True:
            left.pop()
        if not left or left[-1] in known:
            known[one] = not left
            waiting.pop()
        else:
            _ask(left[-1] not in parts, "an atom is made of itself")
            waiting.append(left[-1])
    return known[atom]


def _parts_for_a_value(atoms: Sequence[Atom], atom: int, budget: _Budget | None) -> set[int] | bool:
    """Of what an atom has a value whatever is true (`_has_a_value`): the atoms that each have to
    have one for it to have one, or whether it has one by its kind alone."""
    one = atoms[atom]
    if one.kind in ("sin", "cos", "exp", "atan", "erf_integral"):
        return _atoms_in(one.of)
    if one.kind == "root":
        spend = None if budget is None else budget.spend
        return _atoms_in(one.of) if _square_root(one.of, spend) is not None else False
    if one.kind == "jet":
        return _jet_dependencies(one)
    return one.kind in _VALUED


_SMOOTH = ("unknown", "pi", "sin", "cos", "root", "inverse", "exp", "log", *_ANALYTIC)


def _is_smooth(atoms: Sequence[Atom], a: Polynomial) -> bool:
    """Whether every atom in a formula, and in what it is made of, is of a kind with a rate.

    An unknown, the exact angle pi, a sine, a cosine, a root, one over something, e to a power,
    and a log are. Where each has a value, and where the root and one over something are not zero,
    they are differentiable, and `_change` gives the derivative by the chain rule. A log has a
    value only where what it is the log of is above zero, and it is differentiable there. A floor,
    a whole number, a whole turn, a least, and an integral are not taken here.
    """
    seen: set[int] = set()
    waiting = list(_atoms_in(a))
    while waiting:
        atom = waiting.pop()
        if atom not in seen:
            seen.add(atom)
            if atoms[atom].kind not in _SMOOTH:
                return False
            waiting += _atoms_in(atoms[atom].of)
    return True


def _exact_square_root(a: Polynomial) -> Fraction | None:
    """The root that is not below zero of a number that is the square of a fraction, or `None`."""
    if set(a) != {()} or a[()] < 0:
        return None
    number = a[()]
    top, bottom = isqrt(number.numerator), isqrt(number.denominator)
    return (
        Fraction(top, bottom)
        if top * top == number.numerator and bottom**2 == number.denominator
        else None
    )


_AT_AN_END = ("sin", "cos", "root", "inverse", "exp", "log", *_ANALYTIC)
"""The kinds of atom that `_at` makes again where the unknown that runs is at an end."""


def _at(atoms: Sequence[Atom], a: Polynomial, by: int, end: Polynomial) -> Polynomial:
    """A formula where the unknown `by` is the formula `end`, and each atom is rebuilt with it.

    An atom that is about `by` is another atom there: the sine of its angle there, one over what is
    under the line there, the root of what is under the root there, e to its power there, the log
    of what it is the log of there. It has to be an atom that is already in the list, of the same
    kind and of the same formula, so that nothing is taken on trust: for a wave at a known angle
    there is the exact value, and one over a number is that number's inverse. e to the power 0 is
    1, and the log of 1 is 0. No other e to a number or log of a number is worked out: it is the
    atom of that number, if the list has one. A wave of an angle that has no atom of its own is
    made from the waves that are in the list, by the laws of `_wave_by_laws`. A formula that is not
    about `by` is as it was.
    """
    put: dict[int, Polynomial] = {by: end}

    def rebuilt(atom: int) -> Polynomial:
        if atom in put:
            return put[atom]
        if by not in _unknowns(atoms, _atom(atom)):
            return _atom(atom)
        one = atoms[atom]
        _ask(one.kind in _AT_AN_END, "an atom of this kind has no end")
        of = _put_atoms(one.of, {x: rebuilt(x) for x in _atoms_in(one.of)}, keep=True)
        found: Polynomial
        exact = _exact_angle_wave(atoms, one.kind, of) if one.kind in ("sin", "cos") else None
        if exact is not None:
            found = _number(exact)
        elif one.kind == "inverse" and set(of) == {()}:
            _ask(of[()] != 0, "one over zero has no value at an end")
            found = _number(1 / of[()])
        elif one.kind == "root" and (_square := _exact_square_root(of)) is not None:
            found = _number(_square)
        elif one.kind == "root" and not of:
            found = _number(0)
        elif one.kind in ("atan", "erf_integral") and not of:
            found = {}
        elif (one.kind == "gamma" and of in (_number(1), _number(2))) or (
            one.kind == "exp" and not of
        ):
            found = _number(1)
        elif one.kind == "log" and of == _number(1):
            found = _number(0)
        else:
            same = next((n for n, b in enumerate(atoms) if b.kind == one.kind and b.of == of), None)
            if same is None and one.kind in ("sin", "cos"):
                found = _settle_waves(atoms, _wave_by_laws(atoms, one.kind, of))
            else:
                _ask(same is not None, "an atom at an end is not in the list of atoms")
                assert same is not None
                found = _atom(same)
        put[atom] = found
        return found

    for atom in _atoms_in(a):
        rebuilt(atom)
    return _put_atoms(a, put, keep=True)


_Waves = tuple[Polynomial | None, Polynomial | None]
"""The sine and the cosine of one angle. One that is `None` is not in the list of atoms."""


def _wave_by_laws(
    atoms: Sequence[Atom], kind: str, angle: Polynomial, *, budget: int | None = None
) -> Polynomial:
    """The sine or cosine of an angle that has no atom of its own, from waves that are in the list.

    The angle is a sum of terms, each a number times a product of atoms, and three laws are used.
    The opposite angle turns the sine and keeps the cosine. The sum of two angles has the sine
    `sin a cos b + cos a sin b` and the cosine `cos a cos b - sin a sin b`. A whole multiple of an
    angle is that angle added up. Each holds for every angle, so the wave that is made is the wave
    of this angle, whichever way the prover wrote it. If the prover wrote it another way, the two
    differ as formulas only by the circle, which `same` settles.

    Every wave that a law needs has to be an atom in the list, or to have an exact value.
    """
    missing = "an atom at an end is not in the list of atoms"
    # A term with zero in front adds nothing, and is no multiple of any angle.
    angle = {monomial: share for monomial, share in angle.items() if share}
    _ask(budget is None or len(angle) <= budget, "too many terms in a wave expansion")
    terms = [
        _waves_of_term(atoms, monomial, share, max_multiple=budget)
        for monomial, share in sorted(angle.items())
    ]
    if len(terms) == 1:
        alone = terms[0][0 if kind == "sin" else 1]
        _ask(alone is not None, missing)
        assert alone is not None
        return alone
    sine, cosine = _number(0), _number(1)
    for term in terms:
        _ask(term[0] is not None and term[1] is not None, missing)
        assert term[0] is not None and term[1] is not None
        sine, cosine = _waves_added((sine, cosine), (term[0], term[1]))
    return sine if kind == "sin" else cosine


def _waves_added(
    one: tuple[Polynomial, Polynomial], other: tuple[Polynomial, Polynomial]
) -> tuple[Polynomial, Polynomial]:
    """The sine and cosine of the sum of two angles, from those of each: the addition law."""
    return (
        _add(_times(one[0], other[1]), _times(one[1], other[0])),
        _add(_times(one[1], other[1]), _times(one[0], other[0]), -1),
    )


def _waves_of_term(
    atoms: Sequence[Atom], monomial: Monomial, share: Fraction, *, max_multiple: int | None = None
) -> _Waves:
    """The sine and cosine of one term of an angle: `share` times a product of atoms.

    It is exact where the term is a known angle. Otherwise it is made from the two waves of a part
    of the term: an angle in the list that the term is a whole number of times, with either sign.
    Of several such parts, the one that takes the fewest steps is used, and the term itself first.
    """
    term = {monomial: share}
    exact = _exact_angle_wave(atoms, "sin", term), _exact_angle_wave(atoms, "cos", term)
    if exact[0] is not None and exact[1] is not None:
        return _number(exact[0]), _number(exact[1])
    parts: dict[Fraction, dict[str, int]] = {}
    for number, one in enumerate(atoms):
        if one.kind in ("sin", "cos") and set(one.of) == {monomial} and one.of[monomial]:
            times = share / one.of[monomial]
            if (
                times.denominator == 1
                and times
                and (max_multiple is None or abs(times) <= max_multiple)
            ):
                parts.setdefault(times, {}).setdefault(one.kind, number)
    if not parts:
        return None, None
    times = min(parts, key=lambda times: (abs(times), times < 0))
    found = parts[times]
    sine = _atom(found["sin"]) if "sin" in found else None
    cosine = _atom(found["cos"]) if "cos" in found else None
    if abs(times) > 1:
        if sine is None or cosine is None:
            return None, None
        part = (sine, cosine)
        whole = part
        for _ in range(abs(int(times)) - 1):
            whole = _waves_added(whole, part)
        sine, cosine = whole
    if times < 0 and sine is not None:
        sine = _add({}, sine, -1)
    return sine, cosine


def _has_derivative_jet(atoms: Sequence[Atom], *formulas: Polynomial) -> bool:
    return any(
        jet is not None and any(jet.index)
        for jet in (atoms[n].jet for n in _reachable(atoms, *formulas))
    )

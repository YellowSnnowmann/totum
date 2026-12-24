"""The rule `emerges`: the one motion that is regular at a singular point, from a series.

The series is put into the rates again with whole numbers and the remainder is bounded with exact
intervals, each number of them with at most `intervals._MOST_BITS` bits a part (ADR 128).

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

from collections.abc import Container, Iterable, Mapping, Sequence
from dataclasses import dataclass
from fractions import Fraction

from .atoms import Atom, _atoms_in
from .core import Claim, Interval, Json, Polynomial, _ask
from .formulas import _change, _unknowns
from .intervals import (
    _derivative,
    _exact,
    _exact_power,
    _interval_of,
    _power_interval,
    _times_interval,
)
from .polynomials import _add, _atom, _number, _power, _times
from .statements import Emergence, Statement
from .work import (
    _TERM,
    _add_numbers,
    _divide_numbers,
    _multiply_numbers,
    _number_work,
    _pass_work,
    _spend,
    _subtract_numbers,
)


def _lowest(a: Polynomial, atom: int) -> int:
    """The lowest power of an atom in a polynomial that is not 0."""
    _spend(_pass_work(a))
    return min(dict(monomial).get(atom, 0) for monomial in a)


def _lifted(a: Polynomial, atom: int, power: int) -> Polynomial:
    """A polynomial divided by a power of an atom that every term has."""
    _spend(_pass_work(a))
    found: Polynomial = {}
    for monomial, number in a.items():
        powers = dict(monomial)
        powers[atom] = powers.get(atom, 0) - power
        found[tuple(sorted((x, p) for x, p in powers.items() if p))] = number
    return found


def _put_in(a: Polynomial, to: Mapping[int, Polynomial]) -> Polynomial:
    """A polynomial with a formula for some of its atoms, all put in at once."""
    total: Polynomial = {}
    for monomial, number in a.items():
        term = _number(number)
        rest = []
        for atom, power in monomial:
            if atom in to:
                term = _times(term, _power(to[atom], power))
            else:
                rest.append((atom, power))
        total = _add(total, _times(term, {tuple(rest): Fraction(1)}))
    return total


def _over_one_denominator(
    atoms: Sequence[Atom], a: Polynomial, to: Mapping[int, Polynomial]
) -> tuple[Polynomial, list[tuple[Polynomial, int]]]:
    """A formula with each atom in `to` put in, as a polynomial over a product of powers.

    The atoms that are one over a polynomial are taken out: with D = the polynomial of each, and
    J the highest power of its atom that the formula has, the formula is the first polynomial
    divided by the product of the powers D^J that come second. Each D has `to` put into it.
    """
    inverse = sorted(atom for atom in _atoms_in(a) if atoms[atom].kind == "inverse")
    for atom in inverse:
        _ask(
            all(atoms[x].kind == "unknown" for x in _atoms_in(atoms[atom].of)),
            "a denominator is of plain unknowns",
        )
    most = {atom: max(dict(monomial).get(atom, 0) for monomial in a) for atom in inverse}
    bottoms = {atom: _put_in(atoms[atom].of, to) for atom in inverse}
    _ask(all(bottoms.values()), "a denominator is 0")
    top: Polynomial = {}
    for monomial, number in a.items():
        powers = dict(monomial)
        term = _put_in({tuple((x, p) for x, p in monomial if x not in most): number}, to)
        for atom in inverse:
            term = _times(term, _power(bottoms[atom], most[atom] - powers.get(atom, 0)))
        top = _add(top, term)
    return top, [(bottoms[atom], most[atom]) for atom in inverse]


def _centred(a: Polynomial, box: Mapping[int, Interval], keep: Container[int] = ()) -> Interval:
    """An interval that holds a polynomial on a box, with each wide side taken about its middle.

    A number between two ends is its middle plus a number from minus to plus half the width. The
    polynomial is worked out again so, so that what a number makes of itself cancels before it is
    bounded, as 2x - 2x does, and the width that is left is the one that the formula really has.
    """
    moved: dict[int, Polynomial] = {}
    narrow: dict[int, Interval] = {}
    for atom, (low, high) in box.items():
        if atom in keep or low == high:
            narrow[atom] = (low, high)
        else:
            middle = _divide_numbers(_add_numbers(low, high), 2)
            moved[atom] = _add(_number(middle), _atom(atom))
            half = _divide_numbers(_subtract_numbers(high, low), 2)
            narrow[atom] = (-half, half)
    return _interval_of(_put_in(a, moved), narrow, most_power=None)


def _pulled(
    atoms: Sequence[Atom],
    a: Polynomial,
    to: Mapping[int, Polynomial],
    clock: int,
    box: Mapping[int, Interval],
    minus: Polynomial | None = None,
) -> tuple[int | None, Interval]:
    """A formula, less a polynomial, as a power of the clock times a number in an interval.

    `to` is put into the formula first. The power is the lowest one that the top of the fraction
    has, less those of its denominators. The interval holds what is left, at each point of the box,
    where the clock goes from 0. It is the power None, with the interval 0, if there is nothing
    left. A denominator that may be 0 after its power of the clock is taken out is refused.
    """
    top, bottoms = _over_one_denominator(atoms, a, to)
    if minus is not None:
        whole = _number(1)
        for bottom, power in bottoms:
            whole = _times(whole, _power(bottom, power))
        top = _add(top, _times(minus, whole), -1)
    if not top:
        return None, (Fraction(0), Fraction(0))
    low = _lowest(top, clock)
    below: Interval = (Fraction(1), Fraction(1))
    for bottom, power in bottoms:
        least = _lowest(bottom, clock)
        low -= power * least
        lifted = _centred(_lifted(bottom, clock, least), box, (clock,))
        below = _times_interval(below, _power_interval(lifted, power))
    _ask(below[0] > 0 or below[1] < 0, "a denominator may be 0 near the singular point")
    above = _centred(_lifted(top, clock, _lowest(top, clock)), box, (clock,))
    over = (_divide_numbers(1, below[1]), _divide_numbers(1, below[0]))
    return low, _times_interval(above, over)


def _bounds_of_numbers(
    atoms: Sequence[Atom], given: Sequence[Claim], numbers: Iterable[int]
) -> dict[int, Interval]:
    """The ends between which each unknown that never changes is, as the givens say plainly."""
    wanted = set(numbers)
    low: dict[int, Fraction] = {}
    high: dict[int, Fraction] = {}
    for atom in wanted:
        _spend(_TERM)
        one = atoms[atom]
        if one.above is not None:
            low[atom] = max(low.get(atom, one.above), one.above)
        if one.below is not None:
            high[atom] = min(high.get(atom, one.below), one.below)
        if one.range is not None:
            low[atom] = max(low.get(atom, one.range[0]), one.range[0])
            high[atom] = min(high.get(atom, one.range[1]), one.range[1])
    for kind, of in given:
        names = _atoms_in(of)
        if len(names) != 1:
            continue
        [atom] = names
        alone = ((atom, 1),)
        if atom not in wanted or not set(of) <= {(), alone} or alone not in of:
            continue
        # The quotient, and its comparison with the ends found so far.
        _spend(_number_work(of.get((), Fraction(0)), of[alone]) * 3)
        value = -of.get((), Fraction(0)) / of[alone]
        if kind == "==" or (kind in (">", ">=") and of[alone] > 0):
            low[atom] = max(low.get(atom, value), value)
        if kind == "==" or (kind in (">", ">=") and of[alone] < 0):
            high[atom] = min(high.get(atom, value), value)
    _ask(low.keys() >= wanted and high.keys() >= wanted, "a number has no two ends")
    return {atom: (low[atom], high[atom]) for atom in wanted}


@dataclass
class Emerged:
    """What the series and boxes of a motion come to when they are put into its rates."""

    images: dict[int, tuple[int | None, Interval]]
    """For each unknown that moves: the power of the clock that its rate leaves over, and the
    interval that holds the rest."""
    slopes: dict[tuple[int, int], tuple[int, Fraction]]
    """For each pair of unknowns that move: the power of the clock in how much the rate of one
    changes with the other, and the greatest size of the rest."""


def _emerged(
    atoms: Sequence[Atom],
    rates: Mapping[int, Polynomial],
    e: Emergence,
    numbers: Mapping[int, Interval],
) -> Emerged:
    """Put each series and its box into the rates, and bound what is left, as `_check_emerges` says.

    A number z that moves is its series plus c^order times a number `u` in its box, where c is
    the clock, so the atom of z stands for u from here on. Put into a rate, and less the rate of
    the series, what is left is c^p times a number in an interval. The same is done to how much
    each rate changes with each other unknown, which is c^s times a number.
    """
    moving = sorted(e.series)
    to = {
        z: _add(e.series[z], _times({((e.clock, e.orders[z]),): Fraction(1)}, _atom(z)))
        for z in moving
    }
    box: dict[int, Interval] = {e.clock: (Fraction(0), e.until), **numbers}
    box.update({z: e.boxes[z] for z in moving})
    images: dict[int, tuple[int | None, Interval]] = {}
    slopes: dict[tuple[int, int], tuple[int, Fraction]] = {}
    for z in moving:
        speed = _derivative(e.series[z], e.clock)
        images[z] = _pulled(atoms, rates[z], to, e.clock, box, speed)
        for other in moving:
            change = _change(atoms, rates[z], {other: _number(1)}, set())
            if not change:
                continue
            power, size = _pulled(atoms, change, to, e.clock, box)
            if power is not None:
                slopes[z, other] = (power, max(abs(size[0]), abs(size[1])))
    return Emerged(images, slopes)


def _end_of_emergence(e: Emergence, found: Emerged) -> dict[int, Interval]:
    """What is left of each number over its series at the end: `until^(p + 1) / (p + 1)` times
    the interval of what is left of its rate, if that is c^p times it."""
    ends: dict[int, Interval] = {}
    for z, (power, size) in found.images.items():
        if power is None:
            ends[z] = (Fraction(0), Fraction(0))
        else:
            scale = _divide_numbers(_exact_power(e.until, power + 1), power + 1)
            ends[z] = (
                _exact(_multiply_numbers(scale, size[0])),
                _exact(_multiply_numbers(scale, size[1])),
            )
    return ends


def _check_emerges(s: Statement, data: Json, before: Sequence[Statement]) -> None:
    """The one motion that is regular at a singular point, by a contraction on what is left over.

    The clock c begins at 0, where some rate has a denominator that is 0. Each other unknown z that
    moves is written z = M + c^j u, where M is the series that the statement gives, j its order,
    and u a function that has a box [a, b] to be in. Where c is above 0 the rates are those of the
    motion, so z solves them if and only if u is a fixed point of

        (T u)(c) = c^(-j) times the integral from 0 to c of (rate of z at M + s^j u) - M'(s) ds.

    The checker puts M + c^j u into each rate, less M', and works out each denominator and
    numerator as polynomials. `_pulled` takes the lowest power c^p out of both, and bounds what is
    left over the box with an interval, which is where c is from 0 to `until`, each number that
    never changes is in the box that its givens give it, and each u in its box. What it bounds does
    not have a denominator that is 0. The rest are asks, with c^p times R standing for the
    integrand, and h = p + 1 - j:

    1. h is not below 0. Then (T u)(c) is c^h / (p + 1) times a number of the hull of R, and so is
       in the box for each c, if the hull of 0 and `until`^h / (p + 1) times R is. So T takes paths
       in the boxes to paths in them, and is continuous at 0, where it is R(0, u(0)) / (p + 1) if
       h is 0 and 0 if h is above 0.
    2. The slopes. How much the rate of z changes with another number w is c^s times a number of
       size at most S, so the part of (T u) that is from w changes at most c^(s + k + 1 - j) S / (s
       + k + 1) times the greatest distance of u_w, where k is the order of w. That needs s + k + 1
       above 0 and, so that it grows with c, s + k + 1 - j not below 0. The sum of those over w,
       each times the size of the box of w, must be below the size of the box of z, for each z. So
       T shrinks distances, in the norm of the greatest distance of each u_z divided by the size
       of its box, and by Banach it has one fixed point, which is in the boxes.
    3. That fixed point gives z = M + c^j u on the whole of the clock, from 0. It solves the rates
       where c is above 0 and is regular at 0, with the series as its place there. And it is the
       one motion that has each z in its box, as T has one fixed point there.

    At the end, u is in T u, so z is its series plus what is left, which is only as wide as
    `until^(p + 1) / (p + 1)` times the interval of R. The claims of `goal` are shown at the
    moment `until` from that, each number that never changes in its box, and the unknowns that
    stand for what is left in `remainders` as those intervals.
    """
    e = s.emergence
    assert e is not None
    _ask(
        not (s.throughout or s.always or s.limits or s.each or s.large or s.varies), "not for this"
    )
    _ask(
        all(a.kind in ("unknown", "inverse") for a in s.atoms),
        "a rate uses something that cannot be followed from a singular point",
    )
    clock, moving = e.clock, s.rates.keys() - {e.clock}
    _ask(s.rates.get(clock) == _number(1), "the clock does not change at the rate 1")
    _ask(bool(moving), "nothing but the clock moves")
    _ask(e.series.keys() == moving and e.orders.keys() == moving, "an unknown has no series")
    for atom in e.remainders:
        _ask(atom in moving, "a remainder is of an unknown that moves")
    leftover = set(e.remainders.values())
    _ask(len(leftover) == len(e.remainders), "two unknowns have one remainder")
    _ask(not leftover & s.rates.keys(), "a remainder is something that moves")
    numbers = (s.fixed | _unknowns(s.atoms, *s.rates.values())) - s.rates.keys() - leftover
    _ask(
        _unknowns(s.atoms, *s.rates.values()) <= s.rates.keys() | numbers,
        "a rate is of an unknown that is neither fixed nor moving",
    )
    for atom in moving:
        _ask(
            _unknowns(s.atoms, e.series[atom]) <= {clock} | numbers,
            "a series is of the clock and of what never changes",
        )
        _ask(
            s.atoms[atom].above is None
            and s.atoms[atom].below is None
            and s.atoms[atom].range is None,
            "a moving unknown has no bound of its own",
        )
    _ask(
        all(kind in (">", ">=", "==") for kind, _ in s.goal) and bool(s.goal),
        "a goal is a bound or an equality",
    )
    # Where it begins: the clock at 0, and each unknown at its series there.
    wanted = [_atom(clock)]
    for atom in sorted(moving):
        wanted.append(_add(_atom(atom), _put_in(e.series[atom], {clock: {}}), -1))
    stated = [of for kind, of in s.start if kind == "=="]
    _ask(len(stated) == len(s.start) == len(wanted), "it begins in another place")
    for of in wanted:
        _ask(
            of in stated or _add({}, of, -1) in stated,
            "it begins in another place than the series says",
        )
    box = _bounds_of_numbers(s.atoms, s.given, sorted(numbers))
    found = _emerged(s.atoms, s.rates, e, box)
    _ask_emerged(e, found)
    ends = _end_of_emergence(e, found)
    # The end: each number is its series at the clock `until`, and what is left of it.
    at_end: dict[int, Polynomial] = {clock: _number(e.until)}
    last: dict[int, Interval] = {}
    for z in moving:
        series = _put_in(e.series[z], {clock: _number(e.until)})
        name = e.remainders.get(z, z)
        at_end[z] = _add(series, _atom(name))
        last[name] = ends[z]
    where = {**box, **last}
    for kind, of in s.goal:
        _ask(
            all(s.atoms[atom].kind == "unknown" for atom in _atoms_in(of)),
            "a claim of the goal is of plain unknowns",
        )
        shown = _put_in(of, at_end)
        _ask(_atoms_in(shown) <= where.keys(), "a claim is of an unknown with no bounds")
        if kind == "==":
            _ask(not shown, "an equality of the goal is not shown")
        else:
            low = _centred(shown, where)[0]
            _ask(low > 0 or (kind == ">=" and low >= 0), "a claim is not shown by the boxes")
    s.sure = True


def _ask_emerged(e: Emergence, found: Emerged) -> None:
    """Asks 1 and 2 of `_check_emerges`: the boxes are mapped into themselves, and shrunk."""
    moving = sorted(e.series)
    sizes = {z: max(abs(e.boxes[z][0]), abs(e.boxes[z][1])) for z in moving}
    for z in moving:
        low, high = e.boxes[z]
        power, size = found.images[z]
        reach = (Fraction(0), Fraction(0))
        if power is not None:
            h = power + 1 - e.orders[z]
            _ask(h >= 0, "the series is too short: what is left of its rate is of too low a power")
            scale = _divide_numbers(_exact_power(e.until, h), power + 1)
            reach = (
                _exact(_multiply_numbers(scale, size[0])),
                _exact(_multiply_numbers(scale, size[1])),
            )
            if h > 0:
                reach = (min(reach[0], Fraction(0)), max(reach[1], Fraction(0)))
        _ask(low <= reach[0] and reach[1] <= high, "a path may leave its box")
    for z in moving:
        total = Fraction(0)
        for w in moving:
            if (z, w) not in found.slopes:
                continue
            power, size_of_slope = found.slopes[z, w]
            need = power + e.orders[w] + 1
            _ask(need > 0, "a rate changes too fast with another number near the singular point")
            _ask(
                need - e.orders[z] >= 0,
                "the series is too short: a rate changes with another number at too low a power",
            )
            power_of_until = _exact_power(e.until, need - e.orders[z])
            share = _divide_numbers(_multiply_numbers(power_of_until, size_of_slope), need)
            reached = _multiply_numbers(share, sizes[w])
            total = _exact(_add_numbers(total, reached))
        _ask(total < sizes[z], "the map of paths does not shrink distances")

"""Motions that are followed in boxes of time and place: the rules `reaches` and `periodic_orbit`.

A `Tube` is a polynomial in `s0` (time, from 0 to 1 in each step) and in numbers that each range
over -1 to 1. `_check_reaches` follows every motion that starts in a box, step by step, with whole
numbers. `_turned` asks that new tubes hold all that old ones do, and `_check_return_fixed_point`
shows that a return map has a fixed point. No whole number of a product of tubes, and no number of
the intervals and powers here, has more than `intervals._MOST_BITS` bits (ADR 128).

**Work** (ADR 129). Each operation of a tube is charged to the current budget before it is made:
`work._TERM` for each term that it goes through, and for a product each pair of terms that it
multiplies, with the words of one number times those of the other. A product may not have more
terms, one for each and one for each of their powers, than the statement may make
(`work._Budget.making`), as a formula may not. What the tubes of one step make of products is kept
while the step is checked. A public method called with no budget open takes an allowance of its
own (`work.bounded`).

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

import sys
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from fractions import Fraction
from math import ceil, factorial

from .atoms import Atom, _atoms_in
from .core import Claim, Interval, Json, Polynomial, _ask
from .formulas import _change, _unknowns
from .intervals import (
    _MOST_BITS,
    _TOO_MANY_BITS,
    _derivative,
    _exact,
    _exact_power,
    _exp_point,
    _fraction,
    _interval_of,
    _interval_sum,
    _log_point,
    _scaled,
    _times_interval,
)
from .polynomials import _add, _atom, _number, _polynomial, _put_atoms, _says, _times
from .statements import Statement
from .stream import _StreamSteps
from .work import (
    _TERM,
    _add_numbers,
    _current,
    _keeping,
    _Kept,
    _number_work,
    _pass_work,
    _spend,
    _TooMuchWork,
    _words,
    bounded,
)


def _moved(a: Polynomial, to: Mapping[int, int]) -> Polynomial:
    """A polynomial with other numbers for its atoms."""
    found: Polynomial = {}
    for monomial, number in a.items():
        _ask(all(atom in to for atom, _ in monomial), "it builds on what is not a plain unknown")
        found[tuple(sorted((to[atom], power) for atom, power in monomial))] = number
    return found


_Groups = dict[tuple[int, int], tuple[list[tuple[tuple[int, ...], int]], int]]
"""The terms of a tube for each power of time and degree, with the sum of their sizes."""


@dataclass(frozen=True)
class Tube:
    """A polynomial in s0 = time, from 0 to 1 in each step, and s1, s2, ..., each from -1 to 1.

    It stands for every number that is at most `off` away from its value. All are whole numbers of
    a small unit, 1 / `one`, and whatever is rounded or left out is added to `off`.
    """

    terms: dict[tuple[int, ...], int]
    off: int
    one: int

    @bounded
    def plus(self, other: Tube, scale: int = 1) -> Tube:
        """The sum, with the other taken a whole number of times."""
        # Each term of both is gone through; a scale of more than one word multiplies each number.
        work = _TERM * (1 + len(self.terms) + len(other.terms))
        if _words(scale) > 1:
            work += _words(scale) * sum(map(_words, other.terms.values()))
        _spend(work)
        total = dict(self.terms)
        for powers, number in other.terms.items():
            total[powers] = total.get(powers, 0) + scale * number
        return Tube(total, self.off + abs(scale) * other.off, self.one)

    @bounded
    def times(self, other: Tube, most: Sequence[int]) -> Tube:
        """The product. `most` has the highest power of time, and the highest degree of a term.

        Its third number is how many of s1, s2, ... count once for each power. Those after them are
        for small errors. They count as the highest degree, so that they stay alone in a term.

        A product is the one operation of tubes whose numbers grow with each use, as a power is a
        product of products. So each of its whole numbers is asked against `_MOST_BITS`.

        Each pair of terms that it multiplies is charged before it is made: its powers, and the
        words of its two numbers, which are no more than those of the sizes of their groups. The
        terms that it makes are asked against what the statement may make as they are made.
        """
        exact: dict[tuple[int, ...], int] = {}
        sizes = (self.size(), other.size())
        _spend(3 * _number_work(max(self.off, other.off, 1), max(*sizes, 1)))
        off = self.off * sizes[1] + other.off * sizes[0] + self.off * other.off
        ours, theirs = self._sorted(most), other._sorted(most)
        # One for each term, and one for each of its powers: a tube may have no term.
        width = 1 + len(next(iter(self.terms or other.terms), ()))
        _spend(_product_work(ours, theirs, most, width))
        budget = _current()
        # The most terms that it may make, each of `width`; with no budget open, no fewer than any.
        most_terms = sys.maxsize if budget is None else budget.making() // width
        for (time, degree), (some, large) in ours.items():
            for (later, more), (others, wide) in theirs.items():
                if time + later > most[0] or degree + more > most[1]:
                    off += large * wide  # All of these products are left out.
                    continue
                for one, p in some:
                    for two, q in others:
                        powers = tuple(map(int.__add__, one, two, strict=True))
                        exact[powers] = exact.get(powers, 0) + p * q
                    if len(exact) > most_terms:
                        assert budget is not None
                        budget.too_large(len(exact) * width)
        # Each is rounded down, which leaves out less than 1. No number is larger than the product
        # of the two sizes.
        _spend(len(exact) * (_TERM + (_words(sizes[0]) + _words(sizes[1])) * _words(self.one)))
        terms = {powers: number // self.one for powers, number in exact.items()}
        off = -(-off // self.one) + len(exact)
        if off.bit_length() > _MOST_BITS or any(
            number.bit_length() > _MOST_BITS for number in terms.values()
        ):
            raise _TooMuchWork(_TOO_MANY_BITS)
        return Tube(terms, off, self.one)

    def _sorted(self, most: Sequence[int]) -> _Groups:
        """The terms for each power of time and degree, with the sum of their sizes."""
        _spend(_TERM * (1 + len(self.terms)))
        found: _Groups = {}
        first = 1 + most[2]
        for powers, number in self.terms.items():
            if number:
                key = (powers[0], sum(powers[1:first]) + most[1] * sum(powers[first:]))
                terms, size = found.get(key, ([], 0))
                terms.append((powers, number))
                found[key] = (terms, size + abs(number))
        return found

    @bounded
    def size(self) -> int:
        """At least the size of the polynomial, without `off`, as no power is above 1."""
        _spend(_TERM + len(self.terms))
        return sum(map(abs, self.terms.values()))

    @bounded
    def least(self) -> int:
        """No number that it stands for is below this. An even power of s1, ... is not below 0."""
        _spend(_TERM * (1 + len(self.terms)))
        low = -self.off
        for powers, number in self.terms.items():
            even = all(power % 2 == 0 for power in powers[1:])
            low += 0 if even and number > 0 and any(powers) else number if even else -abs(number)
        return low

    @bounded
    def at(self, time: int) -> Tube:
        """The same at the start of the step, or at its end."""
        _spend(_TERM * (1 + len(self.terms)))
        total: dict[tuple[int, ...], int] = {}
        for powers, number in self.terms.items():
            if time or not powers[0]:
                rest = (0, *powers[1:])
                total[rest] = total.get(rest, 0) + number
        return Tube(total, self.off, self.one)

    @bounded
    def when(self, time: Tube, most: Sequence[int]) -> Tube:
        """The same at a time that depends on s1, s2, ..., and is from 0 to 1 for all of them."""
        _spend(_TERM * (1 + len(self.terms)))
        powers_of: dict[int, dict[tuple[int, ...], int]] = {}
        for powers, number in self.terms.items():
            powers_of.setdefault(powers[0], {})[(0, *powers[1:])] = number
        total = Tube({(0,) * len(_any(time)): 0}, 0, self.one)
        for power in range(max(powers_of), -1, -1):
            total = total.times(time, most).plus(Tube(powers_of.get(power, {}), 0, self.one))
        return Tube(total.terms, total.off + self.off, self.one)

    @bounded
    def slope(self) -> Tube:
        """How fast the polynomial changes with time, without `off`."""
        _spend(_TERM * (1 + len(self.terms)))
        terms = {(p[0] - 1, *p[1:]): p[0] * number for p, number in self.terms.items() if p[0]}
        return Tube(terms, 0, self.one)


def _value(
    formula: Polynomial,
    tubes: Sequence[Tube],
    most: Sequence[int],
    made: dict[tuple[int, ...], Tube] | None = None,
    kept: _Kept | None = None,
) -> Tube:
    """A formula, for what each atom can be. `made` keeps the products of these same tubes.

    With `kept`, each product that `made` comes to hold is kept in it by its weight, for as long as
    the caller holds `made`.
    """
    made = {} if made is None else made
    one = tubes[0].one
    nothing = (0,) * len(next(iter(tubes[0].terms)))
    total = Tube({nothing: 0}, 0, one)
    _spend(_pass_work(formula))
    for monomial, number in formula.items():
        part = Tube({nothing: one}, 0, one)
        atoms = tuple(atom for atom, power in monomial for _ in range(power))
        # Each factor, and each first part of the product that is looked for in `made`.
        _spend(_TERM * len(atoms) + len(atoms) * len(atoms) // 2)
        for n, atom in enumerate(atoms):
            if atoms[: n + 1] not in made:
                made[atoms[: n + 1]] = product = part.times(tubes[atom], most) if n else tubes[atom]
                if kept is not None and n:
                    kept.add(len(product.terms) * (1 + len(nothing)))
            part = made[atoms[: n + 1]]
        # Times p / q: each term is rounded down, and so is off by less than 1.
        p, q = number.numerator, number.denominator
        # Each number of the tube, no larger than its size, times p and over q.
        scale = _words(number)
        _spend(len(part.terms) * (_TERM + _words(part.size()) * scale) + _words(part.off) * scale)
        terms = {powers: n * p // q for powers, n in part.terms.items()}
        total = total.plus(Tube(terms, -(-part.off * abs(p) // q) + len(terms), one))
    return total


def _read_tubes(data: Json, one: int, many: int, atoms: int, most: Sequence[int]) -> list[Tube]:
    tubes = []
    for terms, off in data:
        found: dict[tuple[int, ...], int] = {(0,) * (many + 1): 0}
        for powers, number in terms:
            good = len(powers) == many + 1 and all(type(p) is int and p >= 0 for p in powers)
            _ask(good, "a power is not a whole number")
            _ask(powers[0] <= most[0], "a time power is above the declared order")
            _ask(tuple(powers) not in found or not any(powers), "a term is there twice")
            _ask(type(number) is int, "a tube is inexact")
            found[tuple(powers)] = number
        _ask(type(off) is int and off >= 0, "a tube is narrower than nothing")
        tubes.append(Tube(found, off, one))
    _ask(len(tubes) == atoms, "each atom needs a tube")
    return tubes


def _check_reaches(
    s: Statement, data: Json, before: Sequence[Statement], *, divergence: Polynomial | None = None
) -> None:
    """Follow every motion that starts in a box, in steps of time.

    Each atom, including roots, reciprocals, exponentials, and logs, changes at a rate
    that is a polynomial in the atoms. Each step has a polynomial P for each, and a width.

    **Why a step is right.** Let d be how far an atom is from its P, at most `off` at the start of
    the step. For all numbers within `off + grow` of their polynomials, the rate of d is shown to be
    below `grow`, with time from 0 to 1. Take the last time until which each d was at most `off +
    grow * time`. If it is before 1, all are below `off + grow` there, and so for a little longer.
    But then no d can have grown faster than allowed, so it was not the last time. And as all stay
    in bounds, the motion does not end, and what is divided by does not get to 0. Nor does a root
    that changes, as `_change` asks for one over it, and that is one of the atoms too.

    A step begins in the tubes with which the one before it ended, or in others that hold them. See
    `_turned` for those.
    """
    _ask(not s.always and not s.throughout and bool(s.goal) and bool(s.rates), "it needs a goal")
    many, most, bits = data["many"], data["most"], data["bits"]
    whole = all(type(number) is int and 0 <= number <= 10_000 for number in (many, *most, bits))
    _ask(whole and len(most) == 3 and most[2] <= many, "the size of the tubes is not given")
    one = 1 << bits
    n = len(s.atoms)
    _ask(
        all(what.kind in ("unknown", "root", "inverse", "exp", "log") for what in s.atoms),
        "a reach has no whole number, exact angle, or wave",
    )
    unknowns = {atom for atom, what in enumerate(s.atoms) if what.kind == "unknown"}
    _ask(unknowns <= s.rates.keys() | s.fixed, "an unknown has no rate, and is not fixed")
    _ask(not _unknowns(s.atoms, *(of for _, of in s.given)) & s.rates.keys(), "it moves")
    changes = [_change(s.atoms, _atom(atom), s.rates, set()) for atom in range(n)]
    close = _read_gaps(s, data, changes)
    ready: list[Tube] | None = None
    tubes: list[Tube] = []
    elapsed = lasting = Fraction(0)
    integrated = (Fraction(0), Fraction(0))
    _ask(
        isinstance(data["steps"], (list, _StreamSteps)) and bool(data["steps"]),
        "there are no steps",
    )
    for step in data["steps"]:
        if divergence is not None and ready is not None:
            integrated = _interval_sum(
                integrated, _scaled(_tube_bounds(_value(divergence, tubes, most)), lasting)
            )
            # The bottom of the sum of the times may grow with each step of a bottom of its own.
            elapsed = _exact(_add_numbers(elapsed, lasting))
        tubes = _read_tubes(step["tubes"], one, many, n, most)
        starts = [tube.at(0) for tube in tubes]
        if ready is None:
            _check_start(s, starts, close, most)
            if s.section is not None:
                axis, level, lower_bound, upper_bound = s.section
                center = (lower_bound + upper_bound) / 2
                for state, point in ((axis, level), (1 - axis, center)):
                    tube = starts[state]
                    constant = tube.terms.get((0,) * (many + 1), 0)
                    _ask(
                        abs(point * one - constant) <= tube.off,
                        "the section center is not covered at zero initial coordinates",
                    )
        elif "turned" in step:
            _turned(s, ready, starts, step["turned"], close, most)
        else:
            for old, new in zip(ready, starts, strict=True):
                gap = old.plus(Tube(new.terms, 0, one), -1)
                _ask(gap.size() + gap.off <= new.off, "a step does not begin where one ended")
        lasting, grow = _fraction(step["time"], "a time is not an exact number"), step["grow"]
        _ask(lasting > 0 and len(grow) == n, "a step takes no time")
        _ask(all(type(more) is int and more >= 0 for more in grow), "a tube may not get narrower")
        wide = [Tube(t.terms, t.off + more, one) for t, more in zip(tubes, grow, strict=True)]
        made: dict[tuple[int, ...], Tube] = {}
        around = close.beside(wide, most)
        _check_log_tubes(s.atoms, close.of, around, most)
        with _keeping() as kept:
            for change, tube, more in zip(close.changes, tubes, grow, strict=True):
                rate = _times(_number(lasting), change)
                _spend(_TERM * (1 + len(tube.terms)))
                if rate or any(powers[0] and number for powers, number in tube.terms.items()):
                    gap = _value(rate, around, most, made, kept).plus(tube.slope(), -1)
                    _ask(gap.size() + gap.off < more, "a motion may leave its tube")
        tubes = wide
        ready = [tube.at(1) for tube in wide]
    assert ready is not None
    crossed = [of for kind, of in s.goal if kind == "=="]
    _ask(len(crossed) <= 1, "only one equality can be waited for")
    _ask(bool(crossed) == ("when" in data), "an equality needs a time at which it comes true")
    if crossed:
        # In the last step, for each motion by itself: it is below 0 at `when` - off, and above at
        # `when` + off, or the other way round. So it is 0 in between, as it does not jump.
        [when] = _read_tubes([data["when"]], one, many, 1, most)
        nothing = (0,) * (many + 1)
        _ask(not any(powers[0] for powers in when.terms), "a time depends on itself")
        until = Tube({nothing: one}, 0, one).plus(when, -1)
        _ask(when.least() >= 0 and until.least() >= 0, "a time is not in the last step")
        sides = []
        for more in (-when.off, when.off):
            time = Tube({nothing: more}, 0, one).plus(Tube(when.terms, 0, one))
            value = _value(crossed[0], [tube.when(time, most) for tube in tubes], most)
            sides.append((value.least() > 0, Tube({}, 0, one).plus(value, -1).least() > 0))
        [(high, low), (higher, lower)] = sides
        _ask((low and higher) or (high and lower), "it may not be crossed")
        ready = [tube.when(when, most) for tube in tubes]
        if divergence is not None:
            _check_return_fixed_point(
                s, tubes, when, most, lasting, elapsed, integrated, divergence
            )
    for kind, of in s.goal:
        if kind != "==":
            least = _value(of, ready, most).least()
            _ask(kind != "!=" and (least > 0 or (kind == ">=" and least == 0)), "it may miss")
    # Each motion stays in its tubes up to that moment, so it does not end before it. Nothing is
    # said of every moment, and what is given is about nothing that moves, so nothing else ends it.
    s.sure = divergence is None


def _check_periodic_orbit(s: Statement, data: Json, before: Sequence[Statement]) -> None:
    """Reuse reachability replay on the section, then validate a fixed point of its return."""
    _ask(
        len(s.atoms) == len(s.rates) == 2
        and all(
            a.kind == "unknown" and a.above is None and a.below is None and a.range is None
            for a in s.atoms
        )
        and not (s.fixed or s.given or s.always or s.throughout),
        "a periodic orbit needs two unbounded states and autonomous polynomial rates",
    )
    section = data["section"]
    _ask(isinstance(section, list) and len(section) == 4, "a section needs four fields")
    axis, *written = section
    _ask(type(axis) is int and axis in s.rates, "no such section axis")
    level, low, high = [_fraction(n, "a section number is not exact") for n in written]
    _ask(low < high, "the section interval must have positive width")
    along = 1 - axis
    face = _add(_atom(axis), _number(level), -1)
    starts = (
        ("==", face),
        (">=", _add(_atom(along), _number(low), -1)),
        (">=", _add(_number(high), _atom(along), -1)),
    )
    _ask(
        len(s.start) == len(starts) and all(_says(s.start, kind, of) for kind, of in starts),
        "the start differs from the section interval",
    )
    _ask(
        len(s.goal) == 2
        and _says(s.goal, "==", face)
        and (_says(s.goal, ">", s.rates[axis]) or _says(s.goal, ">", _add({}, s.rates[axis], -1))),
        "a return needs the same section and a crossing direction",
    )
    s.section = axis, level, low, high
    divergence = _add(_derivative(s.rates[axis], axis), _derivative(s.rates[along], along))
    _check_reaches(s, data, before, divergence=divergence)


def _tube_bounds(tube: Tube) -> Interval:
    return Fraction(tube.least(), tube.one), Fraction(
        -Tube({}, 0, tube.one).plus(tube, -1).least(), tube.one
    )


def _zero_initial_places(tube: Tube, places: int) -> Tube:
    terms = {p: n for p, n in tube.terms.items() if not any(p[1 : 1 + places])}
    # A zero polynomial still needs its coordinate count in Tube.when.
    return Tube(terms or {(0,) * len(_any(tube)): 0}, tube.off, tube.one)


def _check_return_fixed_point(
    s: Statement,
    tubes: Sequence[Tube],
    when: Tube,
    most: Sequence[int],
    lasting: Fraction,
    elapsed: Fraction,
    integrated: Interval,
    divergence: Polynomial,
) -> None:
    """A transverse crossing defines a smooth map on the interval, with one fixed point inside.

    At either end of the flight the determinant of (field, section tangent) is the normal
    rate. Flow transports the field to itself and scales determinants by exp(integral div).
    Projecting the transported tangent back onto the section adds a multiple of the field,
    preserving that determinant. Their quotient therefore gives the scalar map derivative.
    """
    assert s.section is not None
    axis, level, low, high = s.section
    along = 1 - axis
    # The original coordinates remain fixed when the step changes its error coordinates.
    # They are zero for the center flight, as checked at the initial step.
    center_tube = _zero_initial_places(tubes[along], most[2])
    center_when = _zero_initial_places(when, most[2])
    end = _tube_bounds(center_tube.when(center_when, most))
    last = _scaled(_tube_bounds(when), lasting)
    _ask(elapsed + last[0] > 0, "the crossing may be at the start")
    normal = s.rates[axis]
    if not _says(s.goal, ">", normal):
        normal = _add({}, normal, -1)
    speed = _value(normal, tubes, most)
    _ask(speed.least() > 0, "the final step is not transverse to the section")
    incoming = _interval_of(normal, {axis: (level, level), along: (low, high)})
    _ask(incoming[0] > 0, "the initial section is not transverse in that direction")
    integrated = _interval_sum(
        integrated, _times_interval(_tube_bounds(_value(divergence, tubes, most)), last)
    )
    multiplier = _exp_point(integrated[0], when.one)[0], _exp_point(integrated[1], when.one)[1]
    a, b = _tube_bounds(speed)
    derivative = _times_interval(_times_interval(multiplier, incoming), (1 / b, 1 / a))
    residual = (derivative[0] - 1, derivative[1] - 1)
    _ask(sum(residual) != 0, "there is no inverse for the middle residual slope")
    inverse = Fraction(2) / sum(residual)
    center, radius = (low + high) / 2, (high - low) / 2
    offset = _scaled((end[0] - center, end[1] - center), -inverse)
    slope = _interval_sum((Fraction(1), Fraction(1)), _scaled(residual, -inverse))
    image = _interval_sum(offset, _times_interval(slope, (-radius, radius)))
    _ask(-radius < image[0] <= image[1] < radius, "the Krawczyk interval does not fit inside")


def _check_periodic_continuation(s: Statement, other: Statement) -> None:
    """Extend the existential return by repeating its autonomous polynomial flight."""
    assert other.section is not None
    _ask(
        not (s.given or s.start or s.throughout or s.always or s.goal or s.fixed),
        "a periodic return supplies only the existence of a motion going round",
    )
    here = {atom.name: n for n, atom in enumerate(s.atoms)}
    _ask(len(here) == len(other.atoms) == len(s.atoms), "it is about another motion")
    to = {n: here[atom.name] for n, atom in enumerate(other.atoms) if atom.name in here}
    _ask(
        len(to) == len(here)
        and all(other.atoms[n] == s.atoms[m] for n, m in to.items())
        and {to[n]: _moved(rate, to) for n, rate in other.rates.items()} == s.rates,
        "it is about another motion",
    )
    axis, level, low, high = other.section
    s.section = to[axis], level, low, high


@dataclass(frozen=True)
class _Gaps:
    """Sums of unknowns, such as x - y, and the formulas of a motion as written with them.

    Two things that are close have a small gap between two places that are not small. In a product
    of tubes, what is left out and what is rounded is as large as the places are, and that of x^2,
    - 2 x y, and y^2 adds up. The tube of x - y is found first, and there x and y cancel. Its square
    is then as small as it should be.

    **Why this is right.** A gap is a number that the unknowns make, so it is in the tube that their
    tubes give. And a formula with gaps in it is the one it stands for, as putting each gap back
    gives the same polynomial.
    """

    each: list[Polynomial]
    changes: list[Polynomial]
    """How fast each atom changes, where a gap is numbered after all atoms."""
    of: list[Polynomial]
    """What each root is of, and what each one over something is over."""

    def beside(self, tubes: Sequence[Tube], most: Sequence[int]) -> list[Tube]:
        """The tubes of all atoms, and after them that of each gap."""
        return [*tubes, *(_value(gap, tubes, most) for gap in self.each)]

    def made_of(self, atom: int) -> set[int]:
        """All atoms that have to be known first, also those in a gap."""
        first = len(self.of)
        found = _atoms_in(self.of[atom])
        return {one for one in found if one < first}.union(
            *(_atoms_in(self.each[one - first]) for one in found if one >= first)
        )


def _read_gaps(s: Statement, data: Json, changes: list[Polynomial]) -> _Gaps:
    """The gaps of a certificate, if it has any, and the formulas that it writes with them."""
    n, of = len(s.atoms), [what.of for what in s.atoms]
    if "gaps" not in data:
        return _Gaps([], changes, of)
    each = [_polynomial(one, n) for one in data["gaps"]["each"]]
    for gap in each:
        _ask(all(s.atoms[a].kind == "unknown" for a in _atoms_in(gap)), "a gap is of unknowns only")
    back = {n + at: gap for at, gap in enumerate(each)}

    def read(written: Json, meant: list[Polynomial]) -> list[Polynomial]:
        found = [_polynomial(one, n + len(each)) for one in written]
        _ask(len(found) == n, "each atom needs a formula")
        for one, known in zip(found, meant, strict=True):
            _ask(_put_atoms(one, back, keep=True) == known, "a gap does not stand for what it is")
        return found

    return _Gaps(each, read(data["gaps"]["rates"], changes), read(data["gaps"]["of"], of))


def _turned(
    s: Statement,
    old: Sequence[Tube],
    new: Sequence[Tube],
    back: Json,
    close: _Gaps,
    most: Sequence[int],
) -> None:
    """Whether new tubes hold all that old ones do, with new errors e1, e2, ... in place of the old.

    These are the last of s1, s2, ..., one for each unknown x that moves. In its new tube, x is A
    + the sum of B e, with numbers B and with no e in A. Any numbers C are given in `back`. Let w be
    x - A, which the old tube knows, and take for e the sum of C w. Two things are left to show:

    - Each e is from -1 to 1.
    - x is as near to A + B e as its tube says. That is w - B C w, so it is small if C undoes B.

    Each derived atom then needs a fresh bound, as at the start.
    """
    one, first = old[0].one, 1 + most[2]
    moving = sorted(s.rates)
    _ask(
        len(back) == len(moving) == len(_any(old[0])) - first, "there is no error for each unknown"
    )
    _ask(all(len(row) == len(moving) for row in back), "a number is missing")
    _ask(all(type(number) is int for row in back for number in row), "a number is inexact")
    left: list[Tube] = []
    times: list[list[int]] = []
    for atom, (tube, what) in enumerate(zip(new, s.atoms, strict=True)):
        # Two passes over its terms, and for an unknown that moves a term for each error.
        width = len(next(iter(tube.terms), ()))
        _spend(_TERM * (2 * len(tube.terms) + len(moving) * width))
        plain = {powers: number for powers, number in tube.terms.items() if not any(powers[first:])}
        if what.kind != "unknown":
            continue
        gap = old[atom].plus(Tube(plain, 0, one), -1)
        rest = {powers: number for powers, number in tube.terms.items() if powers not in plain}
        if atom in s.rates:
            _ask(all(sum(powers) == 1 for powers in rest), "an error is not alone")
            alone = [
                tuple(int(n == at) for n in range(len(_any(tube))))
                for at in range(first, first + len(moving))
            ]
            times.append([rest.get(powers, 0) for powers in alone])
            left.append(gap)
        else:
            _ask(not rest, "what never changes has no error that turns")
            _ask(gap.size() + gap.off <= tube.off, "a step does not begin where one ended")
    for row in back:
        error = Tube({}, 0, one)
        for number, gap in zip(row, left, strict=True):
            error = error.plus(gap, number)
        _ask(error.size() + error.off <= one * one, "an error is more than 1")
    # Each B C is a sum of products of the numbers of the errors and of `back`.
    most_times = max((_words(b) for row in times for b in row), default=1)
    most_back = max((_words(c) for row in back for c in row), default=1)
    for at, atom in enumerate(moving):
        missed = 0
        _spend(len(left) * (len(back) * (_TERM + most_times * most_back) + _TERM))
        for n, gap in enumerate(left):
            # What B C is off from 1 here, or from 0.
            product = sum(b * row[n] for b, row in zip(times[at], back, strict=True))
            missed += abs(one * one * (at == n) - product) * (gap.size() + gap.off)
        _ask(missed <= new[atom].off * one * one, "a tube does not hold the one before it")
    beside = close.beside(new, most)
    for atom, what in enumerate(s.atoms):
        _ask(what.kind in ("unknown", "root", "inverse", "exp", "log"), "a reach has no wave")
        if what.kind != "unknown":
            _solves(what.kind, close.of[atom], new[atom], beside, most)


def _check_log_tubes(
    atoms: Sequence[Atom],
    formulas: Sequence[Polynomial],
    tubes: Sequence[Tube],
    most: Sequence[int],
) -> None:
    for atom, of in zip(atoms, formulas, strict=True):
        if atom.kind == "log":
            _ask(_value(of, tubes, most).least() > 0, "a log argument may be zero or negative")


def _elementary_tube(kind: str, of: Tube, most: Sequence[int]) -> Tube:
    """Compose a tube with exp or log using Taylor at its polynomial's constant term.

    The argument's width propagates through tube arithmetic. Ignored powers, coefficient
    intervals and rounding add to the width, as does a Lagrange bound on the Taylor tail.
    """
    one = of.one
    zero = (0,) * len(_any(of))
    middle = Fraction(of.terms.get(zero, 0), one)
    delta = of.plus(Tube({zero: -of.terms.get(zero, 0)}, 0, one))
    low = min(middle, Fraction(of.least(), one))
    high = max(middle, Fraction(-Tube({}, 0, one).plus(of, -1).least(), one))
    radius = max(middle - low, high - middle)
    degree = min(most[1], 10)
    if kind == "exp":
        at = _exp_point(middle, one)
        coefficients = [_scaled(at, Fraction(1, factorial(n))) for n in range(degree + 1)]
        tail = _exp_point(high, one)[1] * _exact_power(radius, degree + 1) / factorial(degree + 1)
    else:
        _ask(low > 0, "a log argument may be zero or negative")
        # On a positive interval the log is increasing. A constant model is tighter when
        # the Taylor tail around the polynomial's center covers the entire range many times.
        if radius >= low:
            a, b = _log_point(low, one)[0], _log_point(high, one)[1]
            center = round((a + b) * one / 2)
            return Tube({zero: center}, ceil(max(center - a * one, b * one - center)), one)
        coefficients = [_log_point(middle, one)]
        for n in range(1, degree + 1):
            c = Fraction((-1) ** (n - 1), n) / _exact_power(middle, n)
            coefficients.append((c, c))
        tail = _exact_power(radius / low, degree + 1) / (degree + 1)
    result = Tube({zero: 0}, 0, one)
    for a, b in reversed(coefficients):
        center = round((a + b) * one / 2)
        width = ceil(max(center - a * one, b * one - center))
        result = result.times(delta, most).plus(Tube({zero: center}, width, one))
    return Tube(result.terms, result.off + ceil(tail * one), one)


def _solves(
    kind: str, formula: Polynomial, tube: Tube, tubes: Sequence[Tube], most: Sequence[int]
) -> None:
    """Whether the tube of a derived atom holds it, if the others are right.

    It has to solve its equation nearly, and then is near the right number: for i = 1 / D and a
    guess g, |i - g| is |1 - g D| / |D|. For r = sqrt(p) and a guess g > 0, |r - g| is |p - g^2|
    over r + g.
    """
    one = tube.one
    guess, of = Tube(tube.terms, 0, one), _value(formula, tubes, most)
    if kind in ("exp", "log"):
        gap = _elementary_tube(kind, of, most).plus(guess, -1)
        _ask(gap.size() + gap.off <= tube.off, "a tube misses what it is for")
        return
    _ask(kind in ("root", "inverse"), "an unsupported atom has a tube")
    if kind == "inverse":
        below = max(of.least(), Tube({}, 0, one).plus(of, -1).least())
        gap = guess.times(of, most).plus(Tube({(0,) * len(_any(tube)): one}, 0, one), -1)
    else:
        below = guess.least()
        _ask(of.least() >= 0, "a root may be of a number below zero")
        gap = guess.times(guess, most).plus(of, -1)
    _ask(below > 0, "a formula may have no value")
    _ask((gap.size() + gap.off) * one <= tube.off * below, "a tube misses what it is for")


def _check_start(s: Statement, tubes: Sequence[Tube], close: _Gaps, most: Sequence[int]) -> None:
    """Whether the tubes hold all that the start allows.

    Each unknown is between two numbers, with an s of its own for where, or is said to be equal to a
    formula in others. See `_solves` for derived atoms.

    The atoms are gone through again and again, in order, until each is settled, so a chain of
    starts that are each written in the next is gone through once for each link. Each time, an
    unknown is asked only of the claims in which it stands alone with a number (`_starts_at` reads
    no other), found once, in the order of `known`: with them all asked each time, 400 unknowns
    started so took 24 seconds.
    """
    known = [*s.given, *s.start]
    alone_in: dict[int, list[Claim]] = {}
    for claim in known:
        for monomial in claim[1]:
            if len(monomial) == 1 and monomial[0][1] == 1:
                alone_in.setdefault(monomial[0][0], []).append(claim)
    beside = close.beside(tubes, most)
    taken: set[int] = set()
    settled: set[int] = set()
    made_of: dict[int, set[int]] = {}
    waiting = [atom for atom, what in enumerate(s.atoms)]
    while waiting:
        _spend(_TERM * len(waiting))
        left = []
        for atom in waiting:
            what, tube = s.atoms[atom], tubes[atom]
            _ask(what.kind in ("unknown", "root", "inverse", "exp", "log"), "a reach has no wave")
            if what.kind != "unknown":
                if atom not in made_of:
                    made_of[atom] = close.made_of(atom)
                if not made_of[atom] <= settled:
                    left.append(atom)
                    continue
                _solves(what.kind, close.of[atom], tube, beside, most)
            elif not _starts_at(atom, alone_in.get(atom, ()), tubes, settled, taken, most):
                left.append(atom)
                continue
            settled.add(atom)
        _ask(len(left) < len(waiting), "nothing says where an unknown starts")
        waiting = left


def _product_work(ours: _Groups, theirs: _Groups, most: Sequence[int], width: int) -> int:
    """The work of a product of tubes, before it is made, from the groups of their terms by power
    of time and degree: for each pair of groups that it multiplies, 10, the `width` of a term and
    the words of the sizes of the two groups, which bound those of their numbers, for each pair of
    their terms; and for each pair of groups that it leaves out, 10 and the words of their sizes,
    as it multiplies the sizes.

    With few groups it goes through their pairs. With more pairs than powers of time and degree, it
    sums the groups of `theirs` no higher than each power of time and degree, as a group of ours
    meets those no higher than what it leaves of `most`: so no pass goes over the pairs, which
    took as long as the product. The two give the same number; the sums cost 10 for each power.
    """
    top_time, top_degree = most[0], most[1]
    cells = (top_time + 1) * (top_degree + 1)
    if top_time < 0 or top_degree < 0 or len(ours) * len(theirs) <= cells:
        each = [
            (later, more, len(others), _words(wide))
            for (later, more), (others, wide) in theirs.items()
        ]
        work = 0
        for (time, degree), (some, size) in ours.items():
            count, words = len(some), _words(size)
            for later, more, many, wide in each:
                if time + later > top_time or degree + more > top_degree:
                    work += _TERM + words * wide
                else:
                    work += count * many * (_TERM + width + words * wide)
        return work
    _spend(_TERM * cells)
    # For each power of time t and degree d, of the groups of `theirs` at t and d: how many, their
    # terms, their terms times the words of their sizes, and the words of their sizes.
    columns = top_degree + 1
    tables = [[0] * cells for _ in range(4)]
    met, terms, terms_words, met_words = tables
    groups = words_of_all = 0
    for (later, more), (others, wide) in theirs.items():
        wide_words = _words(wide)
        groups += 1
        words_of_all += wide_words
        if later <= top_time and more <= top_degree:
            at = later * columns + more
            met[at] += 1
            terms[at] += len(others)
            terms_words[at] += len(others) * wide_words
            met_words[at] += wide_words
    # Summed over those no higher in degree, then no higher in time.
    for table in tables:
        for at in range(cells):
            if at % columns:
                table[at] += table[at - 1]
        for at in range(columns, cells):
            table[at] += table[at - columns]
    work = 0
    for (time, degree), (some, size) in ours.items():
        words = _words(size)
        if time <= top_time and degree <= top_degree:
            at = (top_time - time) * columns + top_degree - degree
            n, k, kw, w = met[at], terms[at], terms_words[at], met_words[at]
        else:
            n = k = kw = w = 0
        work += len(some) * (k * (_TERM + width) + words * kw)
        work += (groups - n) * _TERM + words * (words_of_all - w)
    return work


def _any(tube: Tube) -> tuple[int, ...]:
    return next(iter(tube.terms))


def _starts_at(
    atom: int,
    known: Sequence[Claim],
    tubes: Sequence[Tube],
    settled: set[int],
    taken: set[int],
    most: Sequence[int],
) -> bool:
    """Whether what is known of the start puts an unknown in its tube."""
    tube, alone = tubes[atom], ((atom, 1),)
    low: list[Fraction] = []
    high: list[Fraction] = []
    for kind, of in known:
        times = of.get(alone, Fraction(0))
        _spend(_TERM + sum(_number_work(number, times) for number in of.values()))
        rest = (
            {monomial: -number / times for monomial, number in of.items() if monomial != alone}
            if times
            else {}
        )
        if not times or atom in _atoms_in(rest):
            continue
        if kind == "==" and _atoms_in(rest) and _atoms_in(rest) <= settled:
            gap = _value(rest, tubes, most).plus(Tube(tube.terms, 0, tube.one), -1)
            if gap.size() + gap.off <= tube.off:
                return True
        if not _atoms_in(rest) and kind != "!=":
            number = rest.get((), Fraction(0))
            low += [number] if kind == "==" or times > 0 else []
            high += [number] if kind == "==" or times < 0 else []
    if not low or not high:
        return False
    _spend(
        sum(_number_work(number, tube.one) for number in (*low, *high)) + _TERM * len(tube.terms)
    )
    least, largest = max(low) * tube.one, min(high) * tube.one
    used = [powers for powers, number in tube.terms.items() if number and any(powers)]
    middle = sum(number for powers, number in tube.terms.items() if not any(powers))
    wide = 0
    if used:
        # middle + wide s, where no other unknown has this s.
        _ask(len(used) == 1 and sum(used[0]) == 1 and not used[0][0], "a start is not a box")
        at = used[0].index(1)
        _ask(at not in taken, "two unknowns start at places that depend on each other")
        taken.add(at)
        wide = abs(tube.terms[used[0]])
    inside = middle - wide - tube.off <= least and largest <= middle + wide + tube.off
    _ask(inside, "a tube does not hold all of the start")
    return True

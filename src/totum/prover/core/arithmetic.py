"""Arithmetic on polynomials of names, below the formulas that are made from it.

`_multiply` and `_power` multiply polynomials, `_written_out` replaces the square of each root by
what it is the root of, and `_reduce_waves` makes the circle `sin^2 + cos^2 = 1` a fact by writing
each sine squared as one minus a cosine squared. `_Below` and `_times` do the same for sums of
fractions, as `unknowns.py` needs them. Nothing here knows what an `Unknown` is: it works on the
dictionaries of `polynomials.py`, with the names of `state.py`.
"""

import itertools
from collections.abc import Iterable, Mapping
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from math import comb

from totum.checking.evidence import note
from totum.prover.core import state
from totum.prover.core.state import _names
from totum.prover.polynomials import Monomial, Polynomial, add, constant, times


def _multiply(a: Polynomial, b: Polynomial) -> Polynomial:
    """The product. Squares of roots stay as they are, as written out they are long."""
    total: dict[Monomial, Fraction] = {}
    get = total.get
    for (one, p), (two, q) in itertools.product(a.items(), b.items()):
        monomial = times(one, two)
        # `total.get(monomial, Fraction(0)) + p * q`, without a zero made for each term.
        value = p * q
        have = get(monomial)
        if have is not None:
            total[monomial] = have + value
        else:
            total[monomial] = value if type(value) is Fraction else Fraction(0) + value
    return {monomial: number for monomial, number in total.items() if number}


def _written_out(a: Polynomial) -> Polynomial:
    """The same, with the square of each root replaced by what it is the root of.

    Each term is written out on its own and added in, in order, as `add` adds. A term in which
    each root is to the power 1, and each other name to a power of at least 1, is itself. Any
    other is its number times what the same term with the number 1 is written out as, which is
    kept (`_written_out_one`).
    """
    result: dict[Monomial, Fraction] = {}
    get = result.get
    for monomial, number in a.items():
        if all(n == 1 or (n > 1 and _names[x].square is None) for x, n in monomial):
            parts: Iterable[tuple[Monomial, Fraction]] = ((monomial, number),)
        else:
            parts = ((m, number * share) for m, share in _written_out_one(monomial))
        for m, share in parts:
            # What `add(result, {m: share})` makes, without a copy of the sum for each term.
            found = get(m, Fraction(0)) + share
            if found:
                result[m] = found
            else:
                result.pop(m, None)
    return result


@lru_cache(maxsize=1 << 14)
def _written_out_one(monomial: Monomial, /) -> tuple[tuple[Monomial, Fraction], ...]:
    """The terms of a term with the number 1 written out, in order: a root to a power n is the
    square that it is the root of to the power n // 2, times the root if n is odd.

    It depends on nothing but the term: a name's square is fixed when the name is made, and names
    are only added. A term with another number is that number times these, in the same order: a
    number above or below zero changes no term into zero, nor zero into another.
    """
    kept = [(x, n % 2 if _names[x].square is not None else n) for x, n in monomial]
    part: Polynomial = {tuple((x, n) for x, n in kept if n): Fraction(1)}
    for x, n in monomial:
        square = _names[x].square
        if square is not None and n > 1:
            part = _written_out(_multiply(part, _power(square, n // 2)))
    return tuple(part.items())


def _power(a: Polynomial, power: int) -> Polynomial:
    result = constant(1)
    for _ in range(power):
        result = _multiply(result, a)
    return result


_Key = frozenset[tuple[Monomial, Fraction]]


_NO_PARTS: frozenset[int] = frozenset()


@dataclass(frozen=True)
class _Below:
    """What something is divided by: above zero if `signed`, and otherwise only not zero."""

    terms: _Key
    signed: bool

    @property
    def base(self) -> Polynomial:
        """The same as a polynomial."""
        return dict(self.terms)


Shape = tuple[object, ...]
"""How a formula was written: ("+", a, b), ("neg", a), ("*", a, b), ("^", a, n), ("inv", a), or
("sqrt", a), with a and b formulas. A formula that was not made in one of these ways has none."""


_Pieces = Mapping[frozenset[tuple[_Below, int]], Polynomial]
"""A sum of fractions: what is on top, for each thing that some of them are over."""


def _times(a: _Pieces, b: _Pieces) -> _Pieces:
    total: dict[frozenset[tuple[_Below, int]], Polynomial] = {}
    for (one, p), (two, q) in itertools.product(a.items(), b.items()):
        below = dict(one)
        for key, power in two:
            below[key] = below.get(key, 0) + power
        under = frozenset(below.items())
        total[under] = add(total.get(under, {}), _multiply(p, q))
    return total


def _has_waves(a: Polynomial) -> bool:
    """Whether a polynomial holds a sine or cosine of a symbolic angle."""
    return state._any_waves and any(_names[atom].trig is not None for one in a for atom, _ in one)


def _reduce_waves(a: Polynomial) -> Polynomial:
    """Replace every `sin(t)^2` by `1 - cos(t)^2`, so that the circle is already a fact.

    This is the only rule of the waves that changes a polynomial. A sine left alone has power
    zero or one. The cosine is kept as it is, and the two names of one angle point at each other.
    """
    current = dict(a)
    while True:
        change = False
        total: dict[Monomial, Fraction] = {}
        for monomial, number in current.items():
            powers: dict[int, int] = dict(monomial)
            for atom, power in monomial:
                one = _names[atom]
                if one.trig == "sin" and power >= 2 and one.partner is not None:
                    rest = dict(powers)
                    rest.pop(atom)
                    for taken in range(power // 2 + 1):
                        made: dict[int, int] = dict(rest)
                        if power % 2:
                            made[atom] = 1
                        if taken:
                            made[one.partner] = made.get(one.partner, 0) + 2 * taken
                        key: Monomial = tuple(sorted(made.items()))
                        size = number * comb(power // 2, taken) * (-1) ** taken
                        total[key] = total.get(key, Fraction(0)) + size
                    change = True
                    break
            else:
                total[monomial] = total.get(monomial, Fraction(0)) + number
        if not change:
            return total
        note(trig=True)
        current = {monomial: number for monomial, number in total.items() if number}

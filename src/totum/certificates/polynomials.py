"""Exact polynomials in atoms: how to make one, add, multiply, raise to a power, and differentiate.

A polynomial is `{monomial: Fraction}`, and a monomial is a tuple of `(atom, power)` pairs. All
the arithmetic is whole numbers and fractions. `_put_atoms` writes formulas in for atoms.
This is the only arithmetic that a claim is checked with.

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

from collections.abc import Callable, Iterable, Sequence
from fractions import Fraction
from heapq import heapify, heappop, heappush
from itertools import product
from math import isqrt
from typing import Any

from .atoms import _COMPLEX_GAMMA, Atom, _atoms_in
from .core import Claim, Json, Polynomial, _ask, _read_number

_HIGHEST_POWER = 1000
"""The highest power of an atom in a formula that a file writes, and in `^` of a construction.

A power is worked out, by the change of a formula and by `_vanishes`, which clears one over a sum by
multiplying by it as often as its power: so a power is work, and a file of 400 bytes with
`(1 / (1 + x))^2000` held the checker for seconds. The highest power in the proofs of the library
and the examples is 80, in a formula, and 9 in a construction (ADR 127). A name's formula (`let`)
is not read here: it is never multiplied out, and has no cap on its powers."""


_TOO_HIGH_POWER = f"a power in a formula is at most {_HIGHEST_POWER:,}"


def _polynomial(data: Json, atoms: int) -> Polynomial:
    """Read a polynomial in the first `atoms` atoms. Floats are refused, as they are not exact.

    A number is a whole number or a fraction a/b, as text or a JSON whole number (`_read_number`),
    and a power is a whole number from 1 to `_HIGHEST_POWER`.
    """
    found: Polynomial = {}
    for number, powers in data:
        _ask(isinstance(number, str | int) and not isinstance(number, bool), "a number is inexact")
        monomial = tuple((atom, power) for atom, power in powers)
        for atom, power in monomial:
            _ask(type(atom) is int and 0 <= atom < atoms, "an atom is used before it is defined")
            _ask(type(power) is int and power > 0, "a power is not a whole number above zero")
            _ask(power <= _HIGHEST_POWER, _TOO_HIGH_POWER)
        _ask(list(monomial) == sorted(dict(monomial).items()), "atoms are out of order")
        _ask(monomial not in found, "a term is there twice")
        found[monomial] = _read_number(number, integers=True)
    return {monomial: number for monomial, number in found.items() if number}


def _add(a: Polynomial, b: Polynomial, scale: Fraction | int = 1) -> Polynomial:
    total = dict(a)
    for monomial, number in b.items():
        total[monomial] = total.get(monomial, Fraction(0)) + scale * number
    return {monomial: number for monomial, number in total.items() if number}


def _times(a: Polynomial, b: Polynomial) -> Polynomial:
    total: Polynomial = {}
    for (one, p), (two, q) in product(a.items(), b.items()):
        powers = dict(one)
        for atom, power in two:
            powers[atom] = powers.get(atom, 0) + power
        monomial = tuple(sorted(powers.items()))
        total[monomial] = total.get(monomial, Fraction(0)) + p * q
    return {monomial: number for monomial, number in total.items() if number}


def _power(a: Polynomial, power: int) -> Polynomial:
    """a to a whole power, as the product of `power` copies of it.

    A polynomial of one term is raised at once: its monomial with each power `power` times as
    high, and its number to the power, which is what the product of the copies is, with the
    monomial written as `_times` writes it. The products no longer grow with the power: `x` to the
    power 3,000,000 took seconds as 3,000,000 of them. The number to the power still grows with it:
    squared k times, a fact of `(3 y)^1000` asks for 3 to the power 1,000 times 2^k, which only a
    budget of work bounds. A polynomial of more terms is multiplied out one product at a time, as
    before, so that its terms come in the same order.
    """
    if power > 0 and len(a) == 1:
        [(monomial, number)] = a.items()
        powers: dict[int, int] = {}
        for atom, times in monomial:
            powers[atom] = powers.get(atom, 0) + times * power
        value = number**power
        return {tuple(sorted(powers.items())): value} if value else {}
    total = _number(1)
    for _ in range(power):
        total = _times(total, a)
    return total


def _weight(a: Polynomial) -> int:
    """The size of a formula as work on it goes: one for each term, and one for each factor of it.

    A term of 300 atoms weighs 301, so a cap in weight bounds the work and the memory that a
    formula takes, where a cap in terms alone would not.
    """
    return sum(1 + len(monomial) for monomial in a)


def _product_work(a: Polynomial, b: Polynomial) -> int:
    """The work of multiplying two formulas: each pair of their terms, with the factors of both.

    It bounds the weight of the product too, before it is made: no product weighs more.
    """
    return len(a) * _weight(b) + len(b) * _weight(a)


def _number(value: Fraction | int) -> Polynomial:
    return {(): Fraction(value)} if value else {}


def _atom(number: int) -> Polynomial:
    return {((number, 1),): Fraction(1)}


def _partial_derivative(polynomial: Polynomial, axis: int) -> Polynomial:
    """Differentiate a rational polynomial with respect to one variable index."""
    result: Polynomial = {}
    for monomial, coefficient in polynomial.items():
        powers = dict(monomial)
        power = powers.pop(axis, 0)
        if power:
            if power > 1:
                powers[axis] = power - 1
            reduced = tuple(sorted(powers.items()))
            term = {reduced: coefficient * power}
            result = _add(result, term)
    return result


_Order = tuple[int, tuple[tuple[int, int], ...]]
"""Where a monomial is in the order of `_square_root`: by degree, and then by `_order`."""


def _order(monomial: tuple[tuple[int, int], ...]) -> _Order:
    """A key for the order of `_square_root`: by degree, and then by the power of each atom in
    turn, the first atom first, as if each monomial listed every atom of the formula.

    It is read from the monomial's own atoms, which are written in order. At the first atom at
    which two monomials of one degree differ, either both have it, and the higher power is the
    later; or one has it, and the other has only later atoms from there on, whose pairs
    `(-atom, power)` are below its pair. So the key takes time by the monomial's own size, and not
    by the number of atoms of the formula.
    """
    return sum(power for _, power in monomial), tuple((-atom, power) for atom, power in monomial)


class _First:
    """A monomial in a heap that gives the one first in the order of `_square_root` first."""

    __slots__ = ("key", "monomial")

    def __init__(self, key: _Order, monomial: tuple[tuple[int, int], ...]) -> None:
        self.key, self.monomial = key, monomial

    def __lt__(self, other: _First) -> bool:
        return self.key > other.key


def _square_root(a: Polynomial, spend: Callable[[int], None] | None = None) -> Polynomial | None:
    """The polynomial q with q * q == a, as written, if there is one, or `None`.

    It is the one whose first term, in the order of degree and then of atoms, is above zero. The
    atoms are taken for names, as `_vanishes` takes them last, so a formula that is a square only
    by what an atom is (as `sin^2 + cos^2` is 1), or only where atoms have a value, is not one: this
    reads what is written, and searches for nothing. Each term of q follows from the first term of
    what is left, as the square root of a number is worked out digit by digit: what is left is a
    less the square of the terms found so far, its first term is twice the first term of q times
    the next one, and it falls in that order at each step. What is left is kept from step to step,
    less twice the terms found times the new one, and its square.

    The work is bounded by the size of a. A square is first asked what each square has: its first
    and last terms are squares, and at the points where every atom is 1, -1 or 2 its value is the
    square of a fraction. A root of more terms than a has, plus one, is not looked for, and nor is
    a term below the root of a's last term; each of these refuses only what is no square, or a
    square whose root is longer than it is, which is the safe side. The answer is then asked
    again whole: a less q times q is 0.

    With `spend`, the work of each step is asked of it before it is done, in the units of a budget
    (`formulas._Budget`): each pass over a counts its terms and their factors, and each product of
    two terms counts one, and the factors of the two.
    """
    if not a:
        return {}
    size = sum(1 + len(monomial) for monomial in a)
    if spend is not None:
        # The first and last terms, the three points, what is left, and its heap.
        spend(6 * size)
    keys: dict[tuple[tuple[int, int], ...], _Order] = {}

    def order(monomial: tuple[tuple[int, int], ...]) -> _Order:
        if monomial not in keys:
            keys[monomial] = _order(monomial)
        return keys[monomial]

    first, last = max(a, key=order), min(a, key=order)
    lead, root = _half(first, a[first])
    lowest, _ = _half(last, a[last])
    if lead is None or lowest is None or root is None:
        return None
    for point in (1, -1, 2):
        value = sum(
            (number * point ** sum(power for _, power in one) for one, number in a.items()),
            Fraction(0),
        )
        if value and _half((), value)[1] is None:
            return None
    floor = order(lowest)
    found: Polynomial = {lead: root}
    left = {monomial: number for monomial, number in a.items() if monomial != first}
    waiting = [_First(order(monomial), monomial) for monomial in left]
    heapify(waiting)
    while left:
        if len(found) > len(a):
            return None
        top = heappop(waiting).monomial
        if top not in left:
            continue
        term = _divided(top, lead)
        if term is None or order(term) < floor:
            return None
        number = left[top] / (2 * root)
        pairs = [*found.items(), (term, number / 2)]
        if spend is not None:
            spend(sum(1 + len(monomial) + len(term) for monomial, _ in pairs))
        for monomial, have in pairs:
            made = _multiplied(monomial, term)
            value = left.get(made, Fraction(0)) - 2 * have * number
            if value:
                left[made] = value
                heappush(waiting, _First(order(made), made))
            else:
                left.pop(made, None)
        found[term] = number
    if spend is not None:
        longest = max(len(monomial) for monomial in found)
        spend(len(found) ** 2 * (1 + 2 * longest) + size)
    if _add(a, _times(found, found), -1):
        return None
    return found


def _half(monomial: tuple[tuple[int, int], ...], number: Fraction) -> tuple[Any, Any]:
    """The term whose square is this one, with a number above zero, or `(None, None)`."""
    if number <= 0 or any(power % 2 for _, power in monomial):
        return None, None
    root = Fraction(isqrt(number.numerator), isqrt(number.denominator))
    if root * root != number:
        return None, None
    return tuple((atom, power // 2) for atom, power in monomial), root


def _divided(
    monomial: tuple[tuple[int, int], ...], by: tuple[tuple[int, int], ...]
) -> tuple[tuple[int, int], ...] | None:
    """A monomial over another, if that is one."""
    powers = dict(monomial)
    for atom, power in by:
        if powers.get(atom, 0) < power:
            return None
        powers[atom] -= power
    return tuple(sorted((atom, power) for atom, power in powers.items() if power))


def _multiplied(
    one: tuple[tuple[int, int], ...], other: tuple[tuple[int, int], ...]
) -> tuple[tuple[int, int], ...]:
    """The product of two monomials."""
    powers = dict(one)
    for atom, power in other:
        powers[atom] = powers.get(atom, 0) + power
    return tuple(sorted(powers.items()))


def _by_power(a: Polynomial, atom: int) -> dict[int, Polynomial]:
    """What each power of an atom is multiplied by."""
    found: dict[int, Polynomial] = {}
    for monomial, number in a.items():
        power = dict(monomial).get(atom, 0)
        rest = tuple(pair for pair in monomial if pair[0] != atom)
        found.setdefault(power, {})[rest] = number
    return found


def _whole_valued(atoms: Sequence[Atom], a: Polynomial) -> bool:
    """Whether a formula is a whole number wherever its atoms have a value.

    It is, if each number in it is whole, and each atom in it is a whole unknown or a floor. The
    whole numbers are closed under sums and products, so this is all that has to be asked.
    """
    return all(number.denominator == 1 for number in a.values()) and all(
        atoms[atom].kind in ("whole", "floor") for atom in _atoms_in(a)
    )


def _made_of(atoms: Sequence[Atom], *formulas: Polynomial) -> set[int]:
    """Every atom in some formulas, and in what each of those atoms is of, all the way down."""
    found: set[int] = set()
    waiting = [atom for one in formulas for atom in _atoms_in(one)]
    while waiting:
        atom = waiting.pop()
        if atom not in found:
            found.add(atom)
            one = atoms[atom]
            waiting += _atoms_in(one.of)
            if one.kind in (*_COMPLEX_GAMMA, "jet", "follow"):
                waiting += [part for arg in one.members for part in _atoms_in(arg)]
    return found


def _put_atoms(a: Polynomial, by: dict[int, Polynomial], keep: bool = False) -> Polynomial:
    """A polynomial with other polynomials for some atoms. With `keep`, the others stay."""
    total: Polynomial = {}
    for monomial, number in a.items():
        part = _number(number)
        for atom, power in monomial:
            value = by.get(atom, _atom(atom)) if keep else by[atom]
            part = _times(part, _power(value, power))
        total = _add(total, part)
    return total


def _ask_unknowns(atoms: Sequence[Atom], numbers: Iterable[Json]) -> None:
    for atom in numbers:
        _ask(type(atom) is int and 0 <= atom < len(atoms), "there is no such unknown")
        _ask(atoms[atom].kind == "unknown", "only an unknown changes or is fixed by itself")


def _ask_fixed(atoms: Sequence[Atom], numbers: Iterable[Json]) -> None:
    """What a motion takes as fixed: plain unknowns, and whole numbers, which never change."""
    for atom in numbers:
        _ask(type(atom) is int and 0 <= atom < len(atoms), "there is no such unknown")
        _ask(
            atoms[atom].kind in ("unknown", "whole"),
            "only an unknown or a whole number is fixed by itself",
        )


def _says(claims: Sequence[Claim], kind: str, of: Polynomial) -> bool:
    """Whether one of the claims is this one. `a == 0` and `-a == 0` are one claim."""
    sides = [of, _add({}, of, -1)] if kind == "==" else [of]
    return any(known == kind and here in sides for known, here in claims)

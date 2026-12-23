"""Exact polynomials in atoms: how to make one, add, multiply, raise to a power, and differentiate.

A polynomial is `{monomial: Fraction}`, and a monomial is a tuple of `(atom, power)` pairs. All
the arithmetic is whole numbers and fractions. `_put_atoms` writes formulas in for atoms.
This is the only arithmetic that a claim is checked with.

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

from collections.abc import Iterable, Sequence
from fractions import Fraction
from itertools import product

from .atoms import _COMPLEX_GAMMA, Atom, _atoms_in
from .core import Claim, Json, Polynomial, _ask


def _polynomial(data: Json, atoms: int) -> Polynomial:
    """Read a polynomial in the first `atoms` atoms. Floats are refused, as they are not exact."""
    found: Polynomial = {}
    for number, powers in data:
        _ask(isinstance(number, str | int) and not isinstance(number, bool), "a number is inexact")
        monomial = tuple((atom, power) for atom, power in powers)
        for atom, power in monomial:
            _ask(type(atom) is int and 0 <= atom < atoms, "an atom is used before it is defined")
            _ask(type(power) is int and power > 0, "a power is not a whole number above zero")
        _ask(list(monomial) == sorted(dict(monomial).items()), "atoms are out of order")
        _ask(monomial not in found, "a term is there twice")
        found[monomial] = Fraction(number)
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

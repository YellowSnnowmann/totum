"""Exact polynomials in atoms: how to make one, add, multiply, raise to a power, and differentiate.

A polynomial is `{monomial: Fraction}`, and a monomial is a tuple of `(atom, power)` pairs. All
the arithmetic is whole numbers and fractions. `_put_atoms` writes formulas in for atoms.
This is the only arithmetic that a claim is checked with.

Each product, sum, power and pass here spends its work from the current budget before it is done
(ADR 129): the charges of `work`, with each merge of two numbers in a product or a sum charged by
their words. A product or a sum also counts its weight as it puts each new term in, and is refused
past what the statement may hold with what it keeps (`work._Budget.making`). With no budget current
they spend nothing, as for the prover. A polynomial of one term to a power is asked first whether
its number would have more bits than the cap on exact numbers (ADR 128) allows.

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

from collections.abc import Callable, Iterable, Sequence
from fractions import Fraction
from heapq import heapify, heappop, heappush
from itertools import product
from math import isqrt
from typing import Any

from .atoms import _COMPLEX_GAMMA, _KINDS_READ, _UNKNOWN_KIND, Atom, _atoms_in
from .core import Claim, Json, Polynomial, Refused, _ask, _read_number
from .intervals import _MOST_BITS, _TOO_MANY_BITS, _exact
from .work import (
    _CURRENT,
    _TERM,
    _Budget,
    _current,
    _number_work,
    _numbers_words,
    _one_term_power_work,
    _pass_work,
    _power_bits,
    _spend,
    _terms_work,
    _times_work,
    _TooMuchWork,
    _words,
)

_HIGHEST_POWER = 1000
"""The highest power of an atom in a formula that a file writes, and in `^` of a construction.

A power is worked out, by the change of a formula and by `_vanishes`, which clears one over a sum by
multiplying by it as often as its power: so a power is work, and a file of 400 bytes with
`(1 / (1 + x))^2000` held the checker for seconds. The highest power in the proofs of the library
and the examples is 80, in a formula, and 9 in a construction (ADR 127). A name's formula (`let`)
is not read here but by its own reader, which holds its powers to the same cap."""


_TOO_HIGH_POWER = f"a power in a formula is at most {_HIGHEST_POWER:,}"


def _polynomial(data: Json, atoms: int) -> Polynomial:
    """Read a polynomial in the first `atoms` atoms. Floats are refused, as they are not exact.

    A number is a whole number or a fraction a/b, as text or a JSON whole number (`_read_number`),
    and a power is a whole number from 1 to `_HIGHEST_POWER`.
    """
    found: Polynomial = {}
    # Each question is asked here, in the order of `_ask` and with its words, without a call for
    # each: most formulas are read once for each statement, so the questions are much of a check.
    for number, powers in data:
        if not (isinstance(number, str | int) and not isinstance(number, bool)):
            raise Refused("a number is inexact")
        monomial = tuple((atom, power) for atom, power in powers)
        for atom, power in monomial:
            if not (type(atom) is int and 0 <= atom < atoms):
                raise Refused("an atom is used before it is defined")
            if not (type(power) is int and power > 0):
                raise Refused("a power is not a whole number above zero")
            if power > _HIGHEST_POWER:
                raise Refused(_TOO_HIGH_POWER)
        if list(monomial) != sorted(dict(monomial).items()):
            raise Refused("atoms are out of order")
        if monomial in found:
            raise Refused("a term is there twice")
        found[monomial] = _read_number(number, integers=True)
    return {monomial: number for monomial, number in found.items() if number}


_ONE_WORD = 2**62
"""A whole number above -2^62 and below it has one word (`work._words`)."""


def _add(a: Polynomial, b: Polynomial, scale: Fraction | int = 1) -> Polynomial:
    """a + scale * b, with its zeros dropped.

    With a budget current, its work is spent first (`work._add_work`), and it is refused if, as its
    terms are put in, it would weigh more than a formula may (`_Budget.making`): a sum only grows,
    so that is asked of the weight that it reaches, before any of it is made.
    """
    budget = _CURRENT.get()
    if isinstance(budget, _Budget):
        # The work of `work._add_work`, and the weight that the sum reaches, in one pass over b,
        # with the words of each number (`work._words`) and the factors of b's terms counted
        # here. Most sums are of a term or two, for which a loop counts a's factors sooner than
        # `sum(map(len, a))` does.
        if len(a) < 8:
            factors = 0
            for monomial in a:
                factors += len(monomial)
        else:
            factors = sum(map(len, a))
        merges = new = b_factors = 0
        get = a.get
        for monomial, number in b.items():
            size = len(monomial)
            b_factors += size
            words = 1 + (number.numerator.bit_length() + number.denominator.bit_length()) // 64
            have = get(monomial)
            if have is None:
                merges += words
                new += 1 + size
            else:
                merges += words * (
                    1 + (have.numerator.bit_length() + have.denominator.bit_length()) // 64
                )
        # A whole number of less than 2^62, as -1, is one word.
        small = type(scale) is int and -_ONE_WORD < scale < _ONE_WORD
        scaled = 1 if small else _words(scale)
        times = scaled * _numbers_words(b) if scaled > 1 else 0
        terms = _TERM * (len(b) + len(a)) + b_factors + factors
        budget.spend(_TERM + terms + merges + times)
        made = len(a) + factors + new
        if made > budget.making():
            budget.too_large(made)
    total = dict(a)
    get = total.get
    one = type(scale) is int and scale == 1
    for monomial, number in b.items():
        # What `total.get(monomial, Fraction(0)) + scale * number` is, without a zero made for
        # each term, or a product by 1: a new term is the fraction that it is, and a whole
        # number is made a fraction, as 0 + it.
        value = number if one else scale * number
        have = get(monomial)
        if have is not None:
            total[monomial] = have + value
        else:
            total[monomial] = value if type(value) is Fraction else Fraction(0) + value
    return {monomial: number for monomial, number in total.items() if number}


def _times(a: Polynomial, b: Polynomial) -> Polynomial:
    """a times b, with its zeros dropped.

    With a budget current, its work but for its merges is spent first (`work._times_work`). Each
    merge of a product of two numbers into the term that it meets is spent as it comes, before it
    is made, by the words of the two, as a sum of two large numbers is as much work as their product
    (ADR 129). Each new term counts its weight as it is put in, and the product is
    refused there if it would weigh more than a formula may (`_Budget.making`).
    """
    budget = _current()
    if budget is None:
        total: Polynomial = {}
        get = total.get
        for (one, p), (two, q) in product(a.items(), b.items()):
            powers = dict(one)
            for atom, power in two:
                powers[atom] = powers.get(atom, 0) + power
            monomial = tuple(sorted(powers.items()))
            # `total.get(monomial, Fraction(0)) + p * q`, without a zero made for each term.
            value = p * q
            have = get(monomial)
            if have is not None:
                total[monomial] = have + value
            else:
                total[monomial] = value if type(value) is Fraction else Fraction(0) + value
        return {monomial: number for monomial, number in total.items() if number}
    # The work of `work._times_work`, worked out here.
    a_words = b_words = 0
    for number in a.values():
        a_words += 1 + (number.numerator.bit_length() + number.denominator.bit_length()) // 64
    for number in b.values():
        b_words += 1 + (number.numerator.bit_length() + number.denominator.bit_length()) // 64
    a_terms = _TERM * len(a) + sum(map(len, a))
    b_terms = _TERM * len(b) + sum(map(len, b))
    budget.spend(_TERM + len(a) * b_terms + len(b) * a_terms + a_words * b_words)
    room, most = budget._surely(), budget.making()
    made = merged = 0
    total = {}
    for (one, p), (two, q) in product(a.items(), b.items()):
        powers = dict(one)
        for atom, power in two:
            powers[atom] = powers.get(atom, 0) + power
        monomial = tuple(sorted(powers.items()))
        value = p * q
        have = total.get(monomial)
        if have is None:
            made += 1 + len(monomial)
            if made > most:
                budget.spend(merged)
                budget.too_large(made)
            total[monomial] = value if type(value) is Fraction else Fraction(0) + value
        else:
            # `_words(have) * _words(value)`, worked out here: most merges are of numbers of one
            # word each, and the two calls cost more than the sum.
            merged += (1 + (have.numerator.bit_length() + have.denominator.bit_length()) // 64) * (
                1 + (value.numerator.bit_length() + value.denominator.bit_length()) // 64
            )
            if merged > room:
                # Refused here if that is past its budget, or else measured, and asked again.
                budget.spend(merged)
                merged, room = 0, budget._surely()
            total[monomial] = have + value
    budget.spend(merged)
    return {monomial: number for monomial, number in total.items() if number}


def _power(a: Polynomial, power: int) -> Polynomial:
    """a to a whole power, as the product of `power` copies of it.

    A polynomial of one term is raised at once: its monomial with each power `power` times as
    high, and its number to the power, which is what the product of the copies is, with the
    monomial written as `_times` writes it. `x` to the power 3,000,000 took seconds as 3,000,000
    products. Its number still grows with the power: `(3 y)` to the power 16,384,000, which squaring
    a fact again and again asks of `_vanishes`, took 18.5 s in `Fraction`'s power alone. So the
    number is first asked whether its power would have more bits than the cap on exact numbers
    allows, by ADR 98's estimate, as `intervals._exact_power` asks: a part of k bits to the power p
    has at least p (k - 1) + 1 bits. One that passes is charged by its words (`work`), made, and
    asked again. To the power 1 it is the one product with 1 that it was, which grows nothing, and
    is charged as that product. A polynomial of more terms is multiplied out one product at a time,
    as before, so that its terms come in the same order, each product charged.
    """
    if power > 0 and len(a) == 1:
        [(monomial, number)] = a.items()
        if power == 1:
            # The one product of 1 and a, which makes no number larger.
            _spend(_times_work(_number(1), a))
        elif max(_power_bits(number.numerator, power), _power_bits(number.denominator, power)) > (
            _MOST_BITS
        ):
            raise _TooMuchWork(_TOO_MANY_BITS)
        else:
            _spend(_one_term_power_work(number, len(monomial), power))
        powers: dict[int, int] = {}
        for atom, times in monomial:
            powers[atom] = powers.get(atom, 0) + times * power
        value = number**power if power == 1 else _exact(number**power)
        return {tuple(sorted(powers.items())): value} if value else {}
    _spend(_TERM)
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
    _spend(_pass_work(polynomial))
    result: Polynomial = {}
    for monomial, coefficient in polynomial.items():
        powers = dict(monomial)
        power = powers.pop(axis, 0)
        if power:
            if power > 1:
                powers[axis] = power - 1
            reduced = tuple(sorted(powers.items()))
            _spend(_number_work(coefficient, power))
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

    With a budget current (`work`), each of its passes, and each operation on two numbers, is spent
    from it too before it is done, by the words of the numbers (ADR 129); and what is left and the
    root, as they are made, are held to the weight that a formula may have (`_Budget.making`).
    """
    if not a:
        return {}
    size = sum(1 + len(monomial) for monomial in a)
    if spend is not None:
        # The first and last terms, the three points, what is left, and its heap.
        spend(6 * size)
    budget = _current()
    if budget is not None:
        budget.spend(_TERM + 6 * _terms_work(a))
    keys: dict[tuple[tuple[int, int], ...], _Order] = {}

    def order(monomial: tuple[tuple[int, int], ...]) -> _Order:
        if monomial not in keys:
            keys[monomial] = _order(monomial)
        return keys[monomial]

    first, last = max(a, key=order), min(a, key=order)
    if budget is not None:
        # The root of a number is worked out from its top and its bottom, as a square is.
        budget.spend(_number_work(a[first], a[first]) + _number_work(a[last], a[last]))
    lead, root = _half(first, a[first])
    lowest, _ = _half(last, a[last])
    if lead is None or lowest is None or root is None:
        return None
    for point in (1, -1, 2):
        value = Fraction(0)
        for one, number in a.items():
            degree = sum(power for _, power in one)
            if budget is not None:
                # The point to the degree has at most the bits of 2 to it.
                budget.spend(_TERM + _words(number) * (1 + (degree + 2) // 64))
            term = number * point**degree
            if budget is not None:
                budget.spend(_number_work(value, term))
            value = value + term
        if budget is not None:
            budget.spend(_number_work(value, value))
        if value and _half((), value)[1] is None:
            return None
    floor = order(lowest)
    found: Polynomial = {lead: root}
    left = {monomial: number for monomial, number in a.items() if monomial != first}
    twice = 2 * root
    held = size - len(first) + len(lead)
    most = budget.making() if budget is not None else 0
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
        if budget is not None:
            budget.spend(_number_work(left[top], twice))
        number = left[top] / twice
        if budget is not None:
            budget.spend(_number_work(number, 2))
        pairs = [*found.items(), (term, number / 2)]
        if spend is not None:
            spend(sum(1 + len(monomial) + len(term) for monomial, _ in pairs))
        for monomial, have in pairs:
            made = _multiplied(monomial, term)
            if budget is not None:
                budget.spend(2 * _TERM + _words(have) + (_words(have) + 1) * _words(number))
            product = 2 * have * number
            before = left.get(made)
            if budget is not None:
                budget.spend(_number_work(Fraction(0) if before is None else before, product))
            value = (Fraction(0) if before is None else before) - product
            if value:
                if before is None:
                    held += 1 + len(made)
                    if budget is not None and held > most:
                        budget.too_large(held)
                left[made] = value
                heappush(waiting, _First(order(made), made))
            elif before is not None:
                held -= 1 + len(made)
                del left[made]
        found[term] = number
        held += 1 + len(term)
        if budget is not None and held > most:
            budget.too_large(held)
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
    _spend(_pass_work(a))
    return _by_power_unspent(a, atom)


def _by_power_unspent(a: Polynomial, atom: int) -> dict[int, Polynomial]:
    """`_by_power` WITHOUT its work spent: its one caller, `formulas._formula_change`, spends
    `_pass_work(a)` just before it, as `_by_power` would. Any other caller calls `_by_power`.

    A term without the atom is its own rest, so only a term with it is written again.
    """
    found: dict[int, Polynomial] = {}
    for monomial, number in a.items():
        powers = dict(monomial)
        if atom in powers:
            power = powers[atom]
            rest = tuple(pair for pair in monomial if pair[0] != atom)
        else:
            power, rest = 0, monomial
        found.setdefault(power, {})[rest] = number
    return found


def _whole_valued(atoms: Sequence[Atom], a: Polynomial) -> bool:
    """Whether a formula is a whole number wherever its atoms have a value.

    It is, if each number in it is whole, and each atom in it is a whole unknown or a floor. The
    whole numbers are closed under sums and products, so this is all that has to be asked.
    """
    _spend(_pass_work(a))
    return all(number.denominator == 1 for number in a.values()) and all(
        atoms[atom].kind in ("whole", "floor") for atom in _atoms_in(a)
    )


def _made_of(atoms: Sequence[Atom], *formulas: Polynomial) -> set[int]:
    """Every atom in some formulas, and in what each of those atoms is of, all the way down. Each
    formula passed over, and each atom visited, is spent from the current budget (ADR 129)."""
    found: set[int] = set()
    budget = _current()
    if budget is not None:
        budget.spend(sum(map(_pass_work, formulas)))
    work, room = 0, budget._surely() if budget is not None else 0
    waiting = [atom for one in formulas for atom in _atoms_in(one)]
    while waiting:
        atom = waiting.pop()
        if atom not in found:
            found.add(atom)
            one = atoms[atom]
            if budget is not None:
                work += _TERM + _pass_work(one.of)
                if one.kind in (*_COMPLEX_GAMMA, "jet", "follow", "partials"):
                    work += sum(map(_pass_work, one.members))
                if work > room:
                    # Refused here if that is past its budget, or else measured, and asked again.
                    budget.spend(work)
                    work, room = 0, budget._surely()
            _ask(one.kind in _KINDS_READ, _UNKNOWN_KIND)
            waiting += _atoms_in(one.of)
            if one.kind in (*_COMPLEX_GAMMA, "jet", "follow", "partials"):
                waiting += [part for arg in one.members for part in _atoms_in(arg)]
        elif budget is not None:
            work += _TERM
    if budget is not None:
        budget.spend(work)
    return found


def _put_atoms(a: Polynomial, by: dict[int, Polynomial], keep: bool = False) -> Polynomial:
    """A polynomial with other polynomials for some atoms. With `keep`, the others stay."""
    _spend(_pass_work(a))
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
    """Whether one of the claims is this one. `a == 0` and `-a == 0` are one claim. Each claim
    that is compared is spent from the current budget, by the terms that it is compared in."""
    sides = [of, _add({}, of, -1)] if kind == "==" else [of]
    budget = _current()
    for known, here in claims:
        if budget is not None:
            budget.spend(_TERM + len(sides) * min(len(here), len(of)))
        if known == kind and here in sides:
            return True
    return False

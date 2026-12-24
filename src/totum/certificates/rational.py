"""Exact rational vectors and matrices, as the standalone certificates read them.

Reads lists and matrices of fractions written as text, each with the reader of every number of the
file (`core._read_number`), and has the determinant, product, transpose, and the tests for a
symmetric or positive definite matrix. All of it is exact.

Each product, quotient, sum and difference of two numbers is charged to the current budget before
it is made, by `work`'s charged operations (ADR 129): so a determinant of many rows, or of numbers
that grow as it is worked out, is bounded by its budget, as is every sum (`_total`, `_dot`).

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

from collections.abc import Iterable, Sequence
from fractions import Fraction

from .core import Polynomial, _ask, _read_number
from .intervals import _interval_of
from .work import (
    _TERM,
    _add_numbers,
    _divide_numbers,
    _multiply_numbers,
    _spend,
    _words,
)


def _read_rationals(data: object, what: str) -> tuple[Fraction, ...]:
    _ask(isinstance(data, list), f"{what} is a list")
    assert isinstance(data, list)
    values: list[Fraction] = []
    for value in data:
        _ask(isinstance(value, str), f"each {what} value is written as a rational")
        assert isinstance(value, str)
        exact = _read_number(value, f"each {what} value is in reduced form")
        _ask(str(exact) == value, f"each {what} value is in reduced form")
        values.append(exact)
    return tuple(values)


def _read_rational_list(data: object, size: int, what: str) -> list[Fraction]:
    _ask(isinstance(data, list) and len(data) == size, f"{what} has one entry per variable")
    assert isinstance(data, list)
    return [_read_number(value, f"{what} uses exact rationals") for value in data]


def _read_rational_matrix(data: object, size: int, what: str) -> list[list[Fraction]]:
    _ask(isinstance(data, list) and len(data) == size, f"{what} is square")
    assert isinstance(data, list)
    return [_read_rational_list(row, size, what) for row in data]


def _evaluate_box_polynomial(poly: Polynomial, point: Sequence[Fraction]) -> Fraction:
    return _interval_of(poly, {index: (value, value) for index, value in enumerate(point)})[0]


def _evaluate_vector_field(
    polynomials: Sequence[Polynomial], point: Sequence[Fraction]
) -> list[Fraction]:
    return [_evaluate_box_polynomial(poly, point) for poly in polynomials]


def _total(numbers: Iterable[Fraction | int]) -> Fraction:
    """The sum of some numbers, from 0 and in their order, as `sum(numbers, Fraction())` makes it,
    with each sum charged before it is made."""
    found = Fraction()
    for number in numbers:
        found = _add_numbers(found, number)
    return found


def _dot(pairs: Iterable[tuple[Fraction | int, Fraction | int]]) -> Fraction:
    """The sum of the products of some pairs of numbers, from 0 and in their order, as
    `sum((x * y for x, y in pairs), Fraction())` makes it, with each product and each sum charged
    before it is made. A pair with a zero in it adds 0, which leaves the sum as it is, so it is
    passed over: the rows of certificates are mostly zeros."""
    found = Fraction()
    for x, y in pairs:
        if x and y:
            found = _add_numbers(found, _multiply_numbers(x, y))
    return found


def _symmetric(matrix: Sequence[Sequence[Fraction]]) -> bool:
    return all(
        matrix[row][column] == matrix[column][row]
        for row in range(len(matrix))
        for column in range(row)
    )


def _positive_definite(matrix: Sequence[Sequence[Fraction]]) -> bool:
    return all(
        _determinant([row[:size] for row in matrix[:size]]) > 0
        for size in range(1, len(matrix) + 1)
    )


def _determinant(rows: Sequence[Sequence[Fraction]]) -> Fraction:
    """Compute a rational determinant by elimination, including row-swap signs.

    A row with a zero below the pivot is left as it is, and so is each entry under a zero of the
    pivot's row: subtracting nothing changes nothing. Each row is charged once, before it is
    worked out: for each entry that changes, its product with the scale and the difference, whose
    words are no more than those of the scale and the entry above together.
    """
    size = len(rows)
    table = [list(row) for row in rows]
    result = Fraction(1)
    for column in range(size):
        # The search for a pivot, the words of the pivot's row, and the zero below it of each row.
        _spend(3 * _TERM * (size - column))
        pivot = next((row for row in range(column, size) if table[row][column]), None)
        if pivot is None:
            return Fraction(0)
        if pivot != column:
            table[column], table[pivot] = table[pivot], table[column]
            result = -result
        above = table[column]
        value = above[column]
        result = _multiply_numbers(result, value)
        changed = [
            (index, _words(above[index])) for index in range(column + 1, size) if above[index]
        ]
        for row in range(column + 1, size):
            below = table[row]
            if not below[column]:
                continue
            scale = _divide_numbers(below[column], value)
            words = _words(scale)
            _spend(
                sum(
                    2 * _TERM + words * up + _words(below[index]) * (words + up)
                    for index, up in changed
                )
            )
            for index, _ in changed:
                below[index] -= scale * above[index]
    return result


def _multiply_rational_matrices(
    left: Sequence[Sequence[Fraction]], right: Sequence[Sequence[Fraction]]
) -> list[list[Fraction]]:
    size = len(left)
    return [
        [_dot((left[i][k], right[k][j]) for k in range(size)) for j in range(size)]
        for i in range(size)
    ]


def _transpose_rational_matrix(matrix: Sequence[Sequence[Fraction]]) -> list[list[Fraction]]:
    return [list(column) for column in zip(*matrix, strict=True)]

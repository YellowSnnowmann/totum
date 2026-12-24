"""Exact rational vectors and matrices, as the standalone certificates read them.

Reads lists and matrices of fractions written as text, each with the reader of every number of the
file (`core._read_number`), and has the determinant, product, transpose, and the tests for a
symmetric or positive definite matrix. All of it is exact.

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

from collections.abc import Sequence
from fractions import Fraction

from .core import Polynomial, _ask, _read_number
from .intervals import _interval_of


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
    """Compute a rational determinant by elimination, including row-swap signs."""
    size = len(rows)
    table = [list(row) for row in rows]
    result = Fraction(1)
    for column in range(size):
        pivot = next((row for row in range(column, size) if table[row][column]), None)
        if pivot is None:
            return Fraction(0)
        if pivot != column:
            table[column], table[pivot] = table[pivot], table[column]
            result = -result
        value = table[column][column]
        result *= value
        for row in range(column + 1, size):
            scale = table[row][column] / value
            for index in range(column + 1, size):
                table[row][index] -= scale * table[column][index]
    return result


def _multiply_rational_matrices(
    left: Sequence[Sequence[Fraction]], right: Sequence[Sequence[Fraction]]
) -> list[list[Fraction]]:
    size = len(left)
    return [
        [sum((left[i][k] * right[k][j] for k in range(size)), Fraction()) for j in range(size)]
        for i in range(size)
    ]


def _transpose_rational_matrix(matrix: Sequence[Sequence[Fraction]]) -> list[list[Fraction]]:
    return [list(column) for column in zip(*matrix, strict=True)]

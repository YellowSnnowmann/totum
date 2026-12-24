"""The Krawczyk test that a box holds one root of a polynomial system, used for `box_root` atoms.

Given the system, a box, and an approximate inverse of its Jacobian, this works out the Krawczyk
image with exact intervals and asks that it lies strictly inside the box. That shows one root and
no other in the box. Everything is recomputed here; nothing of the search is read. Each number of
the image has at most `intervals._MOST_BITS` bits a part (ADR 128), and each operation on two
numbers is charged to the current budget before it is made (ADR 129).

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

from collections.abc import Sequence
from fractions import Fraction

from .atoms import _CheckedBox
from .core import _MOST_POWER, Interval, Polynomial, Refused, _ask
from .intervals import _derivative, _fraction, _interval_of, _interval_sum, _scaled, _times_interval
from .work import (
    _TERM,
    _add_numbers,
    _divide_numbers,
    _multiply_numbers,
    _spend,
    _subtract_numbers,
    bounded_by_size,
)


@bounded_by_size
def check_krawczyk_certificate(data: object) -> bool:
    """Independently check that an exact Krawczyk image lies strictly inside its box."""
    try:
        _check_krawczyk_certificate(data)
    except Refused, TypeError, ValueError, KeyError, ZeroDivisionError:
        return False
    return True


def _check_krawczyk_certificate(data: object) -> _CheckedBox:
    """Check a strict Krawczyk inclusion by exact interval arithmetic.

    The image encloses the preconditioned Newton map. Each centered offset is symmetric, so
    the image radius in a row is the sum of the absolute bounds on the derivative entries
    times the corresponding box radii. Strict inclusion makes this sum smaller than that
    row's box radius. The map is therefore a contraction in the weighted maximum norm and
    has one fixed point inside the box. Nonsingularity makes it a zero of the system.
    """
    words = {"polynomials", "box", "preconditioner"}
    _ask(isinstance(data, dict) and set(data) == words, "a Krawczyk witness has three fields")
    assert isinstance(data, dict)
    raw_polynomials, raw_box, raw_preconditioner = (
        data["polynomials"],
        data["box"],
        data["preconditioner"],
    )
    _ask(isinstance(raw_polynomials, list), "the equations are listed")
    assert isinstance(raw_polynomials, list)
    size = len(raw_polynomials)
    _ask(1 <= size <= 6, "a root system has 1 to 6 equations")
    _ask(
        isinstance(raw_box, list) and len(raw_box) == size, "the box has one interval per variable"
    )
    _ask(
        isinstance(raw_preconditioner, list) and len(raw_preconditioner) == size,
        "the preconditioner is square",
    )
    assert isinstance(raw_box, list) and isinstance(raw_preconditioner, list)
    polynomials = [_read_box_polynomial(raw, size) for raw in raw_polynomials]
    box: list[Interval] = []
    for raw in raw_box:
        _ask(isinstance(raw, list) and len(raw) == 2, "each box interval has two ends")
        assert isinstance(raw, list)
        low, high = (_fraction(value, "box ends are exact rational numbers") for value in raw)
        _ask(low < high, "each box interval has positive width")
        box.append((low, high))
    preconditioner: list[list[Fraction]] = []
    for raw in raw_preconditioner:
        _ask(isinstance(raw, list) and len(raw) == size, "the preconditioner is square")
        assert isinstance(raw, list)
        preconditioner.append(
            [_fraction(value, "preconditioner entries are exact rationals") for value in raw]
        )
    _ask(_nonsingular_rational_matrix(preconditioner), "the preconditioner is nonsingular")

    center = [_divide_numbers(_add_numbers(low, high), 2) for low, high in box]
    jacobian = [
        [_interval_of(_derivative(poly, column), dict(enumerate(box))) for column in range(size)]
        for poly in polynomials
    ]
    point = {index: (value, value) for index, value in enumerate(center)}
    values = [_interval_of(poly, point) for poly in polynomials]
    image = _krawczyk_image(box, values, jacobian, preconditioner)
    _ask(
        all(box[i][0] < image[i][0] and image[i][1] < box[i][1] for i in range(size)),
        "the Krawczyk image lies strictly inside the box",
    )
    return _CheckedBox(tuple(polynomials), tuple(box))


def _krawczyk_image(
    box: Sequence[Interval],
    values: Sequence[Interval],
    jacobian: Sequence[Sequence[Interval]],
    preconditioner: Sequence[Sequence[Fraction]],
) -> list[Interval]:
    """Enclose the Newton image from bounded midpoint values and box derivatives."""
    size = len(box)
    center = [_divide_numbers(_add_numbers(low, high), 2) for low, high in box]
    image: list[Interval] = []
    for row in range(size):
        base: Interval = (center[row], center[row])
        for column in range(size):
            base = _interval_sum(base, _scaled(values[column], -preconditioner[row][column]))
        correction: Interval = (Fraction(0), Fraction(0))
        for column in range(size):
            product: Interval = (Fraction(0), Fraction(0))
            for inner in range(size):
                term = jacobian[inner][column]
                product = _interval_sum(product, _scaled(term, preconditioner[row][inner]))
            factor = (
                _subtract_numbers(int(row == column), product[1]),
                _subtract_numbers(int(row == column), product[0]),
            )
            offset = (
                _subtract_numbers(box[column][0], center[column]),
                _subtract_numbers(box[column][1], center[column]),
            )
            correction = _interval_sum(correction, _times_interval(factor, offset))
        image.append(_interval_sum(base, correction))
    return image


def _read_box_polynomial(data: object, size: int) -> Polynomial:
    """Read a sparse polynomial over local variable indices."""
    _ask(isinstance(data, list), "a polynomial is a list of terms")
    assert isinstance(data, list)
    result: Polynomial = {}
    for term in data:
        _ask(
            isinstance(term, list) and len(term) == 2,
            "a polynomial term has a coefficient and powers",
        )
        assert isinstance(term, list)
        coefficient = _fraction(term[0], "a coefficient is an exact rational")
        powers = term[1]
        _ask(isinstance(powers, list), "powers are a list")
        assert isinstance(powers, list)
        monomial: list[tuple[int, int]] = []
        for pair in powers:
            _ask(
                isinstance(pair, list)
                and len(pair) == 2
                and type(pair[0]) is int
                and 0 <= pair[0] < size
                and type(pair[1]) is int
                and 1 <= pair[1] <= _MOST_POWER,
                "a power names a variable and a positive bounded exponent",
            )
            assert isinstance(pair, list)
            monomial.append((pair[0], pair[1]))
        _ask(
            monomial == sorted(monomial) and len({name for name, _ in monomial}) == len(monomial),
            "powers are sorted and distinct",
        )
        key = tuple(monomial)
        _ask(coefficient != 0 and key not in result, "a nonzero term is listed only once")
        result[key] = coefficient
    return result


def _nonsingular_rational_matrix(rows: Sequence[Sequence[Fraction]]) -> bool:
    """Whether exact row reduction finds a pivot in every column."""
    size = len(rows)
    table = [list(row) for row in rows]
    for column in range(size):
        _spend(_TERM * (size - column))
        pivot = next((row for row in range(column, size) if table[row][column]), None)
        if pivot is None:
            return False
        table[column], table[pivot] = table[pivot], table[column]
        scale = table[column][column]
        table[column] = [_divide_numbers(value, scale) for value in table[column]]
        for row in range(column + 1, size):
            scale = table[row][column]
            table[row] = [
                _subtract_numbers(a, _multiply_numbers(scale, b))
                for a, b in zip(table[row], table[column], strict=True)
            ]
    return True

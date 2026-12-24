"""Matrix exponentials at exact or symbolic time, and linear motions that use them.

`check_exponential_certificate` recomputes `sum (At)^k/k!` and bounds the omitted tail on its
own, or checks `M(0) = I` and `M' = AM` for a polynomial-exponential `M`.
`check_linear_motion_certificate` checks a state against its exponential and its start. Each
operation on two numbers is charged to the current budget before it is made (ADR 129): the terms
of the series grow with each power of the generator, and the budget bounds them.

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

from fractions import Fraction
from math import factorial

from .core import Json, Refused, _ask
from .intervals import _fraction
from .rational import (
    _multiply_rational_matrices,
    _read_rational_list,
    _read_rational_matrix,
    _total,
)
from .work import (
    _add_numbers,
    _divide_numbers,
    _multiply_numbers,
    _one_term_power_work,
    _spend,
    bounded_by_size,
)


@bounded_by_size
def check_exponential_certificate(data: object) -> bool:
    """Check a matrix exponential's Taylor bound or its symbolic differential equation."""
    try:
        if isinstance(data, dict) and set(data) == {"generator", "terms"}:
            _check_symbolic_exponential(data)
        else:
            _check_exponential_certificate(data)
    except Refused, TypeError, ValueError, KeyError, ZeroDivisionError:
        return False
    return True


def _check_exponential_certificate(data: object) -> None:
    """Recompute `sum (At)^k/k!` and independently bound its omitted tail."""
    fields = {"generator", "time", "degree", "value", "exact", "error_bound"}
    _ask(
        isinstance(data, dict) and set(data) == fields, "an exponential certificate has six fields"
    )
    assert isinstance(data, dict)
    raw_generator = data["generator"]
    _ask(isinstance(raw_generator, list), "the generator matrix is written as rows")
    assert isinstance(raw_generator, list)
    size = len(raw_generator)
    _ask(1 <= size <= 6, "a generator is 1 to 6 square")
    generator = _read_rational_matrix(raw_generator, size, "generator")
    value = _read_rational_matrix(data["value"], size, "exponential value")
    time = _fraction(data["time"], "time is an exact rational")
    degree = data["degree"]
    _ask(type(degree) is int and 0 <= degree <= 64, "the Taylor degree is from 0 to 64")
    exact = data["exact"]
    _ask(type(exact) is bool, "the result is exact or bounded")
    bound = _fraction(data["error_bound"], "the error bound is an exact rational")
    _ask(bound >= 0, "the error bound is nonnegative")

    identity = [[Fraction(int(row == column)) for column in range(size)] for row in range(size)]
    total = [row[:] for row in identity]
    term = [row[:] for row in identity]
    for order in range(1, degree + 1):
        product = _multiply_rational_matrices(term, generator)
        term = [
            [_divide_numbers(_multiply_numbers(entry, time), order) for entry in row]
            for row in product
        ]
        total = [[_add_numbers(total[i][j], term[i][j]) for j in range(size)] for i in range(size)]
    _ask(value == total, "the written value is the exact rational Taylor sum")

    next_product = _multiply_rational_matrices(term, generator)
    next_term = [
        [_divide_numbers(_multiply_numbers(entry, time), degree + 1) for entry in row]
        for row in next_product
    ]
    nilpotent_through_degree = time == 0 or all(entry == 0 for row in next_term for entry in row)
    _ask(exact is nilpotent_through_degree, "exactness agrees with a zero next Taylor term")
    if exact:
        _ask(bound == 0, "an exact exponential has zero error")
        return
    norm = max((_total(abs(value) for value in row) for row in generator), default=Fraction(0))
    argument = _multiply_numbers(norm, abs(time))
    _ask(argument < 1, "the Taylor remainder bound requires ||A||∞ times |time| below one")
    _spend(_one_term_power_work(argument, 0, degree + 1))
    power = argument ** (degree + 1)
    required = _divide_numbers(power, _multiply_numbers(factorial(degree + 1), 1 - argument))
    _ask(bound >= required, "the written bound covers the Taylor remainder")


def _check_symbolic_exponential(data: dict[str, Json]) -> None:
    """Check M(0) = I and M' = AM coefficient by coefficient for polynomial-exponential M."""
    raw_generator = data["generator"]
    _ask(
        isinstance(raw_generator, list) and 1 <= len(raw_generator) <= 6,
        "a generator is 1 to 6 square",
    )
    assert isinstance(raw_generator, list)
    size = len(raw_generator)
    generator = _read_rational_matrix(raw_generator, size, "generator")
    raw_terms = data["terms"]
    _ask(isinstance(raw_terms, list) and 1 <= len(raw_terms) <= size, "one term per distinct rate")
    assert isinstance(raw_terms, list)
    zero = [[Fraction(0)] * size for _ in range(size)]
    initial = [row[:] for row in zero]
    seen: set[Fraction] = set()
    remaining = size
    for term in raw_terms:
        _ask(
            isinstance(term, dict) and set(term) == {"rate", "coefficients"},
            "a symbolic exponential term lists its rate and polynomial coefficients",
        )
        assert isinstance(term, dict)
        rate = _fraction(term["rate"], "the rate is an exact rational")
        _ask(rate not in seen, "symbolic exponential rates are distinct")
        seen.add(rate)
        raw_coefficients = term["coefficients"]
        _ask(
            isinstance(raw_coefficients, list) and 1 <= len(raw_coefficients) <= remaining,
            "the total number of coefficients is at most the matrix size",
        )
        assert isinstance(raw_coefficients, list)
        remaining -= len(raw_coefficients)
        coefficients = [
            _read_rational_matrix(item, size, "polynomial coefficient") for item in raw_coefficients
        ]
        for i in range(size):
            for j in range(size):
                initial[i][j] = _add_numbers(initial[i][j], coefficients[0][i][j])
        pairs = zip(coefficients, [*coefficients[1:], zero], strict=True)
        for degree, (current, following) in enumerate(pairs):
            product = _multiply_rational_matrices(generator, current)
            _ask(
                all(
                    _add_numbers(
                        _multiply_numbers(degree + 1, following[i][j]),
                        _multiply_numbers(rate, current[i][j]),
                    )
                    == product[i][j]
                    for i in range(size)
                    for j in range(size)
                ),
                "the derivative and the generator product agree at each degree",
            )
    _ask(
        all(initial[i][j] == int(i == j) for i in range(size) for j in range(size)),
        "the symbolic exponential starts at the identity",
    )


@bounded_by_size
def check_linear_motion_certificate(data: object) -> bool:
    """Check a linear-motion state against its exponential and initial vector."""
    try:
        _check_linear_motion_certificate(data)
    except Refused, TypeError, ValueError, KeyError, ZeroDivisionError:
        return False
    return True


def _check_linear_motion_certificate(data: object) -> None:
    """Verify the matrix exponential, its action on the start, and the propagated error."""
    fields = {"exponential", "initial", "values", "error_bound"}
    _ask(
        isinstance(data, dict) and set(data) == fields, "a motion-state certificate has four fields"
    )
    assert isinstance(data, dict)
    exponential = data["exponential"]
    _check_exponential_certificate(exponential)
    assert isinstance(exponential, dict)
    raw_value = exponential["value"]
    assert isinstance(raw_value, list)
    size = len(raw_value)
    matrix_value = _read_rational_matrix(raw_value, size, "exponential value")
    initial = _read_rational_list(data["initial"], size, "initial state")
    state = _read_rational_list(data["values"], size, "motion state")
    expected = [
        _total(
            _multiply_numbers(matrix_value[row][column], initial[column]) for column in range(size)
        )
        for row in range(size)
    ]
    _ask(state == expected, "the motion state is the exponential times its initial state")
    matrix_error = _fraction(exponential["error_bound"], "the matrix error is rational")
    state_error = _fraction(data["error_bound"], "the state error is rational")
    initial_norm = max((abs(value) for value in initial), default=Fraction(0))
    _ask(
        state_error >= _multiply_numbers(initial_norm, matrix_error),
        "the state error covers the propagated matrix error",
    )

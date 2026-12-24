"""Rank and partial derivative certificates, replayed with exact fractions.

`check_rank_certificate` checks a matrix rank from a nonzero minor and a basis of the kernel.
`check_partial_derivative_certificate` checks a formal partial derivative of one rational
polynomial. Each operation on two numbers is charged to the current budget before it is made
(ADR 129).

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""


from .core import Refused, _ask, _read_number
from .names import _plain_name
from .polynomials import _partial_derivative, _polynomial
from .rational import _determinant, _read_rational_list, _total
from .work import _multiply_numbers, bounded_by_size


@bounded_by_size
def check_rank_certificate(data: object) -> bool:
    """Check an exact rational matrix rank from a nonzero minor and a kernel basis."""
    try:
        _check_rank_certificate(data)
    except Refused, TypeError, ValueError, KeyError, IndexError, ZeroDivisionError:
        return False
    return True


def _check_rank_certificate(data: object) -> None:
    """Replay both bounds on rank using the supplied minor and independent kernel vectors."""
    fields = {
        "kind",
        "matrix",
        "rank",
        "minor_rows",
        "minor_columns",
        "null_vectors",
        "free_columns",
    }
    _ask(isinstance(data, dict) and set(data) == fields, "a rank certificate has seven fields")
    assert isinstance(data, dict)
    _ask(data["kind"] == "rational_matrix_rank", "the rank certificate has a known kind")
    raw_matrix = data["matrix"]
    _ask(
        isinstance(raw_matrix, list) and 1 <= len(raw_matrix) <= 32,
        "a rank certificate has 1 to 32 rows",
    )
    assert isinstance(raw_matrix, list)
    _ask(
        all(isinstance(row, list) and 1 <= len(row) <= 32 for row in raw_matrix),
        "a rank certificate has 1 to 32 columns",
    )
    assert all(isinstance(row, list) for row in raw_matrix)
    columns = len(raw_matrix[0])
    _ask(all(len(row) == columns for row in raw_matrix), "a rank certificate matrix is rectangular")
    matrix = [
        [_read_number(entry, "matrix entries are exact rationals") for entry in row]
        for row in raw_matrix
    ]
    rows = len(matrix)
    rank = data["rank"]
    _ask(type(rank) is int and 0 <= rank <= min(rows, columns), "the claimed rank fits the matrix")
    _ask(rank <= 32, "a rank certificate has rank at most 32")
    minor_rows = data["minor_rows"]
    minor_columns = data["minor_columns"]
    _ask(
        isinstance(minor_rows, list)
        and len(minor_rows) == rank
        and all(type(index) is int and 0 <= index < rows for index in minor_rows)
        and len(set(minor_rows)) == rank,
        "the minor has distinct valid row indices",
    )
    _ask(
        isinstance(minor_columns, list)
        and len(minor_columns) == rank
        and all(type(index) is int and 0 <= index < columns for index in minor_columns)
        and len(set(minor_columns)) == rank,
        "the minor has distinct valid column indices",
    )
    assert isinstance(minor_rows, list) and isinstance(minor_columns, list)
    minor = [[matrix[row][column] for column in minor_columns] for row in minor_rows]
    _ask(rank == 0 or _determinant(minor) != 0, "the supplied rank minor is nonzero")

    null_vectors = data["null_vectors"]
    _ask(
        isinstance(null_vectors, list) and len(null_vectors) == columns - rank,
        "there are columns minus rank independent null vectors",
    )
    assert isinstance(null_vectors, list)
    vectors = [_read_rational_list(vector, columns, "a null vector") for vector in null_vectors]
    _ask(
        all(
            all(
                _total(
                    _multiply_numbers(entry, value)
                    for entry, value in zip(row, vector, strict=True)
                )
                == 0
                for row in matrix
            )
            for vector in vectors
        ),
        "each supplied vector is in the matrix null space",
    )
    free_columns = data["free_columns"]
    _ask(
        isinstance(free_columns, list)
        and len(free_columns) == columns - rank
        and all(type(index) is int and 0 <= index < columns for index in free_columns)
        and len(set(free_columns)) == len(free_columns),
        "the identity witness has distinct valid free coordinates",
    )
    assert isinstance(free_columns, list)
    _ask(
        all(
            vectors[basis][coordinate] == int(basis == position)
            for position, coordinate in enumerate(free_columns)
            for basis in range(len(vectors))
        ),
        "the null vectors have identity coordinates and are independent",
    )


@bounded_by_size
def check_partial_derivative_certificate(data: object) -> bool:
    """Replay an exact formal partial derivative of one rational polynomial."""
    try:
        _check_partial_derivative_certificate(data)
    except Refused, TypeError, ValueError, KeyError, IndexError, ZeroDivisionError:
        return False
    return True


def _check_partial_derivative_certificate(data: object) -> None:
    """Check the source, ordered variable names, selected axis, and derivative polynomial."""
    fields = {"kind", "variables", "axis", "source", "derivative"}
    _ask(
        isinstance(data, dict) and set(data) == fields,
        "a partial derivative record has five fields",
    )
    assert isinstance(data, dict)
    _ask(data["kind"] == "polynomial_partial_derivative", "the derivative record has a known kind")
    variables = data["variables"]
    _ask(
        isinstance(variables, list) and 1 <= len(variables) <= 4096,
        "a partial derivative has 1 to 4096 ordered variables",
    )
    assert isinstance(variables, list)
    _ask(all(_plain_name(name) for name in variables), "each variable is a plain name")
    _ask(len(set(variables)) == len(variables), "the ordered variable names are distinct")
    axis = data["axis"]
    _ask(
        type(axis) is int and 0 <= axis < len(variables),
        "the derivative axis is a valid variable index",
    )
    source = _polynomial(data["source"], len(variables))
    derivative = _polynomial(data["derivative"], len(variables))
    _ask(
        derivative == _partial_derivative(source, axis),
        "the recorded polynomial is the selected partial derivative",
    )

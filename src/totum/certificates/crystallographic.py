"""The integer trace of a planar or spatial lattice isometry.

`check_crystallographic_certificate` checks an integer isometry in a positive rational metric, and
the order that its trace gives. Its matrices are charged to the current budget as `rational` works
them out (ADR 129).

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

from fractions import Fraction

from .core import Refused, _ask
from .rational import (
    _determinant,
    _multiply_rational_matrices,
    _positive_definite,
    _read_rational_matrix,
    _symmetric,
    _transpose_rational_matrix,
)
from .work import bounded_by_size


@bounded_by_size
def check_crystallographic_certificate(data: object) -> bool:
    """Check the hypotheses and trace-derived order of a 2D or 3D lattice rotation."""
    try:
        _check_crystallographic_certificate(data)
    except Refused, TypeError, ValueError, KeyError, ZeroDivisionError:
        return False
    return True


def _check_crystallographic_certificate(data: object) -> None:
    """Check an integer isometry in a positive rational metric and its trace-derived order."""
    fields = {"transform", "metric", "trace", "order"}
    _ask(isinstance(data, dict) and set(data) == fields, "a lattice certificate has four fields")
    assert isinstance(data, dict)
    transform = data["transform"]
    _ask(
        isinstance(transform, list)
        and len(transform) in (2, 3)
        and all(isinstance(row, list) and len(row) == len(transform) for row in transform),
        "a lattice transform is a 2 by 2 or 3 by 3 matrix",
    )
    assert isinstance(transform, list)
    size = len(transform)
    _ask(
        all(type(value) is int for row in transform for value in row),
        "lattice transform entries are integers",
    )
    transform_q = [[Fraction(value) for value in row] for row in transform]
    metric = _read_rational_matrix(data["metric"], size, "lattice metric")
    _ask(_symmetric(metric), "the lattice metric is symmetric")
    _ask(_positive_definite(metric), "the lattice metric is positive definite")
    _ask(_determinant(transform_q) == 1, "the lattice isometry preserves orientation")
    gram_after = _multiply_rational_matrices(
        _multiply_rational_matrices(_transpose_rational_matrix(transform_q), metric),
        transform_q,
    )
    _ask(gram_after == metric, "the transform preserves the lattice metric")
    trace = sum(row[index] for index, row in enumerate(transform))
    _ask(
        type(data["trace"]) is int and data["trace"] == trace,
        "the trace is the integer matrix trace",
    )
    orders = {-2: 2, -1: 3, 0: 4, 1: 6, 2: 1}
    # In odd dimension the conjugate eigenvalue pairs leave a real eigenvalue.
    # A metric-preserving real eigenvalue is ±1, and determinant one guarantees a +1.
    planar_trace = trace - (size - 2)
    _ask(planar_trace in orders, "the rotating plane has integer trace from -2 to 2")
    _ask(
        type(data["order"]) is int and data["order"] == orders[planar_trace],
        "the trace gives the only possible rotation order",
    )

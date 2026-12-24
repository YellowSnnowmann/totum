"""Exact witnesses for finite Hermitian spectra and density uniqueness.

`ground_energy_polynomial` certifies the ground energy as the least root of the characteristic
polynomial of an exact Hermitian matrix. `certify_density_chain` records a proof for an open
chain. `certificates/` checks both.
"""

from collections.abc import Sequence
from fractions import Fraction
from itertools import pairwise

from totum.algebra.elimination import char_poly
from totum.algebra.vectors import Matrix
from totum.certificates import check_spectral_certificate
from totum.certificates.spectral_certificates import _MOST_ROWS, _TOO_MANY_ROWS
from totum.checking.evidence import keep_shown
from totum.errors import ChemError
from totum.prover.motion import Shown

Number = int | Fraction


def _rational_rows(rows: Sequence[Sequence[Number]]) -> list[list[Fraction]]:
    size = len(rows)
    if not size or any(len(row) != size for row in rows):
        raise ChemError("a Hamiltonian needs a nonempty square matrix")
    if any(type(value) not in (int, Fraction) for row in rows for value in row):
        raise ChemError("use exact rational real and imaginary entries for the Hamiltonian")
    return [[Fraction(value) for value in row] for row in rows]


def ground_energy_polynomial(
    real: Sequence[Sequence[Number]], imaginary: Sequence[Sequence[Number]] | None = None
) -> tuple[Fraction, ...]:
    """Certify the ground energy as the least root of a monic polynomial, highest power first.

    The real and optional imaginary parts have exact rational entries. The least root need
    not be rational. Rayleigh-Ritz bounds every nonzero complex state's quotient by this root,
    with equality precisely for vectors in its eigenspace.
    """
    re = _rational_rows(real)
    if len(re) > _MOST_ROWS:
        # The checker reads no larger one (ADR 127), and its polynomial would take long to find.
        raise ChemError(_TOO_MANY_ROWS)
    im = _rational_rows(imaginary) if imaginary is not None else []
    size = len(re)
    if any(re[i][j] != re[j][i] for i in range(size) for j in range(i)):
        raise ChemError("the real part of a Hermitian Hamiltonian must be symmetric")
    if im and (
        len(im) != size or any(im[i][j] != -im[j][i] for i in range(size) for j in range(i + 1))
    ):
        raise ChemError("the imaginary part must be skew-symmetric and match the real part")

    if im:
        # On real and imaginary coordinates H acts by [[Re, -Im], [Im, Re]].
        # Its characteristic polynomial is the square of H's, since H has real eigenvalues.
        doubled: tuple[Fraction, ...] = char_poly(
            Matrix(
                [a + [-x for x in b] for a, b in zip(re, im, strict=True)]
                + [b + a for a, b in zip(re, im, strict=True)]
            )
        )
        monic = [Fraction(1)]
        for k in range(1, size + 1):
            monic.append((doubled[k] - sum(monic[j] * monic[k - j] for j in range(1, k))) / 2)
        coefficients = tuple(monic)
    else:
        coefficients = tuple(map(Fraction, char_poly(Matrix(re))))
    _record(
        {
            "kind": "rayleigh_ritz",
            "real": [list(map(str, row)) for row in re],
            "imaginary": [list(map(str, row)) for row in im],
            "polynomial": list(map(str, coefficients)),
        }
    )
    return coefficients


def certify_density_chain(
    hopping: Sequence[Number], particles: int, fillings: Sequence[tuple[int, ...]]
) -> bool:
    """Record a proof for all site potentials and diagonal interactions on an open chain."""
    # Move the leftmost particle that has a hole to its left. Each step makes the filling
    # lexicographically larger until the particles are packed at the left end.
    parents = []
    for filling in fillings:
        edge = next((i for i, pair in enumerate(pairwise(filling)) if pair == (0, 1)), None)
        parents.append(-1 if edge is None else edge)
    _record(
        {
            "kind": "density_chain",
            "hopping": list(map(str, hopping)),
            "particles": particles,
            "fillings": [list(row) for row in fillings],
            "parents": parents,
        }
    )
    return True


def _record(witness: dict[str, object]) -> None:
    if not check_spectral_certificate(witness):
        raise ChemError("the finite Hamiltonian certificate did not check")
    keep_shown(Shown("finite_spectrum", (), finite_spectrum=witness))

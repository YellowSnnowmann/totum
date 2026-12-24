"""Spectral certificates: Rayleigh-Ritz energies of finite Hermitian matrices, and finite densities.

`check_spectral_certificate` replays a ground energy bound or a finite density certificate
without the producer, and checks the premises of Hohenberg-Kohn on a finite chain. A Hamiltonian
has at most `_MOST_ROWS` rows, asked before its matrices are read (ADR 127). Each operation on two
numbers of its determinants and polynomials is charged to the current budget before it is made
(ADR 129), so the work, which grows as the fourth power of the rows, is bounded by the budget.

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

from collections.abc import Sequence
from fractions import Fraction
from math import comb
from typing import Any

from .core import Json, Refused, _ask
from .rational import _determinant, _read_rational_matrix, _read_rationals, _symmetric
from .statements import Statement
from .work import _add_numbers, _multiply_numbers, _subtract_numbers, bounded_by_size

_MOST_ROWS = 32
"""The most rows of a Hamiltonian. The check works out a determinant for each row, of the matrix
doubled for a complex one, so its work grows as the fourth power of the rows. The largest in the
proofs of the library has 3 (ADR 127)."""


_TOO_MANY_ROWS = f"a Hamiltonian has at most {_MOST_ROWS} rows"


@bounded_by_size
def check_spectral_certificate(data: object) -> bool:
    """Replay a Rayleigh-Ritz or finite density certificate without the producer."""
    try:
        _spectral_claim(data)
    except Refused, ValueError, TypeError, KeyError, IndexError, ZeroDivisionError:
        return False
    return True


def _check_spectrum_statement(s: Statement, data: Json, _before: Sequence[Statement]) -> None:
    _ask(
        not any((s.atoms, s.given, s.start, s.throughout, s.goal, s.always, s.rates, s.fixed)),
        "a finite spectrum claim uses its listed Hamiltonian or family alone",
    )
    s.explicit_words = _spectral_claim(data["finite_spectrum"])


def _spectral_claim(data: object) -> list[str]:
    _ask(isinstance(data, dict), "a finite spectrum certificate is a record")
    assert isinstance(data, dict)
    if data.get("kind") == "density_chain":
        return _density_chain_claim(data)
    _ask(
        data.get("kind") == "rayleigh_ritz"
        and set(data) == {"kind", "real", "imaginary", "polynomial"},
        "a Ritz certificate names its Hamiltonian and polynomial",
    )
    polynomial = _read_rationals(data["polynomial"], "characteristic polynomial")
    size = len(polynomial) - 1
    _ask(size > 0 and polynomial[0] == 1, "the polynomial is monic of positive degree")
    _ask(size <= _MOST_ROWS, _TOO_MANY_ROWS)
    re = _read_rational_matrix(data["real"], size, "real part")
    _ask(_symmetric(re), "the real part is symmetric")
    im = data["imaginary"]
    if im != []:
        im = _read_rational_matrix(im, size, "imaginary part")
        _ask(
            all(im[i][j] == -im[j][i] for i in range(size) for j in range(i + 1)),
            "the imaginary part is skew-symmetric",
        )
        rows = [a + [-x for x in b] for a, b in zip(re, im, strict=True)]
        rows += [b + a for a, b in zip(re, im, strict=True)]
    else:
        rows = re

    # Both polynomials are monic of the same degree. Their difference has lower
    # degree and vanishes identically if it vanishes at these distinct arguments.
    # The realification of a complex Hermitian matrix repeats each eigenvalue twice.
    for point in range(len(rows)):
        value = Fraction()
        for coefficient in polynomial:
            value = _add_numbers(_multiply_numbers(value, point), coefficient)
        shifted = [
            [_subtract_numbers(point * (i == j), x) for j, x in enumerate(row)]
            for i, row in enumerate(rows)
        ]
        _ask(
            _determinant(shifted) == (_multiply_numbers(value, value) if im else value),
            "the determinant differs",
        )

    # An orthonormal eigenbasis exists by the Hermitian spectral theorem. The quotient
    # is the convex combination of its eigenvalues weighted by squared amplitudes.
    entries = ", ".join(map(str, polynomial))
    return [
        "Hermitian Hamiltonian H = real part + i * imaginary part, with "
        f"real part {data['real']} and imaginary part {data['imaginary']}",
        "the ground energy is the least root of the monic polynomial with "
        f"coefficients {entries}, highest power first",
        "every nonzero complex state's Rayleigh quotient is at least that energy, "
        "with equality exactly in the ground eigenspace",
    ]


def _density_chain_claim(data: dict[str, Any]) -> list[str]:
    """Check the geometric premises of finite-chain Hohenberg-Kohn."""
    _ask(
        set(data) == {"kind", "hopping", "particles", "fillings", "parents"},
        "a density proof names the chain and its occupation graph witness",
    )
    hopping = _read_rationals(data["hopping"], "hopping")
    sites, particles = len(hopping) + 1, data["particles"]
    _ask(all(x > 0 for x in hopping), "every hopping is positive")
    _ask(type(particles) is int and 0 < particles < sites, "the chain is partially filled")
    fillings, parents = data["fillings"], data["parents"]
    _ask(
        isinstance(fillings, list)
        and isinstance(parents, list)
        and len(fillings) == len(parents) == comb(sites, particles),
        "there is one entry for each filling",
    )
    basis = set()
    for row in fillings:
        _ask(
            isinstance(row, list)
            and len(row) == sites
            and all(type(x) is int and x in (0, 1) for x in row)
            and sum(row) == particles,
            "each filling has the stated particle number",
        )
        basis.add(tuple(row))
    _ask(len(basis) == len(fillings), "the fillings are distinct and therefore complete")
    root = (1,) * particles + (0,) * (sites - particles)
    exchanges: set[int] = set()
    for row, parent in zip(fillings, parents, strict=True):
        current = tuple(row)
        _ask(type(parent) is int, "a parent names the bond of a leftward hop")
        if current == root:
            _ask(parent == -1, "the packed filling is the root")
        else:
            _ask(
                0 <= parent < sites - 1 and current[parent : parent + 2] == (0, 1),
                "a parent moves one particle left into an empty site",
            )
            # The parent is in the complete basis and strictly increases the occupation
            # tuple. Hence the parent links connect every filling to the packed root.
        exchanges.update(i for i in range(sites - 1) if current[i : i + 2] == (0, 1))
    _ask(len(exchanges) == sites - 1, "adjacent occupation differences span modulo constants")

    # The ordered fermion basis gives -hopping on every edge: a nearest-neighbor
    # hop crosses no other fermion. An arbitrary diagonal leaves this graph intact.
    # Replacing a ground state's coefficients by their moduli cannot raise the
    # Rayleigh quotient, so by Ritz equality the result is a ground eigenvector g.
    # A zero coordinate of g forces all its neighbors to vanish by the eigen-equation.
    # Connectivity would make g zero everywhere. With g strictly positive the form
    # of H-E is a sum over edges ij of t_ij*g_i*g_j*|z_i/g_i-z_j/g_j|^2, by Hg=Eg.
    # Its kernel is exactly the span of g, again by connectivity.
    #
    # For v and w with equal densities the two cross-trial Ritz gaps are nonnegative
    # and sum to (v-w) dot (rho_w-rho_v) = 0. Both vanish, so Ritz equality gives a
    # shared ground vector. Subtract its eigen-equations and divide by every g_i:
    # (v-w) dot occupation is constant. Adjacent exchanges give equal neighboring
    # entries of v-w, which proves uniqueness modulo a constant.
    #
    # At fixed v, minimize the expectation of the common Hamiltonian over normalized
    # states of each attainable density. Compactness gives this minimum. Adding
    # v dot rho gives the minimum of the full quotient on that fiber. Ritz and its
    # equality case give the minimum over densities, uniquely at the ground density.
    return [
        f"{particles} spinless fermions on {sites} open-chain sites "
        f"with hoppings {data['hopping']}",
        "the Hamiltonian has minus the hopping strength as the matrix entry of each "
        "nearest-neighbor hop in the occupation basis, a fixed real diagonal interaction, "
        "and the site potential times the occupations",
        "for every common diagonal interaction and every pair of real site potentials, "
        "the ground states are simple and equal ground densities imply "
        "a constant potential difference",
        "for each site potential the density functional is minimized "
        "uniquely at the ground density",
    ]

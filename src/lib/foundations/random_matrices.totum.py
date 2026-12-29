"""How the levels of a random matrix space themselves: the ratio of neighbouring gaps.

The energy levels of a chaotic quantum system, a heavy nucleus or a billiard of odd shape, are
spaced like the eigenvalues of a large random matrix of the right symmetry: real symmetric for a
system with time reversal (the Gaussian orthogonal ensemble, beta = 1), complex Hermitian without
it (unitary, beta = 2), and quaternion for half-odd spin with time reversal (symplectic, beta =
4). Their levels repel: two are seldom close, while the levels of an integrable system fall
independently, as points of Poisson. The ratio of two neighbouring gaps, r = s_n / s_{n-1},
tells the two apart without first making the density of levels even. For Poisson levels
P(r) = 1/(1 + r)^2; for three levels of a Gaussian ensemble it is exactly
(r + r^2)^beta / (Z_beta (1 + r + r^2)^(1 + 3 beta / 2)), the Wigner-like surmise, and it is close
to the law of large matrices.
"""

_calculus = use("calculus")

_ATAS = (
    "Atas, Bogomolny, Giraud and Roux, Distribution of the ratio of consecutive level spacings "
    "in random matrix ensembles, Phys. Rev. Lett. 110, 084101 (2013), "
    "doi:10.1103/PhysRevLett.110.084101, arXiv:1212.5611, eqs. 1-4 and 7 and table I"
)

# Z_beta for each Dyson index (table I); beta = 0 stands for Poisson levels.
_NORMS = {1: exact("8/27"), 2: exact("4/81") * pi / sqrt(3), 4: exact("4/729") * pi / sqrt(3)}


def _shown(value):
    """The value as Python writes it, or a note that it has too many digits to write."""
    try:
        return repr(value)
    except ValueError:
        return "a number with too many digits to show"


def _index(beta):
    """Refuse a Dyson index other than 0 (Poisson), 1, 2 or 4, and give it as a whole number,
    so that it can raise a series to its power."""
    if isinstance(beta, bool) or beta not in (0, 1, 2, 4):
        raise ChemError(f"the Dyson index must be 0 (Poisson), 1, 2 or 4: it is {_shown(beta)}")
    return next(index for index in (0, 1, 2, 4) if beta == index)


def ratio_density(ratio, beta):
    """P(r) for r = s_n / s_{n-1}: 1/(1 + r)^2 for Poisson levels (beta = 0), and the
    Wigner-like surmise (r + r^2)^beta / (Z_beta (1 + r + r^2)^(1 + 3 beta / 2)) for the Gaussian
    ensembles. It takes a series as well as a number."""
    beta = _index(beta)
    plain = isinstance(ratio, int | type(exact(1))) and not isinstance(ratio, bool)
    plain = plain or (isinstance(ratio, Quantity) and ratio.dimension == pi.dimension)
    if not (plain or isinstance(ratio, _calculus.Series)):
        raise ChemError(f"the ratio of two gaps must be a plain number: it is {_shown(ratio)}")
    if plain and ratio < 0:
        raise ChemError(f"the ratio of two gaps must not be below zero: it is {_shown(ratio)}")
    if beta == 0:
        return 1 / (1 + ratio) ** 2
    spread = 1 + ratio + ratio**2
    power = spread ** (1 + 3 * beta // 2)
    if beta == 1:  # the power 5/2: a square and a root
        power = spread**2 * _calculus.root(spread)
    return (ratio + ratio**2) ** beta / (_NORMS[beta] * power)


def mean_smaller_ratio(beta, pieces=8):
    """<r~>, the mean of min(r, 1/r), as 2 times the integral of r P(r) from 0 to 1, in
    `pieces` pieces."""
    beta = _index(beta)
    if isinstance(pieces, bool) or not isinstance(pieces, int) or pieces < 1:
        raise ChemError(f"the pieces must be a whole number of 1 or more: it is {_shown(pieces)}")
    return 2 * _calculus.integral(lambda r: r * ratio_density(r, beta), 0, 1, pieces)


def _a_ratio_of_an_ensemble(density, ratio, beta):
    """A Dyson index of 0, 1, 2 or 4 and a ratio of gaps that is a plain number not below zero."""
    plain = isinstance(ratio, int | type(exact(1))) and not isinstance(ratio, bool)
    return beta in (0, 1, 2, 4) and not isinstance(beta, bool) and plain and ratio >= 0


@law(when=_a_ratio_of_an_ensemble, source=_ATAS)
def ratio_of_level_gaps(density, ratio, beta):
    """The ratio of neighbouring level gaps falls as 1/(1 + r)^2 for independent levels, and as
    (r + r^2)^beta / (Z_beta (1 + r + r^2)^(1 + 3 beta / 2)) for a Gaussian ensemble.

    Approximate for the ensembles: exact for three levels, and within about 1% of the mean of
    min(r, 1/r) for large matrices; levels must lie in the bulk of the spectrum, of one
    symmetry class, without mixing classes.
    """
    return agrees(density, ratio_density(ratio, beta))


@theorem
def a_ratio_and_its_inverse_are_equally_likely():
    """P(r) = P(1/r) / r^2 for Poisson and for all three ensembles, at r = 1/3, 2 and 7/5: a gap
    is as likely to follow a larger one as a smaller one. The law takes the density at r = 2
    and refuses a ratio below zero, which no two gaps can make."""
    law = ratio_of_level_gaps
    return (
        all(
            agrees(ratio_density(r, beta), ratio_density(1 / r, beta) / r**2)
            for beta in (0, 1, 2, 4)
            for r in (exact("1/3"), exact(2), exact("7/5"))
        )
        and law(ratio_density(exact(2), 1), exact(2), 1)
        and not law.applies(ratio_density(exact(2), 1), exact(-2), 1)
    )


@theorem
def levels_of_a_chaotic_system_repel_and_those_of_an_integrable_one_do_not():
    """The surmise vanishes as r^beta at r = 0, so a gap of zero beside a finite one never
    happens in a Gaussian ensemble; Poisson gives it the largest chance, P(0) = 1. Half of all
    ratios lie below 1 in each case, as the symmetry says."""
    tiny = exact("1/1000")
    half = all(
        agrees(_calculus.integral(lambda r, b=beta: ratio_density(r, b), 0, 1, 8), exact("1/2"))
        for beta in (0, 1, 2)
    )
    return (
        ratio_density(0, 0) == 1
        and all(ratio_density(0, beta) == 0 for beta in (1, 2, 4))
        and ratio_density(tiny, 1) < ratio_density(tiny, 0) / 100
        and half
    )


@theorem
def the_mean_smaller_ratio_tells_chaos_from_order():
    """<min(r, 1/r)> is 2 ln 2 - 1 = 0.386 for Poisson levels and 4 - 2 sqrt 3 = 0.536 for the
    orthogonal ensemble, against the 0.5307 that large matrices give (table I): the surmise is
    within 1% of it. The unitary ensemble gives 2 sqrt 3 / pi - 1/2 = 0.603, its index given
    as an exact 2."""
    poisson, orthogonal = mean_smaller_ratio(0), mean_smaller_ratio(1)
    return (
        agrees(poisson, 2 * log(2) - 1)
        and agrees(mean_smaller_ratio(exact(2)), 2 * sqrt(3) / pi - exact("1/2"))
        and agrees(orthogonal, 4 - 2 * sqrt(3))
        and abs(orthogonal / exact("0.5307") - 1) < exact("0.011")
    )

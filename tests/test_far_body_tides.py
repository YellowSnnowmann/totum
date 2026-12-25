"""The tide of a far body on a close pair: what its laws refuse, and that they take unknowns."""

from fractions import Fraction

import pytest

from totum import ChemError, exact, show, unknown, use
from totum.checking.checker import check


def test_an_order_that_is_not_a_whole_number_from_zero_up_is_refused() -> None:
    tides = use("far_body_tides")
    for order in (-1, Fraction(3, 2), 2.0):
        with pytest.raises(ChemError, match="the order of a term is a whole number from 0 up"):
            tides.multipole_weights(order)
    with pytest.raises(ChemError, match="True"):
        tides.multipole_weights(True)


def test_the_masses_have_no_term_of_order_zero() -> None:
    """c_0 would be 1 / nu: the monopole is the pair's whole mass, not a term of the tide."""
    tides = use("far_body_tides")
    with pytest.raises(ChemError, match="the order of a term is a whole number from 1 up, not 0"):
        tides.pair_strength(0, exact("1/2"))


def test_a_share_outside_zero_and_one_is_refused_in_words() -> None:
    tides = use("far_body_tides")
    for share in (exact(0), exact(1), exact("3/2")):
        with pytest.raises(ChemError, match="the share of the first member's mass is between 0"):
            tides.tide(share, exact(1), exact(1), exact(1))
    with pytest.raises(ChemError, match="True"):
        tides.tide_slope_pair(True, exact(1), exact(1))


def test_the_quadrupole_is_three_halves_along_squared_less_half_the_square() -> None:
    """For unknowns the term is a formula, the one that a claim is built from."""
    tides = use("far_body_tides")
    along, inner, outer = unknown("X"), unknown("Q"), unknown("T")
    assert show(tides.multipole(2, along, inner, outer) == (3 * along**2 - inner * outer) / 2)
    assert tides.multipole(0, along, inner, outer) == 1


def test_a_reduction_off_its_range_says_how_far_it_is_off() -> None:
    """Twice as far as the pair is wide is refused, and a light first member is then off by more."""
    tides = use("far_body_tides")
    case = (exact("1/10"), exact(1), exact(1), exact(2))
    assert not tides.potential_to_fourth_order.applies(*case)
    with pytest.raises(ChemError):
        tides.potential_to_fourth_order(*case)
    assert tides.potential_to_fourth_order.gap(*case) > exact("1/2000")


def test_the_averaged_energy_refuses_an_orbit_that_does_not_close() -> None:
    secular = use("three_body_secular")
    with pytest.raises(ChemError):
        secular.averaged_energy(exact(1), exact(0), exact(0))
    assert secular.secular_energy(0, 1, 0) == -2


def test_the_energy_of_a_pair_is_minus_the_strength_times_the_masses_over_the_distance() -> None:
    bodies = use("interacting_bodies")
    assert bodies.pair_energy(exact(2), exact(3), exact(5), exact("1/10")) == -3
    pair = [
        bodies.body(exact(1), [exact(0), exact(0)], [exact(0), exact(0)]),
        bodies.body(exact(2), [exact(3), exact(4)], [exact(0), exact(0)]),
    ]
    assert bodies.energy_of_gravity(pair, exact(1)) == exact("-2/5")


SLOPES = """
tides = use("far_body_tides")
alpha = unknown("alpha", above=0)
q, y, d = ([unknown(f"{name}{i}") for i in "123"] for name in "qYd")


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


@theorem
def the_slopes_are_the_tides_own():
    first = [y[i] + (1 - alpha) * q[i] for i in range(3)]
    second = [y[i] - alpha * q[i] for i in range(3)]
    with given(1 - alpha > 0, dot(first, first) > 0, dot(second, second) > 0, dot(y, y) > 0):
        lengths = [sqrt(dot(r, r)) for r in (first, second, y)]
        whole = tides.tide(alpha, *(1 / length for length in lengths))
        pulls = [dot(d, r) / length**3 for r, length in zip((first, second, y), lengths)]
        moved = change(whole, list(zip(y, d)))
        stretched = change(whole, list(zip(q, d)))
        return show(moved == tides.tide_slope_far(alpha, *SLOPE_FAR)) and show(
            stretched == tides.tide_slope_pair(alpha, *SLOPE_PAIR)
        )
"""


def test_the_two_slopes_are_the_tides_own_derivatives_for_every_place() -> None:
    """The tide is written with the roots of its three squared distances, and `change` takes its
    derivative along d in Y and along d in q: each is the slope that the program gives. It is shown
    here rather than in the program, where it would add seconds to every check that uses it. With
    the two pulls of the pair swapped, the claim is refused."""
    right = SLOPES.replace("SLOPE_FAR", "pulls").replace("SLOPE_PAIR", "pulls[:2]")
    assert check(right, "slopes.totum.py").ok
    wrong = SLOPES.replace("SLOPE_FAR", "pulls").replace("SLOPE_PAIR", "pulls[1::-1]")
    result = check(wrong, "slopes.totum.py")
    assert not result.ok
    assert "does not hold in every case" in result.problems[0].message

"""What `random_matrices` refuses, and its ratio law on a case its theorems do not try."""

import pytest

from totum import ChemError, exact, use


def test_the_ratio_law_takes_its_own_density_and_refuses_another_index() -> None:
    """At r = 1 the orthogonal surmise is 2 / (Z_1 3^(5/2)) = 27 / (4 * 3^(5/2)), about 0.433,
    and Poisson gives 1/4. The law refuses a negative ratio and a Dyson index of 3, and the
    density refuses that index with a message."""
    levels = use("random_matrices")
    law = levels.ratio_of_level_gaps
    one = levels.ratio_density(exact(1), 1)
    assert exact("0.433") < one < exact("0.434")
    assert law(one, exact(1), 1)
    assert law(exact("1/4"), exact(1), 0)
    assert not law(exact("1/4"), exact(1), 1)
    assert not law.applies(one, exact(-1), 1)
    assert not law.applies(one, exact(1), 3)
    with pytest.raises(ChemError, match="the Dyson index must be"):
        levels.ratio_density(exact(1), 3)


def test_the_density_refuses_a_ratio_below_zero() -> None:
    """A ratio of two gaps cannot be negative: the density refuses one rather than give 1 for
    Poisson levels at r = -2 or a negative density at r = -1/2."""
    levels = use("random_matrices")
    for ratio, beta in ((exact(-2), 0), (exact("-1/2"), 1)):
        with pytest.raises(ChemError, match="must not be below zero"):
            levels.ratio_density(ratio, beta)


def test_a_value_with_too_many_digits_to_write_is_still_refused_with_a_message() -> None:
    """Python will not write an integer of more than 4300 digits, so the refusals say so
    instead of failing to say what they refuse."""
    levels = use("random_matrices")
    huge = 10**4300
    with pytest.raises(ChemError, match=r"the Dyson index must be.*too many digits"):
        levels.ratio_density(exact(1), huge)
    with pytest.raises(ChemError, match=r"must not be below zero.*too many digits"):
        levels.ratio_density(exact(-huge), 0)
    with pytest.raises(ChemError, match=r"the pieces must be.*too many digits"):
        levels.mean_smaller_ratio(1, -huge)

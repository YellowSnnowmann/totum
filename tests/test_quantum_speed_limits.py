"""The Mandelstam-Tamm and Margolus-Levitin speed limits in `quantum/time_evolution`."""

import pytest

from totum import ChemError, agrees, exact, pi, quantity, use


def test_each_bound_is_pi_hbar_over_twice_its_energy() -> None:
    evolution = use("time_evolution")
    assert agrees(evolution.mandelstam_tamm_time(exact(1), 1), pi / 2)
    assert agrees(evolution.margolus_levitin_time(exact(1), 1), pi / 2)
    assert agrees(evolution.mandelstam_tamm_time(exact(2), 1), pi / 4)
    assert agrees(evolution.margolus_levitin_time(exact(1), 2), pi)


def test_a_stationary_state_has_no_mandelstam_tamm_time() -> None:
    evolution = use("time_evolution")
    with pytest.raises(ChemError, match="only gathers a phase and never turns orthogonal"):
        evolution.mandelstam_tamm_time(0, 1)


def test_a_system_in_its_ground_state_has_no_margolus_levitin_time() -> None:
    evolution = use("time_evolution")
    with pytest.raises(ChemError, match="resting in its ground state never leaves it"):
        evolution.margolus_levitin_time(0, 1)


def test_both_bounds_refuse_a_backwards_hbar() -> None:
    evolution = use("time_evolution")
    with pytest.raises(ChemError, match="hbar is above zero"):
        evolution.mandelstam_tamm_time(exact(1), 0)
    with pytest.raises(ChemError, match="hbar is above zero"):
        evolution.margolus_levitin_time(exact(1), -1)


def test_the_speed_limit_is_the_later_of_the_two_bounds() -> None:
    """Whichever energy is smaller carries the later bound, so that is the binding one."""
    evolution = use("time_evolution")
    wide = evolution.speed_limit_time(exact(1), exact(4), 1)
    assert agrees(wide, evolution.mandelstam_tamm_time(exact(1), 1))
    assert agrees(wide, pi / 2)

    cold = evolution.speed_limit_time(exact(4), exact(1), 1)
    assert agrees(cold, evolution.margolus_levitin_time(exact(1), 1))
    assert agrees(cold, pi / 2)


def test_the_speed_limit_survives_the_case_where_the_two_bounds_coincide() -> None:
    """The saturating state sits where both bounds are equal, which a comparison of the two times
    cannot decide. Choosing on the energies keeps that case answerable."""
    evolution = use("time_evolution")
    together = evolution.speed_limit_time(exact(1), exact(1), 1)
    assert agrees(together, pi / 2)


def test_the_bound_accepts_a_time_on_it_and_rejects_one_plainly_short_of_it() -> None:
    evolution = use("time_evolution")
    bound = evolution.no_state_turns_orthogonal_before_the_speed_limit
    spread, mean_energy = exact(1), exact(1)
    on_it = evolution.speed_limit_time(spread, mean_energy, 1)
    assert bound(on_it, spread, mean_energy, 1)
    assert bound(on_it * 2, spread, mean_energy, 1)
    assert not bound(on_it / 2, spread, mean_energy, 1)
    assert not bound(quantity("0"), spread, mean_energy, 1)


def test_the_bound_refuses_a_stationary_state_and_a_ground_state() -> None:
    evolution = use("time_evolution")
    bound = evolution.no_state_turns_orthogonal_before_the_speed_limit
    on_it = evolution.speed_limit_time(exact(1), exact(1), 1)
    assert bound.applies(on_it, exact(1), exact(1), 1)
    assert not bound.applies(on_it, 0, exact(1), 1)
    assert not bound.applies(on_it, exact(1), 0, 1)
    assert not bound.applies(-on_it, exact(1), exact(1), 1)


def test_numeric_arguments_refuse_truth_values_at_the_boundary() -> None:
    evolution = use("time_evolution")
    with pytest.raises(ChemError, match="must be a number, not True"):
        evolution.margolus_levitin_time(True, 1)


def test_an_equal_pair_of_levels_turns_orthogonal_exactly_on_the_bound() -> None:
    """The state of the review's equation (18), followed by summing the series rather than by the
    phase the bound predicts."""
    evolution = use("time_evolution")
    matrices = use("matrices")
    gap = exact(2)
    energy = matrices.diagonal(0, gap)
    start = matrices.column(matrices.root(exact("1/2")), matrices.root(exact("1/2")))
    weights = evolution.chances(start)
    mean_energy = sum(w * e for w, e in zip(weights, (0, gap), strict=True))
    second = sum(w * e * e for w, e in zip(weights, (0, gap), strict=True))
    assert mean_energy == 1
    assert second == 2

    soonest = evolution.speed_limit_time(exact(1), mean_energy, 1)
    assert agrees(soonest, pi / 2)
    after = evolution.evolved(start, energy, soonest, 1)
    overlap = (start.dagger @ after).rows[0][0]
    assert (overlap * matrices.amplitude(1)).probability.least < exact("1e-20")


def test_a_state_left_half_as_long_is_not_yet_orthogonal() -> None:
    """Half the speed limit leaves a clear overlap, so the bound is not vacuous."""
    evolution = use("time_evolution")
    matrices = use("matrices")
    gap = exact(2)
    energy = matrices.diagonal(0, gap)
    start = matrices.column(matrices.root(exact("1/2")), matrices.root(exact("1/2")))
    soonest = evolution.speed_limit_time(exact(1), exact(1), 1)
    after = evolution.evolved(start, energy, soonest / 2, 1)
    overlap = (start.dagger @ after).rows[0][0]
    assert (overlap * matrices.amplitude(1)).probability.most > exact("1/4")

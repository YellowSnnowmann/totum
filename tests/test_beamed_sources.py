"""Pair-production opacity and the beaming of a moving blob, in `motion/relativity`."""

import pytest

from totum import ChemError, agrees, exact, quantity, use


def test_pair_threshold_falls_as_the_gamma_ray_hardens() -> None:
    relativity = use("relativity")
    head_on = -1
    hard = relativity.pair_threshold_energy(quantity("1 TeV"), head_on)
    soft = relativity.pair_threshold_energy(quantity("100 GeV"), head_on)
    assert agrees(soft, hard * 10)
    assert hard < quantity("1 eV")


def test_pair_threshold_refuses_photons_that_chase_each_other() -> None:
    relativity = use("relativity")
    with pytest.raises(ChemError, match="must not chase each other"):
        relativity.pair_threshold_energy(quantity("1 TeV"), 1)
    with pytest.raises(ChemError, match="must not chase each other"):
        relativity.pair_threshold_energy(quantity("1 TeV"), exact("3/2"))


def test_pair_threshold_refuses_a_gamma_ray_of_no_energy() -> None:
    relativity = use("relativity")
    with pytest.raises(ChemError, match="gamma-ray energy must be above zero"):
        relativity.pair_threshold_energy(quantity("0 TeV"), -1)


def test_pair_speed_refuses_a_background_photon_of_no_energy() -> None:
    relativity = use("relativity")
    with pytest.raises(ChemError, match="background-photon energy must be above zero"):
        relativity.pair_speed_squared(quantity("1 TeV"), quantity("0 eV"), -1)


def test_a_tera_electronvolt_gamma_ray_pairs_on_an_electronvolt_photon() -> None:
    relativity = use("relativity")
    speed_squared = relativity.pair_speed_squared(quantity("1 TeV"), quantity("1 eV"), -1)
    assert 0 < speed_squared < 1
    assert speed_squared > exact("7/10")


def test_the_pair_law_holds_above_threshold_and_refuses_a_chasing_pair() -> None:
    relativity = use("relativity")
    law = relativity.light_that_makes_a_pair_leaves_its_members_rest_energy_behind
    gamma_energy, background = quantity("1 TeV"), quantity("1 eV")
    speed_squared = relativity.pair_speed_squared(gamma_energy, background, -1)
    case = (speed_squared, gamma_energy, background, -1)
    assert law(*case)
    assert law.applies(*case)
    assert not law.applies(speed_squared, gamma_energy, background, 1)
    assert not law.applies(speed_squared, gamma_energy, quantity("1 meV"), -1)


def test_the_doppler_factor_takes_its_printed_values() -> None:
    relativity = use("relativity")
    beta, stretch = exact("3/5"), exact("5/4")
    assert relativity.doppler_factor(beta, stretch, -1) == exact("1/2")
    assert relativity.doppler_factor(beta, stretch, 0) == exact("4/5")
    assert relativity.doppler_factor(beta, stretch, exact("3/5")) == exact("5/4")


def test_the_doppler_factor_refuses_light_speed_and_an_unreal_angle() -> None:
    relativity = use("relativity")
    stretch = exact("5/4")
    with pytest.raises(ChemError, match="bulk speed must be a fraction of light speed"):
        relativity.doppler_factor(1, stretch, -1)
    with pytest.raises(ChemError, match="cosine of the viewing angle"):
        relativity.doppler_factor(exact("3/5"), stretch, exact("-3/2"))
    with pytest.raises(ChemError, match="Lorentz factor must be above zero"):
        relativity.doppler_factor(exact("3/5"), 0, -1)


def test_numeric_arguments_refuse_truth_values_at_the_boundary() -> None:
    relativity = use("relativity")
    with pytest.raises(ChemError, match="must be a number, not True"):
        relativity.doppler_factor(True, exact("5/4"), -1)


def test_the_size_limit_is_light_crossing_the_stretched_flare() -> None:
    relativity = use("relativity")
    beta, stretch, interval = exact("3/5"), exact("5/4"), quantity("1 s")
    size = relativity.variability_size_limit(beta, stretch, -1, interval)
    assert size == use("constants").speed_of_light * interval / 2
    with pytest.raises(ChemError, match="flare must last longer than no time"):
        relativity.variability_size_limit(beta, stretch, -1, quantity("0 s"))


def test_compactness_refuses_a_source_with_no_size_or_no_light() -> None:
    relativity = use("relativity")
    with pytest.raises(ChemError, match="radius must be above zero"):
        relativity.radiative_compactness(quantity("1e40 W"), quantity("0 m"))
    with pytest.raises(ChemError, match="luminosity must be above zero"):
        relativity.radiative_compactness(quantity("0 W"), quantity("1 m"))


def test_a_blob_brightens_as_the_fourth_power_and_thins_as_the_fifth() -> None:
    relativity = use("relativity")
    beta, stretch, head_on = exact("3/5"), exact("5/4"), -1
    emitted = quantity("1 W/m^2")
    brighten = relativity.a_moving_blob_brightens_as_the_fourth_power_of_its_doppler_factor
    case = (emitted / 16, emitted, beta, stretch, head_on)
    assert brighten(*case)
    assert brighten.applies(*case)
    assert not brighten.applies(emitted / 16, emitted, 1, stretch, head_on)

    luminosity, interval = quantity("1e40 W"), quantity("1 s")
    thin = relativity.beaming_thins_a_flare_as_the_fifth_power_of_its_doppler_factor
    own = relativity.radiative_compactness(
        luminosity * 16, relativity.variability_size_limit(beta, stretch, head_on, interval)
    )
    flare = (own, luminosity, interval, beta, stretch, head_on)
    assert thin(*flare)
    assert thin.applies(*flare)
    assert not thin.applies(own, luminosity, interval, 1, stretch, head_on)


def test_the_two_routes_to_a_flares_compactness_agree() -> None:
    """The law's fifth power against the definition applied to the blob's own frame."""
    relativity = use("relativity")
    constants = use("constants")
    beta, stretch, head_on = exact("3/5"), exact("5/4"), -1
    luminosity, interval = quantity("1e40 W"), quantity("1 s")
    factor = relativity.doppler_factor(beta, stretch, head_on)
    by_definition = relativity.radiative_compactness(
        luminosity / factor**4,
        relativity.variability_size_limit(beta, stretch, head_on, interval),
    )
    rest_energy = use("particles").electron.mass * constants.speed_of_light**2
    by_law = (
        luminosity
        * constants.thomson_cross_section_codata
        / (factor**5 * interval * rest_energy * constants.speed_of_light**2)
    )
    assert agrees(by_definition, by_law)


def test_the_printed_peak_constant_sits_above_the_printed_peak_speed() -> None:
    """Equation (8)'s 1.07 is about four parts in a hundred above its own peak speed's 1.024."""
    relativity = use("relativity")
    constants = use("constants")
    rest_energy = use("particles").electron.mass * constants.speed_of_light**2
    unit = quantity("1 TeV") * quantity("1 eV")
    implied = 2 * rest_energy**2 / (1 - exact("49/100")) / unit
    assert exact("1023/1000") < implied < exact("1025/1000")
    assert not agrees(implied, exact("107/100"))
    assert relativity.pair_threshold_energy(quantity("1 TeV"), -1) > quantity("0 eV")

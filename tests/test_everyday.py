"""What the everyday programs of the library refuse, and where their formulas stop."""

import pytest

from totum import ChemError, agrees, exact, measured, pi, quantity, use

CM, MM = quantity("1 cm"), quantity("1 mm")
G = quantity("9.80665 m s^-2")


def test_one_centimetre_ripples_are_outside_the_deep_water_law() -> None:
    """Gravity alone gives 0.125 m/s for 1 cm waves in 1 m of water; surface tension doubles it."""
    waves = use("waves")
    depth, gravity_only = quantity("1 m"), waves.water_wave_speed(CM, quantity("1 m"), G)
    assert abs(gravity_only - quantity("0.125 m/s")) < quantity("0.001 m/s")
    assert not waves.deep_water.applies(gravity_only, CM, depth, G)
    assert not waves.deep_water.applies(quantity("0.248 m/s"), CM, depth, G)
    with pytest.raises(ChemError, match="25 cm or longer"):
        waves.deep_water(quantity("0.248 m/s"), CM, depth, G)


def test_the_shallow_water_law_stops_below_25_cm_too() -> None:
    waves = use("waves")
    thin = quantity("0.4 mm")
    speed = waves.water_wave_speed(CM, thin, G)
    assert not waves.shallow_water.applies(speed, CM, thin, G)
    long = quantity("30 cm")
    assert waves.shallow_water.applies(
        waves.water_wave_speed(long, quantity("1 cm"), G), long, CM, G
    )


@pytest.mark.parametrize(
    ("wavelength", "depth", "gravity", "word"),
    [
        ("0 m", "1 m", "9.8 m/s^2", "wavelength"),
        ("-1 m", "1 m", "9.8 m/s^2", "wavelength"),
        ("1 m", "0 m", "9.8 m/s^2", "depth"),
        ("1 m", "1 m", "0 m/s^2", "gravity"),
    ],
)
def test_water_speed_refuses_what_has_no_wave(
    wavelength: str, depth: str, gravity: str, word: str
) -> None:
    waves = use("waves")
    with pytest.raises(ChemError, match=f"the {word} must be above zero"):
        waves.water_wave_speed(quantity(wavelength), quantity(depth), quantity(gravity))


def test_sound_needs_a_heat_ratio_above_one_and_a_real_gas() -> None:
    waves = use("waves")
    mass, kelvin = quantity("29 g/mol"), quantity("300 K")
    assert not waves.sound_speed.applies(exact("1/2"), mass, kelvin)
    assert not waves.sound_speed.applies(exact("7/5"), 0 * mass, kelvin)
    assert not waves.sound_speed.applies(exact("7/5"), mass, 0 * kelvin)
    with pytest.raises(ChemError, match="heat ratio is above 1"):
        waves.sound_speed(exact("1/2"), mass, kelvin)
    with pytest.raises(ChemError, match="bulk modulus must be above zero"):
        waves.liquid_sound_speed(quantity("0 Pa"), quantity("1000 kg/m^3"))


def test_sound_in_dry_air_is_not_called_agreement_with_a_measurement() -> None:
    """The formula is 0.135 m/s below 331.45(1) m/s: 13 times the error, so `agrees` is False."""
    waves = use("waves")
    air = measured("28.96546(17) g/mol", "iso-tr-29922-2017")
    formula = waves.sound_speed(exact("7/5"), air, quantity("273.15 K"))
    reading = measured("331.45(1) m/s", "smith-harlow-1963")
    assert not agrees(formula, reading)
    assert abs(formula - reading) < quantity("0.2 m/s")


def test_the_thin_tube_formula_is_within_its_claim_at_the_edge_of_its_range() -> None:
    """At 0.99 of a quarter of the capillary length it was 1.03% off, past its 1%."""
    s = use("surfaces")
    tension, density = quantity("72.74 mN/m"), quantity("998.2 kg/m^3")
    length = s.capillary_length(tension, density)
    quarter = length * exact("0.2475")
    assert s.jurin_height.gap(tension, density, quarter, 0 * pi) > exact("0.01")
    assert not s.jurin_height.applies(tension, density, quarter, 0 * pi)
    edge = length * exact("2/9") * exact("0.99")
    assert s.jurin_height.applies(tension, density, edge, 0 * pi)
    assert s.jurin_height.gap(tension, density, edge, 0 * pi) < exact("0.01")


def test_mercury_is_out_of_the_range_of_jurin_and_does_not_raise() -> None:
    s = use("surfaces")
    tension, density = quantity("486 mN/m"), quantity("13534 kg/m^3")
    case = (quantity("-1 cm"), tension, density, quantity("0.1 mm"), 7 * pi / 9)
    assert not s.jurin.applies(*case)
    with pytest.raises(ChemError, match="does not cover this case"):
        s.jurin(*case)


def test_a_ripple_is_only_compared_away_from_the_neutral_wavelength() -> None:
    """For r/12 the gap is 1.0 at 2 pi r, 4.7% at 6 r, and 7.7% at 0.8 r."""
    s = use("surfaces")
    r = MM
    for wavelength in (2 * pi * r, 6 * r, exact("0.8") * r):
        case = (r, wavelength, r / 12)
        assert not s.ripple_area_change.applies(*case)
    assert s.ripple_area_change.gap(r, 2 * pi * r, r / 12) > exact("0.9")
    assert s.ripple_area_change.gap(r, exact("0.8") * r, r / 12) > exact("0.05")
    inside = (r, 2 * pi * r * exact("0.79"), r / 20)
    assert s.ripple_area_change.applies(*inside)
    assert s.ripple_area_change.gap(*inside) < exact("0.013")


def test_the_glowing_lump_was_off_by_more_than_five_percent_at_its_old_edge() -> None:
    heat = use("heat_flow")
    old = (
        quantity("310 K"),
        quantity("300 K"),
        quantity("100 J/K"),
        quantity("0.02 m^2"),
        exact("0.9"),
        quantity("5000 s"),
    )
    assert heat.glowing_lump.gap(*old) > exact("0.05")
    assert not heat.glowing_lump.applies(*old)
    edge = (quantity("305 K"), *old[1:])
    assert heat.glowing_lump.applies(*edge)
    assert heat.glowing_lump.gap(*edge) < exact("0.05")


def test_cooling_has_no_surroundings_at_absolute_zero() -> None:
    heat = use("heat_flow")
    zero, tau = quantity("0 K"), quantity("900 s")
    assert not heat.newton_cooling.applies(zero, zero, zero, tau, tau)
    with pytest.raises(ChemError, match="cold temperature must be above zero"):
        heat.layered_flux([(quantity("1 mm"), quantity("1 W/m/K"))], quantity("300 K"), zero)
    with pytest.raises(ChemError, match="viscosity must be above zero"):
        heat.rayleigh(
            CM, quantity("1 K"), quantity("2e-4 K^-1"), quantity("0 m^2/s"), quantity("1e-7 m^2/s")
        )


def test_a_pushed_spring_and_a_shaken_pendulum_refuse_what_averaging_cannot_see() -> None:
    """One needs a push and a swing to speak of; the other a shake that is small and fast."""
    swing = use("oscillations")
    push = swing.cubic_spring_answers_a_push
    one, tenth = exact(1), exact("1/10")
    assert push.applies(exact("1/2"), one, one, tenth, exact("1/5"), one)
    for wrong in ((exact(0), one), (exact("1/2"), exact(0))):
        size, omega = wrong
        assert not push.applies(size, one, one, tenth, exact("1/5"), omega)
    up = swing.shaking_holds_a_pendulum_up
    metre, gravity = quantity("1 m"), quantity("9.81 m s^-2")
    fast, slow = quantity("1000 s^-1"), quantity("3 s^-1")
    assert up.applies(True, metre, gravity, quantity("5 mm"), fast)
    assert up(True, metre, gravity, quantity("5 mm"), fast)
    assert up(False, metre, gravity, quantity("4 mm"), fast)
    # Too slow to average over, and too wide to call a small shake.
    assert not up.applies(True, metre, gravity, quantity("5 mm"), slow)
    assert not up.applies(True, metre, gravity, quantity("50 cm"), fast)


def test_the_double_pendulum_refuses_steps_and_times_that_make_no_sense() -> None:
    chaos = use("chaos")
    a, one = exact("0.1"), exact(1)
    for step, time, message in [
        (exact(0), one, "step must be above zero"),
        (exact("-0.01"), one, "step must be above zero"),
        (exact(50), one, "step must be at most 1/20"),
        (exact("0.01"), -one, "time must not be negative"),
    ]:
        with pytest.raises(ChemError, match=message):
            chaos.double_pendulum(a, a, time, step)
    with pytest.raises(ChemError, match="without units"):
        chaos.double_pendulum(quantity("0.1 m"), a, one, exact("0.01"))
    with pytest.raises(ChemError, match="whole number of times"):
        chaos.gap_history(a, a, exact("1e-10"), 1, 0, exact("0.01"))


def test_steps_to_part_needs_a_start_above_zero_and_a_hundred_times_more_room() -> None:
    chaos = use("chaos")
    limit = exact(1) / 64
    assert not chaos.steps_to_part.applies(exact(0), limit)
    assert not chaos.steps_to_part.applies(-exact(1) / 2**40, limit)
    assert not chaos.steps_to_part.applies(limit / 5000, limit)
    assert chaos.steps_to_part.applies(exact(1) / 2**40, limit)
    with pytest.raises(ChemError, match="does not cover this case"):
        chaos.steps_to_part(exact(0), limit)


def test_the_cycle_exponent_refuses_points_off_the_map() -> None:
    chaos = use("chaos")
    with pytest.raises(ChemError, match="r above 0 and up to 4"):
        chaos.cycle_exponent(exact(5), exact("0.3"), 2)
    with pytest.raises(ChemError, match="slope is 0"):
        chaos.cycle_exponent(exact(4), exact("1/2"), 1)


def test_a_flat_frame_has_two_parts_of_velocity_and_bodies_have_mass() -> None:
    bodies = use("turning_bodies")
    spin = quantity("1 s^-1")
    with pytest.raises(ChemError, match="needs two parts"):
        bodies.coriolis((MM, MM, MM), spin)
    with pytest.raises(ChemError, match="mass must be above zero"):
        bodies.moment_of_inertia("rod", quantity("-1 kg"), quantity("1 m"))
    top = (
        quantity("1 kg"),
        G,
        quantity("0.05 m"),
        quantity("4e-4 kg m^2"),
        quantity("500 s^-1"),
        quantity("5e-4 kg m^2"),
    )
    assert bodies.top_precession.applies(quantity("1 s^-1"), *top)
    assert not bodies.top_precession.applies(quantity("1 s^-1"), top[0], G, -top[2], *top[3:])


def _rigid_layer(rayleigh_number: str, churning: bool) -> tuple[object, ...]:
    """The arguments of `heat_flow.convection_onset` for an exact layer of this Rayleigh number."""
    heat, constants = use("heat_flow"), use("constants")
    gap, expansion = quantity("1 cm"), quantity("2e-4 K^-1")
    viscosity, rate = quantity("1e-6 m^2/s"), quantity("1e-7 m^2/s")
    drop = (
        exact(rayleigh_number)
        * viscosity
        * rate
        / (constants.standard_gravity * expansion * gap**3)
    )
    assert heat.rayleigh(gap, drop, expansion, viscosity, rate) == exact(rayleigh_number)
    return (churning, gap, 20 * gap, drop, expansion, viscosity, rate)


def test_rigid_plates_churn_at_a_rayleigh_number_between_the_published_one_and_1708() -> None:
    """The least number is at most 1707.7627, so a layer at 1707.9 churns, which 1708 denied."""
    onset = use("heat_flow").convection_onset
    assert onset(*_rigid_layer("1707.9", True))
    assert not onset(*_rigid_layer("1707.9", False))
    assert onset(*_rigid_layer("1707.8", True))
    assert onset(*_rigid_layer("1708.5", True))
    assert not onset(*_rigid_layer("1708.5", False))


def test_rigid_plates_rest_below_the_published_number() -> None:
    onset = use("heat_flow").convection_onset
    assert onset(*_rigid_layer("1707.7", False))
    assert not onset(*_rigid_layer("1707.7", True))
    assert onset(*_rigid_layer("1707.7614", False))


def test_rigid_plates_are_not_decided_between_the_published_number_and_the_proved_bound() -> None:
    """Nothing bounds the number from below but its printed digits, so the band is refused."""
    onset = use("heat_flow").convection_onset
    for number in ("1707.7615", "1707.7622", "1707.7627"):
        for churning in (True, False):
            case = _rigid_layer(number, churning)
            assert not onset.applies(*case)
            with pytest.raises(ChemError, match="law 'convection_onset' does not cover"):
                onset(*case)
    assert onset.applies(*_rigid_layer("1707.76149", False))
    assert onset.applies(*_rigid_layer("1707.76271", True))


def test_taylor_onset_holds_at_the_calculated_rate_and_only_for_co_rotating_narrow_gaps() -> None:
    c = use("convection")
    inner, outer, nu = quantity("3.80 cm"), quantity("4.035 cm"), quantity("1 cm^2/s")
    assert c.taylor_onset(quantity("191.5 s^-1"), exact(0), inner, outer, nu)
    assert not c.taylor_onset(quantity("201 s^-1"), exact(0), inner, outer, nu)
    assert not c.taylor_onset.applies(quantity("219 s^-1"), exact("-0.5"), inner, outer, nu)
    assert c.taylor_onset.applies(quantity("191.5 s^-1"), exact(0), inner, inner * exact("5/4"), nu)
    assert not c.taylor_onset.applies(quantity("1 s^-1"), exact(0), inner, inner * 2, nu)


def test_lorenz_convection_with_sigma_4_and_b_1_fails_at_r_16() -> None:
    """sigma (sigma + b + 3)/(sigma - b - 1) is 4 x 8 / 2 = 16, so r = 15 is steady and 17 is
    not; with sigma = 2 = b + 1, or below the onset, the law does not apply."""
    chaos = use("chaos")
    law = chaos.steady_convection_holds_below_the_critical_rayleigh_number
    sigma, b = exact(4), exact(1)
    assert chaos.lorenz_critical(sigma, b) == 16
    assert law.applies(True, sigma, exact(15), b)
    assert law(True, sigma, exact(15), b)
    assert law(False, sigma, exact(17), b)
    assert not law(True, sigma, exact(17), b)
    assert not law.applies(True, exact(2), exact(15), b)
    assert not law.applies(True, sigma, exact("1/2"), b)
    with pytest.raises(ChemError, match="never loses its stability"):
        chaos.lorenz_critical(exact(2), b)


def test_a_spreading_liquid_and_a_drop_swallowed_by_its_edge_are_refused() -> None:
    """Young's balance needs a liquid that covers only part of the solid, and the modified one
    needs an edge whose pull still leaves a cosine an angle can have."""
    s = use("surfaces")
    tension, dry = quantity("72.74 mN/m"), quantity("500 mN/m")
    assert s.young.applies(dry, dry - tension / 2, tension, pi / 3)
    assert not s.young.applies(dry, dry - 2 * tension, tension, pi / 3)
    assert not s.young.applies(dry, dry - tension / 2, tension, 4 * pi / 3)
    assert not s.young.applies(0 * tension, dry, tension, pi / 3)
    with pytest.raises(ChemError, match="does not cover this case"):
        s.young(dry, dry - 2 * tension, tension, pi / 3)
    edge = quantity("1e-10 J/m")
    assert s.a_drops_edge_pulls_its_angle_round.applies(
        edge, tension, quantity("1 um"), pi / 2, pi / 2
    )
    assert not s.a_drops_edge_pulls_its_angle_round.applies(
        edge, tension, quantity("1 nm"), pi / 2, pi / 2
    )
    with pytest.raises(ChemError, match="radius must be above zero"):
        s.contact_angle_shift(edge, tension, 0 * MM)


def test_a_layer_heated_from_above_drives_no_marangoni_flow() -> None:
    """The Marangoni number is about the drive a temperature drop gives a free surface, so a layer
    cooled from below, or one of no depth, has none to give."""
    s = use("surfaces")
    fall = quantity("0.1728 mN m^-1 K^-1")
    viscosity, spread = quantity("1.001 mPa s"), quantity("1.4331e-7 m^2/s")
    drop, depth = quantity("1 K"), MM
    number = s.marangoni_number(fall, depth, drop, viscosity, spread)
    assert abs(number - exact(1204)) < exact(2)
    assert number > s.critical_marangoni
    law = s.a_free_surface_cells_up_above_eighty
    assert law(fall, depth, drop, viscosity, spread, True)
    assert not law(fall, depth, drop, viscosity, spread, False)
    assert not law.applies(fall, depth, -drop, viscosity, spread, True)
    assert not law.applies(fall, 0 * depth, drop, viscosity, spread, True)
    with pytest.raises(ChemError, match="temperature difference must be above zero"):
        s.marangoni_number(fall, depth, 0 * drop, viscosity, spread)

"""The half-wave voltage and the collapse distance in simple cases."""

from totum import exact, quantity, use


def test_a_longer_crystal_needs_less_voltage_and_a_still_beam_collapses_at_a_root() -> None:
    optics = use("nonlinear_optics")
    args = (quantity("1 um"), quantity("1 mm"), exact(2), quantity("10 pm/V"))
    short = optics.half_wave_voltage(*args, quantity("1 cm"))
    long = optics.half_wave_voltage(*args, quantity("2 cm"))
    assert short == 2 * long
    assert optics.collapse_distance(exact(4), exact(0), exact(-1)) == 1

"""The jet power and the Penrose inequality, at their edges."""

from totum import exact, quantity, use


def test_a_hole_that_does_not_turn_has_no_jet_and_fills_its_bound() -> None:
    holes = use("rotating_black_holes")
    sun = use("stars").solar_mass
    assert holes.jet_power(quantity("1e12 Wb"), 10 * sun, exact(0), exact("0.05")) == quantity(
        "0 W"
    )
    area = holes.edge_area(exact(1), exact(0))
    assert holes.penrose_inequality(exact("1.01"), area)
    assert not holes.penrose_inequality(exact("0.99"), area)

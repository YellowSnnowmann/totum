"""Stars and black holes on cases that the library does not try, and what they refuse."""

from fractions import Fraction
from itertools import pairwise
from typing import Any

import pytest

from totum import ChemError, H, Quantity, exact, exp, log, quantity, sqrt, use
from totum.checking.checker import check
from totum.numbers.units import middle


# Programs are looked up inside the tests, so that `conftest.py` sees them being checked.
def solar_mass() -> Quantity:
    """The mass of the Sun."""
    mass: Quantity = use("stars").solar_mass
    return mass


def test_an_ejection_slower_than_the_wind_and_a_ray_at_the_wrong_energy_are_refused() -> None:
    """The drag-based model holds for a cloud the wind holds back, not one it pushes, and the
    force-field spectrum needs a particle with an energy."""
    wind_lib = use("solar_wind")
    wind, drag = quantity("400 km/s"), quantity("0.2e-7 km^-1")
    start, elapsed = wind_lib.source_surface, 40 * quantity("3600 s")
    carries = wind_lib.drag_carries_the_cloud
    fast = quantity("1000 km/s")
    far = wind_lib.drag_distance(start, fast, wind, drag, elapsed)
    assert carries.applies(far, start, fast, wind, drag, elapsed)
    assert carries(far, start, fast, wind, drag, elapsed)
    assert not carries(2 * far, start, fast, wind, drag, elapsed)
    assert not carries.applies(far, start, quantity("300 km/s"), wind, drag, elapsed)
    assert not carries.applies(far, 0 * start, fast, wind, drag, elapsed)
    shifts = wind_lib.the_wind_shifts_the_cosmic_ray_spectrum
    rest, kinetic = quantity("938.272 MeV"), quantity("1 GeV")
    potential = middle(wind_lib.modulation_energy)
    flux = wind_lib.force_field_flux(exact(1), kinetic, potential, rest)
    assert shifts.applies(flux, exact(1), kinetic, potential, rest)
    assert shifts(flux, exact(1), kinetic, potential, rest)
    assert not shifts.applies(flux, exact(1), kinetic, -potential, rest)
    assert flux < exact(1)


def test_the_magnetopause_fit_is_refused_outside_the_crossings_it_was_made_from() -> None:
    magnetospheres = use("magnetospheres")
    push = quantity("2 nPa")
    assert magnetospheres.shue_nose(push, quantity("0 nT")) > 5 * magnetospheres.earth_radius
    for outside in ("0.3 nPa", "10 nPa"):
        with pytest.raises(ChemError, match="the fit covers a push of"):
            magnetospheres.shue_nose(quantity(outside), quantity("0 nT"))
    # The law is the balance itself, so it holds where the balance puts the nose and nowhere else.
    field, radius = magnetospheres.earth_field, magnetospheres.earth_radius
    nose = magnetospheres.nose(field, radius, push)
    assert magnetospheres.nose_balances_the_wind(nose, field, radius, push)
    assert not magnetospheres.nose_balances_the_wind(2 * nose, field, radius, push)
    assert not magnetospheres.nose_balances_the_wind.applies(nose, field, radius, 0 * push)


def close(a: Quantity | Fraction | int, b: Quantity | Fraction | int, share: str) -> bool:
    """Whether two numbers differ by at most a share of the second, leaving out their bounds."""
    one, two = (x.value if isinstance(x, Quantity) else Fraction(x) for x in (a, b))
    return abs(one / two - 1) < Fraction(share)


# Worked out by others in https://zingale.github.io/comp_astro_tutorial/stars/lane-emden.html
@pytest.mark.parametrize(
    ("index", "radius", "mass"),
    [("1/2", "2.752698", "3.788627"), ("3/2", "3.65375", "2.71406"), ("2", "4.35287", "2.41105")],
)
def test_stars_have_the_published_shapes(index: str, radius: str, mass: str) -> None:
    made = use("star_interiors").ball(index)
    assert close(made.radius, exact(radius), "1e-4")
    assert close(made.mass, exact(mass), "1e-4")


@pytest.mark.parametrize("index", ["5", "-1", "1/3"])
def test_a_star_needs_an_index_that_can_be_built(index: str) -> None:
    with pytest.raises(ChemError, match="the index must be 0, 1/2, 1, and so on up to 9/2"):
        use("star_interiors").ball(index)


def test_the_binding_formula_holds_for_an_index_that_was_not_tried() -> None:
    assert use("star_interiors").binding_number.gap(exact("2")) < exact("0.0001")


def test_a_white_dwarf_weighs_what_was_asked_for() -> None:
    made = use("compact_stars").white_dwarf_of(exact("0.8") * solar_mass())
    assert close(made.mass / solar_mass(), exact("0.8"), "0.001")


def test_electrons_cannot_hold_more_than_their_limit() -> None:
    with pytest.raises(ChemError, match="cannot hold up this much mass"):
        use("compact_stars").white_dwarf_of(exact("1.45") * solar_mass())
    with pytest.raises(ChemError, match="weighs less than a tenth of the Sun"):
        use("compact_stars").light_white_dwarf_radius(solar_mass())


def test_light_neutron_stars_follow_newton() -> None:
    """With weak gravity, the stars of Einstein and Newton are the same one of index 3/2.

    Cold and slow fermions then have a radius that goes as 1 / mass^(1/3).
    """
    one, other = (use("compact_stars").neutron_star(exact(x)) for x in ("1/50", "1/40"))
    assert close((one.radius / other.radius) ** 3 * one.mass / other.mass, 1, "0.002")


@pytest.mark.parametrize(("turn", "way"), [("1/4", 1), ("1/4", -1), ("99/100", 1)])
def test_the_shadow_formula_holds_for_turns_that_were_not_tried(turn: str, way: int) -> None:
    assert use("black_hole_paths").shadow_edge.gap(exact(turn), way) < exact("0.0001")


def test_the_last_orbit_of_a_fast_hole_is_found_by_nudging() -> None:
    assert use("black_hole_paths").last_orbit.gap(exact("9/10"), 1) < exact("0.005")


def test_half_the_step_bends_light_the_same(monkeypatch: pytest.MonkeyPatch) -> None:
    """The steps are short enough that the angle has settled, even close to the shadow."""

    def bent(steps: int) -> Quantity:
        follow = use("black_hole_paths").follow.__globals__
        made = follow["_steps"]
        with monkeypatch.context() as patch:
            patch.setitem(follow, "_steps", lambda *a: made(*a[:6], steps))
            angle: Quantity = use("black_hole_paths").bend(exact("5.5"))
        return angle

    assert close(bent(32), bent(64), "1e-5")


def test_light_that_is_caught_has_no_way_out() -> None:
    with pytest.raises(ChemError, match="falls in, so it has no way out"):
        use("black_hole_paths").bend(exact(5))
    with pytest.raises(ChemError, match="sent at the middle"):
        use("black_hole_paths").light_path(0)


@pytest.mark.parametrize(("start", "end"), [(2, 1), (10, 10), (10, 0)])
def test_a_fall_starts_outside_and_ends_before_the_middle(start: int, end: int) -> None:
    with pytest.raises(ChemError, match="must start outside the edge"):
        use("black_hole_paths").time_to_fall(start, end)


def test_a_body_that_stays_put_is_not_moved_by_symmetry() -> None:
    """Circles of any size leave nothing that pulls in or out, and a wrong turning does."""
    energy, turning = use("black_hole_paths").circle(exact(12), exact("1/2"))
    states = use("black_hole_paths").approach(
        exact("1/12"), exact(0), energy, turning, 1, exact("1/2")
    )
    for _ in range(100):
        near, _ = next(states)
    assert close(near, exact("1/12"), "1e-9")


def test_a_disc_is_four_times_hotter_for_256_times_the_power() -> None:
    size = quantity("100 km")
    low, high = (use("accretion").hottest(power * quantity("1e30 W"), size) for power in (1, 256))
    assert close(high / low, 4, "1e-9")
    with pytest.raises(ChemError, match="no heat further in"):
        use("accretion").disc_heat(solar_mass(), quantity("1 kg/s"), size, size)


def test_stars_are_found_by_name_wherever_they_are_kept() -> None:
    """`stars` moved from one folder to another, and programs must not notice."""
    result = check(
        "from totum import *\nstars = use('stars')\n"
        "@theorem\ndef it_shines():\n    return stars.sun.brightness > quantity('1 W')\n"
    )
    assert result.ok, result.problems


def test_the_weight_of_each_electron_is_that_of_real_carbon() -> None:
    """Hydrogen weighs 0.8% more per nucleon than carbon, and used to stand in for it.

    That made every white dwarf of carbon too small, and Sirius B seemed 4% too large.
    """
    # 2.018236 * sqrt(3 pi) / 2 * (hbar c / G)^(3/2) / (2 u)^2, with the constants of CODATA 2022.
    by_hand = quantity("2.8957e30 kg")
    assert close(use("stars").white_dwarf_limit(), by_hand, "0.0001")
    found = use("compact_stars").white_dwarf_of(exact("1.018") * solar_mass()).radius
    assert close(exact("0.008098") * use("stars").sun.radius / found, 1, "0.015")


@pytest.mark.parametrize("speed", ["3", "10"])
def test_dense_neutron_stars_have_settled(speed: str) -> None:
    """Equal steps in energy were too coarse in the steep middle, and gave 5% too little at 10."""
    rough, fine = (use("compact_stars").neutron_star(exact(speed), steps) for steps in (64, 256))
    assert close(rough.mass, fine.mass, "0.005")
    assert close(rough.radius, fine.radius, "0.005")


def test_the_binding_formula_holds_at_the_end_of_what_can_be_built() -> None:
    assert use("star_interiors").binding_number.gap(exact("9/2")) < exact("0.0001")


def test_an_angle_is_as_good_as_its_docstring_says() -> None:
    """The error of the steps is not in the bounds, so the text has to give it, and be right."""
    angle = use("black_hole_paths").bend(exact("5.25"))
    assert close(angle, exact("4.194799712"), "1e-6")


@pytest.mark.parametrize("mass", [0, -1])
def test_a_star_has_a_mass(mass: int) -> None:
    with pytest.raises(ChemError, match="a star needs a mass above zero"):
        use("compact_stars").white_dwarf_of(mass * solar_mass())


@pytest.mark.parametrize("build", ["white_dwarf", "neutron_star"])
@pytest.mark.parametrize("speed", [0, -1])
def test_what_holds_up_a_dead_star_must_move(build: str, speed: int) -> None:
    with pytest.raises(ChemError, match="must be above zero"):
        getattr(use("compact_stars"), build)(exact(speed))


@pytest.mark.parametrize(("distance", "turn"), [(0, 0), (3, 0), ("5/2", 0), (-6, 0), (1, "1/2")])
def test_nothing_circles_where_light_does_or_further_in(distance: object, turn: object) -> None:
    with pytest.raises(ChemError, match="no body can circle there"):
        use("black_hole_paths").circle(exact(str(distance)), exact(str(turn)))


@pytest.mark.parametrize("turn", [1, 2, -1])
def test_no_hole_turns_faster_than_the_limit(turn: int) -> None:
    with pytest.raises(ChemError, match="between -1 and 1"):
        use("black_hole_paths").circle(exact(10), exact(turn))


@pytest.mark.parametrize("share", ["0", "1", "-1/2", "2"])
def test_a_hole_grows_only_if_it_keeps_a_part(share: str) -> None:
    with pytest.raises(ChemError, match="between 0 and 1"):
        use("accretion").growth_time(exact(share))


def test_no_last_orbit_is_inside_the_edge_of_the_fastest_hole() -> None:
    with pytest.raises(ChemError, match="no last orbit is closer than 1"):
        use("accretion").share_freed(exact("1/2"))


def test_the_weight_law_is_for_weak_gravity() -> None:
    law = use("star_interiors").pressure_holds_the_weight
    sun = use("stars").sun
    case = (quantity("1 Pa/m"), quantity("1 kg/m^3"), solar_mass())
    assert law.applies(*case, sun.radius)
    assert not law.applies(*case, quantity("12 km"))


def test_planets_are_where_jpl_says() -> None:
    """The place of Mars at the start of 27 August 2003, in km from the Sun (JPL Horizons).

    On its ellipse alone, it is off by less than 0.1% of its distance.
    """
    system = use("solar_system")
    there, _ = system.place(system.planets["mars"], quantity("1333.5 day"))
    seen = ("1.854133869e8", "-9.097228848e7", "-6.461100800e6")
    for here, number in zip(there, seen, strict=True):
        assert abs(middle(here) - quantity(f"{number} km")) < quantity("2e5 km")


def test_mercury_turns_the_same_for_more_places_along_each_orbit() -> None:
    system = use("solar_system")
    mercury, venus = (system.planets[name] for name in ("mercury", "venus"))
    rough, fine = (system.turned_by(mercury, venus, places) for places in ((16, 24), (32, 64)))
    assert close(rough, fine, "0.0002")


def test_half_the_tick_finds_mars_in_the_same_place() -> None:
    system = use("solar_system")
    when = quantity("400 day")
    rough, fine = (
        system.sky("earth", "mars", tick=quantity(tick)).after(when) for tick in ("4 day", "2 day")
    )
    assert close(system.apart(rough.earth, rough.mars), system.apart(fine.earth, fine.mars), "1e-5")


def test_there_is_no_planet_that_we_do_not_know() -> None:
    with pytest.raises(ChemError, match="no planet called 'pluto'; use one of mercury, venus"):
        use("solar_system").sky("pluto")
    earth = use("solar_system").planets["earth"]
    with pytest.raises(ChemError, match="does not turn its own orbit"):
        use("solar_system").turned_by(earth, earth)


def test_tidal_formulas_hold_for_cases_that_were_not_tried() -> None:
    tides, orbits = use("tides"), use("orbits")
    titan = use("solar_system").titan
    saturn = use("solar_system").planets["saturn"].pull
    assert tides.tidal_stretch.gap(saturn, titan.radius, titan.half_length) < exact("0.01")
    mars = quantity("42828.375816e9 m^3 s^-2")
    far = orbits.mars_orbit.half_length
    assert tides.balance_point.gap(orbits.sun.pull, mars, far, 1) < exact("0.03")


def test_a_round_moon_is_torn_further_out_if_it_can_flow() -> None:
    """Two halves part at 1.26 planet radii for equal densities, the cube root of 2."""
    tides, earth = use("tides"), use("orbits").earth
    own = use("solar_system").density(earth)
    assert close(tides.halves_part_at(earth.pull, own) / earth.radius, exact("1.259921"), "1e-6")
    assert tides.breakup_distance(earth.pull, own) > tides.halves_part_at(earth.pull, own)


def test_tides_refuse_what_cannot_be() -> None:
    tides, sun = use("tides"), use("orbits").sun
    for call in (tides.halves_part_at, tides.breakup_distance):
        with pytest.raises(ChemError, match="a density above zero"):
            call(sun.pull, quantity("0 kg/m^3"))
    for distance in ("-1 m", "0 m", "3e9 m"):
        with pytest.raises(ChemError, match="cannot take the Moon to"):
            tides.day_when_moon_is_at(quantity(distance))
    with pytest.raises(ChemError, match="side is 1 or -1"):
        tides.balance_point(sun.pull, use("orbits").earth.pull, quantity("1 au"), 2)


def test_the_wobble_formula_holds_for_a_case_that_was_not_tried() -> None:
    orbits = use("orbits")
    case = orbits.sun.pull, 10 * orbits.jupiter.pull, quantity("1 au"), exact("7/10")
    assert use("exoplanets").wobble_speed.gap(*case) < exact("0.001")


def test_exoplanets_refuse_what_cannot_be() -> None:
    planets, sun = use("exoplanets"), use("orbits").sun
    speed, year = quantity("1 m/s"), quantity("1 day")
    with pytest.raises(ChemError, match="from 0 to below 1"):
        planets.planet_from_wobble(sun.pull, speed, year, exact(1))
    with pytest.raises(ChemError, match="longer than nothing"):
        planets.orbit_size(sun.pull, -year)
    with pytest.raises(ChemError, match="smaller than its star"):
        planets.hidden_share(sun.radius, sun.radius)
    with pytest.raises(ChemError, match="inside the star"):
        planets.chance_to_pass(sun.radius, sun.radius)


def test_the_tunnelling_formula_holds_for_cases_that_were_not_tried() -> None:
    fusion = use("star_fusion")
    for pair, heat in ((fusion.protons, "5e6 K"), (fusion.heliums, "25e6 K")):
        assert fusion.tunnelling_rate.gap(pair, quantity(heat)) < exact("0.005")


def test_the_strength_of_a_reaction_keeps_its_published_error() -> None:
    """It is 0.7% for two protons in the Sun, and a measured number carries three times that."""
    fusion = use("star_fusion")
    rate = fusion.fusion_rate(fusion.protons, quantity("15.7e6 K"))
    assert exact("0.020") < rate.error / rate.value < exact("0.023")


def test_fusion_refuses_what_cannot_be() -> None:
    fusion = use("star_fusion")
    dense, hot = quantity("150 g/cm^3"), quantity("15e6 K")
    for gas in ((dense, hot, exact(2)), (dense, 0 * hot, exact(1)), (0 * dense, hot, exact(1))):
        with pytest.raises(ChemError, match="a star needs a density, a temperature"):
            fusion.power_of_protons(*gas)
    with pytest.raises(ChemError, match="too dense or too cool"):
        fusion.helped_by_electrons(fusion.nitrogen, 10**6 * dense, hot, exact("0.7"))


def test_starlight_matches_tables() -> None:
    """Sirius gives 24.74 suns, which is 3.483 magnitudes brighter, worked out by hand."""
    light, sun = use("starlight"), use("orbits").sun
    apart = light.magnitudes_apart(exact("24.74") * sun.brightness, sun.brightness)
    assert abs(apart - exact("3.483")) < exact("0.001")
    assert light.places.gap(quantity("50000 K")) < exact("1e-6")


def test_starlight_refuses_what_cannot_be() -> None:
    light = use("starlight")
    with pytest.raises(ChemError, match="both must be above zero"):
        light.magnitudes_apart(exact(0), exact(1))
    with pytest.raises(ChemError, match="too crowded"):
        light.ions_for_each_atom(quantity("13.6 eV"), quantity("5000 K"), quantity("1e28 m^-3"))


def test_light_crosses_the_universe_the_same_in_finer_steps() -> None:
    distances = use("distances")
    for redshift in (exact("0.1"), exact(2)):
        rough, fine = (distances.way_of_light(redshift, steps=n) for n in (32, 128))
        assert close(rough, fine, "0.0001")


def test_a_universe_of_matter_is_known_exactly() -> None:
    """The way is 2 - 2 / sqrt(1 + z), which is 4/3 at a redshift of 8."""
    assert close(use("distances").way_of_light(exact(8), exact(1), 128), exact(4) / 3, "0.0005")


def test_distances_refuse_what_cannot_be() -> None:
    distances = use("distances")
    with pytest.raises(ChemError, match="too far away to tell"):
        distances.distance_from_parallax(exact(0))
    with pytest.raises(ChemError, match="light that is squeezed"):
        distances.way_of_light(exact("-0.1"))


@pytest.mark.parametrize("shape", ["7/10", "4/5", "9/10"])
def test_formulas_for_stretched_orbits_hold_as_far_as_their_range_says(shape: str) -> None:
    """Steps of one size were far too long where such an orbit passes its closest point."""
    orbits, size = use("orbits"), quantity("1 au")
    sun, jupiter = orbits.sun.pull, orbits.jupiter.pull
    assert use("exoplanets").wobble_speed.gap(sun, jupiter, size, exact(shape)) < exact("0.001")
    assert orbits.two_body_period.gap(size, exact(shape), sun, jupiter) < exact("0.0001")


def test_steps_that_follow_the_bodies_must_lead_somewhere() -> None:
    bodies = use("interacting_bodies")
    one = bodies.body(quantity("1 kg"), (quantity("0 m"),), (quantity("0 m/s"),))
    two = bodies.body(quantity("1 kg"), (quantity("1 m"),), (quantity("0 m/s"),))
    push = bodies.gravity(quantity("1 m^3 kg^-1 s^-2"))
    with pytest.raises(ChemError, match="a step has to take some time"):
        next(bodies.follow_closely([one, two], push, lambda _: quantity("0 s")))


def test_planets_refuse_bodies_and_places_that_cannot_be() -> None:
    tides, planets, sun = use("tides"), use("exoplanets"), use("orbits").sun
    earth, au = use("orbits").earth, quantity("1 au")
    for distance in (0 * au, -au):
        with pytest.raises(ChemError, match="a distance above zero"):
            tides.balance_point(sun.pull, earth.pull, distance, 1)
    with pytest.raises(ChemError, match="a pull above zero"):
        tides.tidal_stretch(-sun.pull, earth.radius, au)
    with pytest.raises(ChemError, match="a speed above zero"):
        planets.planet_from_wobble(sun.pull, quantity("-1 m/s"), quantity("1 day"))
    with pytest.raises(ChemError, match="a radius above zero"):
        planets.hidden_share(-sun.radius, sun.radius)
    with pytest.raises(ChemError, match="a radius above zero"):
        planets.chance_to_pass(-sun.radius, au)
    with pytest.raises(ChemError, match="a temperature above zero"):
        planets.warmth(quantity("-5 K"), sun.radius, au)


@pytest.mark.parametrize("places", [(0, 0), (-3, 5), (1, 1), (16, 4)])
def test_an_orbit_needs_enough_places_to_be_followed(places: tuple[int, int]) -> None:
    system = use("solar_system")
    mercury, venus = (system.planets[name] for name in ("mercury", "venus"))
    with pytest.raises(ChemError, match="at least 8 places along each orbit"):
        system.turned_by(mercury, venus, places)


def test_a_planet_as_heavy_as_its_star_is_found_from_the_wobble() -> None:
    planets, orbits = use("exoplanets"), use("orbits")
    sun, size = orbits.sun.pull, quantity("1 au")
    for planet in (sun, 10 * sun):
        year = orbits.two_body_period(size, exact(0), sun, planet)
        speed = planets.wobble_speed(sun, planet, size, exact(0))
        assert close(planets.planet_from_wobble(sun, speed, year), planet, "1e-12")


def test_the_most_stretched_orbits_are_outside_the_range() -> None:
    orbits, size = use("orbits"), quantity("1 au")
    with pytest.raises(ChemError, match="eccentricity is at most 0"):
        orbits.two_body_period(size, exact("0.91"), orbits.sun.pull, orbits.earth.pull)
    with pytest.raises(ChemError, match="eccentricity is at most 0"):
        use("exoplanets").wobble_speed(orbits.sun.pull, orbits.earth.pull, size, exact("0.91"))


def test_fusion_stops_where_the_strength_is_no_longer_known() -> None:
    """The straight line for nitrogen falls below nothing at 500 keV, far beyond its range."""
    fusion = use("star_fusion")
    assert not fusion.tunnelling_rate.applies(fusion.nitrogen, quantity("1e9 K"))
    for pair, hottest in ((fusion.protons, "27e6 K"), (fusion.nitrogen, "37e6 K")):
        assert fusion.tunnelling_rate.applies(pair, quantity(hottest))
        assert fusion.tunnelling_rate.gap(pair, quantity(hottest)) < exact("0.005")


def test_stars_refuse_gas_that_cannot_be() -> None:
    fusion, sun = use("star_fusion"), use("orbits").sun
    here, mass = fusion.sun_middle, use("stars").solar_mass
    with pytest.raises(ChemError, match="a share of hydrogen up to 1"):
        fusion.helped_by_electrons(fusion.protons, here.density, here.temperature, exact(3))
    with pytest.raises(ChemError, match="helpers cannot be fewer than none"):
        fusion.power_of_carbon(here.density, here.temperature, here.hydrogen, exact(-1))
    with pytest.raises(ChemError, match="a power above zero"):
        fusion.neutrinos_at(-sun.brightness, quantity("1 au"))
    with pytest.raises(ChemError, match="add up to more than all of the gas"):
        fusion.whole_star(mass, sun.radius, exact("0.8"), exact("0.5"), here.helpers)
    for every in (0, 200):
        with pytest.raises(ChemError, match="from every layer to every 8th"):
            fusion.whole_star(mass, sun.radius, exact("0.7"), exact("0.28"), here.helpers, every)


def test_atoms_refuse_light_and_gas_that_cannot_be() -> None:
    light, heat = use("starlight"), quantity("5000 K")
    some = quantity("1e20 m^-3")
    for energy, electrons in (("-5 eV", some), ("5 eV", -some), ("5 eV", 0 * some)):
        with pytest.raises(ChemError, match="an energy and a number of electrons above zero"):
            light.ions_for_each_atom(quantity(energy), heat, electrons)
    with pytest.raises(ChemError, match="a pressure and a temperature above zero"):
        light.hydrogen_ready_for_lines(heat, quantity("-1 Pa"))


def test_light_crosses_only_a_universe_that_can_be() -> None:
    distances = use("distances")
    for matter in (exact(2), exact(-1)):
        assert not distances.way_nearby.applies(exact("0.1"), matter)
        with pytest.raises(ChemError, match="a share of matter from 0 to 1"):
            distances.way_of_light(exact(1), matter)
    with pytest.raises(ChemError, match="light itself weighed too much"):
        distances.way_of_light(exact(1500))
    with pytest.raises(ChemError, match="at least one step"):
        distances.way_of_light(exact(1), steps=0)


def test_the_sway_of_stars_has_the_error_that_gaia_gives() -> None:
    """0.0599 and 0.0499 thousandths of an arcsecond. Once they were a thousand times too small."""
    sways = use("distances").sways
    for name, error in (("61 Cygni", "0.0599"), ("Proxima Centauri", "0.0499")):
        assert close(sways[name].error, 3 * exact(error) / 1000, "0.01")


def test_electrons_have_places_in_cool_stars_too() -> None:
    """The sum over waves holds at any heat, until electrons come near the speed of light."""
    light = use("starlight")
    for heat in ("500 K", "2400 K", "1e6 K"):
        assert light.places.gap(quantity(heat)) < exact("1e-6")
    cool = light.ions_for_each_atom(quantity("4.34 eV"), quantity("2400 K"), quantity("1e18 m^-3"))
    assert cool > 0
    for heat in ("0 K", "-5 K", "1e8 K"):
        assert not light.places.applies(quantity(heat))


@pytest.mark.parametrize("matter", ["0", "0.05", "0.315", "1"])
def test_the_way_of_light_is_as_sure_as_it_says_for_any_share_of_matter(matter: str) -> None:
    """Steps of equal size were 3% off at a redshift of 20, if there is no matter."""
    way, share = use("distances").way_of_light, exact(matter)
    for redshift, sure in ((exact(2), "0.0001"), (exact(20), "0.0005")):
        assert close(way(redshift, share), way(redshift, share, 512), sure)


def test_light_and_stars_refuse_what_they_used_to_answer() -> None:
    light, fusion, sun = use("starlight"), use("star_fusion"), use("orbits").sun
    for distance in ("0 au", "-1 au"):
        with pytest.raises(ChemError, match="a distance above zero"):
            light.apparent_magnitude(sun.brightness, quantity(distance))
    for states in (0, -1):
        with pytest.raises(ChemError, match="at least some states"):
            light.ions_for_each_atom(
                quantity("5 eV"), quantity("5000 K"), quantity("1e20 m^-3"), states
            )
    with pytest.raises(ChemError, match="a temperature above zero"):
        light.colour(quantity("0 K"))
    with pytest.raises(ChemError, match="helium cannot be less than none"):
        fusion.whole_star(
            solar_mass(), sun.radius, exact("0.7"), exact("-0.1"), fusion.sun_middle.helpers
        )
    with pytest.raises(ChemError, match="m\\^2"):
        fusion.neutrinos_at(quantity("1 kg"), quantity("1 au"))
    for heat in ("1e9 K", "0 K"):
        with pytest.raises(ChemError, match="Most pairs fuse at"):
            fusion.steepness(fusion.nitrogen, quantity(heat))


@pytest.mark.parametrize(("heat", "push"), [("9900 K", "20 Pa"), ("20000 K", "200 Pa")])
def test_lifted_atoms_whole_atoms_and_ions_make_up_all_hydrogen(heat: str, push: str) -> None:
    """The share of lifted atoms was once divided by the ions for each atom in the first level."""
    light, hydrogen, proton = use("starlight"), use("hydrogen"), use("isotopes").isotope(H, 1)
    warm = use("constants").boltzmann * quantity(heat)
    first, second = (hydrogen.energy(n, proton) for n in (1, 2))
    lifted = 4 * exp((first - second) / warm)
    electrons = light.electrons_at(quantity(push), quantity(heat))
    ions = light.places(quantity(heat)) / electrons / 2 * exp(first / warm)
    found = light.hydrogen_ready_for_lines(quantity(heat), quantity(push))
    assert close(found, lifted / (1 + lifted + ions), "1e-12")


def test_hydrogen_is_refused_where_levels_that_were_left_out_matter() -> None:
    light = use("starlight")
    hot = quantity("100000 K")
    crowded = light.places(hot) / 100 * use("constants").boltzmann * hot
    with pytest.raises(ChemError, match="higher levels hold over a hundredth"):
        light.hydrogen_ready_for_lines(hot, crowded)
    with pytest.raises(ChemError, match="a temperature above zero"):
        light.hydrogen_ready_for_lines(quantity("0 K"), quantity("20 Pa"))


def test_without_helpers_carbon_gives_no_power_at_any_heat() -> None:
    """In cool gas this once failed, as nitrogen cannot fuse there, and nothing was to fuse."""
    fusion, gas = use("star_fusion"), (quantity("1 kg/m^3"), quantity("1e6 K"), exact("0.7"))
    assert fusion.power_of_carbon(*gas, 0) == quantity("0 W/kg")
    with pytest.raises(ChemError, match="a share of hydrogen up to 1"):
        fusion.power_of_carbon(gas[0], gas[1], exact(2), 0)
    mix = exact("0.7"), exact("0.28")
    star = fusion.whole_star(solar_mass(), use("orbits").sun.radius, *mix, 0)
    assert star > quantity("0 W")
    with pytest.raises(ChemError, match="a mass and a radius above zero"):
        fusion.whole_star(0 * solar_mass(), use("orbits").sun.radius, *mix, 0)


def test_a_star_is_refused_where_no_rule_fits_it() -> None:
    stars = use("ageing_stars")
    for suns in ("0", "-1", "0.5", "1.3", "7"):
        with pytest.raises(ChemError, match=r"0\.9 to 1\.2 suns, or 1\.5 to 6"):
            stars.new_star(exact(suns))
    for hydrogen in ("0", "0.5", "0.9"):
        with pytest.raises(ChemError, match=r"0\.6 to 0\.75 hydrogen"):
            stars.new_star(1, exact(hydrogen))
    for layers in (0, -3, 10, 1000, exact("60.5")):
        with pytest.raises(ChemError, match="30 to 240 layers"):
            stars.new_star(1, layers=layers)


def test_a_star_only_gets_older_and_only_while_it_has_hydrogen() -> None:
    stars = use("ageing_stars")
    star = stars.new_star(1)
    for time in ("0 yr", "-1e9 yr"):
        with pytest.raises(ChemError, match="only gets older"):
            stars.older(star, quantity(time))
    for careful in ("0", "-1", "0.2"):
        with pytest.raises(ChemError, match="`careful` is a share"):
            stars.older(star, quantity("1e9 yr"), careful)
    with pytest.raises(ChemError, match="becomes a giant"):
        stars.older(star, quantity("5e10 yr"))


def test_the_age_of_a_star_does_not_depend_on_the_steps() -> None:
    """One step for all of that time left 0.283 hydrogen in the middle, and not 0.155."""
    stars = use("ageing_stars")
    young, time = stars.new_star(1), quantity("8e9 yr")
    few, many = (
        stars.look(star) for star in (stars.older(young, time), stars.older(young, time, "0.02"))
    )
    assert few.age == many.age
    for of, near in (("power", "0.002"), ("radius", "0.001"), ("hydrogen_left", "0.01")):
        assert abs(getattr(few, of) / getattr(many, of) - 1) < exact(near), of


def test_a_star_that_has_run_out_is_refused_whatever_the_steps() -> None:
    """Here 5 suns burn for 80 million years. A single long step once went past the end."""
    stars = use("ageing_stars")
    for careful in ("0.1", "0.03"):
        with pytest.raises(ChemError, match="becomes a giant"):
            stars.older(stars.new_star(5), quantity("8.5e7 yr"), careful)


def test_a_star_with_more_helium_is_brighter() -> None:
    """The docstring says that one error of the helium, 0.006, moves the power by 6%."""
    stars = use("ageing_stars")
    usual, rich = (
        stars.look(stars.new_star(1, x)).power
        for x in (stars.hydrogen_at_birth, stars.hydrogen_at_birth - exact("0.006"))
    )
    assert exact("1.03") < rich / usual < exact("1.08")


def test_a_heavy_star_mixes_its_middle_as_it_burns() -> None:
    """Twice the Sun boils in the middle, so all of that has lost the same share of hydrogen."""
    stars = use("ageing_stars")
    star = stars.older(stars.new_star(2), quantity("2e8 yr"))
    assert star.hydrogen[0] == star.hydrogen[5] < star.hydrogen[-1]
    assert stars.look(star).stirred_core > exact("0.05")


def test_opacity_is_read_back_from_the_table() -> None:
    """At log T = 7.0 and log R = -3.0, GN93hz has -0.266 and -0.356 for 0.7 and 0.35 hydrogen."""
    opacity = use("star_opacity")
    found, _, _ = opacity.read(exact(7), exact(-3), exact("0.7"))
    assert found == exact("-0.266")
    found, _, _ = opacity.read(exact(7), exact(-3), exact("0.35"))
    assert found == exact("-0.356")
    with pytest.raises(ChemError, match="the tables do not have this gas"):
        opacity.opacity(quantity("1 g/cm^3"), quantity("1e5 K"), exact("0.7"))


@pytest.mark.parametrize(("suns", "time"), [("2", "6e8 yr"), ("5", "6e7 yr")])
def test_stars_with_a_mixed_core_age_the_same_in_steps_half_as_long(suns: str, time: str) -> None:
    """The core ended at whole layers, and 5 suns had 0.192 or 0.222 of hydrogen left in it."""
    stars = use("ageing_stars")
    young = stars.new_star(exact(suns))
    few, many = (
        stars.look(stars.older(young, quantity(time), careful)) for careful in ("0.06", "0.03")
    )
    for of, near in (("hydrogen_left", "0.02"), ("stirred_core", "0.02"), ("radius", "0.005")):
        share: Any = middle(getattr(few, of) / getattr(many, of))
        assert abs(share - 1) < exact(near), of


def test_a_mixed_core_ends_between_two_layers() -> None:
    """It was 0.120 for 2 suns at birth and 400 million years later, where the layers change."""
    stars = use("ageing_stars")
    young = stars.new_star(2)
    before, after = (
        stars.look(x).stirred_core for x in (young, stars.older(young, quantity("4e8 yr")))
    )
    assert before not in [middle(inside / 2) for inside in young.inside]
    assert after < exact("0.99") * before


def test_a_mixed_core_keeps_count_of_its_hydrogen() -> None:
    """What is gone is what burned. For 5 suns 2.1% was missing, at the edge of the core."""
    stars = use("ageing_stars")
    young = stars.new_star(5)
    ages = [young]
    for _ in range(4):
        ages.append(stars.older(ages[-1], quantity("15e6 yr")))
    edges = [0, *((a + b) / 2 for a, b in pairwise(young.inside)), young.inside[-1]]
    thick = [b - a for a, b in pairwise(edges)]
    gone = sum(
        t * (a - b) for t, a, b in zip(thick, young.hydrogen, ages[-1].hydrogen, strict=True)
    )
    pace = [sum(t * x.burned for t, x in zip(thick, star.layers(), strict=True)) for star in ages]
    burned = (pace[0] + 4 * pace[1] + 2 * pace[2] + 4 * pace[3] + pace[4]) / 12 * ages[-1].age
    share: Any = middle(gone / burned)
    assert abs(share - 1) < exact("0.005")


@pytest.mark.parametrize("layers", [150, 240])
def test_a_heavy_star_can_be_cut_into_many_layers(layers: int) -> None:
    """It failed with a division that could be by zero, as bounds grew from layer to layer."""
    stars = use("ageing_stars")
    rough, fine = (stars.look(stars.new_star(6, layers=n)) for n in (60, layers))
    for of in ("power", "radius", "middle_heat"):
        share: Any = middle(getattr(fine, of) / getattr(rough, of))
        assert abs(share - 1) < exact("0.02"), of


def test_a_star_refuses_what_is_not_a_number() -> None:
    stars = use("ageing_stars")
    star = stars.new_star(1)
    asks: list[tuple[Any, tuple[Any, ...]]] = [
        (stars.new_star, ("x",)),
        (stars.new_star, (1, "x")),
        (stars.older, (star, "x")),
        (stars.older, (star, quantity("1e9 yr"), "x")),
    ]
    for ask, given in asks:
        with pytest.raises(ChemError, match="must be"):
            ask(*given)


@pytest.mark.parametrize("time", ["1 s", "1e5 yr", "1e7 yr"])
def test_a_star_can_be_followed_for_a_short_time(time: str) -> None:
    """Less than a thousandth of its hydrogen burns. No step was tried, and no star was found."""
    stars = use("ageing_stars")
    young = stars.new_star(1)
    after = stars.older(young, quantity(time))
    assert after.age == middle(quantity(time) / quantity("1e9 yr"))
    assert after.hydrogen[0] < young.hydrogen[0]
    share: Any = middle(after.states[-1][3] / young.states[-1][3])
    assert abs(share - 1) < exact("0.001")


def test_numbers_for_a_star_may_be_text() -> None:
    """Text that is a number was let through, and then compared as text."""
    stars = use("ageing_stars")
    assert stars.new_star("1", "0.70") is stars.new_star(1, exact("0.7"))
    with pytest.raises(ChemError, match=r"0\.6 to 0\.75 hydrogen"):
        stars.new_star(1, "0.9")


def test_a_star_cannot_be_changed_from_outside() -> None:
    """New stars are kept for the next time, so a change to one would reach every later one."""
    stars = use("ageing_stars")
    young = stars.new_star(1)
    for star in (young, stars.older(young, quantity("1e8 yr"))):
        for rows in (star.inside, star.hydrogen, star.gas, star.gas[0], star.states):
            with pytest.raises(TypeError):
                rows[0] = exact("0.5")
        for row in (star.gas[0][0], star.states[0]):
            with pytest.raises(TypeError):
                row[0] = exact("0.5")
        for name in ("suns", "boiling", "inside", "gas", "states", "age", "hydrogen"):
            with pytest.raises(AttributeError):
                setattr(star, name, None)
    assert stars.new_star(1).hydrogen[0] == stars.hydrogen_at_birth


def test_a_star_followed_for_far_too_long_is_refused_at_once() -> None:
    """The steps were counted one at a time, and here that would be 10^29 of them."""
    stars = use("ageing_stars")
    with pytest.raises(ChemError, match="becomes a giant"):
        stars.older(stars.new_star(5), quantity("1e36 yr"), "0.1")


def test_a_step_is_halved_if_no_star_fits_at_its_end(monkeypatch: pytest.MonkeyPatch) -> None:
    """No star is known for which that happens, so here a long step starts from a guess far off."""
    stars = use("ageing_stars")
    kind = stars.older.__globals__["_Star"]
    settled, young, tried = kind.settled, stars.new_star(1), []

    def astray(star: Any) -> Any:
        tried.append(star.age)
        if star.age > exact("0.3"):
            states = [(away, push, heat + 1, power) for away, push, heat, power in star.states]
            star = kind(star.suns, star.boiling, star.inside, star.gas, states, star.age)
        return settled(star)

    monkeypatch.setattr(kind, "settled", astray)
    time = quantity("4e8 yr")
    with pytest.raises(ChemError, match=r"follows the one 0\.3 billion years old"):
        stars.older(young, time)
    assert exact("0.4") in tried
    assert exact("0.2") in tried


def test_other_problems_in_a_step_are_not_taken_for_a_long_step(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    stars = use("ageing_stars")
    young = stars.new_star(1)

    def broken(star: Any) -> Any:
        raise ChemError("something else is wrong")

    monkeypatch.setattr(type(young), "settled", broken)
    with pytest.raises(ChemError, match="something else is wrong"):
        stars.older(young, quantity("4e8 yr"))


def test_a_star_outside_the_opacity_tables_is_refused() -> None:
    """The message says where. It failed with a `TypeError` outside of the innermost layers."""
    young = use("ageing_stars").new_star(1)
    for layer, inside in ((0, "0.0002"), (30, "0.51"), (59, "0.997")):
        states = list(young.states)
        away, push, _, power = states[layer]
        states[layer] = (away, push, exact(-5), power)
        star = type(young)(young.suns, young.boiling, young.inside, young.gas, states, young.age)
        with pytest.raises(ChemError, match=f"not known where {inside} suns are inside"):
            star.in_the_tables()


@pytest.mark.parametrize("stiffness", ["220", "260"])
def test_the_heaviest_neutron_star_moves_by_a_tenth_of_a_sun_with_the_stiffness(
    stiffness: str,
) -> None:
    """The docstring of `neutron_stars` says so, and the library tries only the middle value."""
    matter = use("nuclear_matter")
    made = matter.matter(quantity("31.95 MeV"), quantity("52.5 MeV"), quantity(f"{stiffness} MeV"))
    heaviest = use("neutron_stars").heaviest
    gap = abs(middle(heaviest(made).mass) - middle(heaviest(matter.usual).mass)) / solar_mass()
    assert exact("0.05") < gap < exact("0.12")


def test_a_neutron_star_grows_heavier_with_a_stiffer_force() -> None:
    matter, build = use("nuclear_matter"), use("neutron_stars").build
    masses = [build(made, exact(5)).mass for made in (matter.soft, matter.usual, matter.stiff)]
    assert masses[0] < masses[1] < masses[2]


def test_a_neutron_star_refuses_what_its_matter_cannot_do() -> None:
    stars, matter = use("neutron_stars"), use("nuclear_matter")
    with pytest.raises(ChemError, match="must be above zero, not 0"):
        stars.build(matter.usual, exact(0))
    with pytest.raises(ChemError, match="at 12 times the density of nuclei sound would outrun"):
        stars.build(matter.stiff, exact(12))
    with pytest.raises(ChemError, match="no star of this matter is that heavy"):
        stars.star_of(matter.soft, 2 * solar_mass())


@pytest.mark.parametrize("stiffness", [0, 10, 100])
def test_matter_too_easy_to_squeeze_is_refused(stiffness: int) -> None:
    """The pull then grew faster than the push, and the numbers that came out meant nothing."""
    matter = use("nuclear_matter").matter
    with pytest.raises(ChemError, match="would pull nucleons together without end"):
        matter(quantity("32 MeV"), quantity("52 MeV"), quantity("1 MeV") * stiffness)


def test_neutrons_that_would_fall_together_are_refused() -> None:
    matter = use("nuclear_matter").matter
    with pytest.raises(ChemError, match="neutrons alone would fall together"):
        matter(quantity("60 MeV"), quantity("10 MeV"))


@pytest.mark.parametrize("made", [None, "soft", 3])
def test_what_is_not_nuclear_matter_is_refused(made: object) -> None:
    stars, nuclear = use("neutron_stars"), use("nuclear_matter")
    asks: list[tuple[Any, ...]] = [
        (stars.build, 3),
        (stars.heaviest,),
        (stars.star_of, solar_mass()),
        (nuclear.energy, 1),
        (nuclear.pressure, 1),
        (nuclear.sound_speed_squared, 1),
        (nuclear.proton_share, 1),
    ]
    for ask, *rest in asks:
        with pytest.raises(ChemError, match="matter comes from `matter`"):
            ask(made, *rest)


@pytest.mark.parametrize("protons", ["2", "-1/2"])
def test_a_share_of_protons_is_from_0_to_1(protons: str) -> None:
    nuclear = use("nuclear_matter")
    with pytest.raises(ChemError, match="share of protons must be from 0 to 1"):
        nuclear.energy(nuclear.usual, 1, exact(protons))


def test_a_density_below_zero_is_refused() -> None:
    nuclear = use("nuclear_matter")
    for ask in (nuclear.energy, nuclear.pressure, nuclear.sound_speed_squared):
        with pytest.raises(ChemError, match="density must be above zero"):
            ask(nuclear.usual, -1)


@pytest.mark.parametrize("steps", [0, -3, 5])
def test_a_neutron_star_needs_enough_shells(steps: int) -> None:
    with pytest.raises(ChemError, match="from 12 to 1000 shells"):
        use("neutron_stars").build(use("nuclear_matter").usual, 3, steps)


def test_the_heaviest_star_is_found_also_where_sound_soon_outruns_light() -> None:
    """The search began at 5 times the density of nuclei, and found nothing at all for this one."""
    nuclear, stars = use("nuclear_matter"), use("neutron_stars")
    hard = nuclear.matter(quantity("33.7 MeV"), quantity("70 MeV"), quantity("450 MeV"))
    assert not nuclear.sound_is_slower_than_light(hard, exact(5))
    heaviest: Quantity = stars.heaviest(hard).mass
    assert heaviest > 2 * solar_mass()


def test_a_star_is_looked_for_only_where_more_density_means_more_mass() -> None:
    """Past the heaviest star the mass falls again, and such stars would collapse."""
    nuclear, stars = use("nuclear_matter"), use("neutron_stars")
    for mass_ in (exact(0), exact(-1)):
        with pytest.raises(ChemError, match="mass above zero"):
            stars.star_of(nuclear.usual, mass_ * solar_mass())
    with pytest.raises(ChemError, match="no star of this matter is that light"):
        stars.star_of(nuclear.usual, exact("0.01") * solar_mass())
    found = stars.star_of(nuclear.stiff, 2 * solar_mass())
    assert found.crowd < stars.heaviest(nuclear.stiff).crowd
    mass: Quantity = found.mass
    assert abs(mass - 2 * solar_mass()) < solar_mass() / 100


@pytest.mark.parametrize(
    ("kind", "suns"), [("soft", "0.24"), ("stiff", "0.5"), ("soft", "0.3"), ("usual", "1.8")]
)
def test_a_star_that_is_looked_for_has_the_mass_that_was_asked(kind: str, suns: str) -> None:
    """The search stopped after nine halvings, up to 1.8% off, and did not say so."""
    nuclear, stars = use("nuclear_matter"), use("neutron_stars")
    wanted = exact(suns) * solar_mass()
    share: Any = middle(stars.star_of(getattr(nuclear, kind), wanted).mass / wanted)
    assert abs(share - 1) <= exact("0.0001")


def test_the_heaviest_star_may_sit_where_sound_reaches_the_speed_of_light() -> None:
    """In matter this stiff the mass still rises there. The search stopped at 3, 9% short."""
    nuclear, stars = use("nuclear_matter"), use("neutron_stars")
    made = nuclear.matter(quantity("32 MeV"), quantity("60 MeV"), quantity("450 MeV"))
    top = stars.heaviest(made)
    assert nuclear.sound_is_slower_than_light(made, top.crowd)
    assert not nuclear.sound_is_slower_than_light(made, top.crowd * exact("1.00001"))
    for crowd in ("3.2", "3.4"):
        assert middle(top.mass / stars.build(made, exact(crowd)).mass) > 1
    wanted = exact("2.5") * solar_mass()
    share: Any = middle(stars.star_of(made, wanted).mass / wanted)
    assert abs(share - 1) <= exact("0.0001")


def test_the_heaviest_star_is_found_between_two_whole_densities() -> None:
    nuclear, stars = use("nuclear_matter"), use("neutron_stars")
    for kind in ("soft", "usual", "stiff"):
        made = getattr(nuclear, kind)
        top = stars.heaviest(made)
        for part in ("0.9", "0.95", "1.05", "1.1"):
            crowd = top.crowd * exact(part)
            if nuclear.sound_is_slower_than_light(made, crowd):
                assert middle(stars.build(made, crowd).mass / top.mass) < 1


def test_the_lightest_and_the_heaviest_star_can_be_asked_for_by_their_own_mass() -> None:
    """Both were refused, and the message named the very mass that was asked for."""
    nuclear, stars = use("nuclear_matter"), use("neutron_stars")
    for end in (stars.build(nuclear.usual, exact(1)), stars.heaviest(nuclear.usual)):
        assert stars.star_of(nuclear.usual, end.mass).crowd == end.crowd
        for part in ("0.99995", "1.00005"):
            assert stars.star_of(nuclear.usual, end.mass * exact(part)).crowd == end.crowd
    for end, message in (
        (stars.build(nuclear.usual, exact(1)).mass * exact("0.999"), "that light"),
        (stars.heaviest(nuclear.usual).mass * exact("1.001"), "that heavy"),
    ):
        with pytest.raises(ChemError, match=message):
            stars.star_of(nuclear.usual, end)


def test_a_neutron_star_has_distinct_inner_and_outer_crusts() -> None:
    crust = use("neutron_star_crust")
    light, heavy = (
        crust.build(quantity(density)) for density in ("7e17 kg m^-3", "1.1e18 kg m^-3")
    )
    for star in (light, heavy):
        assert star.core_radius < star.drip_radius < star.radius
        assert quantity("0 kg") < star.crust_mass < star.mass / 30
    assert light.mass < heavy.mass
    assert light.radius - light.core_radius > heavy.radius - heavy.core_radius


@pytest.mark.parametrize("density", ["5.99e17 kg m^-3", "1.201e18 kg m^-3", "1e18 Pa"])
def test_the_crust_model_requires_a_central_density_in_range(density: str) -> None:
    with pytest.raises(ChemError, match=r"central mass density from 6e17 to 1\.2e18 kg"):
        use("neutron_star_crust").build(quantity(density))


@pytest.mark.parametrize("steps", [31, 513, exact("128"), True])
def test_the_crust_model_requires_an_integer_shell_count(steps: int | Fraction) -> None:
    message = (
        "`steps` must be a number, not True"
        if steps is True
        else "integer from 32 to 512 steps per region"
    )
    with pytest.raises(ChemError, match=message):
        use("neutron_star_crust").build(quantity("1e18 kg m^-3"), steps)


def test_a_moon_inside_ten_radii_is_refused_by_the_lagging_tide() -> None:
    friction, earth = use("tidal_friction"), use("orbits").earth
    with pytest.raises(ChemError, match="10 radii or more"):
        friction.recession_rate(exact("0.0255"), 5 * earth.radius)
    with pytest.raises(ChemError, match="above zero"):
        friction.recession_rate(exact("0"), quantity("384400 km"))


def test_locking_takes_64_times_longer_at_twice_the_distance() -> None:
    friction, system = use("tidal_friction"), use("solar_system")
    earth, moon = use("orbits").earth, system.moon
    inertia = quantity("8.7e34 kg m^2")
    spin = quantity("1e-4 s^-1")
    near, far = (
        friction.locking_time(
            exact("0.001"), earth.pull, moon.radius, inertia, spin, k * moon.half_length
        )
        for k in (1, 2)
    )
    assert close(far / near, 64, "1e-9")


def test_going_back_and_forward_returns_the_distance_of_the_moon() -> None:
    friction, system = use("tidal_friction"), use("solar_system")
    now, k = system.moon.half_length, friction.earth_love_over_q
    there = friction.moon_distance(k, now, quantity("-1e9 yr"))
    back = friction.moon_distance(k, there, quantity("1e9 yr"))
    assert close(back, now, "1e-6")
    assert there < now


def test_a_distance_that_the_moon_cannot_have_had_is_refused() -> None:
    friction, system = use("tidal_friction"), use("solar_system")
    k = friction.earth_love_over_q
    assert not friction.moon_distance.applies(k, system.moon.half_length, quantity("-1.55e9 yr"))


def test_a_boiling_star_needs_a_mass_and_a_radius() -> None:
    stars = use("small_stars")
    with pytest.raises(ChemError, match="a star needs a mass and a radius above zero"):
        stars.boiling_middle(0 * solar_mass(), use("orbits").sun.radius)


def test_a_star_too_heavy_for_slow_electrons_has_no_hottest_middle() -> None:
    with pytest.raises(ChemError, match="too fast for this: the star is too heavy"):
        use("small_stars").hottest_middle(solar_mass())
    with pytest.raises(ChemError, match="does not cover this case"):
        use("small_stars").hottest_middle(2 * solar_mass())
    with pytest.raises(ChemError, match="a star needs a mass above zero"):
        use("small_stars").hottest_middle(0 * solar_mass())


def test_burning_cannot_be_balanced_for_a_star_that_is_too_hot_to_start_with() -> None:
    stars = use("small_stars")
    with pytest.raises(ChemError, match="sheds more than burning gives, or less, at every size"):
        stars.size_that_balances(exact("0.3") * solar_mass(), quantity("50 K"), exact("1"))


def test_the_edge_of_fusion_is_refused_when_no_mass_in_range_burns_enough() -> None:
    with pytest.raises(ChemError, match="the burning is more than the surface sheds, or less"):
        use("small_stars").fewest_heavy_enough(exact("1"), quantity("20000 K"))


def test_dust_that_is_not_corrected_puts_a_star_further_by_ten_to_a_fifth_of_the_extinction() -> (
    None
):
    dust, distances = use("dust"), use("distances")
    seen, real = exact(12), exact(3)
    naive = distances.distance_from_magnitudes(seen, real)
    fixed = dust.distance_through_dust(seen, real, exact(1))
    assert close(naive / fixed, exact("1.584893192"), "1e-8")


def test_dust_refuses_the_infrared_that_is_too_high_and_a_column_beyond_the_stars() -> None:
    dust = use("dust")
    with pytest.raises(ChemError, match=r"0\.303 to 0\.909"):
        dust.extinction_ratio(quantity("2.2 um"))
    with pytest.raises(ChemError, match=r"R_V from 2\.5 to 6"):
        dust.extinction_ratio(quantity("0.55 um"), exact(8))
    with pytest.raises(ChemError, match=r"up to 3e21"):
        dust.visual_extinction(quantity("1e22 cm^-2"))
    with pytest.raises(ChemError, match="below zero"):
        dust.colour_excess(exact(-1))


def test_the_yellow_light_of_a_star_is_dimmed_by_one_magnitude_per_1_87e21_hydrogen_atoms() -> None:
    dust = use("dust")
    got = dust.visual_extinction(dust.hydrogen_per_extinction)
    assert close(got, 1, "1e-9")


def test_a_medium_cannot_make_light_grow() -> None:
    attenuation = use("attenuation")
    with pytest.raises(ChemError, match="not below zero"):
        attenuation.share_left(exact(-1))
    with pytest.raises(ChemError, match="above 0 and at most 1"):
        attenuation.depth_of_share(exact(2))
    back = attenuation.share_left(attenuation.depth_of_share(exact("1/3")))
    assert close(back, exact("1/3"), "1e-9")


def test_the_spiral_unwinds_in_a_faster_wind_and_towards_the_pole() -> None:
    wind = use("solar_wind")
    turning, near = quantity("2.86e-6 s^-1"), quantity("1 au")
    slow = wind.spiral_tangent(turning, near, exact("3/2"), quantity("400 km/s"))
    fast = wind.spiral_tangent(turning, near, exact("3/2"), quantity("800 km/s"))
    pole = wind.spiral_tangent(turning, near, exact(0), quantity("400 km/s"))
    assert close(slow / fast, 2, "1e-9")
    assert pole == 0 * pole


def test_the_spiral_refuses_cases_inside_the_source_surface_or_without_a_wind() -> None:
    wind, sun = use("solar_wind"), use("orbits").sun
    turning, speed = quantity("2.86e-6 s^-1"), quantity("400 km/s")
    with pytest.raises(ChemError, match=r"at least 2\.5 solar radii"):
        wind.spiral_tangent(turning, 2 * sun.radius, exact("3/2"), speed)
    with pytest.raises(ChemError, match="above zero"):
        wind.spiral_tangent(turning, quantity("1 au"), exact("3/2"), 0 * speed)
    with pytest.raises(ChemError, match="colatitude from 0"):
        wind.spiral_tangent(turning, quantity("1 au"), exact(4), speed)
    with pytest.raises(ChemError, match="the speed must be a quantity in m/s"):
        wind.spiral_tangent(turning, quantity("1 au"), exact("3/2"), quantity("400 km"))


def test_the_radial_field_is_followed_only_outwards_from_the_source_surface() -> None:
    wind = use("solar_wind")
    field = quantity("1e-4 T")
    twice = wind.radial_field(field, wind.source_surface, 2 * wind.source_surface)
    assert close(twice / field, exact("1/4"), "1e-12")
    with pytest.raises(ChemError, match="followed out from the source surface"):
        wind.radial_field(field, quantity("1 au"), wind.source_surface)
    with pytest.raises(ChemError, match="the field_at_source must be a quantity in T"):
        wind.radial_field(exact(1), wind.source_surface, quantity("1 au"))


def test_a_shock_that_does_not_compress_has_no_power_law() -> None:
    """At a compression of one the particles never gain, and the index would be infinite."""
    shock = use("shock_acceleration")
    for ratio in (exact(1), exact("1/2"), exact(-4)):
        with pytest.raises(ChemError, match="must be above one"):
            shock.momentum_index(ratio)
    with pytest.raises(ChemError, match="exact number without units"):
        shock.energy_index(quantity("4 m"))
    with pytest.raises(ChemError, match="must be a number"):
        shock.radio_index(True)


def test_the_acceleration_time_needs_the_gas_to_slow_across_the_front() -> None:
    shock = use("shock_acceleration")
    fast, slow = quantity("5000 km/s"), quantity("1250 km/s")
    spread = exact("1e22") * quantity("1 m^2/s")
    assert shock.acceleration_time(fast, slow, spread, spread) > quantity("1 s")
    with pytest.raises(ChemError, match="must slow down across the front"):
        shock.acceleration_time(slow, fast, spread, spread)
    with pytest.raises(ChemError, match="must slow down across the front"):
        shock.acceleration_time(fast, fast, spread, spread)
    with pytest.raises(ChemError, match="upstream spread must be above zero"):
        shock.acceleration_time(fast, slow, 0 * spread, spread)


def test_a_weaker_shock_gives_a_steeper_spectrum_than_a_strong_one() -> None:
    """Mach 5 in a single-atom gas compresses 25/7 times, and 25/7 is steeper than 4."""
    shock = use("shock_acceleration")
    assert shock.energy_index(exact("25/7")) == exact("13/6")
    assert shock.energy_index(exact("25/7")) > shock.energy_index(exact(4))
    assert shock.radio_index(exact(4)) == exact("1/2")


def test_the_pulsation_constant_fixes_the_density_only_for_delta_scuti_masses() -> None:
    """A star of 2 solar masses and 3 solar radii has a density of 2/27 of the Sun's, so its
    fundamental period is near 0.1212 days; 0.1 days is too short."""
    oscillations = use("star_oscillations")
    law = oscillations.fundamental_period_follows_the_density
    period = quantity("0.1212 day")
    assert law.applies(period, exact(2), exact(3))
    assert law(period, exact(2), exact(3))
    assert not law(quantity("0.1 day"), exact(2), exact(3))
    assert not law.applies(period, exact("1.2"), exact(3))
    assert not law.applies(period, exact(2), exact(0))
    with pytest.raises(ChemError, match="mass is a share of the Sun's"):
        oscillations.pulsation_constant(period, exact(-2), exact(3))


@pytest.mark.library_program("astronomy/starlight")
def test_the_quadratic_law_dims_the_disc_from_the_middle_out() -> None:
    """A pair of 0.93 and -0.23 leaves the edge at 0.30 of the middle, as the arithmetic says."""
    light = use("starlight")
    first, second = exact("0.93"), exact("-0.23")
    assert light.limb_brightness(exact(1), first, second) == exact(1)
    assert light.limb_brightness(exact(0), first, second) == exact("0.30")
    assert light.disc_brightness(first, second) == 1 - exact("0.31") + exact("0.23") / 6
    assert light.a_darkened_disc_averages_a_third_and_a_sixth(first, second)


@pytest.mark.library_program("astronomy/starlight")
def test_a_disc_whose_edge_would_go_dark_is_refused() -> None:
    """One is the limit: the law is refused at it and beyond, and holds just below it."""
    light = use("starlight")
    assert light.a_darkened_disc_averages_a_third_and_a_sixth.applies(exact("0.99"), exact(0))
    for pair in ((exact(1), exact(0)), (exact("0.7"), exact("0.4"))):
        assert not light.a_darkened_disc_averages_a_third_and_a_sixth.applies(*pair)
        with pytest.raises(ChemError, match="the very edge of the star still shines"):
            light.a_darkened_disc_averages_a_third_and_a_sixth(*pair)


@pytest.mark.library_program("astronomy/starlight")
def test_a_cloud_still_growing_has_no_stromgren_radius() -> None:
    """The balance needs a settled edge, and a time between captures needs gas to capture in."""
    light = use("starlight")
    radius, rate = quantity("3e19 m"), quantity("1e49 s^-1")
    gas, rate_of_capture = quantity("1e8 m^-3"), quantity("2.59e-19 m^3/s")
    with pytest.raises(ChemError, match="its edge no longer moving"):
        light.recombinations_spend_the_ionising_photons(radius, rate, gas, rate_of_capture, False)
    with pytest.raises(ChemError, match="a density and a recombination coefficient above zero"):
        light.recombination_time(0 * gas, rate_of_capture)


def test_a_sun_like_star_that_barely_turns_is_hardly_flattened_or_darkened() -> None:
    """The Sun turns once in 25.4 days, which flattens it by a part in 100,000 and leaves its
    poles 3 mK hotter, so a sphere at one temperature still sits on its level surface."""
    stars = use("stars")
    pull, radius = stars.sun.pull, stars.sun.radius
    rotation = 2 * quantity("3.14159265358979 rad") / (exact("25.4") * quantity("86400 s"))
    flattening = rotation**2 * radius**3 / (2 * pull)
    assert quantity("1e-5") < flattening < quantity("1.1e-5")
    equatorial = radius * (1 + flattening)
    assert stars.a_turning_star_sits_on_one_level_surface(pull, radius, equatorial, rotation)
    hot = stars.polar_gravity(pull, radius)
    cool = stars.equatorial_gravity(pull, equatorial, rotation)
    assert hot > cool
    warmer = stars.sun.temperature * sqrt(sqrt(hot / cool))
    assert warmer - stars.sun.temperature < quantity("0.1 K")


def test_a_star_with_no_size_and_one_spun_past_break_up_are_refused() -> None:
    """Break-up needs a polar radius, and past it no level surface holds the gas."""
    stars = use("stars")
    pull, polar = stars.sun.pull, stars.sun.radius
    with pytest.raises(ChemError, match="polar radius above zero"):
        stars.break_up_rotation(pull, 0 * polar)
    fastest = stars.break_up_rotation(pull, polar)
    edge, hot = 3 * polar / 2, stars.sun.temperature
    assert not stars.a_turning_star_sits_on_one_level_surface.applies(
        pull, polar, edge, fastest * exact("101/100")
    )
    assert not stars.a_radiative_surface_darkens_with_its_gravity.applies(
        pull, polar, edge, fastest * exact("101/100"), hot, hot
    )
    assert not stars.a_radiative_surface_darkens_with_its_gravity.applies(
        pull, polar, edge, fastest / 2, hot, 0 * hot
    )


def test_isostasy_balances_columns_and_refuses_a_sinking_crust() -> None:
    earth = use("earth_figure")
    crust, mantle = quantity("2750 kg m^-3"), quantity("3300 kg m^-3")
    root = earth.airy_root(quantity("1000 m"), crust, mantle)
    assert root == quantity("5000 m")
    assert earth.airy_isostasy(root, quantity("1000 m"), crust, mantle)
    assert not earth.airy_isostasy.applies(root, quantity("1000 m"), mantle, crust)
    assert earth.pratt_density(quantity("1000 m"), quantity("9000 m"), crust) == quantity(
        "2475 kg m^-3"
    )
    with pytest.raises(ChemError, match="mantle must be denser than the crust"):
        earth.airy_root(quantity("1000 m"), mantle, crust)
    with pytest.raises(ChemError, match="water must be lighter than the crust"):
        earth.airy_antiroot(quantity("1000 m"), crust, mantle, mantle)


def test_a_line_driven_wind_speeds_up_outwards_and_refuses_a_star_that_light_unbinds() -> None:
    winds, sun = use("star_winds"), use("orbits").sun
    radius, pull = 10 * sun.radius, 40 * sun.pull
    gamma, alpha = exact("0.3"), exact("0.6")
    near = winds.wind_speed(2 * radius, radius, pull, gamma, alpha)
    far = winds.wind_speed(50 * radius, radius, pull, gamma, alpha)
    top = winds.terminal_speed(radius, pull, gamma, alpha)
    assert near < far < top
    assert winds.line_driven_wind(far, 50 * radius, radius, pull, gamma, alpha)
    assert not winds.line_driven_wind(near, 50 * radius, radius, pull, gamma, alpha)
    with pytest.raises(ChemError):
        winds.wind_speed(2 * radius, radius, pull, exact(1), alpha)
    with pytest.raises(ChemError):
        winds.terminal_speed(radius, pull, gamma, exact(1))
    with pytest.raises(ChemError):
        winds.eddington_factor(quantity("0.034 m^2"), sun.brightness, pull)


def test_a_transit_across_the_middle_lasts_longest_and_a_miss_is_refused() -> None:
    planets, sun = use("exoplanets"), use("orbits").sun
    year = quantity("4 day")
    orbit = planets.orbit_size(sun.pull, year)
    small = sun.radius / 10
    middle_, edge = (
        planets.transit_duration(year, orbit, sun.radius, small, b) for b in (0, exact("0.9"))
    )
    assert edge < middle_ < year / 10
    assert planets.transit_duration(year, orbit, sun.radius, small, 0, inside=True) < middle_
    assert planets.transit_lasts(middle_, year, orbit, sun.radius, small, 0)
    with pytest.raises(ChemError, match="does not cross"):
        planets.transit_duration(year, orbit, sun.radius, small, exact("1.2"))
    assert planets.impact_parameter(orbit, exact("0.05"), sun.radius) > 0


def test_the_balmer_decrement_grows_with_dust_and_refuses_a_bare_ratio() -> None:
    nebula = use("nebular_lines")
    warm, thin = quantity("8000 K"), quantity("50 cm^-3")
    light, heavy = nebula.colour_excess(exact(3)), nebula.colour_excess(exact(6))
    assert 0 < light < heavy
    assert nebula.balmer_decrement(heavy, exact(6), warm, thin)
    assert not nebula.balmer_decrement(light, exact(6), warm, thin)
    with pytest.raises(ChemError, match="must be above zero"):
        nebula.colour_excess(exact(0))
    with pytest.raises(ChemError, match="plain number"):
        nebula.colour_excess(quantity("3 m"))


def test_two_planets_beyond_gladmans_gap_never_meet_and_the_masses_must_be_of_one_kind() -> None:
    """Two Earths at 1 au need a gap of 2 3^(1/6) (2 mu)^(1/3) au, about 0.0437 au; a Jupiter
    and a planet a third its mass just outside its gap are stable, and just inside it not."""
    bodies, orbits = use("interacting_bodies"), use("orbits")
    sun, earth, jupiter = orbits.sun.pull, orbits.earth.pull, orbits.jupiter.pull
    au = quantity("1 au")
    gap = bodies.hill_gap(au, earth, earth, sun)
    assert exact("0.0436") < gap / au < exact("0.0437")
    wide = bodies.hill_gap(5 * au, jupiter, jupiter / 3, sun)
    assert bodies.two_planets_never_meet(
        True, 5 * au, 5 * au + wide * exact("1.01"), jupiter, jupiter / 3, sun
    )
    assert bodies.two_planets_never_meet(
        False, 5 * au, 5 * au + wide * exact("0.99"), jupiter, jupiter / 3, sun
    )
    with pytest.raises(ChemError, match="masses must be quantities of one kind"):
        bodies.hill_gap(au, earth, quantity("6e24 kg"), sun)
    with pytest.raises(ChemError, match="the inner distance must be a length"):
        bodies.hill_gap(exact(1), earth, earth, sun)


def test_the_mass_function_takes_a_period_and_a_speed_and_refuses_none() -> None:
    """A pair that goes round in 10 days at 100 km/s has a mass function of P K^3 / (2 pi G),
    1.036 suns; the law refuses a period of zero or a speed given as a length,
    and the helper refuses a speed of zero with a message."""
    pairs = use("binary_orbits")
    law = pairs.spectroscopic_mass_function
    period, speed = quantity("10 day"), quantity("100 km/s")
    function = pairs.mass_function(period, speed)
    assert exact("1.03") < function / solar_mass() < exact("1.04")
    assert law(function, period, speed)
    assert not law(2 * function, period, speed)
    assert law.applies(function, period, speed)
    assert not law.applies(function, 0 * period, speed)
    assert not law.applies(function, period, quantity("100 km"))
    with pytest.raises(ChemError, match="the speed must be above zero"):
        pairs.mass_function(period, 0 * speed)


def test_a_more_active_star_of_one_colour_turns_faster_and_the_fit_refuses_a_blue_star() -> None:
    activity = use("star_activity")
    quiet, loud = exp(-5 * log(10)), exp(-Fraction(9, 2) * log(10))
    colour = Fraction(3, 4)
    assert activity.period_from_activity(loud, colour) < activity.period_from_activity(
        quiet, colour
    )
    period = activity.period_from_activity(loud, colour)
    assert activity.activity_follows_the_rossby_number(loud, period, colour)
    assert not activity.activity_follows_the_rossby_number(quiet, period, colour)
    with pytest.raises(ChemError):
        activity.period_from_activity(quiet, Fraction(1, 5))
    for end in (Fraction(-26, 5), Fraction(-21, 5)):
        assert activity.period_from_activity(exp(end * log(10)), Fraction(33, 50)) > 0 * period
    with pytest.raises(ChemError):
        activity.rossby_number(quantity("1 m"), colour)


def test_the_roche_lobe_grows_with_the_mass_ratio_and_refuses_a_ratio_of_zero() -> None:
    tides = use("tides")
    small, equal, big = (tides.roche_lobe_share(q) for q in (exact("0.1"), 1, 10))
    assert small < equal < big < 1
    apart = quantity("2e9 m")
    assert tides.roche_lobe(equal * apart, apart, 1)
    assert not tides.roche_lobe(small * apart, apart, 1)
    with pytest.raises(ChemError):
        tides.roche_lobe_share(0)
    assert tides.roche_lobe(exact("0.3799") * apart, apart, 1)
    assert not tides.roche_lobe(exact("0.5") * apart, apart, 1)
    assert not tides.roche_lobe.applies(equal * apart, apart, 0)
    assert not tides.roche_lobe.applies(equal * apart, apart, -1)
    assert not tides.roche_lobe.applies(equal * quantity("1 s"), quantity("1 s"), 1)
    with pytest.raises(ChemError):
        tides.roche_lobe.applies(equal * apart, apart, "1")
    with pytest.raises(ChemError):
        tides.filling_period(quantity("0 g/cm^3"), 1)
    with pytest.raises(ChemError, match="mass per volume"):
        tides.filling_period(quantity("1 kg/m"), 1)

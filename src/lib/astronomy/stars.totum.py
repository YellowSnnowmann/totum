"""Stars: how bright, how hot, how long they last, and what they leave behind."""

from totum.numbers.units import middle

# Other programs of the library, which this one builds on.
_constants = use("constants")
_c, _gravitational = _constants.speed_of_light, _constants.gravitational
_binding = use("binding")
_interiors = use("star_interiors")
_isotopes = use("isotopes")
_orbits = use("orbits")
_particles = use("particles")
_statistical = use("statistical_mechanics")

# Where the measured numbers of Altair below come from.
use("sources")

# The Sun, as `orbits` gives it. Its pull is G times its mass, so dividing by G
# gives the mass.
sun = _orbits.sun
solar_mass = sun.pull / _gravitational


def brightness(radius, temperature):
    """The power a star gives off, as a blackbody."""
    # Stefan and Boltzmann: each square metre of a black surface gives off sigma
    # T^4.
    return 4 * pi * radius**2 * _constants.stefan_boltzmann * temperature**4


def _a_star_has_size_and_heat(power, radius, temperature):
    """The radius and the temperature are above zero."""
    return radius > quantity("0 m") and temperature > quantity("0 K")


@law(
    when=_a_star_has_size_and_heat,
    source="OpenStax Astronomy 2e, §18.3, Diameters of Stars, the Stefan-Boltzmann law for a star",
)
def star_is_a_blackbody(power, radius, temperature):
    """A star shines about as a black surface of its size and temperature would.

    Approximate: within 1%, because a star's temperature is defined to make this fit.
    """
    expected = brightness(radius, temperature)
    return abs(power - expected) < expected / 100


def brightness_at(power, distance):
    """The power per area that arrives at a distance."""
    if not distance > quantity("0 m"):
        raise ChemError(f"light arrives at a distance above zero, not at {distance}")
    return power / (4 * pi * distance**2)


def planet_temperature(star, distance, reflected_share):
    """How warm a fast-turning planet without an atmosphere would be, on average."""
    # The planet catches light across its disc, pi r^2, but glows from all of
    # its surface, 4 pi r^2, which is four times as large. What it reflects it
    # never absorbs.
    absorbed = brightness_at(star.brightness, distance) * (1 - reflected_share) / 4

    # It warms until it glows away what it absorbs: sigma T^4 = absorbed.
    return sqrt(sqrt(absorbed / _constants.stefan_boltzmann))


def fusion_energy():
    """The energy freed when four hydrogen atoms become one of helium.

    Each starts and ends as a neutral atom, so this counts the electrons and positrons that
    meet. Neutrinos carry off a few percent.
    """
    return _binding.energy_released([_isotopes.isotope(H, 1)] * 4, [_isotopes.isotope(He, 4)])


def lifetime(mass_, power, burned_share):
    """How long a star can shine on a share of its mass, taken as hydrogen."""
    # The energy freed per kilogram of hydrogen: each fusion burns four hydrogen
    # atoms.
    per_mass = fusion_energy() / (4 * _isotopes.isotope(H, 1).mass)
    return mass_ * burned_share * per_mass / power


def white_dwarf_limit(nucleons_per_electron=2):
    """The largest mass that cold electrons can hold up (Chandrasekhar).

    `nucleons_per_electron` is the mass of an atom in daltons for each of its electrons. It is 2 for
    carbon, exactly, and close to that for helium and oxygen.

    Exclusion keeps electrons apart, until they move near the speed of light. Their pressure then
    grows as density to the power 4/3, and `star_interiors` builds such a star.
    """
    # The Planck mass, sqrt(hbar c / G), about 22 micrograms, sets the scale of
    # the limit.
    planck_mass = sqrt(_constants.reduced_planck * _c / _gravitational)

    # The mass that comes with each electron. Nearly all of it is in the nuclei.
    per_electron = nucleons_per_electron * _constants.dalton

    # ball(3) is the star whose pressure grows as density^(4/3). It gives the
    # number in front.
    return _interiors.ball(3).mass * sqrt(3 * pi) / 2 * planck_mass**3 / per_electron**2


def _cold_electrons_hold_it_up(mass_, nucleons_per_electron=2):
    """The mass is above zero, and each electron comes with 2 daltons, to a part in 1000."""
    return mass_ > quantity("0 kg") and abs(nucleons_per_electron - 2) <= exact("0.002")


@law(
    when=_cold_electrons_hold_it_up,
    source="Chandrasekhar, The Maximum Mass of Ideal White Dwarfs (1931), doi:10.1086/143324",
)
def white_dwarfs_stay_below_the_limit(mass_, nucleons_per_electron=2):
    """A white dwarf of helium, carbon, or oxygen is lighter than about 1.46 suns.

    Above that it collapses or explodes. Fast spin can shift the limit a little.
    `nucleons_per_electron` is as in `white_dwarf_limit`: 2 for these three, to a part in 1000.
    """
    return mass_ < white_dwarf_limit(nucleons_per_electron)


@theorem
def the_sun_shines_as_a_blackbody():
    """The Sun's power, size, and temperature fit a blackbody."""
    return star_is_a_blackbody(sun.brightness, sun.radius, sun.temperature)


@theorem
def sirius_is_about_25_times_brighter():
    """Measured: 1.7144 solar radii, 9845 K, and 24.74 +- 0.70 times the Sun's power."""
    radius = exact("1.7144") * sun.radius
    share = brightness(radius, quantity("9845 K")) / sun.brightness
    return abs(share - exact("24.74")) < exact("0.70")


@theorem
def the_sun_is_brightest_in_green_light():
    """From the peak that `statistical_mechanics` gives for a blackbody."""
    peak = _statistical.peak_wavelength(sun.temperature)
    return quantity("500 nm") < peak < quantity("505 nm") and _statistical.stefan_boltzmann(
        brightness(sun.radius, sun.temperature), 4 * pi * sun.radius**2, sun.temperature
    )


@theorem
def sunlight_brings_1361_watts_per_square_metre():
    """Sunlight brings 1361 W/m^2 at one astronomical unit (au) from the Sun.

    That is the Sun's power spread over a sphere of that radius.

    An astronomical unit is the Earth's average distance from the Sun, so this
    is the sunlight that reaches the top of the Earth's air.
    """
    flux = brightness_at(sun.brightness, quantity("1 au"))
    return abs(flux - quantity("1361 W/m^2")) < quantity("1 W/m^2")


@theorem
def without_its_air_the_earth_would_be_frozen():
    """It reflects about 30% of sunlight. Air keeps the surface about 33 degrees warmer."""
    found = planet_temperature(sun, quantity("1 au"), exact("0.3"))
    return abs(found - quantity("255 K")) < quantity("1 K")


@theorem
def fusing_hydrogen_frees_26_73_megaelectronvolts():
    """Four hydrogen atoms weigh 26.73 MeV more than one of helium.

    That energy is what makes stars shine.
    """
    return abs(fusion_energy() - quantity("26.73 MeV")) < quantity("0.01 MeV")


@theorem
def the_sun_lasts_about_ten_billion_years():
    """It burns about a tenth of its mass while it shines steadily."""
    years = lifetime(solar_mass, sun.brightness, exact("0.1"))
    return quantity("9e9 yr") < years < quantity("11e9 yr")


@theorem
def white_dwarfs_end_at_about_1_46_suns():
    """Sirius B, the nearest one, has 1.018 solar masses."""
    limit = white_dwarf_limit() / solar_mass
    return abs(limit - exact("1.456")) < exact("0.001") and white_dwarfs_stay_below_the_limit(
        exact("1.018") * solar_mass
    )


@theorem
def the_laws_of_a_star_refuse_what_is_no_star():
    """No size, no heat, and no mass are refused, and so is a dwarf of iron, which has 2.15."""
    hot = star_is_a_blackbody.applies(sun.brightness, sun.radius, sun.temperature)
    zero = quantity("0 K")
    cold = star_is_a_blackbody.applies(sun.brightness, sun.radius, zero)
    heavy = white_dwarfs_stay_below_the_limit.applies(solar_mass)
    empty = white_dwarfs_stay_below_the_limit.applies(0 * solar_mass)
    iron = white_dwarfs_stay_below_the_limit.applies(solar_mass, exact("2.15"))
    return hot and heavy and not (cold or empty or iron)


@theorem
def a_star_twice_as_bright_would_be_hotter_or_larger():
    """Twice the Sun's power, at its size and temperature, is no blackbody.

    So the law can fail: it does not hold for every number.
    """
    return not star_is_a_blackbody(2 * sun.brightness, sun.radius, sun.temperature)


def break_up_rotation(pull, polar_radius):
    """How fast a star of this polar radius can turn before its equator flies off.

    At that rate the equator sits three halves of the polar radius out, and there the pull
    `pull/radius^2` is exactly the spin `rotation^2 radius`, which leaves
    `rotation^2 = 8 pull/(27 polar_radius^3)`.
    """
    if not polar_radius > quantity("0 m"):
        raise ChemError(f"a star has a polar radius above zero, not {polar_radius}")
    return sqrt(8 * pull / (27 * polar_radius**3))


def polar_gravity(pull, polar_radius):
    """How fast things fall at a pole, where spin takes nothing away."""
    return pull / polar_radius**2


def equatorial_gravity(pull, equatorial_radius, rotation):
    """What is left of the pull at the equator once spin has taken its share."""
    return pull / equatorial_radius**2 - rotation**2 * equatorial_radius


def _turns_below_break_up(pull, polar_radius, equatorial_radius, rotation):
    """The star turns below break-up, and its equator is no closer in than its pole."""
    return (
        pull > quantity("0 m^3 s^-2")
        and polar_radius > quantity("0 m")
        and equatorial_radius >= polar_radius
        and rotation >= quantity("0 s^-1")
        and rotation < break_up_rotation(pull, polar_radius)
    )


@law(
    when=_turns_below_break_up,
    source="von Zeipel, The Radiative Equilibrium of a Rotating System of Gaseous Masses, "
    "MNRAS 84, 665 (1924), §6, the level surfaces of a turning gaseous mass",
)
def a_turning_star_sits_on_one_level_surface(pull, polar_radius, equatorial_radius, rotation):
    """The surface of a turning star is one level surface of its pull and its spin together.

    Von Zeipel's §6 calls a surface along which that potential is constant a level surface, and
    shows that pressure and density are constant along it, so the star ends at one of them. For a
    star whose mass sits well inside, the pull outside is that of a point, and the potential is
    `pull/radius` plus the spin's `rotation^2 radius^2/2` across the equator. Setting the pole's
    against the equator's gives `pull/polar_radius = pull/equatorial_radius +
    rotation^2 equatorial_radius^2/2`, which fixes the flattening.

    Approximate: within a part in a hundred, which is as well as measured radii pin it down. It
    holds while the star turns rigidly and below break-up, above which the equator is a singular
    level surface that gas escapes through, and while the mass is concentrated enough for the
    outside pull to be a point's.
    """
    pole = pull / polar_radius
    equator = pull / equatorial_radius + rotation**2 * equatorial_radius**2 / 2
    return abs(pole - equator) < pole / 100


def _a_radiative_surface_turns_below_break_up(
    pull, polar_radius, equatorial_radius, rotation, polar_temperature, equatorial_temperature
):
    """It turns below break-up, and both surface temperatures are above zero."""
    return (
        _turns_below_break_up(pull, polar_radius, equatorial_radius, rotation)
        and polar_temperature > quantity("0 K")
        and equatorial_temperature > quantity("0 K")
    )


@law(
    when=_a_radiative_surface_turns_below_break_up,
    source="von Zeipel, The Radiative Equilibrium of a Rotating System of Gaseous Masses, "
    "MNRAS 84, 665 (1924), §8, equations (36) and (37)",
)
def a_radiative_surface_darkens_with_its_gravity(
    pull, polar_radius, equatorial_radius, rotation, polar_temperature, equatorial_temperature
):
    """A turning star in radiative balance is hotter where its gravity is stronger.

    Von Zeipel proves that "the net flux of energy per second and cm.2 through a level surface
    anywhere within the partial body is proportional to the gravity", and his (37) turns that into
    an effective temperature by Stefan's law, so `temperature^4` follows the gravity and the
    temperature its fourth root. Spin takes nothing from the pull at the pole and most of it at
    the equator, so the poles are the hot ends.

    Approximate: within a tenth of the polar temperature. Von Zeipel calls (36) an approximate
    expression for the surface brightness, good only away from the limiting surface and where the
    energy made near it is small. The fourth root is for a radiative envelope in rigid turning;
    interferometry of the fast rotators prefers a weaker darkening, 0.190(12) as the power of the
    gravity for Altair against von Zeipel's 1/4 (Monnier et al. 2007), which leaves the contrast
    predicted here up to about a fifteenth too strong at nine-tenths of break-up and worse closer
    to it. A boiling envelope darkens far less, near a power of 0.08, and this law is not about one.
    """
    ratio = polar_gravity(pull, polar_radius) / equatorial_gravity(
        pull, equatorial_radius, rotation
    )
    expected = equatorial_temperature * sqrt(sqrt(ratio))
    return abs(polar_temperature - expected) < expected / 10


# Altair, the nearest fast rotator, as a turning star fitted to interferometry: Monnier et al.
# 2007, Table 1, with the power of the gravity left free, and the mass from Peterson et al. 2006,
# Table 2, which read it off an evolutionary grid at Altair's brightness and polar radius.
_altair_mass = measured("1.791(18)", "peterson-2006")
_altair_polar_radius = measured("1.634(11)", "monnier-2007")
_altair_equatorial_radius = measured("2.029(7)", "monnier-2007")
_altair_break_up_share = measured("0.923(6)", "monnier-2007")
_altair_polar_temperature = measured("8450(140) K", "monnier-2007")
_altair_equatorial_temperature = measured("6860(150) K", "monnier-2007")
_altair_tilt = measured("57.2(19)", "monnier-2007") * pi / 180


def _altair():
    """Altair's pull, its two radii, and how fast it turns, from the middle of each measurement.

    The error balls are dropped here because the arithmetic below compares differences that are
    smaller than they are; the brackets above say how far each reaches.
    """
    pull = middle(_altair_mass) * sun.pull
    polar = middle(_altair_polar_radius) * sun.radius
    equatorial = middle(_altair_equatorial_radius) * sun.radius
    rotation = middle(_altair_break_up_share) * break_up_rotation(pull, polar)
    return pull, polar, equatorial, rotation


@theorem
def altairs_oblate_shape_is_one_level_surface():
    """Altair is 2.029(7) solar radii across its equator and 1.634(11) through its poles.

    At 0.923(6) of break-up, with 1.791(18) solar masses, those two radii lie on one level
    surface, and the equator then runs at 285 km/s, which at the 57.2(19) degrees that the pole
    is tipped by shows up as the 240 km/s that the fit reports. All of these come out of the same
    fit of a turning star to the interferometry, so this is their arithmetic held together, not
    the shape of the star measured twice.
    """
    pull, polar, equatorial, rotation = _altair()
    seen = rotation * equatorial * sin(middle(_altair_tilt))
    return a_turning_star_sits_on_one_level_surface(pull, polar, equatorial, rotation) and abs(
        seen - quantity("240 km/s")
    ) < quantity("3 km/s")


@theorem
def von_zeipels_darkening_makes_altairs_poles_too_hot():
    """Altair's surface is 8450(140) K at the poles and 6860(150) K at the equator.

    Spin leaves only a third of the pull at its equator, so the gravity at a pole is 2.98 times
    the gravity there. The fourth root of that asks for 9020 K at the poles, a fifteenth more
    than is seen, which is why the fit prefers 0.190(12) as the power of the gravity instead of
    von Zeipel's 1/4. The law still holds within its tenth.
    """
    pull, polar, equatorial, rotation = _altair()
    ratio = polar_gravity(pull, polar) / equatorial_gravity(pull, equatorial, rotation)
    expected = middle(_altair_equatorial_temperature) * sqrt(sqrt(ratio))
    return (
        quantity("2.97") < ratio < quantity("2.99")
        and quantity("9000 K") < expected < quantity("9040 K")
        and a_radiative_surface_darkens_with_its_gravity(
            pull,
            polar,
            equatorial,
            rotation,
            middle(_altair_polar_temperature),
            middle(_altair_equatorial_temperature),
        )
    )


@theorem
def a_star_turning_past_break_up_is_refused():
    """Altair is accepted at 0.923 of break-up; a star turning past break-up is not.

    At break-up the equator sits three halves of the polar radius out, and there the pull and the
    spin cancel exactly. The surface has an edge, which von Zeipel calls a singular level surface,
    and gas escapes through it instead of staying on the star. His flux, which follows the
    gravity, vanishes along that edge, so no effective temperature is left to compare, and past
    break-up no closed surface holds the gas at all. Both laws are refused there.
    """
    pull, polar, equatorial, rotation = _altair()
    fastest = break_up_rotation(pull, polar) * exact("101/100")
    edge = 3 * polar / 2
    hot, cool = middle(_altair_polar_temperature), middle(_altair_equatorial_temperature)
    shape = a_turning_star_sits_on_one_level_surface.applies
    darkening = a_radiative_surface_darkens_with_its_gravity.applies
    at_break_up = break_up_rotation(pull, polar)
    nothing_holds_it = abs(pull / edge**2 - at_break_up**2 * edge) < pull / edge**2 / 1000
    return (
        shape(pull, polar, equatorial, rotation)
        and darkening(pull, polar, equatorial, rotation, hot, cool)
        and nothing_holds_it
        and not shape(pull, polar, edge, fastest)
        and not darkening(pull, polar, edge, fastest, hot, cool)
    )

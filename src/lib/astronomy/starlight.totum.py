"""What the light of a star tells: how bright and how hot it is, and what it is made of.

Nobody can touch a star. All that arrives is light, and three things can be read from it: how much
there is, how much of it is blue, and which colours are missing. Dark lines are light that atoms
took on the way out. Which lines show says more about heat than about what the star is made of.

The disc of a star is not evenly bright either, and the light that leaves it does not stop at the
star: it eats a round hole in whatever gas surrounds it. Both are here.
"""

from totum.numbers.units import middle

_constants = use("constants")
_k = _constants.boltzmann
_h = _constants.planck
_hydrogen = use("hydrogen")
_isotopes = use("isotopes")
_electron = use("particles").electron
_orbits = use("orbits")
_stars = use("stars")
_statistical = use("statistical_mechanics")
use("sources")

# Hydrogen-1, whose levels give the lines of hydrogen.
_proton = _isotopes.isotope(H, 1)

_parsec = _constants.parsec
_faintest = quantity("3.0128e28 W")
"""A star with this power has absolute magnitude 0, by definition (IAU, 2015, resolution B2)."""


def magnitudes_apart(bright, faint):
    """How many magnitudes lie between two amounts of light.

    Fainter means a larger number, and 5 magnitudes are a factor of 100 (Pogson, 1856). Eyes judge
    light by ratios, so the Greeks had already sorted stars in steps like these.
    """
    if not (bright > 0 * bright and faint > 0 * faint):
        raise ChemError("magnitudes compare two amounts of light, and both must be above zero")
    return 5 * log(bright / faint) / log(exact(100))


def light_ratio(magnitudes):
    """How many times more light the brighter one gives, if it is this many magnitudes ahead."""
    return exp(magnitudes * log(exact(100)) / 5)


def absolute_magnitude(power):
    """How bright a star would look from 10 parsecs away, counting light of every colour."""
    return magnitudes_apart(_faintest, power)


def apparent_magnitude(power, distance):
    """How bright it looks from here, if nothing lies in between."""
    # The light that arrives from a star of magnitude 0 at 10 parsecs.
    near = _stars.brightness_at(_faintest, 10 * _parsec)
    return magnitudes_apart(near, _stars.brightness_at(power, distance))


def _distance_ratio_is_positive(nearer, further, times_as_far):
    """The ratio of the distances is above zero."""
    return times_as_far > 0


@law(
    when=_distance_ratio_is_positive, source="OpenStax Astronomy 2e, §17.1, The Brightness of Stars"
)
def five_magnitudes_for_each_tenfold_distance(nearer, further, times_as_far):
    """Light spreads over a sphere, so ten times as far means 100 times less of it.

    This follows from what a magnitude means, and says nothing new about stars. It is how their
    distances are found.
    """
    return agrees(further - nearer, 5 * log(times_as_far) / log(exact(10)))


# Where the two filters come from.
_FILTERS = "Filter Profile Service of the Spanish Virtual Observatory, Generic/Bessell"
blue = thing("the blue filter", wavelength=quantity("438.07 nm"), zero=quantity("3908.5e-26 J/m^2"))
"""Where the filter B lets light through, and how much of it counts as magnitude 0.

That is power per area and per frequency, so its unit is J/m^2.
"""
yellow = thing(
    "the yellow filter", wavelength=quantity("544.54 nm"), zero=quantity("3630.2e-26 J/m^2")
)
"""The same for the filter V."""


def colour(temperature):
    """How much fainter a black surface looks in blue than in yellow light, in magnitudes (B - V).

    Large is red. This takes each filter as one colour, and a star as black. Lines take away more
    of the blue light of a real star, and most light of a hot one just beyond violet.
    """
    if not temperature > quantity("0 K"):
        raise ChemError(f"a star needs a temperature above zero, not {temperature}")

    def light(filter_):
        """A black surface's light in this filter, over that of magnitude 0."""
        # The zero is given per frequency, and the law of Planck per wavelength.
        per_wavelength = _statistical.blackbody(filter_.wavelength, temperature)
        return per_wavelength * filter_.wavelength**2 / filter_.zero

    # B - V: the blue magnitude less the yellow, 2.5 log10 of yellow over blue.
    return 5 * log(light(yellow) / light(blue)) / log(exact(100))


def _thin(temperature, electrons):
    """There are over 30 places for each electron, so that they do not crowd each other."""
    return 30 * electrons < places(temperature)


def _count_waves_in_a_box(temperature):
    """Let an electron be any wave that fits in a box, and count how easily heat makes each."""
    # Hotter electrons are shorter waves, so a smaller box holds as many.
    side = quantity("12 nm") * sqrt(quantity("3000 K") / temperature)
    weight = _electron.mass

    # Add up the Boltzmann factor of each wave along one side, from 25 waves one
    # way to 25 the other.
    one_way = 0
    for waves in range(-25, 26):
        energy = (_h * waves / side) ** 2 / (2 * weight)
        one_way += _statistical.boltzmann_ratio(energy, temperature)

    # Three directions, and two states for the spin, per volume.
    return middle(2 * (one_way / side) ** 3)


def _slow(temperature):
    """It is above zero, and so low that k T is under a hundredth of an electron's rest energy.

    Faster electrons carry more energy than their speed alone says. At the edge, at 59 million
    kelvin, that would add 2% to the places.
    """
    rest = _electron.mass * _constants.speed_of_light**2
    return 0 * temperature < temperature and 100 * _k * temperature < rest


@reduction(
    of=_count_waves_in_a_box,
    tried=[(quantity("500 K"),), (_orbits.sun.temperature,), (quantity("5e7 K"),)],
    within=exact("1e-6"),
    when=_slow,
)
def places(temperature):
    """How many states a free electron can choose from, per volume. Its spin counts twice.

    The wave of an electron at this heat has a typical length, and it fits two into each cube of it.
    The sum over waves in a box comes to the same at any heat, if the box shrinks with the waves. So
    what limits `ions_for_each_atom` is not the heat, but how crowded the electrons are.
    """
    return 2 * _statistical.places(_electron.mass, temperature)


def ions_for_each_atom(energy, temperature, electrons, states=1):
    """How many atoms have lost an electron for each that has not (Saha, 1920).

    `energy` is what it takes to pull the electron away, and `electrons` is how many are free per
    volume. `states` says how many states the ion has for each of the atom. It costs far more than
    kT to free an electron. But a free one has so many places to go that atoms fall apart anyway.
    """
    if not (energy > 0 * energy and electrons > 0 * electrons):
        raise ChemError("this needs an energy and a number of electrons above zero")
    if not states > 0:
        raise ChemError(f"the ion and the atom have at least some states, not {states}")
    if not _thin(temperature, electrons):
        raise ChemError("the electrons are too crowded for this formula")

    # A free electron has two states, for its spin.
    return _statistical.parted(_electron.mass, energy, temperature, 2 * states) / electrons


def electrons_at(pressure, temperature):
    """How many free electrons there are per volume, if this is their share of the pressure."""
    if not (pressure > 0 * pressure and temperature > 0 * temperature):
        raise ChemError("this needs a pressure and a temperature above zero")
    return pressure / (_k * temperature)


# What frees hydrogen from its first level, 13.6 eV, what lifts it to the
# second, and what lifts it to each level from 3 to 20.
_loose = -_hydrogen.energy(1, _proton)
_lifted = _hydrogen.energy(2, _proton) - _hydrogen.energy(1, _proton)
_HIGHER = [(n, _hydrogen.energy(n, _proton) - _hydrogen.energy(1, _proton)) for n in range(3, 21)]


def hydrogen_ready_for_lines(temperature, electron_pressure):
    """The share of hydrogen that can take visible light: whole atoms lifted to the second level.

    From the first level only light beyond violet will do. Cool atoms are not lifted, and hot ones
    have lost their electron, so there is a best heat in between (Payne, 1925).

    Only the first two levels and the bare proton are counted. This is refused where levels 3 to 20
    would hold over a hundredth of all hydrogen, which happens in gas that is hot and crowded. Level
    20 is 400 times as wide as an atom, and further out the neighbours tear atoms apart. The limits
    on heat and crowding of `places` and `ions_for_each_atom` hold too.
    """
    electrons = electrons_at(electron_pressure, temperature)

    # The atom has 2 states in its first level, and the bare proton counts as 1.
    free = ions_for_each_atom(_loose, temperature, electrons, exact("1/2"))

    # The second level has four times the states of the first: 8 against 2.
    lifted = 4 * _statistical.boltzmann_ratio(_lifted, temperature)

    # Both are for each atom in the first level.
    all_ = 1 + lifted + free

    # Level n has n^2 times the states of the first: 2 n^2 against 2.
    higher = sum(n**2 * _statistical.boltzmann_ratio(up, temperature) for n, up in _HIGHER)
    if higher > all_ / 100:
        raise ChemError(
            "higher levels hold over a hundredth of the hydrogen, and are left out here"
        )
    return lifted / all_


_LIMB_DARKENING = (
    "Mandel and Agol, Analytic Light Curves for Planetary Transit Searches, Astrophys. J. 580, "
    "L171 (2002), doi:10.1086/345520, section 4, with the normalising flux of its section 3"
)
_STROMGREN = (
    "Iliev and others, Cosmological radiative transfer codes comparison project - I, Mon. Not. R. "
    "Astron. Soc. 371, 1057 (2006), doi:10.1111/j.1365-2966.2006.10775.x, equations (7) and (8): "
    "the balance of Stromgren (1939), as Osterbrock and Ferland set it out in their section 2.2"
)


def limb_brightness(cosine, first, second):
    """How bright the disc of a star is at this angle, against its centre.

    `cosine` is the cosine of the angle between the line of sight and the normal to the surface:
    1 at the middle of the disc and 0 at its edge. `first` and `second` are the two coefficients
    of the quadratic law, 1 - u1 (1 - mu) - u2 (1 - mu)^2. Light from the edge leaves at a slant
    and so comes from higher, cooler gas, which is why the edge is darker. The quadratic shape
    itself is a fitting form, not a result of following light through an atmosphere.
    """
    return 1 - first * (1 - cosine) - second * (1 - cosine) ** 2


def disc_brightness(first, second):
    """The mean brightness of the whole disc, against the middle of it: 1 - u1/3 - u2/6.

    A planet hides the brightness under itself, and the transit is measured against this mean, so
    one crossing the middle of the disc dims the star by more than the square of the size ratio
    and one near the edge by less.
    """
    return 1 - first / 3 - second / 6


def _coefficients_that_leave_the_edge_shining(first, second):
    """A pair of coefficients summing to less than one, so the very edge of the star still shines.

    The source states that condition with the law. A pair summing to one or more leaves the edge
    of the disc dark or shining with negative light, which is no atmosphere at all, so the fit is
    refused there.
    """
    return first + second < 1


@law(when=_coefficients_that_leave_the_edge_shining, source=_LIMB_DARKENING)
def a_darkened_disc_averages_a_third_and_a_sixth(first, second):
    """Averaged over its face, the quadratic law gives 1 - u1/3 - u2/6 of the middle brightness.

    The ring at mu covers 2 mu of the disc for each step in mu, so the mean is the integral of
    2 mu I(mu) from the edge to the middle. This says nothing about stars that the fitting form
    does not already say. The integrand is a cubic in mu, and the three-point rule of Simpson
    integrates a cubic exactly, so the check below does not run the formula backwards.
    """

    def ring(cosine):
        """What the ring at this cosine adds to the mean: 2 mu I(mu)."""
        return 2 * cosine * limb_brightness(cosine, first, second)

    rule = (ring(0) + 4 * ring(exact("1/2")) + ring(1)) / 6
    return agrees(disc_brightness(first, second), rule)


def recombination_time(density, coefficient):
    """How long a freed electron goes before a proton catches it again: 1 / (alpha_B n_H).

    `coefficient` is the case B rate, which leaves out captures straight to the lowest level: the
    photon one of those gives off frees another atom at once, so it never leaves the cloud.
    """
    if not (density > 0 * density and coefficient > 0 * coefficient):
        raise ChemError("this needs a density and a recombination coefficient above zero")
    return 1 / (coefficient * density)


def _a_settled_round_cloud_of_hydrogen(radius, photon_rate, density, coefficient, settled):
    """A round cloud of hydrogen of one density around one source, with its edge no longer moving.

    Use a radius, a photon rate, a density and a recombination coefficient above zero. Every
    ionising photon is taken to be spent on hydrogen, with as many free electrons as protons. A
    cloud whose edge is still running outwards has not reached this size yet, so being settled has
    to be attested rather than assumed. Dust, which takes a good share of the photons in a real
    nebula, and clumps, which hurry recombination along, are left out.
    """
    return (
        settled is True
        and radius > 0 * radius
        and photon_rate > 0 * photon_rate
        and density > 0 * density
        and coefficient > 0 * coefficient
    )


@law(when=_a_settled_round_cloud_of_hydrogen, source=_STROMGREN)
def recombinations_spend_the_ionising_photons(
    radius, photon_rate, density, coefficient, settled: bool
):
    """The cloud stops growing where the recombinations inside it come to the star's photon rate.

    That is 4 pi R^3 n_H^2 alpha_B / 3 = Q_H, which fixes the radius of the hole the star eats in
    the gas. Every photon freeing an electron is matched by an electron found again, so the
    radius falls as the two-thirds power of the density: gas a thousand times thicker is lit to a
    hundredth of the distance.
    """
    return agrees(4 * pi * radius**3 * density**2 * coefficient / 3, photon_rate)


@theorem
def a_hundred_times_the_light_is_five_magnitudes():
    """That is what a magnitude means. This only checks that the formulas here say so."""
    return abs(magnitudes_apart(exact(100), exact(1)) - 5) < exact("1e-20") and (
        abs(light_ratio(exact(1)) - exact("2.511886")) < exact("1e-6")
    )


@theorem
def the_sun_is_a_star_of_magnitude_4_74():
    """It would be a faint star from 10 parsecs away. From here it is at -26.83 (IAU, 2015)."""
    # The Sun seen from here, and from 10 parsecs, about 2 million times as far.
    power = _orbits.sun.brightness
    seen = apparent_magnitude(power, quantity("1 au"))
    ratio = 10 * _parsec / quantity("1 au")
    return (
        abs(absolute_magnitude(power) - exact("4.74")) < exact("0.001")
        and abs(seen - exact("-26.832")) < exact("0.001")
        and five_magnitudes_for_each_tenfold_distance(seen, absolute_magnitude(power), ratio)
    )


@theorem
def a_ratio_of_distances_must_be_positive():
    """A distance cannot be a negative or zero multiple of another, so the law refuses it."""
    return five_magnitudes_for_each_tenfold_distance.applies(0, 5, 10) and not any(
        five_magnitudes_for_each_tenfold_distance.applies(0, 5, ratio) for ratio in (0, -10)
    )


@theorem
def the_sun_is_as_yellow_as_a_black_body_but_for_a_tenth():
    """Measured on stars just like it: 0.653(5) (Ramirez and others, ApJ 752, 5, 2012)."""
    # Cooler stars are redder, and hotter ones bluer.
    found = colour(_orbits.sun.temperature)
    return abs(found - exact("0.653")) < exact("0.1") and (
        colour(quantity("3500 K")) > found > colour(quantity("10000 K"))
    )


@theorem
def a_hotter_star_is_never_very_blue():
    """Beyond 30,000 K the colour hardly changes, so it tells little about the hottest stars."""
    return abs(colour(quantity("30000 K")) - colour(quantity("60000 K"))) < exact("0.15") and (
        colour(quantity("3000 K")) - colour(quantity("6000 K")) > exact("0.8")
    )


@theorem
def lines_of_hydrogen_are_strongest_near_9900_kelvin():
    """White stars such as Vega show them most. The electrons have 20 Pa here.

    That is the usual textbook value, and the peak is at 9900 K in the same books (J. Hedberg, notes
    for PHYS 454, City College of New York, figures 9 and 11). It does depend on it: with 1.5 Pa, as
    in the Sun, it is at 8700 K, and with 200 Pa at 11,200 K.
    """

    def best(push):
        """The heat, from 8000 K to 11,900 K, where hydrogen is most ready."""
        heats = [quantity("100 K") * n for n in range(80, 120)]
        return max(heats, key=lambda t: middle(hydrogen_ready_for_lines(t, quantity(push))))

    # Electrons with the pressure in the Sun, in the books, and ten times more.
    return [best(push) for push in ("1.5 Pa", "20 Pa", "200 Pa")] == [
        quantity(heat) for heat in ("8700 K", "9900 K", "11200 K")
    ]


@theorem
def half_of_hydrogen_is_broken_at_a_tenth_of_the_expected_heat():
    """13.6 eV is kT at 158,000 K. But a free electron has many places to go, so 9,600 K will do."""
    heat = quantity("9600 K")

    # Free over whole atoms is near 1, so about half of the hydrogen is broken.
    free = ions_for_each_atom(_loose, heat, electrons_at(quantity("20 Pa"), heat), exact("1/2"))
    return exact("0.8") < free < exact("1.25") and _loose / _k > quantity("157000 K")


@theorem
def the_sun_shows_more_calcium_than_hydrogen_although_it_has_half_a_million_times_less():
    """At the surface of the Sun most calcium has lost one electron, and can take violet light.

    Of hydrogen, five atoms in a billion are lifted far enough. This was how Cecilia Payne found in
    1925 that stars are mostly hydrogen, which hardly anyone believed. Calcium is 10^-5.66 of it
    (Asplund and others, ARA&A 47, 481, 2009), and holds its electron with 6.113 eV (NIST). Higher
    levels of calcium are left out. The electrons have 1.5 Pa.
    """
    heat, push = _orbits.sun.temperature, quantity("1.5 Pa")

    # Calcium holds its outer electron with 6.113 eV. Its ion has twice the
    # states of the atom.
    free = ions_for_each_atom(quantity("6.113 eV"), heat, electrons_at(push, heat), exact(2))

    # The share of calcium that lost one electron, times calcium per hydrogen.
    ready = free / (1 + free) * exact("2.19e-6")
    return free > 100 and 200 < ready / hydrogen_ready_for_lines(heat, push) < 800


@theorem
def inside_a_star_the_formula_does_not_hold():
    """In the middle of the Sun there are only about five places for each electron.

    It is not too hot there, but too crowded. The numbers are those of `star_fusion`: 15.7 million
    kelvin and 153 g/cm^3, of which 34% is hydrogen, and each helium gives one electron for every
    two nucleons. In the far hotter middle of a star that is about to explode, electrons come near
    the speed of light, and `places` stops as well.
    """
    heat, weight = quantity("15.7e6 K"), quantity("153 g/cm^3")

    # Electrons per volume: hydrogen gives one per nucleon, and helium one for
    # every two.
    electrons = weight / _constants.dalton * (1 + exact("0.34")) / 2
    crowded = 4 < places(heat) / electrons < 6 and not _thin(heat, electrons)

    # At a billion kelvin electrons near light speed, and `places` is refused.
    return crowded and not places.applies(quantity("1e9 K"))


@theorem
def the_edge_of_hd_209458_shines_a_third_as_bright_as_its_middle():
    """Its transit gives u1 = 0.296(25) and u2 = 0.34(4), so 1 - u1 - u2 comes to about 0.36.

    Those are the coefficients the source fits to the Hubble light curve of the transit, and the
    edge of the disc is darker than its average, which is darker than its middle. The law itself is
    an exact identity, so it is checked on the pair that models of this star's atmosphere give in
    the I band, 0.292 and 0.35: those average to 0.84433 of the middle brightness, so a planet
    crossing the middle of this star dims it by a fifth more than its share of the area. Measured
    coefficients carry an error ball, which the identity has nothing to say about. A pair summing
    above one is refused.
    """
    first = measured("0.296(25)", "mandel-agol-2002-transits")
    second = measured("0.34(4)", "mandel-agol-2002-transits")
    modelled = (exact("0.292"), exact("0.35"))
    edge, mean = limb_brightness(0, first, second), disc_brightness(first, second)
    return (
        a_darkened_disc_averages_a_third_and_a_sixth.applies(*modelled)
        and a_darkened_disc_averages_a_third_and_a_sixth(*modelled)
        and edge < mean < limb_brightness(1, first, second)
        and abs(disc_brightness(*modelled) - exact("0.84433")) < exact("1e-5")
        and not a_darkened_disc_averages_a_third_and_a_sixth.applies(exact("1.2"), exact(0))
    )


@theorem
def eight_times_the_gas_leaves_a_quarter_of_the_cloud():
    """5e48 photons a second in gas of 1e-3 per cm^3 reach out to the 5.4 kpc the source gives.

    Test 1 of the comparison in the source, at 10,000 K, where case B recombination runs at
    2.59e-13 cm^3/s, taken here as uncertain in its last figure, which is all the source gives of
    it; it falls as the three-quarter power of the temperature, so it belongs to those 10,000 K and
    to nothing else. The gas waits 3.86e15 s between captures, which that
    last figure pins down to about 1.5%. The radius is bracketed rather
    than solved: 5.35 kpc leaves photons over and 5.45 kpc runs short, so it rounds to the 5.4 kpc
    published. Eight times the density leaves exactly a quarter of the radius, the two-thirds
    power. A cloud still growing is refused.
    """
    rate, density = quantity("5e48 s^-1"), quantity("1e-3 cm^-3")
    coefficient = measured("2.59(1)e-13 cm^3/s", "iliev-2006-codes-comparison")
    spent = recombinations_spend_the_ionising_photons

    def balance(across):
        """Recombinations inside a cloud this many kiloparsecs across, over the photons made."""
        radius = exact(across) * 1000 * _parsec
        return 4 * pi * radius**3 * density**2 * coefficient / (3 * rate)

    return (
        spent(exact("5.4") * 1000 * _parsec, rate, density, coefficient, True)
        and spent(exact("1.35") * 1000 * _parsec, rate, 8 * density, coefficient, True)
        and balance("5.35") < 1 < balance("5.45")
        and abs(recombination_time(density, coefficient) - quantity("3.86e15 s"))
        < quantity("6e13 s")
        and not spent.applies(exact("5.4") * 1000 * _parsec, rate, density, coefficient, False)
    )

"""Surfaces of liquids: surface tension as energy per area, and what it does to drops and tubes.

A surface costs energy, so a liquid pulls itself into the least area that it can. That one fact
gives the pressure inside a drop or bubble (Young and Laplace), the climb of a liquid in a thin
tube (Jurin), the break-up of a jet into drops (Plateau and Rayleigh), and the higher vapour
pressure of small drops (Kelvin). Each formula is held against a raw search for the least energy.
Gravity matters only on scales above the capillary length, which is about 2.7 mm for water.
"""

use("sources")

_constants = use("constants")
_fluids = use("fluids")
_calculus = use("calculus")

# The gas constant, for vapour, and standard gravity, for the weight of a column
# of liquid.
_R = _constants.gas_constant
_g = _constants.standard_gravity


def _above_zero(name, value):
    """Refuse a number that is not above zero, and say which one it was."""
    if not value > 0 * value:
        raise ChemError(f"the {name} must be above zero: it is {value}")


def surface_energy(tension, area):
    """The energy that a surface of this area holds, above the same liquid inside."""
    _above_zero("tension", tension)
    _above_zero("area", area)
    return tension * area


def capillary_length(tension, density, gravity=_g):
    """The size above which gravity beats surface tension: sqrt(tension / (density g))."""
    _above_zero("tension", tension)
    _above_zero("density", density)
    _above_zero("gravity", gravity)
    return sqrt(tension / (density * gravity))


def curvature(radius, other=None):
    """How much a surface bends: one over each radius, added. A radius is negative if the surface
    is hollow, as in a meniscus that climbs the wall. `other` is None for a surface that is
    straight in the other direction, as along a jet."""
    for value in (radius, other):
        if value is not None and not abs(value) > 0 * value:
            raise ChemError("a radius of curvature cannot be zero: a flat surface has none to give")

    # A straight direction adds nothing, but the zero keeps the unit of one over
    # a length.
    return 1 / radius + (0 * (1 / radius) if other is None else 1 / other)


def _a_film(force, tension, length):
    """The tension and the length are above zero."""
    return tension > 0 * tension and length > 0 * length


@law(
    when=_a_film,
    source=(
        "OpenStax College Physics 2e, §11.8, Cohesion and Adhesion in Liquids: Surface Tension "
        "and Capillary Action (F = gamma L = gamma 2 l, since two surfaces)"
    ),
)
def film_pull(force, tension, length):
    """A film with two faces pulls on a bar of this length with twice the tension times the length.

    Tension is force per length, and so it is also energy per area.
    """
    return agrees(force, 2 * tension * length)


def _smooth(excess, tension, radius, other=None):
    """The smaller radius of the surface is at least 1 nm, and the tension is above zero."""
    smaller = min(abs(radius), abs(radius if other is None else other))
    return tension > 0 * tension and smaller >= quantity("1 nm")


@law(
    when=_smooth,
    source=(
        "Young, Phil. Trans. R. Soc. 95, 65 (1805), doi:10.1098/rstl.1805.0005; Wikipedia, "
        "Young-Laplace equation, https://en.wikipedia.org/wiki/Young%E2%80%93Laplace_equation"
    ),
)
def laplace(excess, tension, radius, other=None):
    """The pressure just inside a curved surface is higher by the tension times its curvature.

    A drop of radius r has 2 tension / r. Approximate: the surface must be much thicker than
    a molecule, and it is taken to be at rest. Droplets down to 1 nm keep nearly the tension of
    the bulk liquid (Dobruskin, arXiv:1006.2542, section on surface layers).
    """
    return agrees(excess, tension * curvature(radius, other))


def _thin_and_wetted(tension, density, radius, angle):
    """Whether a tube is under two ninths of the capillary length wide, and the liquid wets it.

    A tube of two ninths leaves the formula 0.82% off the energy search; at a quarter it was 1.05%,
    which is more than the 1% that the reduction claims.
    The angle is at most 60 degrees, with a hundredth of a radian for the rounding of pi.
    """
    return (
        tension > 0 * tension
        and density > 0 * density
        and radius > 0 * radius
        and radius * 9 < 2 * capillary_length(tension, density)
        and 0 <= angle < pi / 3 + exact("0.01")
    )


def _wets_and_is_thin_tube(height, tension, density, radius, angle):
    """The tube is under two ninths of the capillary length wide, and the liquid wets it at an angle
    of at most 60 degrees."""
    return _thin_and_wetted(tension, density, radius, angle)


@law(
    when=_wets_and_is_thin_tube,
    source="Jurin, Phil. Trans. R. Soc. 30, 739 (1718), doi:10.1098/rstl.1717.0026",
)
def jurin(height, tension, density, radius, angle):
    """A liquid climbs a thin tube until the weight of the column equals the pull of the wall.

    Approximate: to about 0.8% when the tube is under two ninths of the capillary length wide, as
    the meniscus is then a part of a sphere and holds a little liquid more than the column does.
    The height is that of the lowest point of the meniscus. It covers liquids that wet the wall,
    at angles up to 60 degrees; mercury on glass, at about 140 degrees, is outside it, because the
    energy search it rests on only lifts a liquid.
    """
    return agrees(height, jurin_height(tension, density, radius, angle))


def _grow_a_drop(tension, radius):
    """Blow up a drop a little and down a little, and find the pressure that balances the energy.

    The surface costs tension times area, and the pressure lends back pressure times volume. The
    pressure is searched by halving, until the two changes cancel. A common factor of 4 pi is
    left out of area and volume. It cancels.
    """
    # The change of area and of volume between a drop a step smaller and one a
    # step larger.
    step = radius / 1000
    area = (radius + step) ** 2 - (radius - step) ** 2
    volume = ((radius + step) ** 3 - (radius - step) ** 3) / 3

    # Double the upper guess until that pressure would pay for more than the new
    # surface.
    low, high = 0 * tension / radius, tension / radius
    while tension * area - high * volume > 0 * tension * area:
        high = 2 * high

    # Then halve the bracket 60 times, keeping the balance between its two ends.
    for _ in range(60):
        middle = (low + high) / 2
        if tension * area - middle * volume > 0 * tension * area:
            low = middle
        else:
            high = middle
    return (low + high) / 2


def _drop_is_not_tiny(tension, radius):
    """The radius is at least 1 nm, as for Laplace's law, and the tension is above zero."""
    return tension > 0 * tension and radius >= quantity("1 nm")


@reduction(
    of=_grow_a_drop,
    when=_drop_is_not_tiny,
    tried=[
        # The tension of water at 20 degrees, and of two other liquids, at three
        # sizes of drop.
        (quantity("72.74 mN/m"), quantity("1 mm")),
        (quantity("22.657 mN/m"), quantity("5 um")),
        (quantity("486 mN/m"), quantity("40 nm")),
    ],
    within=exact("1/1000000"),
)
def drop_excess_pressure(tension, radius):
    """The pressure inside a drop is 2 tension / radius higher. Inside a bubble of soap, with
    two faces, it is twice that.

    Approximate: for a radius of at least 1 nm. A drop of a few molecules has no
    surface tension of the bulk liquid to speak of, and the raw drop, which is smooth, cannot show
    that. The gap to the raw drop is 3.3e-7 at every radius, from its step of a thousandth of the
    radius, and a step of a hundredth gave 3.3e-5.
    """
    return 2 * tension / radius


def _lift_by_energy(tension, density, radius, angle):
    """Lift a liquid in a tube and find the height of least energy, by halving.

    Three energies add up. The wall that the liquid wets gains tension times cos(angle) per area.
    The meniscus is part of a sphere that meets the wall at the angle, and it holds tension times
    its area. The liquid in the tube, and in the meniscus, is lifted against gravity. A common
    factor of pi is left out. The result is the height of the lowest point of the meniscus.
    """
    # The sphere of the meniscus, how far it sags below the wall, and the liquid
    # it holds there.
    cap_radius = radius / cos(angle)
    sag = cap_radius * (1 - sin(angle))
    lifted = radius**2 * sag - cap_radius * sag**2 + sag**3 / 3

    def slope(height):
        """How the energy changes as the liquid climbs: the wall pulls up, the
        weight down.
        """
        wall = -2 * tension * radius * cos(angle)
        weight = density * _g * (radius**2 * height + lifted)
        return wall + weight

    # The least energy is where the slope turns from falling to rising: bracket
    # it, then halve.
    low, high = 0 * radius, radius
    while slope(high) < 0 * tension * radius:
        high = 2 * high
    for _ in range(40):
        middle = (low + high) / 2
        if slope(middle) < 0 * tension * radius:
            low = middle
        else:
            high = middle
    return (low + high) / 2


def _wets_and_is_thin(tension, density, radius, angle):
    """The tube is under two ninths of the capillary length wide, and the liquid wets it at an angle
    of at most 60 degrees."""
    return _thin_and_wetted(tension, density, radius, angle)


@reduction(
    of=_lift_by_energy,
    when=_wets_and_is_thin,
    tried=[
        # Water at 20 degrees, at two angles, and a lighter liquid of lower
        # tension.
        (quantity("72.74 mN/m"), quantity("998.2 kg/m^3"), quantity("0.5 mm"), 0 * pi),
        (quantity("72.74 mN/m"), quantity("998.2 kg/m^3"), quantity("0.2 mm"), pi / 3),
        (quantity("22.657 mN/m"), quantity("766.25 kg/m^3"), quantity("0.3 mm"), pi / 18),
    ],
    within=exact("1/100"),
)
def jurin_height(tension, density, radius, angle):
    """How far a liquid climbs a thin tube, above the pool: 2 tension cos(angle) / (density g r).

    A liquid that wets the glass has a small angle and climbs. One with an angle over a quarter
    turn, like mercury on glass, is pushed down and the height is negative, but the energy search
    only lifts, so the formula is held against it only for angles up to 60 degrees, in tubes
    under two ninths of the capillary length wide.
    """
    return 2 * tension * cos(angle) / (density * _g * radius)


def _ripple_area(radius, wavelength, amplitude):
    """Ripple a jet with the same volume and add up its area, piece by piece along its length.

    The radius is a plus b cos(k z). Its mean `a` is set so that one wavelength of the jet keeps
    the volume it had without ripples. The skin is the sum of 2 pi r times the slant length, and
    it is added up by `calculus.integral`. The result is the area less that of the plain jet.
    """
    k = 2 * pi / wavelength
    mean = sqrt(radius**2 - amplitude**2 / 2)

    def skin(z):
        """The area of a thin slice of the rippled jet at z, per length along
        it.
        """
        r = mean + amplitude * _calculus.cosine(k * z)
        slope = -amplitude * k * _calculus.sine(k * z)
        return 2 * pi * r * _calculus.root(1 + slope**2)

    return (
        _calculus.integral(skin, 0 * wavelength, wavelength, 8, 12) - 2 * pi * radius * wavelength
    )


def _small_ripple(radius, wavelength, amplitude):
    """The ripple is at most a twentieth of the radius high, gentle, and not near the neutral one.

    Gentle is a slope of 1/4 at most, which is a wavelength of at least 8 pi times the height.
    Near the wavelength 2 pi r the area hardly changes, and the formula's small answer is wrong in
    its first digit, so a wavelength within a fifth of that is left out.
    """
    neutral = 2 * pi * radius
    return (
        radius > 0 * radius
        and wavelength > 0 * wavelength
        and abs(amplitude) * 20 <= radius
        and abs(amplitude) * 8 * pi < wavelength
        and abs(wavelength - neutral) * 5 >= neutral
    )


@reduction(
    of=_ripple_area,
    when=_small_ripple,
    tried=[
        # Ripples on a jet 1 mm in radius: longer and shorter than its girth,
        # and near the edges.
        (quantity("1 mm"), 4 * pi * quantity("1 mm"), quantity("0.05 mm")),
        (quantity("1 mm"), pi * quantity("1 mm"), quantity("0.05 mm")),
        (quantity("1 mm"), 8 * quantity("1 mm"), quantity("0.049 mm")),
        (quantity("1 mm"), 5 * quantity("1 mm"), quantity("0.049 mm")),
        (quantity("1 mm"), exact("1.26") * quantity("1 mm"), quantity("0.049 mm")),
    ],
    within=exact("1/20"),
)
def ripple_area_change(radius, wavelength, amplitude):
    """The area of a jet with a small ripple, less the area of a plain jet of the same volume.

    It is pi wavelength amplitude^2 (k^2 r^2 - 1) / (2 r), with k = 2 pi / wavelength.
    Approximate, for ripples at most a twentieth of the radius high, with a slope of at most 1/4,
    and a wavelength that is not within a fifth of 2 pi r, where this formula is near zero and
    the true change is not. The raw sum is the area of the rippled jet, found by a bounded sum.
    The gap to it is under 1.3% in that range: 1.2% for the highest ripple at the shortest
    wavelength, and 0.43% at the edge near 2 pi r. Without the limits, for a ripple of r/12 the
    gap is 1.0 at 2 pi r, 4.7% at 6 r, and 7.7% at 0.8 r.
    """
    k = 2 * pi / wavelength
    return pi * wavelength * amplitude**2 * (k**2 * radius**2 - 1) / (2 * radius)


def _a_jet(radius, wavelength, grows):
    """The radius and the wavelength are above zero."""
    return radius > 0 * radius and wavelength > 0 * wavelength


@law(
    when=_a_jet,
    source="Rayleigh, Proc. Lond. Math. Soc. s1-10, 4 (1878), doi:10.1112/plms/s1-10.1.4",
)
def rayleigh_plateau(radius, wavelength, grows: bool):
    """A ripple on a jet grows if it is longer than the jet is round, 2 pi times its radius.

    Longer ripples let the jet lose area, and so energy, by breaking up into drops.
    """
    return grows == (wavelength > 2 * pi * radius)


def _large_enough(ratio, tension, molar_volume, temperature, radius, other=None):
    """The smallest radius of the surface is at least 9 nm, and the rest are above zero."""
    smaller = min(abs(radius), abs(radius if other is None else other))
    return (
        tension > 0 * tension
        and molar_volume > 0 * molar_volume
        and temperature > 0 * temperature
        and smaller >= quantity("9 nm")
    )


def _radius_of(volume, bracket):
    """The radius of a sphere with this volume, by halving, between 0 and `bracket`."""
    low, high = 0 * bracket, bracket
    for _ in range(60):
        middle = (low + high) / 2
        if 4 * pi / 3 * middle**3 < volume:
            low = middle
        else:
            high = middle
    return (low + high) / 2


def _move_molecules(tension, molar_volume, radius, temperature):
    """Take a thousandth of a drop's moles away and put as many back, and read off the vapour.

    A drop of n moles has the volume n Vm and a sphere's area, found from that volume by halving.
    Moving 2 dn moles from the small drop to the large one changes the surface energy by the
    difference of the areas times the tension. A plain surface would cost nothing for it. For the
    drop to stay put, that energy must be paid by the vapour: 2 dn R T ln(ratio) per move.
    """
    # One drop a little smaller and one a little larger than this radius.
    volume = 4 * pi / 3 * radius**3
    step = volume / 1000
    small = _radius_of(volume - step, radius)
    large = _radius_of(volume + step, 2 * radius)

    # The surface energy that the move costs, and the moles it moves.
    energy = tension * 4 * pi * (large**2 - small**2)
    moles = 2 * step / molar_volume
    return exp(energy / (moles * _R * temperature))


def _large_drop(tension, molar_volume, radius, temperature):
    """The radius is at least 9 nm, as for Kelvin's law, and the rest are above zero."""
    return (
        tension > 0 * tension
        and molar_volume > 0 * molar_volume
        and temperature > 0 * temperature
        and radius >= quantity("9 nm")
    )


@reduction(
    of=_move_molecules,
    when=_large_drop,
    tried=[
        # Water, with 18.05 cm^3 to a mole, at two radii, and a liquid of large
        # molecules.
        (
            quantity("72.74 mN/m"),
            quantity("18.05 cm^3/mol"),
            quantity("20 nm"),
            quantity("293.15 K"),
        ),
        (
            quantity("72.74 mN/m"),
            quantity("18.05 cm^3/mol"),
            quantity("100 nm"),
            quantity("293.15 K"),
        ),
        (
            quantity("22.657 mN/m"),
            quantity("295.9 cm^3/mol"),
            quantity("50 nm"),
            quantity("298.15 K"),
        ),
    ],
    within=exact("1/10000"),
)
def drop_vapour_ratio(tension, molar_volume, radius, temperature):
    """The vapour pressure over a drop, against a plain surface: exp(2 tension Vm / (r R T)).

    Small drops have more vapour over them, so they lose to large ones. Approximate: for a radius
    of at least 9 nm, the range of Kelvin's law. The raw drop is a smooth sphere and tells nothing
    about a drop of a few molecules. The gap to the raw drop is under 1e-8 for water at 9 nm,
    and 2e-6 at its worst, with an exponent of 27 (a large molar volume and a low temperature),
    and it shrinks with the square of the raw step. Both the formula and the raw drop rest on
    the same physics, that moving matter to a smaller drop costs surface energy; the raw one
    finds it from the areas of spheres, not from the formula's curvature.
    """
    return exp(2 * tension * molar_volume / (radius * _R * temperature))


@law(
    when=_large_enough,
    source="Thomson, Phil. Mag. 42, 448 (1871), doi:10.1080/14786447108640606",
)
def kelvin(ratio, tension, molar_volume, temperature, radius, other=None):
    """The vapour pressure over a curved liquid, against a plain one, is exp(Vm p / (R T)).

    The pressure p is the extra pressure of Laplace, tension times curvature. So it is higher over
    a drop and lower over a hollow meniscus. Approximate: the smallest radius must be at least 9 nm.
    Water was measured down to a meniscus of 9 nm, with only a small discrepancy from the equation
    once the adsorbed film on the walls was allowed for (Fisher, Gamble, and Middlehurst, Nature
    290, 575, 1981, abstract). No number from that paper is checked here.
    """
    # Hollow surfaces have a negative curvature, and so less vapour than a flat
    # one.
    curve = curvature(radius, other)
    return agrees(ratio, exp(molar_volume * tension * curve / (_R * temperature)))


# Water at 20 and 100 degrees Celsius, the experimental values with the uncertainties of
# Table 1 in the IAPWS Revised Release on the Surface Tension of Ordinary Water Substance,
# R1-76(2014), https://iapws.org/documents/release/Surf-H2O.download. Table 1 gives 72.74 +- 0.36
# and 58.92 +- 0.29 mN/m. They are taken as standard uncertainties, which is the safe reading.
# IAPWS R1-76(2014), Table 1
water_tension_20 = measured("72.74(36) mN/m", "iapws-r1-76-2014")
water_tension_100 = measured("58.92(29) mN/m", "iapws-r1-76-2014")

# 20 and 100 degrees Celsius, and the volume of a mole of water: its mass over
# its density.
_cold, _hot = quantity("293.15 K"), quantity("373.15 K")
_water_volume = mass(water) * quantity("1 g/mol") / _fluids.water_density


@theorem
def a_film_pulls_with_the_energy_it_gains():
    """Slide a bar of 10 cm by 1 cm along a soap film. The work is the energy of the new area."""
    length, distance, tension = quantity("10 cm"), quantity("1 cm"), water_tension_20

    # The film has two faces, so it pulls twice, and the bar opens new area on
    # both.
    force = 2 * tension * length
    new_area = 2 * length * distance
    return (
        film_pull(force, tension, length)
        and agrees(force * distance, surface_energy(tension, new_area))
        # Forgetting the second face gives half the force, which the law
        # refuses.
        and not film_pull(tension * length, tension, length)
        and not film_pull.applies(force, tension, -length)
        and not film_pull.applies(force, -tension, length)
    )


@theorem
def stretching_a_film_takes_in_heat():
    """The tension of water falls as it warms, so its surface has more entropy than the liquid.

    The tension is the free energy per area, and entropy per area is minus its slope with
    temperature. A film stretched slowly at a fixed temperature therefore takes in heat, the
    temperature times that entropy, besides the work done. The slope is the average between 20
    and 100 degrees, from the two measured tensions with their bounds, and not the slope at 20
    degrees, which is smaller: so this is the heat at 20 degrees if the slope were that average.
    It gives 0.051 J/m^2, with a bound of about 14%, against 0.073 J/m^2 of work. The test only
    asks for between half the work and the whole of it.
    """
    # How fast the tension falls with temperature, on average between 20 and 100
    # degrees.
    slope = (water_tension_100 - water_tension_20) / (_hot - _cold)
    entropy = -slope
    heat = _cold * entropy
    return (
        entropy > quantity("0 J m^-2 K^-1")
        and slope < quantity("0 J m^-2 K^-1")
        and heat > water_tension_20 / 2
        and not heat > water_tension_20
    )


@theorem
def a_raindrop_of_1_mm_presses_its_air_by_145_pascals():
    """The 145.5 Pa is 2 tension / radius worked out from the measured tension, so it is a check
    of the arithmetic and of Laplace's law with it, and not a measured pressure."""
    drop = quantity("1 mm")
    excess = drop_excess_pressure(water_tension_20, drop)

    # The formula holds for a drop of 2 nm, but not for one of half a nanometre.
    return (
        drop_excess_pressure.applies(water_tension_20, quantity("2 nm"))
        and not drop_excess_pressure.applies(water_tension_20, quantity("0.5 nm"))
        and laplace(excess, water_tension_20, drop, drop)
        and not laplace(excess / 2, water_tension_20, drop, drop)
        and agrees(excess, quantity("145.5 Pa"))
        and laplace(water_tension_20 / drop, water_tension_20, drop)  # a jet bends one way only
    )


@theorem
def a_bubble_has_two_faces_and_a_small_one_pushes_air_into_a_large_one():
    """A soap bubble has twice the pressure of a drop, and the smaller bubble
    presses harder.

    So if two bubbles are joined by a pipe, the small one empties into the large
    one.
    """
    small, large = quantity("1 cm"), quantity("2 cm")
    tension = water_tension_20

    # Each face adds 2 tension / radius, and a bubble has two.
    inside_small, inside_large = 4 * tension / small, 4 * tension / large
    return (
        inside_small > inside_large
        and laplace(inside_small, 2 * tension, small, small)
        and laplace(inside_large, 2 * tension, large, large)
    )


@theorem
def laplace_is_refused_for_a_drop_of_a_few_atoms():
    """Laplace's law is out of range for a drop of 0.5 nm, a few molecules
    across, but not 2 nm.
    """
    case = (quantity("1 Pa"), water_tension_20, quantity("0.5 nm"))
    return not laplace.applies(*case) and laplace.applies(
        quantity("1 Pa"), water_tension_20, quantity("2 nm")
    )


@theorem
def water_is_lifted_as_far_as_measured_in_a_thin_tube():
    """The tube has an inside diameter of 1.05 +- 0.05 mm (maker's data, confirmed by electron
    microscope), so a radius of 0.525 mm. It is entered as 0.525(9): a bound is three times the
    number in brackets, so it is 0.027 mm here, and the maker's +- 0.025 mm on the radius is
    inside it. Distilled water rose 28.7 +- 0.2 mm. A lab temperature is not stated, so the
    tension at 20 degrees is used, with its uncertainty. Source: Barozzi, J. Phys.: Conf. Ser.
    796, 012001 (2017), https://iris.unimore.it/retrieve/d94c2006-2832-47bc-a039-d6634ade9b18/Barozzi_2017_J._Phys.__Conf._Ser._796_012001.pdf,
    section on L-shaped capillaries. Here the angle is taken as 0, for clean glass. The paper itself
    quotes a mean contact angle of about 15 degrees "corresponding to" this rise, which it must have
    got from the rise, so it is not independent. An angle of 15 degrees would lower the prediction
    by 3.4%, which is inside the bounds below.
    """
    # The radius of the tube, and how far water rose in it, both from the paper.
    radius = measured("0.525(9) mm", "barozzi-2017")
    rise = measured("28.7(2) mm", "barozzi-2017")
    density = _fluids.water_density
    predicted = jurin_height(water_tension_20, density, radius, 0 * pi)

    # Twice or half the prediction would not fit the measured rise, so the test
    # has teeth.
    double = 2 * predicted
    return (
        jurin(rise, water_tension_20, density, radius, 0 * pi)
        and agrees(predicted, rise)
        and not agrees(double, rise)
        and not agrees(predicted / 2, rise)
    )


@theorem
def a_drop_and_a_tube_of_one_size_balance_each_other():
    """The pressure of Laplace for a drop is that of a column of the height of Jurin, in a tube of
    the same radius that is wetted. This ties the two to the hydrostatics of `fluids`.
    """
    radius, density = quantity("0.2 mm"), _fluids.water_density

    # The pressure under a column as high as the rise.
    height = jurin_height(water_tension_20, density, radius, 0 * pi)
    weight = _fluids.pressure_below(density, height)
    return agrees(weight, drop_excess_pressure(water_tension_20, radius))


@theorem
def water_has_a_capillary_length_of_about_2_7_mm():
    """The 2.73 mm is sqrt(tension / (density g)) from the measured tension, and the density in
    `fluids`. It comes from the formula, and the test only checks that it is near 2.7 mm."""
    size = capillary_length(water_tension_20, _fluids.water_density)
    return abs(size - quantity("2.73 mm")) < quantity("0.06 mm")


@theorem
def a_wide_tube_is_outside_jurins_law_and_a_thin_one_is_inside():
    """Jurin's law covers a tube of 0.2 mm, but not one of 2 cm, nor an angle of
    140 degrees.

    In a wide tube the surface is no longer part of a sphere, and gravity
    flattens it.
    """
    density = _fluids.water_density
    wide = (quantity("1 mm"), water_tension_20, density, quantity("2 cm"), 0 * pi)
    thin = (quantity("1 mm"), water_tension_20, density, quantity("0.2 mm"), 0 * pi)
    return (
        jurin.applies(*thin)
        and not jurin.applies(*wide)
        and jurin_height.applies(water_tension_20, density, quantity("0.2 mm"), pi / 6)
        and not jurin_height.applies(water_tension_20, density, quantity("0.2 mm"), 7 * pi / 9)
        and not jurin_height.applies(water_tension_20, density, quantity("2 cm"), 0 * pi)
    )


@theorem
def mercury_that_does_not_wet_glass_is_outside_the_law_and_does_not_raise():
    """Mercury on glass meets it at about 140 degrees, and is pushed down. The law is for angles
    up to 60 degrees, and says so by being out of range, where it used to raise an error."""
    # The surface tension and the density of mercury.
    tension, density = quantity("486 mN/m"), quantity("13534 kg/m^3")
    radius, rise = quantity("0.1 mm"), quantity("-1 cm")

    # 140 degrees, in radians.
    mercury = 7 * pi / 9
    return (
        not jurin.applies(rise, tension, density, radius, mercury)
        and not jurin_height.applies(tension, density, radius, mercury)
        and not jurin.applies(rise, tension, density, radius, -pi / 6)
        and jurin.applies(rise, tension, density, radius, pi / 6)
    )


@theorem
def the_thin_tube_formula_is_within_one_percent_at_the_edge_of_its_range():
    """A tube of 0.99 of two ninths of the capillary length, with the angle 0 and at 60 degrees,
    is 0.8% off the energy search. At a quarter, which was the old edge, it is 1.03% off."""
    # Water at 20 degrees, in a tube just inside the range, and in one at a
    # quarter.
    tension, density = quantity("72.74 mN/m"), quantity("998.2 kg/m^3")
    edge = capillary_length(tension, density) * exact("2/9") * exact("0.99")
    quarter = capillary_length(tension, density) * exact("0.2475")
    return (
        jurin_height.gap(tension, density, edge, 0 * pi) < exact("0.0085")
        and jurin_height.gap(tension, density, edge, pi / 3) < exact("0.0085")
        and jurin_height.gap(tension, density, quarter, 0 * pi) > exact("0.01")
        and not jurin_height.applies(tension, density, quarter, 0 * pi)
        and not jurin_height.applies(tension, density, 0 * edge, 0 * pi)
    )


@theorem
def a_jet_breaks_up_for_ripples_longer_than_its_girth():
    """A ripple longer than 2 pi r takes area away from a jet, and so grows; a
    shorter one adds it.

    This is why a thin stream from a tap breaks into drops (Plateau and
    Rayleigh).
    """
    radius = quantity("1 mm")

    # Two wavelengths, twice and half the girth of the jet, and the area each
    # ripple changes.
    longer, shorter = 4 * pi * radius, pi * radius
    slow, fast = (
        ripple_area_change(radius, longer, radius / 20),
        ripple_area_change(radius, shorter, radius / 20),
    )
    return (
        rayleigh_plateau(radius, longer, True)
        and rayleigh_plateau(radius, shorter, False)
        and not rayleigh_plateau(radius, shorter, True)
        and not rayleigh_plateau.applies(-radius, longer, True)
        and not rayleigh_plateau.applies(radius, -longer, True)
        and slow < quantity("0 m^2") < fast
        and not ripple_area_change.applies(radius, longer, radius / 2)
    )


@theorem
def a_ripple_near_the_neutral_wavelength_is_outside_the_formula():
    """For a ripple of r/12, the formula's gap to the raw area is 1.0 at 2 pi r, 4.7% at 6 r,
    and 7.7% at 0.8 r, so those wavelengths are out of range. Just inside the range the gap is
    under 1.3%, near the edges: 0.79 of 2 pi r, 1.21 of it, and the shortest wavelength for a slope
    of 1/4."""
    r = quantity("1 mm")
    amplitude = r / 20

    # A ripple with this wavelength and this height, both in radii.
    case = lambda wave, high: (r, wave * r, high * r)  # noqa: E731
    out = [case(2 * pi, exact("1/12")), case(6, exact("1/12")), case(exact("0.8"), exact("1/12"))]
    inside = [
        (r, 2 * pi * r * exact("0.79"), amplitude),
        (r, 2 * pi * r * exact("1.21"), amplitude),
        (r, exact("1.26") * r, amplitude),
    ]
    return (
        ripple_area_change.gap(*out[0]) > exact("0.9")
        and ripple_area_change.gap(*out[1]) > exact("0.04")
        and ripple_area_change.gap(*out[2]) > exact("0.05")
        and not any(ripple_area_change.applies(*c) for c in out)
        and not ripple_area_change.applies(*case(2 * pi * exact("0.81"), exact("1/20")))
        and not ripple_area_change.applies(*case(2 * pi * exact("1.19"), exact("1/20")))
        and not ripple_area_change.applies(*case(exact("1.2"), exact("1/20")))
        and not ripple_area_change.applies(r, quantity("-1 mm"), amplitude)
        and all(
            ripple_area_change.applies(*c) and ripple_area_change.gap(*c) < exact("0.013")
            for c in inside
        )
    )


@theorem
def a_water_drop_of_radius_10_nm_has_about_ten_percent_more_vapour():
    """Over a water drop 10 nm in radius, the vapour pressure is 9% to 13% above
    that over a pool.

    A larger drop has less, and below 9 nm the law is out of range.
    """
    ratio = drop_vapour_ratio(water_tension_20, _water_volume, quantity("10 nm"), _cold)
    return (
        kelvin(ratio, water_tension_20, _water_volume, _cold, quantity("10 nm"), quantity("10 nm"))
        and exact("1.09") < ratio < exact("1.13")
        and drop_vapour_ratio(water_tension_20, _water_volume, quantity("100 nm"), _cold) < ratio
        and not kelvin(
            1 + (ratio - 1) / 2,
            water_tension_20,
            _water_volume,
            _cold,
            quantity("10 nm"),
            quantity("10 nm"),
        )
        and not kelvin.applies(
            ratio, water_tension_20, _water_volume, _cold, quantity("3 nm"), quantity("3 nm")
        )
        and drop_vapour_ratio.applies(water_tension_20, _water_volume, quantity("9 nm"), _cold)
        and not drop_vapour_ratio.applies(water_tension_20, _water_volume, quantity("5 nm"), _cold)
    )


def spreading_coefficient(solid_vapour, solid_liquid, liquid_vapour):
    """What a liquid gains per area by covering a solid instead of leaving it dry.

    Above zero it spreads into a film and keeps no angle; below zero it stands as a drop.
    """
    return solid_vapour - solid_liquid - liquid_vapour


def work_of_adhesion(liquid_vapour, angle):
    """The energy per area it takes to part a wetted solid from its liquid (Young and Dupre).

    It is twice the liquid's tension where the liquid spreads, and nothing where it beads up
    completely, at half a turn.
    """
    _above_zero("tension", liquid_vapour)
    return liquid_vapour * (1 + cos(angle))


def contact_angle_shift(line_tension, liquid_vapour, radius):
    """How far the edge of a drop of this contact radius pulls the cosine of its angle down."""
    _above_zero("tension", liquid_vapour)
    _above_zero("radius", radius)
    return line_tension / (liquid_vapour * radius)


def _sits_at_an_angle(solid_vapour, solid_liquid, liquid_vapour, angle):
    """All three energies are above zero, the angle is no more than half a turn, and the liquid
    covers only part of the solid, so neither dry nor wetted solid beats the other by more than
    the liquid's own tension."""
    return (
        solid_vapour > 0 * solid_vapour
        and solid_liquid > 0 * solid_liquid
        and liquid_vapour > 0 * liquid_vapour
        and abs(solid_vapour - solid_liquid) <= liquid_vapour
        and 0 <= angle <= pi
    )


@law(
    when=_sits_at_an_angle,
    source="Young, Phil. Trans. R. Soc. 95, 65 (1805), doi:10.1098/rstl.1805.0005, as written in "
    "Tatyanenko and Apitsin, Phys. Rev. E 111, 035503 (2025), equation (1)",
)
def young(solid_vapour, solid_liquid, liquid_vapour, angle):
    """Three surface energies meet along the edge of a drop, and their balance fixes its angle.

    Pulled along the solid, the dry side pulls with `solid_vapour`, the wetted side with
    `solid_liquid`, and the liquid's own surface with `liquid_vapour cos(angle)`, so
    `solid_vapour = solid_liquid + liquid_vapour cos(angle)`. The cosine cannot pass one, so a
    liquid whose spreading coefficient is above zero keeps no angle at all: it spreads into a
    film, and the law is out of range there.

    Exact for a flat, smooth, rigid solid and a drop large enough for its edge to cost nothing;
    `a_drops_edge_pulls_its_angle_round` is what a small drop does instead. Only two of the three
    energies can be measured on their own, so for a solid this balance is read as what fixes
    `solid_vapour - solid_liquid` from a measured angle, and its content is the bound on the
    cosine and the work of adhesion that follows.
    """
    balance = solid_vapour - solid_liquid - liquid_vapour * cos(angle)
    return abs(balance) < liquid_vapour / 1000


def _a_drop_small_enough_to_feel_its_edge(line_tension, liquid_vapour, radius, angle, wide_angle):
    """The tension and the contact radius are above zero, both angles are no more than half a
    turn, and the edge leaves a cosine that an angle can still have."""
    if not (liquid_vapour > 0 * liquid_vapour and radius > 0 * radius):
        return False
    pulled = cos(wide_angle) - contact_angle_shift(line_tension, liquid_vapour, radius)
    return 0 <= angle <= pi and 0 <= wide_angle <= pi and -1 <= pulled <= 1


@law(
    when=_a_drop_small_enough_to_feel_its_edge,
    source="Tatyanenko and Apitsin, Phys. Rev. E 111, 035503 (2025), equations (2) and (3), the "
    "modified Young equation, doi:10.1103/PhysRevE.111.035503",
)
def a_drops_edge_pulls_its_angle_round(line_tension, liquid_vapour, radius, angle, wide_angle):
    """The edge of a small drop has a tension of its own, which turns its angle from a puddle's.

    Where the three surfaces meet is a line, and holding it costs `line_tension` per length. A
    drop of contact radius `radius` can shorten that line by pulling in, which leaves
    `cos(angle) = cos(wide_angle) - line_tension/(liquid_vapour radius)`, with `wide_angle` the
    angle the same liquid keeps on the same solid when the edge is straight.

    Approximate, and only to a part in a thousand here: it takes the two surface tensions and the
    line tension to be the same at every drop size, which is why what it returns is an apparent
    line tension rather than the line excess of the grand potential itself. Measured apparent
    values run from 1e-11 to 1e-10 J/m, so the turn is under a tenth of a degree for a drop a
    micrometre across and several degrees for one of tens of nanometres.
    """
    pulled = cos(wide_angle) - contact_angle_shift(line_tension, liquid_vapour, radius)
    return abs(cos(angle) - pulled) < exact("1/1000")


def marangoni_number(tension_change, depth, difference, viscosity, diffusivity):
    """How hard a temperature drop across a free surface drives flow along it.

    `tension_change` is how much the surface tension falls for each kelvin, `difference` the drop
    across a layer of this `depth`, and `viscosity` the dynamic one. Viscosity and the spreading
    of heat take the drive away, so the number is their ratio.
    """
    _above_zero("fall in tension with heat", tension_change)
    _above_zero("depth", depth)
    _above_zero("temperature difference", difference)
    _above_zero("viscosity", viscosity)
    _above_zero("spread of heat", diffusivity)
    return tension_change * difference * depth / (viscosity * diffusivity)


# Pearson's linear stability analysis of a layer with a surface that does not dent gives cells at
# a Marangoni number of 80, at a wavelength of about three depths (wavenumber 1.99).
critical_marangoni = exact(80)


def _a_layer_heated_from_below(
    tension_change, depth, difference, viscosity, diffusivity, overturns: bool
):
    """The fall in tension with heat, the depth, the drop across the layer, the viscosity and the
    spread of heat are all above zero, so the layer is heated from below, where the surface pulls
    the warm liquid aside and more warm liquid follows. Heated from above it is refused: the drop
    then runs the other way and the surface damps the flow instead of driving it."""
    return (
        tension_change > 0 * tension_change
        and depth > 0 * depth
        and difference > 0 * difference
        and viscosity > 0 * viscosity
        and diffusivity > 0 * diffusivity
    )


@law(
    when=_a_layer_heated_from_below,
    source="Pearson, On convection cells induced by surface tension, J. Fluid Mech. 4, 489 "
    "(1958), doi:10.1017/S0022112058000616, whose critical number and wavenumber are quoted by "
    "VanHook, Schatz, McCormick, Swift and Swinney, arXiv:patt-sol/9507001",
)
def a_free_surface_cells_up_above_eighty(
    tension_change, depth, difference, viscosity, diffusivity, overturns: bool
):
    """A thin layer heated from below breaks into cells once its Marangoni number passes 80.

    The surface is hottest where warm liquid reaches it, and a hot surface pulls weakest, so the
    surface slides away from the warm spot and drags more warm liquid up behind it. Viscosity and
    the spread of heat hold that back, and the Marangoni number weighs the two.

    Approximate: 80 is Pearson's number for a surface that does not dent, and the measured onset
    for a hexagonal pattern is 84, a twentieth above it. A layer deep enough for its own weight
    to matter overturns by buoyancy as well, which this number leaves out.
    """
    return overturns == (
        marangoni_number(tension_change, depth, difference, viscosity, diffusivity)
        > critical_marangoni
    )


# Water at 20 degrees, as `heat_flow` reads it from the same table: the volume of a kilogram, the
# heat it takes to warm one, how thick it is, and how well it carries heat. The last three give
# how fast heat spreads in it, and the first how fast motion does.
# Wikipedia, Water (data page), 20 C row
_water_litre = measured("1.0018(1)e-3 m^3/kg", "wikipedia-water-data")
_water_heat = measured("4183(1) J kg^-1 K^-1", "wikipedia-water-data")
_water_viscosity = measured("1001(1)e-6 Pa s", "wikipedia-water-data")
_water_conduction = measured("0.5984(1) W m^-1 K^-1", "wikipedia-water-data")
_water_spread = _water_conduction * _water_litre / _water_heat

# How much the tension of water falls with each kelvin, from the two measured tensions above,
# taken as a straight line across the 80 K between them.
water_tension_fall = (water_tension_20 - water_tension_100) / (_hot - _cold)

# The largest apparent line tension measured for a sessile drop on a smooth solid. Zhao, Luo,
# Bonaccurso, Auernhammer, Deng, Li and Chen (Phys. Rev. Lett. 123, 094501, 2019) find magnitudes
# of 1e-11 to 1e-10 J/m, with the sign changing at a critical angle.
_largest_line_tension = quantity("1e-10 J/m")


@theorem
def mercury_on_glass_costs_more_wetted_than_dry():
    """Mercury meets glass at about 140 degrees, where its tension is 486 mN/m.

    Young's balance then puts wetted glass 372 mN/m per area above dry glass, and it takes
    113 mN/m to pull the two apart again. Only the difference between the two solid energies
    enters, so the 500 mN/m for dry glass below is a stand-in that only has to leave both above
    zero. Half a turn, where a liquid touches at a point, costs nothing at all to part.
    """
    tension, angle = quantity("486 mN/m"), 7 * pi / 9
    dry = quantity("500 mN/m")
    adhesion = tension * cos(angle)
    wetted = dry - adhesion
    return (
        young(dry, wetted, tension, angle)
        and abs(adhesion + quantity("372 mN/m")) < quantity("1 mN/m")
        and abs(work_of_adhesion(tension, angle) - quantity("113 mN/m")) < quantity("1 mN/m")
        and work_of_adhesion(tension, pi) < tension / 1000
    )


@theorem
def water_climbs_as_far_up_glass_as_an_angle_allows():
    """Water rose 28.7(2) mm in a tube of 0.525(9) mm, and a wetting angle of zero lifts 28.3 mm.

    The measured rise agrees with that, once the width of the tube is allowed for, so the cosine
    of the angle is one as near as this can tell, and water spreads on clean glass instead of
    standing on it. Young's balance is then out of range: no angle holds a liquid whose spreading
    coefficient is above zero, while a solid that gains nine tenths of what the liquid's own
    surface costs is still inside it.
    """
    radius, rise = measured("0.525(9) mm", "barozzi-2017"), measured("28.7(2) mm", "barozzi-2017")
    spread = jurin_height(water_tension_20, _fluids.water_density, radius, 0 * pi)
    tension, dry = water_tension_20, quantity("500 mN/m")
    wetted = dry - tension * exact("11/10")
    return (
        agrees(rise, spread)
        and spreading_coefficient(dry, wetted, tension) > 0 * tension
        and not young.applies(dry, wetted, tension, 0 * pi)
        and young.applies(dry, dry - tension * exact("9/10"), tension, 0 * pi)
    )


@theorem
def the_edge_of_a_drop_tells_below_a_micrometre():
    """With the largest line tension measured, 1e-10 J/m, water's angle is untouched at 10 um.

    The cosine moves by 1.4e-4 there, under a part in a thousand, so a drop that size keeps a
    puddle's angle. At a micrometre it moves by 1.4e-3, under a tenth of a degree near a right
    angle, and at ten nanometres by 0.14, which is eight degrees. At a nanometre the edge asks for
    a cosine of -1.4, which no angle has, and the law is refused: such a drop cannot stand at any
    angle at all.
    """
    tension, wide = water_tension_20, pi / 2
    far = contact_angle_shift(_largest_line_tension, tension, quantity("10 um"))
    near = contact_angle_shift(_largest_line_tension, tension, quantity("1 um"))
    tiny = contact_angle_shift(_largest_line_tension, tension, quantity("10 nm"))
    edge = a_drops_edge_pulls_its_angle_round
    return (
        quantity("1.3e-4") < far < quantity("1.4e-4")
        and quantity("1.3e-3") < near < quantity("1.4e-3")
        and quantity("0.13") < tiny < quantity("0.14")
        and edge(_largest_line_tension, tension, quantity("10 um"), wide, wide)
        and edge.applies(_largest_line_tension, tension, quantity("10 um"), wide, wide)
        and not edge.applies(_largest_line_tension, tension, quantity("1 nm"), wide, wide)
    )


@theorem
def a_kelvin_across_a_millimetre_of_water_cells_it_up():
    """Water's tension falls by 0.173 mN/m for each kelvin, from 72.74(36) to 58.92(29) mN/m.

    Read as a straight line between two measurements 80 K apart, that fall is only pinned to
    between 0.14 and 0.21 mN/m per kelvin, which is what the test below asks for.

    A millimetre of it with a kelvin across it reaches a Marangoni number near 1200, fifteen times
    Pearson's 80, so the surface breaks into cells. The threshold sits near 70 um; how far the
    fall in tension is pinned down leaves a layer of 120 um certainly above it and one of 40 um
    certainly below.
    The measured onset of the hexagonal pattern, 84, sits a twentieth above Pearson's number.
    Heated from above the layer is refused: the surface then pulls the flow it would have driven.
    """
    fall, drop = water_tension_fall, quantity("1 K")
    thick, thin = quantity("1 mm"), quantity("120 um")
    cells = a_free_surface_cells_up_above_eighty
    number = marangoni_number(fall, thick, drop, _water_viscosity, _water_spread)
    return (
        quantity("0.14 mN m^-1 K^-1") < fall < quantity("0.21 mN m^-1 K^-1")
        and quantity("1000") < number < quantity("1400")
        and marangoni_number(fall, thin, drop, _water_viscosity, _water_spread) > critical_marangoni
        and marangoni_number(fall, thin / 3, drop, _water_viscosity, _water_spread)
        < critical_marangoni
        and abs(exact(84) - critical_marangoni) <= critical_marangoni / 20
        and cells(fall, thick, drop, _water_viscosity, _water_spread, True)
        and cells.applies(fall, thick, drop, _water_viscosity, _water_spread, True)
        and not cells.applies(fall, thick, -drop, _water_viscosity, _water_spread, False)
    )

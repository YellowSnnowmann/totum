"""Star oscillations: what the ringing of a Sun-like star says about its mass and size.

Turbulence near the surface of a star with an outer convective zone makes it ring in many sound
waves at once. Two numbers sum up the ringing: the large separation, the even spacing in frequency
between overtones, and the frequency at which the ringing is strongest. Scaled to the Sun's, the
first follows the root of the star's mean density, and the second its surface gravity
(Chaplin and Miglio 2013).

Hotter stars in the instability strip, the delta Scuti stars, swell and shrink as a whole. The
period of their slowest, fundamental radial mode times the root of their mean density, the
pulsation constant, is nearly the same for all of them (Fitch 1981), so the period fixes the
mean density.
"""

# Other programs of the library, which this one builds on.
_constants = use("constants")

# Where the measured numbers below come from.
use("sources")

# The Sun's two numbers, from nine years of SOHO/VIRGO data cut into 30-day pieces and measured
# as Kepler stars are (Huber et al. 2011).
solar_separation = measured("135.1(1) uHz", "huber-2011")
solar_peak = measured("3090(30) uHz", "huber-2011")
solar_temperature = _constants.solar_effective_temperature

# Stars with solar-like oscillations seen by CoRoT, Kepler, and from the ground lie between these
# effective temperatures (Chaplin and Miglio 2013, Figure 5).
_COOLEST, _HOTTEST = quantity("4000 K"), quantity("7000 K")

# How well the large separation follows the root of the density, from comparisons with the
# computed frequencies of models of Sun-like stars and red giants (Chaplin and Miglio 2013, §4.1).
_MODEL_ERROR = exact("0.03")


def _share(name, x):
    """Refuse a share of the Sun's that is not a number above zero."""
    plain = isinstance(x, int | type(exact(1))) and not isinstance(x, bool)
    if not (plain or (isinstance(x, Quantity) and x.dimension == pi.dimension)) or not x > 0:
        raise ChemError(f"{name} is a share of the Sun's above zero, not {x!r}")


def large_separation(mass, radius):
    """The spacing between overtones of a star of `mass` and `radius` in shares of the Sun's.

    Sound crosses a star in a time that goes as one over the root of its mean density, and the
    spacing is one over twice that time.
    """
    _share("mass", mass)
    _share("radius", radius)
    return solar_separation * sqrt(mass / radius**3)


def peak_frequency(mass, radius, temperature):
    """The frequency of the strongest ringing, for `mass` and `radius` in shares of the Sun's.

    It goes as the surface gravity over the root of the effective temperature, as the cutoff
    frequency of sound in the star's atmosphere does (Kjeldsen and Bedding 1995).
    """
    _share("mass", mass)
    _share("radius", radius)
    return solar_peak * mass / radius**2 / sqrt(temperature / solar_temperature)


def _a_star_with_solar_like_oscillations(separation, mass, radius, temperature):
    """The mass and the radius are above zero, and the effective temperature is from 4000 to
    7000 K, where solar-like oscillations have been seen."""
    return mass > 0 and radius > 0 and _COOLEST <= temperature <= _HOTTEST


@law(
    when=_a_star_with_solar_like_oscillations,
    source=(
        "Chaplin and Miglio, Asteroseismology of Solar-Type and Red-Giant Stars, Annu. Rev. "
        "Astron. Astrophys. 51, 353 (2013), eq. 7, doi:10.1146/annurev-astro-082812-140938"
    ),
)
def separation_follows_the_density(separation, mass, radius, temperature):
    """The large separation of a star agrees with the Sun's times the root of its mean density
    in the Sun's, `large_separation`, to 3%.

    Approximate: Sun-like stars and red giants match the computed frequencies of their models to
    2 to 3%, and red giants that burn helium in their cores differ from those that do not by a few
    percent more. The temperature does not enter the scaling, only the range.
    """
    expected = large_separation(mass, radius)
    spread = Quantity.bounded(exact(0), (0,) * 7, exact(1))  # From -1 to 1.
    return agrees(separation, expected * (1 + _MODEL_ERROR * spread))


# Alpha Centauri A, the brighter star of the nearest pair, whose mass is known from its orbit and
# its radius from its angular size, independently of its oscillations.
# Mass from the orbit with HARPS velocities (Kervella et al. 2016), radius from PIONIER
# interferometry and the parallax, and effective temperature from both (Kervella et al. 2017).
_alpha_cen_a_mass = measured("1.1055(39)", "kervella-2017")
_alpha_cen_a_radius = measured("1.2234(53)", "kervella-2017")
_alpha_cen_a_temperature = measured("5795(19) K", "kervella-2017")
# The large separation from 28 modes measured in its radial velocity with CORALIE
# (Bouchy and Carrier 2002, §3.5).
_alpha_cen_a_separation = measured("105.5(1) uHz", "bouchy-carrier-2002")


@theorem
def alpha_centauri_a_rings_as_its_density_says():
    """Its mass and radius give a separation of 105.0 +- 5.8 uHz, and Bouchy and Carrier measured
    105.5 +- 0.3. The bound comes mostly from the radius, which enters cubed.

    A separation of 120 uHz would not agree.
    """
    star = (_alpha_cen_a_mass, _alpha_cen_a_radius, _alpha_cen_a_temperature)
    return separation_follows_the_density(
        _alpha_cen_a_separation, *star
    ) and not separation_follows_the_density(quantity("120 uHz"), *star)


@theorem
def alpha_centauri_a_rings_most_where_its_modes_were_found():
    """Its strongest ringing comes out at 2.28 mHz, inside the 1.8 to 2.9 mHz where Bouchy and
    Carrier found its 28 modes. That band is wide, so this is a loose check."""
    peak = peak_frequency(_alpha_cen_a_mass, _alpha_cen_a_radius, _alpha_cen_a_temperature)
    return quantity("1.8 mHz") < peak < quantity("2.9 mHz")


@theorem
def the_scaling_refuses_stars_too_hot_or_too_cold_to_ring():
    """A star at 3500 K or 7500 K is outside the range; one at 5795 K is inside."""
    star = (_alpha_cen_a_separation, _alpha_cen_a_mass, _alpha_cen_a_radius)
    inside = separation_follows_the_density.applies(*star, quantity("5795 K"))
    cold = separation_follows_the_density.applies(*star, quantity("3500 K"))
    hot = separation_follows_the_density.applies(*star, quantity("7500 K"))
    return inside and not (cold or hot)


# The pulsation constant of the fundamental radial mode in the 14 models of delta Scuti stars of
# 1.5, 2.0 and 2.5 solar masses that Fitch followed across the instability strip ranges from
# 0.03274 to 0.03324 days (Fitch 1981, Table 2A).
_LEAST_CONSTANT, _MOST_CONSTANT = quantity("0.03274 day"), quantity("0.03324 day")

# The masses of Fitch's lightest and heaviest models.
_LIGHTEST, _HEAVIEST = exact("1.5"), exact("2.5")


def pulsation_constant(period, mass, radius):
    """The period of a mode times the root of the mean density in the Sun's, for `mass` and
    `radius` in shares of the Sun's: Q = P sqrt(rho/rho_sun)."""
    _share("mass", mass)
    _share("radius", radius)
    return period * sqrt(mass / radius**3)


def _a_delta_scuti_star(period, mass, radius):
    """The mass is 1.5 to 2.5 solar masses, the span of Fitch's models, and the period and the
    radius are above zero."""
    return period > quantity("0 day") and radius > 0 and _LIGHTEST <= mass <= _HEAVIEST


@law(
    when=_a_delta_scuti_star,
    source=(
        "Fitch, l = 0, 1, 2, and 3 pulsation constants for evolutionary models of delta Scuti "
        "stars, ApJ 249, 218 (1981), Table 2A, doi:10.1086/159279"
    ),
)
def fundamental_period_follows_the_density(period, mass, radius):
    """The period of the fundamental radial mode of a delta Scuti star times the root of its mean
    density in the Sun's, `pulsation_constant`, is 0.03274 to 0.03324 days.

    Approximate: that is the spread over Fitch's models, from the main sequence to the cool edge
    of the instability strip, whose central densities range from 388 to 540,000 times the mean.
    Overtones ring faster: the first has a constant of 0.02500 to 0.02558 days in the same
    models. A star of 1 or 5 solar masses lies outside the models, and the law says nothing about
    it.

    Squares are compared, so no root is taken. The radius of an eclipsing star is rarely known
    better than 1%, which leaves its density uncertain by some 17% at three standard errors; the
    measured square may carry errors up to a quarter of the constant's square.
    """
    low, high = _LEAST_CONSTANT**2, _MOST_CONSTANT**2
    spread = Quantity.bounded(exact(0), (0,) * 7, exact(1))  # From -1 to 1.
    band = (low + high) / 2 + (high - low) / 2 * spread
    measured_square = period**2 * mass / radius**3
    return agrees(measured_square, band, within=high / 4)


# AB Cassiopeiae, an Algol whose hotter star pulsates. Its mass is from the orbit (Hong et al.
# 2017) and its radius from the TESS light curve; its strongest frequency was shown to be the
# fundamental radial mode from its photometric amplitudes and phases, not from its period
# (Miszuda et al. 2022, Tables 1 and A1 and section 5).
_ab_cas_mass = measured("2.01(2)", "miszuda-2022")
_ab_cas_radius = measured("1.861(23)", "miszuda-2022")
_ab_cas_period = 1 / measured("17.156430(4) day^-1", "miszuda-2022")

# The models of AB Cassiopeiae put its fundamental frequency at 0.7732 to 0.7747 of its first
# overtone's (Miszuda et al. 2022, section 5).
_ab_cas_overtone_period = _ab_cas_period * exact("0.774")


@theorem
def ab_cassiopeiae_rings_in_its_fundamental_mode_as_its_density_says():
    """Its period of 0.0583 days and its mass and radius from the eclipses give a constant of
    0.0326 days, inside Fitch's range.

    Its first overtone, with a period 0.774 times as long, would give 0.0252 days and does not
    agree: that period is too short for its density to be the fundamental.
    """
    star = (_ab_cas_mass, _ab_cas_radius)
    return fundamental_period_follows_the_density(
        _ab_cas_period, *star
    ) and not fundamental_period_follows_the_density(_ab_cas_overtone_period, *star)


@theorem
def the_pulsation_constant_refuses_stars_outside_the_models():
    """AB Cassiopeiae at 2.01 solar masses is inside; the same period and radius for a star of 1
    or 5 solar masses are outside."""
    inside = fundamental_period_follows_the_density.applies(
        _ab_cas_period, _ab_cas_mass, _ab_cas_radius
    )
    light = fundamental_period_follows_the_density.applies(_ab_cas_period, 1, _ab_cas_radius)
    heavy = fundamental_period_follows_the_density.applies(_ab_cas_period, 5, _ab_cas_radius)
    return inside and not (light or heavy)

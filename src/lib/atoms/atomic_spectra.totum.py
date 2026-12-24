"""Two ways a Coulomb spectrum approximates the spectrum of a many-electron atom.

Moseley's K-alpha model subtracts one unit from nuclear charge to represent screening. Sodium's
Rydberg model instead shifts the principal number by a defect inferred from one measured level.
The fitted defect is for the sodium s series. Its remaining errors vary with the level.

A forbidden line comes from an upper level that decays so slowly that collisions can empty it
first. With two levels, the share in the upper one is set by collisions up, collisions down, and
decay. Above the critical density, decay rate over collision rate, collisions win and the levels
take their thermal shares; below it, almost every excitation ends in a photon.
"""

use("sources")
_hydrogen = use("hydrogen")
_constants = use("constants")
_counting = use("counting")
_isotopes = use("isotopes")

_z, _rydberg = unknown("Z"), unknown("R", "J")
_photon, _lower = unknown("photon", "J"), unknown("lower", "J")


def _screened_range(z, rydberg, photon):
    """The atomic number is at least two and the Rydberg energy is positive."""
    return z >= 2, rydberg > 0


@law(
    when=_screened_range,
    over=(_z, _rydberg, _photon),
    context=(_lower,),
    from_=[
        (_hydrogen.coulomb_level, (1, _z - 1, _rydberg, _lower)),
        (_hydrogen.coulomb_level, (2, _z - 1, _rydberg, _lower + _photon)),
    ],
    example=[
        _z == 3,
        _rydberg == quantity("4 eV"),
        _lower == quantity("-16 eV"),
        _photon == quantity("12 eV"),
    ],
    agreement=True,
)
def moseley_k_alpha(z, rydberg, photon):
    """The 2 to 1 photon energy is 3 R (Z - 1)² / 4 for a fixed unit of screening.

    This holds exactly in the screened Coulomb model. For atoms with integer Z,
    the model ignores relativistic splitting and the detailed screening by other
    electrons. The measured K-alpha 1 lines below exceed its predictions.
    """
    return 4 * photon, 3 * rydberg * (z - 1) ** 2


def k_alpha_energy(z):
    """Predict the K-alpha photon energy of an element in the fixed-nucleus screening model."""
    _counting.no_truth_values(z=z)
    if not isinstance(z, int) or z < 2:
        raise ChemError("give an integer atomic number of at least 2")
    rydberg = _hydrogen.rydberg_energy
    return _hydrogen.coulomb_energy(2, z - 1, rydberg) - _hydrogen.coulomb_energy(1, z - 1, rydberg)


_XRAY = "nist-xray-2003"
# https://physics.nist.gov/cgi-bin/XrayTrans/search.pl?element=All&trans=KL3&units=eV
_K_ALPHA_1 = (
    (26, measured("6404.0062(99) eV", _XRAY), "0.0040", "0.0043"),
    (29, measured("8047.8227(26) eV", _XRAY), "0.0058", "0.0061"),
    (42, measured("17479.372(10) eV", _XRAY), "0.0185", "0.0188"),
)


@theorem
def the_screened_gap_follows_the_moseley_law():
    """The screened Coulomb calculation gives the certified scaling and excludes Z=1."""
    scale = _hydrogen.rydberg_energy
    return (
        moseley_k_alpha(26, scale, k_alpha_energy(26))
        and not moseley_k_alpha.applies(1, scale, 0 * scale)
        and _hydrogen.coulomb_level(2, 25, scale, _hydrogen.coulomb_energy(2, 25, scale))
        and not _hydrogen.coulomb_level.applies(0, 25, scale, 0 * scale)
    )


@theorem
def the_measured_k_alpha_lines_are_higher_than_the_screened_model():
    """The screened model underestimates Fe, Cu and Mo by 0.411%, 0.592% and 1.865%.

    NIST's direct KL3 column gives experimental K-alpha 1 energies for 2p₃/₂ to 1s₁/₂.
    The measurements were calibrated independently of the screened model.
    """
    return all(
        exact(low) < 1 - k_alpha_energy(z) / observed < exact(high)
        for z, observed, low, high in _K_ALPHA_1
    )


# Sansonetti, Wavelengths, Transition Probabilities, and Energy Levels for the
# Spectra of Sodium, J. Phys. Chem. Ref. Data 37, 1659 (2008), Table 2.
# https://www.nist.gov/system/files/documents/srd/jpcrd3720081763p.pdf
_NA_RISBERG = "risberg-1956"
_NA_CIOCCA = "ciocca-1992"
_sodium_limit = measured("41449.451(2) cm^-1", _NA_CIOCCA)
_sodium_8s = measured("38968.51(2) cm^-1", _NA_RISBERG)
# Divide the Na23 reduced-mass Coulomb ground binding by Z² and h c to get R_Na.
_sodium = _isotopes.isotope(Na, 23)
_sodium_rydberg = -_hydrogen.energy(1, _sodium) / (
    _sodium.protons**2 * _constants.planck * _constants.speed_of_light
)
# With equal quoted Risberg uncertainties, the lowest n in this range constrains
# the defect most strongly: the wavenumber changes faster with the defect there.
sodium_s_defect = 8 - sqrt(_sodium_rydberg / (_sodium_limit - _sodium_8s))


def _sodium_s_range(n, wavenumber):
    """Neutral sodium ns₁/₂ levels with integer n from 8 to 12 inclusive."""
    return isinstance(n, int) and not isinstance(n, bool) and 8 <= n <= 12


def sodium_s_wavenumber(n):
    """Predict excitation above the neutral sodium ground state, as a wavenumber."""
    if not _sodium_s_range(n, None):
        raise ChemError("give the sodium s series an integer n from 8 to 12")
    return _sodium_limit - _sodium_rydberg / (n - sodium_s_defect) ** 2


@law(when=_sodium_s_range, fitted_on=_NA_RISBERG + " (8s); " + _NA_CIOCCA + " (series limit)")
def sodium_quantum_defect(n, wavenumber):
    """The sodium s series follows an inverse square in n minus the fitted defect.

    The defect is about 1.34936 when fitted to 8s alone. This empirical law
    allows an error below 0.5 cm⁻¹ over the five stated levels. The real defect
    changes with energy, and the fixed defect gives visibly different residuals.
    """
    return abs(wavenumber - sodium_s_wavenumber(n)) < quantity("0.5 cm^-1")


_SODIUM_HELD_OUT = (
    (9, measured("39574.85(2) cm^-1", _NA_RISBERG)),
    (10, measured("39983.27(2) cm^-1", _NA_RISBERG)),
    (11, measured("40271.396(2) cm^-1", _NA_CIOCCA)),
    (12, measured("40482.236(2) cm^-1", _NA_CIOCCA)),
)


@theorem
def the_constant_defect_predicts_four_held_out_sodium_levels():
    """Central residuals (predicted minus observed) are -0.17, -0.20, -0.18, -0.15 cm⁻¹.

    The 9s and 10s levels come from Risberg's observed lines. Ciocca et al.
    measured 11s and 12s by Stark spectroscopy and used those levels with
    earlier optical data when estimating the series limit with an energy-dependent
    defect. The comparison shares that limit and so is only partly independent.
    None of the comparison levels was generated by this constant-defect formula.
    """
    return not sodium_quantum_defect.applies(13, _sodium_limit) and all(
        sodium_quantum_defect(n, observed) for n, observed in _SODIUM_HELD_OUT
    )


@theorem
def the_sodium_defect_agrees_with_an_independent_laser_spectrum():
    """Predictions for 9s and 12s are 0.27 and 0.29 cm⁻¹ below independent laser data.

    Baig et al. (1995), Table 2, calculate excitation wavenumbers from observed
    two-step laser lines. The table quotes an accuracy of 0.35 cm⁻¹, treated here
    conservatively as a standard uncertainty. These measurements postdate the
    ionization-limit fit and were not used to choose either input.
    """
    source = "baig-1995"
    return all(
        agrees(sodium_s_wavenumber(n), measured(observed, source), within=quantity("1.4 cm^-1"))
        for n, observed in ((9, "39574.95(35) cm^-1"), (12, "40482.37(35) cm^-1"))
    )


# Two levels, a slow decay, and collisions.


def critical_density(decay, down_rate):
    """The density of colliders at which collisions empty the upper level as fast as it decays:
    A / q_down (Osterbrock and Ferland 2006, section 3.5; Goldsmith et al. 2012, eq. 37)."""
    return decay / down_rate


def thermal_ratio(upper_weight, lower_weight, gap, temperature):
    """The ratio of upper to lower populations in thermal balance, g_u / g_l exp(-E / k T). By
    detailed balance it is also the ratio of the rates of collisions up and down."""
    return upper_weight / lower_weight * exp(-gap / (_constants.boltzmann * temperature))


def upper_to_lower(density, decay, down_rate, upper_weight, lower_weight, gap, temperature):
    """The ratio of the populations of two levels in steady state, n q_up / (A + n q_down), with
    q_up = q_down times the thermal ratio, for colliders of `density` and no light coming in."""
    crowd = density / critical_density(decay, down_rate)
    return thermal_ratio(upper_weight, lower_weight, gap, temperature) * crowd / (1 + crowd)


def _two_levels(ratio, density, decay, down_rate, upper_weight, lower_weight, gap, temperature):
    """The ratio and the density are not below zero, and the decay, the collision rate, the
    weights, the gap, and the temperature are above zero."""
    return (
        ratio >= 0
        and density >= quantity("0 m^-3")
        and decay > quantity("0 s^-1")
        and down_rate > quantity("0 m^3/s")
        and upper_weight > 0
        and lower_weight > 0
        and gap > quantity("0 J")
        and temperature > quantity("0 K")
    )


@law(
    when=_two_levels,
    source=(
        "Osterbrock and Ferland, Astrophysics of Gaseous Nebulae and Active Galactic Nuclei, 2nd "
        "ed. (2006), section 3.5; Goldsmith, Langer, Pineda and Velusamy, Astrophys. J. Suppl. "
        "203, 13 (2012), eqs. 11 and 37, doi:10.1088/0067-0049/203/1/13"
    ),
)
def two_levels_balance(
    ratio, density, decay, down_rate, upper_weight, lower_weight, gap, temperature
):
    """The ratio of the upper to the lower population of two levels agrees with
    `upper_to_lower`: collisions up balance collisions down and spontaneous decay.

    Approximate: it holds in steady state for an optically thin line with no light from outside
    to excite it, with collisions up and down related by detailed balance at one temperature, and
    with no other level fed or emptied. At the critical density the upper level holds half its
    thermal share.
    """
    return agrees(
        ratio,
        upper_to_lower(density, decay, down_rate, upper_weight, lower_weight, gap, temperature),
    )


# Ionized carbon's 158 micron line, from 2P3/2 (weight 4) to 2P1/2 (weight 2), as given by
# Goldsmith et al. 2012: its decay rate, its measured frequency (Cooksy et al. 1986), and the rate
# at which electrons de-excite it, 8.7e-8 (T / 2000 K)^-0.37 cm^3/s from 100 K to 20000 K (eq.
# 40). No uncertainties are printed: one unit of the last digit.
_carbon_decay = measured("2.3(1)e-6 s^-1", "goldsmith-2012")
_carbon_gap = _constants.planck * measured("1900.537(1) GHz", "goldsmith-2012")


def _carbon_electron_rate(temperature):
    """How fast electrons de-excite ionized carbon's upper level (Goldsmith et al. 2012, eq. 40)."""
    return quantity("8.7e-8 cm^3/s") * exp(exact("-0.37") * log(temperature / quantity("2000 K")))


@theorem
def ionized_carbon_turns_thermal_above_a_few_tens_of_electrons():
    """The critical density of ionized carbon's 158 micron line for electrons is 9 per cubic
    centimetre at 100 K and 44 at 8000 K, as in Table 2 of Goldsmith et al. (2012)."""
    cold, warm = (
        critical_density(_carbon_decay, _carbon_electron_rate(quantity(t)))
        for t in ("100 K", "8000 K")
    )
    # The table prints no uncertainty: one unit of the last digit. With two-digit inputs the
    # densities are known only to about 15%, so they are compared within the sum of the bounds of
    # the two sides, not more closely.
    table = (measured("9(1) cm^-3", "goldsmith-2012"), measured("44(1) cm^-3", "goldsmith-2012"))
    return agrees(cold, table[0], within=quantity("5 cm^-3")) and agrees(
        warm, table[1], within=quantity("9 cm^-3")
    )


@theorem
def at_the_critical_density_the_upper_level_holds_half_its_thermal_share():
    """At the critical density, the upper level of ionized carbon at 100 K holds half its thermal
    share; a thousand times denser it holds all but a thousandth of it, and a thousand times
    thinner its share grows with the density. Its numbers are taken as exact here, as the
    claim is about the balance, not about them."""
    temperature = quantity("100 K")
    decay, rate = quantity("2.3e-6 s^-1"), quantity("2.6e-7 cm^3/s")
    gap = _constants.planck * quantity("1900.537 GHz")
    critical = critical_density(decay, rate)
    line = (decay, rate, 4, 2, gap, temperature)
    full = thermal_ratio(4, 2, gap, temperature)
    thin = upper_to_lower(critical / 1000, *line)
    return (
        two_levels_balance(full / 2, critical, *line)
        and agrees(upper_to_lower(1000 * critical, *line), full * exact("1000/1001"))
        and agrees(thin / full, exact("1/1001"))
        and not two_levels_balance(full, critical, *line)
    )


@theorem
def a_line_with_no_decay_is_refused():
    """A level that does not decay has no critical density, and is outside the law."""
    temperature = quantity("100 K")
    rate = _carbon_electron_rate(temperature)
    law = two_levels_balance
    return not law.applies(
        0, quantity("1 cm^-3"), quantity("0 s^-1"), rate, 4, 2, _carbon_gap, temperature
    ) and law.applies(0, quantity("0 cm^-3"), _carbon_decay, rate, 4, 2, _carbon_gap, temperature)


_SEATON = (
    "Seaton, Rep. Prog. Phys. 46, 167 (1983); Bai et al., Phys. Rev. A 108, 022804 (2023),"
    " arXiv:2304.07974, eqs. 2 and 3"
)


def rydberg_level(limit, rydberg, n, defect):
    """Level n of a series with quantum defect delta, at limit - R / (n - delta)^2."""
    return limit - rydberg / (n - defect) ** 2


def defect_of(wavenumber, limit, rydberg, n):
    """The quantum defect that puts level n at this wavenumber: n - sqrt(R / (limit - level))."""
    return n - sqrt(rydberg / (limit - wavenumber))


def ritz_defect(n, constant, slope):
    """The Rydberg-Ritz defect delta0 + delta2 / (n - delta0)^2, which changes slowly with n."""
    return constant + slope / (n - constant) ** 2


def _a_level_above_the_core(wavenumber, limit, rydberg, n, defect):
    """The Rydberg energy is above zero and n is above the defect, so the level is bound outside
    the core."""
    return rydberg > 0 * rydberg and n - defect > 0


@law(when=_a_level_above_the_core, source=_SEATON)
def rydberg_series(wavenumber, limit, rydberg, n, defect):
    """The levels of one series of a one-electron atom lie at limit - R / (n - delta)^2.

    The outer electron sees a bare charge of one far from the core, and the core only shifts the
    phase of its wave, by pi delta. So the defect delta of a series is nearly the same for every n,
    and one measured level gives the whole series; it changes slowly, as in the Ritz form. With
    no defect the series is hydrogen's. A level with n at or below the defect would lie inside the
    core: sodium has no 1s level for its outer electron, as the inner shells fill it, and it is
    refused.
    """
    return agrees(wavenumber, rydberg_level(limit, rydberg, n, defect))


@theorem
def one_defect_gives_a_whole_series():
    """With no defect the series is hydrogen's levels. Sodium's s series is the general series with
    its defect, about 1.349 from 8s. The defect of the caesium nF5/2 levels changes by 1.9 10^-5
    from n = 45 to 50, under a thousandth of itself."""
    hydrogen = _isotopes.isotope(H, 1)
    rydberg = -_hydrogen.energy(1, hydrogen) / (_constants.planck * _constants.speed_of_light)
    level_3 = rydberg_level(0 * rydberg, rydberg, 3, 0)
    hydrogen_3 = _hydrogen.energy(3, hydrogen) / (_constants.planck * _constants.speed_of_light)
    sodium_9 = sodium_s_wavenumber(9)
    constant = measured("0.03341537(70)", "bai-2023")
    slope = measured("-0.2014(16)", "bai-2023")
    change = ritz_defect(50, constant, slope) - ritz_defect(45, constant, slope)
    return (
        agrees(level_3, hydrogen_3)
        and agrees(defect_of(_sodium_8s, _sodium_limit, _sodium_rydberg, 8), sodium_s_defect)
        and exact("1.349") < sodium_s_defect < exact("1.350")
        and rydberg_series(sodium_9, _sodium_limit, _sodium_rydberg, 9, sodium_s_defect)
        and not rydberg_series(_sodium_limit, _sodium_limit, _sodium_rydberg, 9, sodium_s_defect)
        and rydberg_series.applies(sodium_9, _sodium_limit, _sodium_rydberg, 9, sodium_s_defect)
        # Sodium's 1s would be inside its core: n = 1 is below the defect.
        and not rydberg_series.applies(sodium_9, _sodium_limit, _sodium_rydberg, 1, sodium_s_defect)
        and exact("1.8e-5") < change < exact("2e-5")
        and change < constant / 1000
    )


_KING = (
    "King, J. Opt. Soc. Am. 53, 638 (1963); Flambaum, Geddes and Viatkina, Phys. Rev. A 97,"
    " 032510 (2018), arXiv:1709.00600, eqs. 19-23; Solaro et al., Phys. Rev. Lett. 125, 123003"
    " (2020), arXiv:2005.00529, eqs. 1 and 4"
)


def mass_factor(heavy, light):
    """mu = 1 / m_light - 1 / m_heavy, the difference of the inverse nuclear masses of two
    isotopes, which the mass shift is proportional to."""
    return 1 / light - 1 / heavy


def isotope_shift(mass_term, field_term, factor, radius_change):
    """delta nu = K mu + F delta<r^2>: the recoil of the nucleus and the size of its charge."""
    return mass_term * factor + field_term * radius_change


def _two_isotopes_and_a_line_that_feels_the_nucleus(
    second, first, factor, first_mass, second_mass, first_field, second_field
):
    """The two isotopes differ, so mu is not zero, and the first line feels the size of the
    nucleus, so its field factor is not zero."""
    return factor != 0 * factor and first_field != 0 * first_field


@law(when=_two_isotopes_and_a_line_that_feels_the_nucleus, source=_KING)
def king_relation(second, first, factor, first_mass, second_mass, first_field, second_field):
    """The isotope shifts of two lines, over mu, lie on a straight line (King):
    delta nu_2 / mu = (F_2 / F_1) delta nu_1 / mu + K_2 - F_2 K_1 / F_1.

    Each shift is K mu + F delta<r^2>, and delta<r^2>, which is poorly known, drops out between
    the two lines. It holds to the leading order of the shift: a field shift that does not go as
    delta<r^2> alone, the polarizability of the nucleus, or a new force between electrons and
    neutrons bends the line. For one isotope against itself there is no shift, and for a line
    that does not feel the nucleus there is no delta<r^2> to remove; both are refused.
    """
    slope = second_field / first_field
    return agrees(second / factor, slope * first / factor + second_mass - slope * first_mass)


def king_nonlinearity(points):
    """How far the third point of a King plot is off the line through the first two, as a
    frequency (Flambaum, Geddes and Viatkina, eq. 23). Each point is (nu_1 / mu, nu_2 / mu, mu)."""
    (one_a, two_a, _), (one_b, two_b, _), (one_c, two_c, factor) = points
    slope = (two_b - two_a) / (one_b - one_a)
    return (two_c - (two_b + slope * (one_c - one_b))) * factor


_particles = use("particles")
_electron_daltons = _particles.electron.mass / _constants.dalton
# The 729 nm shifts are Knollmann's, from Table I of Solaro et al.; the fine structure
# splitting shifts are Solaro's.
_CALCIUM_SHIFTS = {
    42: ("2771.8724676(76) MHz", "-3.519896(24) MHz"),
    44: ("5340.8873946(78) MHz", "-6.792470(22) MHz"),
    48: ("9990.3818700(63) MHz", "-12.746610(27) MHz"),
}


def _calcium_nucleus(mass_number):
    """The mass of a calcium nucleus in daltons: the atom less its twenty electrons. Their binding,
    some 10^-6 of a dalton, is left out."""
    return _isotopes.isotope(Ca, mass_number).daltons - 20 * _electron_daltons


# A made-up pair of lines, K = (1, 2) and F = (3, 4), for mu = 1/100 and delta<r^2> = 5.
_KING_EXAMPLE = (
    isotope_shift(exact(2), exact(4), exact("1/100"), exact(5)),
    isotope_shift(exact(1), exact(3), exact("1/100"), exact(5)),
    exact("1/100"),
    exact(1),
    exact(2),
    exact(3),
    exact(4),
)


@theorem
def the_king_plot_of_calcium_ions_is_straight():
    """For every mass and field factor of two lines and every change of radius, the shifts obey
    King's relation. The 729 nm line and the fine structure splitting of Ca+, for the isotopes 42,
    44 and 48 against 40, lie on one line within their errors, a few hundred Hz; Solaro et al.
    found it straight to 1.3 standard errors. Unless the shifts are divided by mu, the third point
    is 31 kHz off the line."""
    k1, k2, f1, f2 = (unknown(name) for name in ("K1", "K2", "F1", "F2"))
    factor, radius = unknown("mu"), unknown("dr2")
    with given(f1 > 0, factor > 0):
        first, second = isotope_shift(k1, f1, factor, radius), isotope_shift(k2, f2, factor, radius)
        line = show(second / factor == f2 / f1 * first / factor + k2 - f2 / f1 * k1)
    light = _calcium_nucleus(40)
    points, raw = [], []
    for mass_number, (line_729, splitting) in _CALCIUM_SHIFTS.items():
        mu = mass_factor(_calcium_nucleus(mass_number), light)
        first = measured(line_729, "solaro-2020")
        second = measured(splitting, "solaro-2020")
        points.append((first / mu, second / mu, mu))
        raw.append((first, second, exact(1)))
    zero = quantity("0 MHz")
    return (
        line
        and agrees(king_nonlinearity(points), zero)
        and not agrees(king_nonlinearity(raw), zero)
        and king_relation(*_KING_EXAMPLE)
        and not king_relation(2 * _KING_EXAMPLE[0], *_KING_EXAMPLE[1:])
        and king_relation.applies(*_KING_EXAMPLE)
        # One isotope against itself has no shift to plot.
        and not king_relation.applies(exact(0), exact(0), exact(0), *_KING_EXAMPLE[3:])
    )

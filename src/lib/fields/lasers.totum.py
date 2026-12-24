"""Atoms and light in step: how atoms glow, and how light makes more light.

An atom in a high level can drop by itself, or be pushed down by a photon that already has the
right energy. The pushed atom adds a second photon, exactly in step with the first (Einstein).
If more atoms are high than low, light grows as it passes: a laser. Tables give the strength of a
line as an oscillator strength f; the rate of the glow fixes it.
"""

from math import factorial as _factorial

_calculus = use("calculus")
_constants = use("constants")
_alpha, _c = _constants.fine_structure, _constants.speed_of_light
_boltzmann, _hbar, _planck = (
    _constants.boltzmann,
    _constants.reduced_planck,
    _constants.planck,
)
_hydrogen = use("hydrogen")
_isotopes = use("isotopes")
_light = use("light")
_electron_mass = use("particles").electron.mass
_statistical = use("statistical_mechanics")


def glow_rate(wavelength, reach_squared):
    """How often an atom drops by itself to one lower state, giving out one photon.

    `reach_squared` is the squared average of the electron's position between the two states,
    added over x, y, and z. This comes from the golden rule, with the empty modes of light.
    """
    turning = 2 * pi * _c / wavelength

    # The rate grows as the cube of the frequency, so atoms give out blue light
    # far more readily than radio waves. The fine-structure constant, about
    # 1/137, sets how strongly light couples.
    return 4 * _alpha * turning**3 * reach_squared / (3 * _c**2)


def push_rate(glow, wavelength, light):
    """How often light pushes an atom down. `light` is its energy per volume and frequency.

    This is Einstein's B times the light, with B found from the glow rate.
    """
    return glow * wavelength**3 / (8 * pi * _planck) * light


def line_strength(rate, wavelength, lower, upper):
    """The absorption oscillator strength f of a line, from its Einstein A coefficient `rate`.

    f = (g_upper / g_lower) 2 pi eps0 m c^3 A / (omega^2 e^2), with omega = 2 pi c / wavelength and
    g the numbers of states in the lower and upper levels (Hilborn 1982, eq. 33). The f value is
    how tables of atomic lines give the strength of a line; this turns it into a rate.
    """
    if not (isinstance(lower, int) and isinstance(upper, int) and lower > 0 and upper > 0):
        raise ChemError(f"the numbers of states must be whole and positive: {lower}, {upper}")
    turning = 2 * pi * _c / wavelength
    charge = _constants.elementary_charge
    return (
        exact(upper)
        / lower
        * 2
        * pi
        * _constants.vacuum_permittivity
        * _electron_mass
        * _c**3
        * rate
        / (turning**2 * charge**2)
    )


def _a_line_in_empty_space(strength, rate, wavelength, lower, upper, index):
    """The atom is in empty space (refractive index 1), the rate and the wavelength are above zero,
    and the numbers of states are whole and positive."""
    return (
        index == 1
        and rate > 0 * rate
        and wavelength > 0 * wavelength
        and isinstance(lower, int)
        and isinstance(upper, int)
        and lower > 0
        and upper > 0
    )


@law(
    when=_a_line_in_empty_space,
    source="Hilborn, Am. J. Phys. 50, 982 (1982), eq. 33, arXiv:physics/0202029",
)
def a_line_absorbs_as_strongly_as_it_glows(strength, rate, wavelength, lower, upper, index):
    """The absorption oscillator strength of a line is fixed by its Einstein A coefficient,
    `line_strength`, for an atom in empty space.

    Hilborn takes the refractive index of the surroundings to be 1. Inside a glass or a crystal
    (index above 1) the light around the atom has other modes, the rate of spontaneous emission
    changes, and this conversion does not apply, so the law says nothing there.
    """
    return agrees(strength, line_strength(rate, wavelength, lower, upper))


def heat_light(wavelength, temperature):
    """The energy of light per volume and frequency, inside a hot closed box (Planck)."""
    frequency = _c / wavelength

    # The number of ways light can fill the box, per volume and frequency, times
    # the average energy that each way holds at this temperature.
    ways = 8 * pi * frequency**2 / _c**3
    return ways * _statistical.mode_energy(frequency, temperature)


def _atoms_in_a_hot_box(high, low, glow, wavelength, temperature):
    """The shares are from 0 to 1, and the glow rate, wavelength, and temperature are above zero."""
    return (
        0 <= high <= 1
        and 0 <= low <= 1
        and glow > 0 * glow
        and wavelength > 0 * wavelength
        and temperature > 0 * temperature
    )


@law(
    when=_atoms_in_a_hot_box,
    source=(
        "D. A. Steck, Quantum and Atom Optics (rev. 0.16.11), "
        "https://steck.us/teaching, section 3.3, eqs (3.3)-(3.5): steady state of the "
        "Einstein rate equations, with B12 = B21 for levels that are not degenerate"
    ),
)
def balance_with_heat(high, low, glow, wavelength, temperature):
    """In a hot box, as many atoms go up as come down, with both states counted alike.

    `high` and `low` are the shares of atoms in each. Light pushes up as readily as down.
    """
    # High atoms come down by themselves or are pushed; low atoms are pushed up
    # just as readily.
    pushed = push_rate(glow, wavelength, heat_light(wavelength, temperature))
    return agrees(high * (glow + pushed), low * pushed)


def gain(high, low, glow, wavelength, width):
    """How fast light grows on its way, for each length, at the middle of its line.

    `high` and `low` are atoms per volume, with equal numbers of states, and `width` is the
    spread of the line in frequency, which is taken to have the natural shape.
    """
    # The cross-section: how large a target each atom is for a passing photon,
    # at the middle of the line. High atoms add photons and low ones take them,
    # so only the difference counts.
    area = wavelength**2 / (8 * pi) * glow * 2 / (pi * width)
    return (high - low) * area


def _atoms_in_two_states(growth, high, low):
    """The numbers of atoms in the high state and in the low state are not below zero."""
    return high >= 0 * high and low >= 0 * low


@law(
    when=_atoms_in_two_states,
    source="OpenStax, University Physics Volume 3, §8.6, Lasers (population inversion)",
)
def lasers_need_an_upside_down_gas(growth, high, low):
    """Light grows only if more atoms are in the high state than in the low one."""
    return (growth > 0 * growth) == (high > low)


def least_gain(length, mirror_a, mirror_b):
    """The gain that makes up for what two mirrors let out on each round trip."""
    # After a round trip, light keeps the share that both mirrors return. Over
    # twice the length, an exponential gain must win back exactly that share.
    return -log(mirror_a * mirror_b) / (2 * length)


def natural_width(lifetime):
    """The spread in frequency of a line whose upper state lasts this long on average."""
    return 1 / (2 * pi * lifetime)


def heat_width(frequency, mass_, temperature):
    """The spread in frequency because atoms move towards us and away (Doppler), at half height."""
    return frequency / _c * sqrt(8 * log(2) * _boltzmann * temperature / mass_)


def _radial(power, rate):
    """The integral of r^power e^(-rate r) from 0 outwards, with lengths in Bohr radii."""
    return _factorial(power) / rate ** (power + 1)


# Between 2p and 1s of hydrogen, the average of z is a product of a radial and an angular part.
_one_to_two = _radial(4, exact("3/2")) / sqrt(6) / sqrt(3)

# Hydrogen-1, and its line from level 2 down to 1 (Lyman alpha, about 122 nm,
# in the ultraviolet). `_glow` is how often a 2p atom drops to 1s by itself.
_atom = _isotopes.isotope(H, 1)
_blue = _hydrogen.wavelength(2, 1, _atom)
_glow = glow_rate(_blue, (_one_to_two * _hydrogen.bohr_radius) ** 2)


@theorem
def hydrogen_2p_lasts_1_6_nanoseconds():
    """The rate is 6.2649e8 each second (NIST Atomic Spectra Database)."""
    return abs(_glow - quantity("6.265e8 s^-1")) < quantity("0.01e8 s^-1") and abs(
        1 / _glow - quantity("1.596 ns")
    ) < quantity("0.003 ns")


@theorem
def the_average_position_between_the_states_is_exact():
    """Its square is 2^15 / 3^10 of the squared Bohr radius."""
    return agrees(_one_to_two**2, exact(2**15) / 3**10)


@theorem
def pushed_light_explains_the_color_of_heat():
    """Einstein's argument of 1917: with Planck's light, atoms settle as Boltzmann says.

    Without light that pushes atoms down, the two would not agree.
    """
    wavelength, hot = quantity("600 nm"), quantity("5000 K")

    # Atoms at 5000 K, shared as Boltzmann says between two levels that are
    # 600 nm of light apart.
    ratio = _statistical.boltzmann_ratio(_light.photon_energy(wavelength), hot)
    high, low = ratio / (1 + ratio), 1 / (1 + ratio)
    return balance_with_heat(high, low, quantity("1e8 s^-1"), wavelength, hot) and not (
        # The same shares the wrong way round, with more atoms high than low,
        # do not balance.
        balance_with_heat(low, high, quantity("1e8 s^-1"), wavelength, hot)
    )


@theorem
def a_hot_box_needs_shares_and_light_that_exists():
    """A share above 1, no glow, a wavelength of nothing, and a temperature of zero are refused."""
    wavelength, hot, glow = quantity("600 nm"), quantity("5000 K"), quantity("1e8 s^-1")
    ratio = _statistical.boltzmann_ratio(_light.photon_energy(wavelength), hot)
    high, low = ratio / (1 + ratio), 1 / (1 + ratio)
    return balance_with_heat.applies(high, low, glow, wavelength, hot) and not any(
        balance_with_heat.applies(*case)
        for case in (
            (exact(2), low, glow, wavelength, hot),
            (high, exact("-1/2"), glow, wavelength, hot),
            (high, low, 0 * glow, wavelength, hot),
            (high, low, glow, 0 * wavelength, hot),
            (high, low, glow, wavelength, 0 * hot),
        )
    )


@theorem
def a_number_of_atoms_cannot_be_below_zero():
    """Fewer than no atoms is refused, and not read as an upside-down gas."""
    atoms, growth = quantity("1e15 cm^-3"), quantity("1 m^-1")
    return lasers_need_an_upside_down_gas.applies(growth, 2 * atoms, atoms) and not (
        lasers_need_an_upside_down_gas.applies(growth, atoms, -atoms)
    )


@theorem
def heat_alone_never_makes_a_laser():
    """At any temperature the lower level holds more atoms, so light fades."""
    # Even at 100,000 K, the upper level of a 633 nm line holds fewer atoms than
    # the lower one. Only the sign of the gain matters here, so the hydrogen
    # line stands in for its size.
    atoms = quantity("1e15 cm^-3")
    ratio = _statistical.boltzmann_ratio(
        _light.photon_energy(quantity("633 nm")), quantity("100000 K")
    )
    growth = gain(ratio * atoms, atoms, _glow, _blue, quantity("1 GHz"))
    return growth < 0 * growth and lasers_need_an_upside_down_gas(growth, ratio * atoms, atoms)


@theorem
def a_red_gas_laser_needs_only_a_little_gain():
    """Mirrors that return 100% and 99%, 30 cm apart, let out 1% per round trip."""
    # -ln(0.99) / 0.6 m: a gain of about 1.7% per metre is enough.
    needed = least_gain(quantity("30 cm"), exact(1), exact("0.99"))
    return quantity("0.016 m^-1") < needed < quantity("0.017 m^-1")


@theorem
def moving_atoms_smear_the_line_of_a_gas_laser():
    """Neon at 400 K spreads its 632.8 nm line over about 1.5 GHz."""
    # Neon-20 atoms, giving out red light of 632.8 nm, at 400 K.
    neon = _isotopes.isotope(Ne, 20).mass
    width = heat_width(_c / quantity("632.8 nm"), neon, quantity("400 K"))
    return quantity("1.4 GHz") < width < quantity("1.6 GHz")


@theorem
def short_lives_make_wide_lines():
    """The 2p level of hydrogen blurs its line by 100 MHz, a tenth of the shift Lamb found."""
    # A state that lasts 1.6 ns on average blurs its line by
    # 1 / (2 pi 1.6 ns), about 100 MHz.
    width = natural_width(1 / _glow)
    return quantity("99 MHz") < width < quantity("101 MHz")


@theorem
def microwaves_come_out_by_pushing_and_blue_light_by_itself():
    """In a box at room temperature, pushing wins by far at 1.4 GHz, and never at 600 nm."""
    room = quantity("300 K")

    def pushed_share(wavelength):
        """How many pushed drops come with each drop by itself, at 300 K."""
        light = heat_light(wavelength, room)
        return push_rate(quantity("1 s^-1"), wavelength, light) / quantity("1 s^-1")

    # 21 cm is the radio line of hydrogen, at 1.4 GHz; 600 nm is orange light.
    return pushed_share(quantity("21 cm")) > 4000 and pushed_share(quantity("600 nm")) < exact(
        "1e-30"
    )


@theorem
def growth_follows_from_a_steady_gain():
    """Light that grows by the same share in every length grows as an exponential."""
    rate = quantity("0.5 m^-1")
    at = quantity("2 m")

    # The slope of e^(g x) at 2 m is g times its value there: light grows in
    # proportion to how much there is.
    slope = _calculus.slope(lambda x: _calculus.exponential(rate * x), at)
    return agrees(slope, rate * exp(rate * at))


# NIST prints these with no uncertainty, so each stands for every number that rounds to it.
_rounding = Quantity.bounded(exact(0), (0,) * 7, exact(1))


def _printed(text, half_digit):
    """A value printed by the NIST Atomic Spectra Database (5.12), good to half its last digit."""
    return measured(text, "nist-asd-5.12") + half_digit * _rounding


# The hydrogen line 1s - 2p (3/2), with 2 and 4 states.
_nist_rate = _printed("6.2647(0)e8 s^-1", quantity("0.00005e8 s^-1"))
_nist_strength = _printed("0.27760(0)", exact("0.000005"))
_lyman = quantity("121.5668237310 nm")


@theorem
def hydrogens_tabulated_strength_follows_from_its_tabulated_rate():
    """NIST gives A = 6.2647e8 per second and f = 0.27760 for 1s - 2p (3/2). The rate gives
    0.2775992, which rounds to the printed strength."""
    return agrees(
        line_strength(_nist_rate, _lyman, 2, 4), _nist_strength
    ) and a_line_absorbs_as_strongly_as_it_glows(_nist_strength, _nist_rate, _lyman, 2, 4, 1)


@theorem
def the_calculated_glow_of_2p_gives_hydrogens_measured_strength():
    """The glow rate computed above for 2p (orbital states: 1 below, 3 above) gives the strength of
    the whole 1s - 2 line, which NIST lists as 0.41641, within the 0.16 percent to which the rate
    itself is claimed."""
    found = line_strength(_glow, _blue, 1, 3)
    return abs(found / _printed("0.41641(0)", exact("0.000005")) - 1) < exact("16/10000")


@theorem
def calcium_measured_strength_follows_from_its_lifetime():
    """Calcium's 422.7 nm line (4 1S - 4 1P, 1 and 3 states): the upper level lives 4.5 ns and
    decays almost only on this line, so A = 1/(4.5 ns), and the line strength comes out 1.79.
    The measured value Hilborn quotes is 1.71 +- 0.20 (Parkinson, Reeves and Tomkins 1976). The
    air wavelength is used; the vacuum one differs by 3 parts in 10^4."""
    found = line_strength(1 / quantity("4.5 ns"), quantity("422.7 nm"), 1, 3)
    return abs(found - measured("1.71(0)", "hilborn-1982")) < exact("0.20")


@theorem
def inside_a_glass_the_conversion_says_nothing():
    """In empty space the law applies to hydrogen's line; in a glass of index 3/2 it does not."""
    law = a_line_absorbs_as_strongly_as_it_glows
    line = (_nist_strength, _nist_rate, _lyman, 2, 4)
    return law.applies(*line, 1) and not law.applies(*line, exact("3/2"))

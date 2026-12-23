"""The oldest light: the glow that fills the sky, from the day that atoms formed.

Hydrogen turned from plasma to gas when the universe was 2,973 K, long after 13.6 eV would
suggest, and the light that was let go still reaches us as a perfect blackbody at 2.7255 K. This
program counts its photons, finds when atoms formed with the Saha balance (approximate: off by
about 18% in redshift, because the balance assumes equilibrium that the real gas did not keep, as
`first_atoms` shows),
and measures its spots: the sound that travelled before then, and the angle that it fills in the
sky. It also compares three measurements of the dipole, and what the sky says about flat space,
and finds the dip that hot gas in clusters of galaxies makes in the glow.
"""

from totum.numbers.units import middle

_constants = use("constants")
_c, _h, _k = _constants.speed_of_light, _constants.planck, _constants.boltzmann
_stat = use("statistical_mechanics")
_expansion = use("expansion")
_hydrogen = use("hydrogen")
_isotopes = use("isotopes")
_trends = use("periodic_trends")
_particles = use("particles")
_qed = use("quantum_electrodynamics")

# Where the measured numbers come from.
_sources = use("sources")
_PLANCK = _sources.planck_2018_vi
# Planck 2018 results VI (arXiv:1807.06209), table 2, TT,TE,EE+lowE+lensing
_DIPOLE = _sources.planck_2018_i

megaparsec = _expansion.megaparsec
temperature_today = _expansion.background_temperature

# By Planck: the redshift when the light was let go, how far sound had gone by
# then, and the angle that this fills in the sky.
last_scattering = _expansion.last_scattering
sound_horizon_measured = measured("144.43(26)", _PLANCK) * megaparsec
angle_measured = measured("1.04110(31)e-2", _PLANCK)

# Where WMAP saw the first peak, and how much the gas pulls it down.
first_peak_measured = measured("220.1(8)", "page-2003")
peak_shift = measured("0.265(6)", "page-2003")

# How curved space is, and when matter weighed as much as light.
curvature_measured = measured("0.0007(19)", "planck-2018-vi")
equality_measured = measured("3402(26)", "planck-2018-vi")

# The dipole, the warmth that our own motion adds ahead of us, seen three times.
dipole_planck = measured("3.36208(99) mK", _DIPOLE)
dipole_cobe = measured("3.358(24) mK", _DIPOLE)
dipole_wmap = measured("3.355(8) mK", _DIPOLE)

# Fixsen 1996 gives no error for the summaries below, so each has one unit in its last digit.
firas_rms = measured("50(1)e-6", "fixsen-1996")
firas_dipole_rms = measured("14(1)", "fixsen-1996")

# Planck's fitted parameters at their middle, without their errors. The sound horizon and the angle
# that Planck lists are computed from these same parameters by a Boltzmann code, so comparing with
# them checks our integral against that code, and is not a second measurement.
_hubble = quantity("67.36 km/s") / megaparsec  # table 2, H0 = 67.36
_matter, _helium = exact("0.3153"), _expansion.primordial_helium_fraction
_baryons = _expansion.baryon_density_parameter.value

# The weight of baryons is given for 100 km/s per Mpc. Then the glow today.
_h100 = quantity("100 km/s") / megaparsec
# The formulas below use the measured glow's middle value; the measurement and its bound remain in
# `expansion.background_temperature` and `temperature_today`.
_background = middle(_expansion.background_temperature)

# Neutrinos next to light: 7/8 as fermions, (4/11)^(4/3) as they are cooler, and
# 3.046 families in effect.
_neutrino_share = exact("7/8") * exp(exact("4/3") * log(exact("4/11"))) * exact("3.046")


def _zeta_three():
    """Apery's constant, from the series 5/2 sum (-1)^(n+1) / (n^3 C(2n,n)), to 1e-24."""
    total, choose = exact(0), exact(1)
    for n in range(1, 41):
        choose = choose * (2 * n) * (2 * n - 1) / (n * n)
        total += exact(5 if n % 2 else -5) / (2 * n**3 * choose)
    return total


# Apery's constant, zeta(3), and some units.
_zeta3 = _zeta_three()
_K, _PER_M3, _PER_S, _PER_M = (quantity(x) for x in ("1 K", "1 m^-3", "1 s^-1", "1 m^-1"))


def _need_positive(unit, **named):
    """Refuse a temperature, density, or wavenumber that is zero, negative, or in the wrong unit."""
    for name, value in named.items():
        if not value > 0 * unit:
            raise ChemError(f"the {name.replace('_', ' ')} must be above zero: it is {value}")


def _need_slices(slices):
    """Refuse a number of slices that is not a whole number from 1 up."""
    if not isinstance(slices, int) or isinstance(slices, bool) or slices < 1:
        raise ChemError(f"the number of slices must be a whole number from 1 up: it is {slices!r}")


def _need_redshift(redshift):
    """Refuse a redshift below zero."""
    if not redshift >= 0:
        raise ChemError(f"the redshift must not be below zero: it is {redshift}")


# The electron's mass, hydrogen-1, and what frees one electron from hydrogen and
# from helium.
_electron = _particles.electron.mass
_hydrogen_atom = _isotopes.isotope(H, 1)
_binding = -_hydrogen.energy(1, _hydrogen_atom)
_helium_binding = _trends.ionization_energy(He)


def photon_density_raw(temperature):
    """Add up the photons of every frequency, in 150 slices of equal width in the logarithm.

    Each slice holds 8 pi f^2 df / c^3 modes of light, and each mode holds the average number of
    quanta of `statistical_mechanics`. The slices run from 1/1000 to 40 times kT/h.
    """
    # Slices from 1/1000 to 40 times kT / h, equal in the logarithm.
    reach, slices = _k * temperature / _h, 150
    low, width = log(exact("1/1000")), log(40000) / slices

    # The middle frequency of each slice, and the modes of light in it.
    freqs = [reach * exp(low + (i + exact("1/2")) * width) for i in range(slices)]
    modes = [8 * pi * f**3 * width / _c**3 for f in freqs]

    # Each mode holds its mean energy, which is that many photons of h f.
    return sum(
        m * _stat.mode_energy(f, temperature) / (_h * f) for m, f in zip(modes, freqs, strict=True)
    )


def _warm(temperature):
    """The temperature is above zero."""
    return temperature > 0 * _K


@reduction(
    of=photon_density_raw,
    when=_warm,
    tried=[
        _background,
        quantity("3000 K"),
        quantity("0.1 K"),
        quantity("1e9 K"),
    ],
    within=exact("1e-6"),
)
def photon_density(temperature):
    """Blackbody light holds 2 zeta(3) / pi^2 photons in each (kT / hbar c) cubed.

    Approximate: the gap is 2.1e-7 at every temperature, because the slices are in kT / h, and
    with 2 and 4 times as many slices (300 and 600) it is 2.08e-7, so the steps do not matter.
    The slices stop at 40 kT / h and start at kT / (1000 h), which is what the gap is.
    """
    return 2 * _zeta3 / pi**2 * (_k * temperature / _constants.reduced_planck / _c) ** 3


def saha_factor(temperature, binding=_binding):
    """What a free electron and ion need, in number per volume, to meet and stay free."""
    _need_positive(_K, temperature=temperature)
    return _stat.parted(_electron, binding, temperature)


def ionised_share(temperature, atoms):
    """The share of hydrogen that is split into protons and electrons, by the Saha balance."""
    _need_positive(_PER_M3, atoms=atoms)
    factor = saha_factor(temperature) / atoms

    # The root of x^2 / (1 - x) = factor is (sqrt(f^2 + 4 f) - f) / 2, which loses all its digits
    # when f is large (a gas that is nearly all free), so it is written 2 / (1 + sqrt(1 + 4 / f)).
    return 2 / (1 + sqrt(1 + 4 / factor))


def _helium_keeps_its_electrons(share, temperature, atoms):
    """The share is between 0 and 1, the temperature and atoms are above zero, and helium is under
    a hundredth ionised, so hydrogen gives nearly all the electrons."""
    if not (0 < share < 1 and temperature > 0 * _K and atoms > 0 * _PER_M3):
        return False

    # How far helium is split, next to the free electrons.
    ratio = 4 * saha_factor(temperature, _helium_binding) / (share * atoms)
    return ratio * 100 < 1


@law(
    when=_helium_keeps_its_electrons,
    source=("Saha, Ionization in the solar chromosphere (1920), doi:10.1080/14786441008636148"),
)
def saha(share, temperature, atoms):
    """In balance, ions times electrons over atoms is a fixed number per volume (Saha).

    Approximate: the real gas fell out of balance, so atoms formed later than this says. It
    counts only hydrogen's electrons and takes both free and bound states as ground states.
    """
    return agrees(share**2 / (1 - share), saha_factor(temperature) / atoms)


def hydrogen_atoms(redshift):
    """Hydrogen nuclei in a cubic metre at this redshift: 75% of the baryon mass (Planck)."""
    if not redshift > -1:
        raise ChemError(f"the redshift must be above -1: it is {redshift}")

    # Hydrogen per cubic metre today: the baryons' weight, less helium, over the
    # mass of an atom. They crowd as the cube of 1 + redshift.
    today = (1 - _helium) * _baryons * _expansion.critical_density(_h100) / _hydrogen_atom.mass
    return today * (1 + redshift) ** 3


def half_ionised_temperature():
    """The temperature at which Saha says half the hydrogen is free, found by halving.

    It stops when the share is 1/2 to within the error of the measured constants.
    """
    # The answer lies between 3000 K and 5000 K.
    low, high = quantity("3000 K"), quantity("5000 K")
    for _ in range(40):
        middle = (low + high) / 2

        # The hydrogen in a cubic metre, when the glow had this heat.
        share = ionised_share(middle, hydrogen_atoms(middle / _background - 1))
        if agrees(share, exact("1/2")):
            return middle
        low, high = (low, middle) if share > exact("1/2") else (middle, high)
    return (low + high) / 2


def _rate_ratio(plus, matter, radiation, curvature):
    """How much faster space expanded when distances were 1 / plus of today's."""
    square = _expansion.expansion_squared(1 / plus, matter, radiation, curvature)
    if not square > 0:
        raise ChemError(
            f"with curvature {curvature} the expansion stops before this size, so no distance "
            f"is defined: lower the redshift or the curvature"
        )
    return sqrt(square)


def radiation_share(temperature=_background, hubble=_hubble):
    """The share of today's critical density that light and neutrinos hold: 9.2e-5."""
    _need_positive(_K, temperature=temperature)
    _need_positive(_PER_S, hubble=hubble)

    # The energy of light per volume, a T^4, as a mass, and neutrinos with it.
    light = 4 * _constants.stefan_boltzmann * temperature**4 / _c**3
    return light * (1 + _neutrino_share) / _expansion.critical_density(hubble)


def expansion_rate(redshift):
    """How fast space grew at this redshift, with the matter, light, and dark energy of Planck."""
    _need_redshift(redshift)
    return _hubble * _rate_ratio(1 + redshift, _matter, radiation_share(), 0)


def _slices(top, count):
    """Midpoints of equal slices of the logarithm of one plus the redshift."""
    width = top / count
    return [(i + exact("1/2")) * width for i in range(count)], width


def comoving_distance(redshift, curvature=0, slices=100):
    """The distance that a drawing on the sky fills, from here to this redshift.

    It adds `slices` steps of the expansion rate. With curvature, straight lines spread (open)
    or draw together (closed), by sinh or sin. Light and neutrinos count. A closed space is
    refused once the sine passes half a turn, where the distance would turn negative: that is
    the case for a curvature of -1 at redshift 1089.92. A share of dark energy below zero (a
    curvature above 0.68) still gives a positive distance, because the expansion rate keeps
    growing from today's value, and is not refused.
    """
    _need_redshift(redshift)
    _need_slices(slices)
    radiation = radiation_share()

    # Add up c dz / H in slices of the log of 1 + z.
    points, width = _slices(log(1 + redshift), slices)
    area = sum(exp(u) / _rate_ratio(exp(u), _matter, radiation, curvature) for u in points) * width
    reach = _c / _hubble
    if curvature == 0:
        return reach * area

    # Curved space: sin for closed and sinh for open, of the root of the
    # curvature times the distance.
    root = sqrt(abs(curvature))
    if curvature < 0 and not root * area < pi:
        raise ChemError(
            f"a space this closed wraps round before redshift {float(redshift):g}, and its "
            f"distance would turn negative: lower the redshift or the curvature {curvature}"
        )
    wave = sin(root * area) if curvature < 0 else (exp(root * area) - exp(-root * area)) / 2
    return reach * wave / root


def baryon_loading(size):
    """Three quarters of the ratio of baryon density to photon density at this scale factor."""
    light = 4 * _constants.stefan_boltzmann * _background**4 / _c**3
    return 3 * _baryons * _expansion.critical_density(_h100) * size / (4 * light)


def sound_horizon(redshift, slices=100):
    """The distance that sound travelled in light and baryons before this redshift.

    Sound moves at c / sqrt(3 (1 + R)), where R weighs the baryons against the light. The sum
    stops at redshift 10^7, and the rest, below 0.03 Mpc, is added as radiation alone.
    """
    _need_redshift(redshift)
    _need_slices(slices)
    if not redshift < 10**7:
        raise ChemError(
            f"the sum starts at redshift 10^7, so the redshift must be below it: {redshift}"
        )

    # The sum runs from this redshift up to 10^7.
    top = log(1 + 10**7)
    start = log(1 + redshift)
    radiation = radiation_share()

    # R: three quarters of the weight of baryons over that of light. It grows as
    # 1 / plus.
    weight = baryon_loading(1)
    points, width = _slices(top - start, slices)
    total = exact(0)
    for step in points:
        # The speed of sound, and how far it goes in this slice.
        plus = exp(start + step)
        speed = 1 / sqrt(3 * (1 + weight / plus))
        total += speed * plus / _rate_ratio(plus, _matter, radiation, 0)

    # Beyond 10^7, light alone, where sound goes at c / sqrt(3).
    tail = 1 / (sqrt(3) * sqrt(radiation) * (1 + 10**7))
    return _c / _hubble * (total * width + tail)


def _small_angle(angle, horizon, distance):
    """The angle, horizon, and distance are above zero, and the angle is under a tenth of a
    radian, where an angle and its sine agree."""
    return (
        angle > 0
        and horizon > 0 * quantity("1 m")
        and distance > 0 * quantity("1 m")
        and angle * 10 < 1
    )


@law(
    when=_small_angle,
    source=(
        "Hu and Dodelson (2002), doi:10.1146/annurev.astro.40.060401.093926, the angular "
        "diameter of the sound horizon"
    ),
)
def acoustic_angle(angle, horizon, distance):
    """A ruler of known size across the sky fills an angle of its size over its distance."""
    return agrees(angle, horizon / distance)


def _a_peak_and_a_pull(multipole, angle, shift):
    """The angle is above zero, and the shift is a share from 0 to 1, not counting 1."""
    return angle > 0 and shift >= 0 and shift < 1


@law(
    when=_a_peak_and_a_pull,
    fitted_on=(
        "the first peak of the WMAP temperature spectrum and its shift from pi over the "
        "angle (page-2003)"
    ),
)
def first_peak(multipole, angle, shift):
    """The first peak sits at pi over the angle, pulled lower by the share `shift`.

    Approximate: the pull comes from a fit of the gas falling into wells of dark matter, and
    the first peak is not at the full pi over the angle (301.8) but at about 0.735 of it.
    """
    return agrees(multipole, pi / angle * (1 - shift))


@law(
    always=(
        "It bounds the share of curvature of the whole universe, which has no scale to vary: "
        "it states what is observed on the largest scales."
    ),
    fitted_on="the curvature share of Planck 2018 results VI (planck-2018-vi), 0.0007(19)",
)
def flat_space(curvature):
    """Space is flat on the largest scales: its share of curvature is under a hundredth."""
    return abs(curvature) < exact("1/100")


def perfect_blackbody(deviation, peak):
    """A measured spectrum is a blackbody if it differs by under a hundredth of a percent.

    Approximate: the 100 parts per million is twice what FIRAS leaves (50), and is the size of
    what "perfect" means here, not a number that nature fixes.
    """
    if not peak > 0 * peak:
        raise ChemError(f"the peak must be above zero: it is {peak}")
    return abs(deviation) * 10000 < peak


def intensity(wavenumber, temperature):
    """The brightness of a blackbody, per area, frequency and angle (`statistical_mechanics`)."""
    _need_positive(_PER_M, wavenumber=wavenumber)
    _need_positive(_K, temperature=temperature)
    wavelength = 1 / wavenumber
    return _stat.blackbody(wavelength, temperature) / pi * wavelength**2 / _c


def saha_last_scattering(slices=200):
    """The redshift at which Saha's electrons make the glow's path to us one optical depth.

    It adds Thomson scattering of the free electrons from redshift 700 up, and stops at 1.
    """
    _need_slices(slices)

    # Light is stopped by free electrons from redshift 700 up to 1700.
    radiation, atoms_now = radiation_share(), hydrogen_atoms(0)
    start, width = log(701), (log(1701) - log(701)) / slices
    depth = exact(0)
    for i in range(slices):
        # How often the light is stopped in this slice, by Thomson scattering.
        plus = exp(start + (i + exact("1/2")) * width)
        share = ionised_share(_background * plus, atoms_now * plus**3)
        rate = atoms_now * plus**3 * share * _qed.thomson_area * _c / _hubble
        step = rate / _rate_ratio(plus, _matter, radiation, 0) * width

        # The depth reaches 1 within this slice, on a straight line inside it.
        if depth + step > 1:
            return exp(start + (i + (1 - depth) / step) * width) - 1
        depth += step
    raise ChemError("the light was not stopped below redshift 1700")


# The peak of the 2.728 K blackbody, at 5.35 per cm, to measure FIRAS against.
_PEAK = intensity(exact("5.35") / quantity("1 cm"), quantity("2.728 K"))
_JY = quantity("1e-23 J m^-2")  # a kilojansky per steradian, in SI


def _table(text):
    """Rows of numbers, split by semicolons."""
    return [tuple(exact(x) for x in row.split()) for row in text.split(";") if row.strip()]


def _weighted_rms(gaps):
    """The weighted rms of (gap, error) pairs, as in Fixsen: errors count as 1 / error^2."""
    return sqrt(sum((g / e) ** 2 for g, e in gaps) / sum(1 / e**2 for _, e in gaps))


# Fixsen 1996, table 4: wavenumber in 1/cm, what FIRAS saw minus a blackbody (and its Galaxy
# fit) in kJy/sr, and its 1 sigma error.
monopole_table = _table(
    "2.27 5 14; 2.72 9 19; 3.18 15 25; 3.63 4 23; 4.08 19 22; 4.54 -30 21; "
    "4.99 -30 18; 5.45 -10 18; 5.90 32 16; 6.35 4 14; 6.81 -2 13; 7.26 13 12; "
    "7.71 -22 11; 8.17 8 10; 8.62 8 11; 9.08 -21 12; 9.53 9 14; 9.98 12 16; "
    "10.44 11 18; 10.89 -29 22; 11.34 -46 22; 11.80 58 23; 12.25 6 23; "
    "12.71 -6 23; 13.16 6 22; 13.61 -17 21; 14.07 6 20; 14.52 26 19; 14.97 -12 19; "
    "15.43 -19 19; 15.88 8 21; 16.34 7 23; 16.79 14 26; 17.24 -33 28; 17.70 6 30; "
    "18.15 26 32; 18.61 -26 33; 19.06 -6 35; 19.51 8 41; 19.97 26 55; 20.42 57 88; "
    "20.87 -116 155; 21.33 -432 282"
)

# Fixsen 1996, table 3: wavenumber, the dipole's brightness in kJy/sr, and its error.
dipole_table = _table(
    "2.27 458 7; 2.72 605 9; 3.18 770 12; 3.63 956 11; 4.08 1106 11; 4.54 1218 10; "
    "4.99 1346 9; 5.45 1473 9; 5.90 1534 8; 6.35 1588 7; 6.81 1623 6; 7.26 1645 6; "
    "7.71 1619 5; 8.17 1576 5; 8.62 1541 5; 9.08 1490 6; 9.53 1423 7; 9.98 1331 8; "
    "10.44 1234 9; 10.89 1171 11; 11.34 1077 11; 11.80 996 11; 12.25 910 11; "
    "12.71 814 11; 13.16 780 11; 13.61 687 10; 14.07 595 10; 14.52 551 9; "
    "14.97 492 9; 15.43 435 10; 15.88 388 10; 16.34 326 11; 16.79 318 13; "
    "17.24 275 14; 17.70 230 15; 18.15 224 16; 18.61 172 16; 19.06 162 17; "
    "19.51 157 20; 19.97 113 27; 20.42 102 43; 20.87 161 76; 21.33 45 139"
)


@theorem
def space_holds_411_photons_in_each_cubic_centimetre():
    """Counted from the temperature of Fixsen (2009): 2.72548 +- 0.00057 K."""
    count = photon_density(temperature_today) * quantity("1 cm^3")
    return (
        409 < count < 412
        and photon_density.applies(quantity("3000 K"))
        and not photon_density.applies(-quantity("1 K"))
        and not photon_density.applies(0 * quantity("1 K"))
    )


@theorem
def the_zeta_series_gives_apery_s_constant():
    """The series of `_zeta_three` gives Apery's constant to 15 digits."""
    return abs(_zeta3 - exact("1.2020569031595942")) < exact("1e-15")


def _saha_edge(temperature):
    """Whether Saha's law covers the hydrogen of the glow's gas at this temperature."""
    atoms = hydrogen_atoms(temperature / _background - 1)
    return saha.applies(ionised_share(temperature, atoms), temperature, atoms)


@theorem
def hydrogen_is_half_free_at_3700_kelvin_by_the_saha_balance():
    """Saha puts half the hydrogen in atoms at 3734 K, which is 1370 times the temperature now.

    The half is found by solving the balance, so the balance holds there by construction. What is
    tested is where that is, and that the balance is refused in the wrong case and out of range.
    Helium stays under 1% ionised up to somewhere between 6000 K and 6500 K, where the range ends,
    and the law is refused for a share, temperature, or count of atoms that is zero or negative.
    """
    half = half_ionised_temperature()
    atoms = hydrogen_atoms(half / _background - 1)
    share = ionised_share(half, atoms)
    return (
        quantity("3700 K") < half < quantity("3780 K")
        and abs(share - exact("1/2")) < exact("1e-3")
        and not saha(exact("1/2"), quantity("3000 K"), hydrogen_atoms(1089))
        and not saha.applies(share, quantity("10000 K"), hydrogen_atoms(3667))
        and _saha_edge(quantity("6000 K"))
        and not _saha_edge(quantity("6500 K"))
        and not saha.applies(share, -half, atoms)
        and not saha.applies(-share, half, atoms)
        and not saha.applies(share, half, -atoms)
    )


@theorem
def atoms_form_when_light_is_one_fortieth_of_13_6_electronvolts():
    """At half free, B / kT is 42, set by the photons per atom and the mass of the electron.

    The balance gives B / kT = ln(2 ratio), where ratio is free states per atom. Each is a count:
    photons per hydrogen atom (2e9) times (m c^2 / kT)^(3/2), which is about 2e9 too.
    """
    half = half_ionised_temperature()
    heat = _k * half
    atoms = hydrogen_atoms(half / _background - 1)

    # Free states per photon, with nothing to pay to be free.
    states = saha_factor(half, quantity("0 J")) / photon_density(half)

    # B / kT from the counts alone, by the balance.
    by_photons = log(2 * photon_density(half) / atoms * states)
    return (
        40 < _binding / heat < 44
        and 40 < by_photons < 44
        and 21 < log(photon_density(half) / atoms) < 22
    )


@theorem
def saha_makes_atoms_too_early_by_about_a_fifth():
    """Saha's light is stopped at redshift 1291 (3522 K), but Planck's is 1089.92 (2973 K).

    Saha assumes that atoms form as fast as they split. Hydrogen could not keep up, and this
    program only measures the gap. `first_atoms` computes how fast atoms form, and closes it.
    The windows, 1250 to 1330 and a gap of 15% to 22%, were set around the program's own result
    (1291, 18.4%), to notice if the integral changes. They are not outside figures; the only
    outside number is Planck's 1089.92, which the result is far from.
    """
    z = saha_last_scattering()
    gap = abs(z / last_scattering - 1)
    return (
        1250 < z < 1330
        and exact("0.15") < gap < exact("0.22")
        and not agrees(z, last_scattering, within=exact("100"))
    )


@theorem
def light_let_go_when_distances_were_1090_times_smaller_has_cooled_to_2973_kelvin():
    """The redshift at last scattering is 1089.92; the temperature then was 2.7255 K times 1090.92.

    That is 2973 K, a calculation from two measured numbers and not a measurement of its own.
    """
    size = 1 / (1 + last_scattering)
    return agrees(_expansion.temperature_at(size), quantity("2973 K"))


@theorem
def the_glow_is_a_blackbody_to_50_parts_per_million():
    """COBE FIRAS: the spectrum minus a 2.728 K blackbody and the Galaxy, table 4.

    Fixsen quotes 50 ppm of the peak (about 400 MJy/sr). The table's own weighted rms, over the
    peak of the formula (385 MJy/sr), is 49.1 ppm, which agrees with the quoted 50 (+- 1, one unit
    of its last digit). The table is typed in as plain numbers, so the mark of a measurement
    comes from the quoted figure. The error on the 50 ppm, 1, is assumed: Fixsen gives none, so it
    is one unit of the last digit, and `agrees` rests on that. A glow 2% hotter misses by
    thousands of kJy/sr.
    """
    # The gaps of table 4 in SI units, and their weighted rms.
    gaps = [(r * _JY, e * _JY) for _, r, e in monopole_table]
    rms = _weighted_rms(gaps)

    # A glow 2% hotter, at the peak.
    hot = intensity(exact("5.35") / quantity("1 cm"), quantity("2.78 K")) - _PEAK
    return (
        agrees(rms / _PEAK, firas_rms)
        and perfect_blackbody(firas_rms * _PEAK, _PEAK)
        and not perfect_blackbody(abs(hot), _PEAK)
        and not agrees(10 * rms / _PEAK, firas_rms)
    )


@theorem
def the_dipole_spectrum_is_the_blackbody_shifted_in_temperature():
    """COBE FIRAS, table 3: the dipole's brightness is that of a blackbody 3.372 mK warmer.

    Fixsen quotes 14 kJy/sr for the weighted rms, and gives no error: the +- 1 (one unit of the
    last digit) is assumed, and `agrees` rests on it, with a further allowance of 4 kJy/sr. From the
    table's measurement and error columns, with the amplitude 3.372 mK that Fixsen fits, it
    is 15.3. Below 4.5 cm^-1 the Galaxy adds light that this shape lacks. Twice the amplitude
    is wrong by hundreds.
    """
    here = quantity("2.728 K")

    def gaps(amplitude):
        """What table 3 leaves once a dipole of this size is taken away."""
        out = []
        for n, brightness, error in dipole_table:
            wave = n / quantity("1 cm")

            # Warmer by `amplitude` ahead and cooler behind: half the
            # difference.
            shift = (intensity(wave, here + amplitude) - intensity(wave, here - amplitude)) / 2
            out.append((brightness * _JY - shift, error * _JY))
        return out

    # The amplitude that Fixsen fits, and twice it.
    near, far = _weighted_rms(gaps(quantity("3.372 mK"))), _weighted_rms(gaps(quantity("6.744 mK")))

    # Three times the last digit is 3 kJy/sr, over a tenth of 14, so `within` says it is accepted.
    return agrees(near, firas_dipole_rms * _JY, within=4 * _JY) and not agrees(
        far, firas_dipole_rms * _JY, within=4 * _JY
    )


@theorem
def three_experiments_measure_the_same_dipole_of_3_36_millikelvin():
    """Planck, COBE, and WMAP find the same dipole, within their errors."""
    return agrees(dipole_planck, dipole_cobe) and agrees(dipole_planck, dipole_wmap)


@theorem
def light_and_neutrinos_make_matter_equal_light_at_redshift_3400():
    """Radiation from the 2.7255 K glow: Planck gives 3402 +- 26 for the match.

    Here it is 3419, 0.5% above Planck's. Planck counts the 0.06 eV neutrino in the matter.
    """
    # Matter thins as 1 / size^3 and light as 1 / size^4. They are equal at this
    # redshift.
    equal = _matter / radiation_share() - 1
    return agrees(equal, equality_measured)


@theorem
def sound_travelled_144_megaparsecs_before_the_light_was_let_go():
    """Planck's 144.43 +- 0.26 Mpc; here it is 144.25 with 100 slices, 144.27 with 400.

    That is 0.12% below the middle value, and inside the bound of three standard errors. Planck's
    figure is computed from the same parameters, so this checks our integral.
    """
    return agrees(sound_horizon(middle(last_scattering)), sound_horizon_measured)


@theorem
def sound_horizon_over_distance_is_the_angle_of_1_04_hundredths_of_a_radian():
    """Planck: 100 theta = 1.04110 +- 0.00031. Here 1.0402, 0.09% below (2.9 standard errors).

    The gap is the 0.12% of the sound horizon, less 0.03% of the distance. Planck's angle comes
    from the same parameters, so this checks our integral, and the gap is its size.
    """
    z = middle(last_scattering)
    distance = comoving_distance(z)
    angle = sound_horizon(z) / distance
    return (
        agrees(angle, angle_measured)
        and acoustic_angle(angle_measured, sound_horizon_measured, distance)
        and not acoustic_angle(2 * angle_measured, sound_horizon_measured, distance)
        and not acoustic_angle.applies(exact("1/2"), sound_horizon_measured, distance)
        and not acoustic_angle.applies(-angle_measured, sound_horizon_measured, distance)
        and not acoustic_angle.applies(angle_measured, sound_horizon_measured, -distance)
    )


@theorem
def doubling_the_slices_changes_the_distances_by_less_than_a_hundredth_of_a_percent():
    """Twice the slices move the distance to the oldest light by under 1e-4."""
    z = middle(last_scattering)
    return abs(comoving_distance(z, slices=200) / comoving_distance(z) - 1) < exact("1e-4")


@theorem
def the_pull_of_the_first_peak_is_a_share_below_one():
    """A shift of 1 or more, below 0, and an angle of nothing are refused, not found wrong."""
    case = first_peak_measured, angle_measured
    return first_peak.applies(*case, peak_shift) and not any(
        first_peak.applies(multipole, angle, shift)
        for multipole, angle, shift in (
            (*case, exact(1)),
            (*case, exact("-1/2")),
            (first_peak_measured, 0 * angle_measured, peak_shift),
        )
    )


@theorem
def the_first_peak_is_at_220_and_not_at_302():
    """Pi over the angle is 301.8, but the first peak is pulled down to 0.735 of it.

    With the measured shift the formula gives 221.8, 0.8% above WMAP's 220.1. Without it, the
    answer is 37% too high: the angle alone would put the peak at 302. Page et al. use the shift
    as l_peak = l_A (1 - phi_1), with phi_1 = 0.265 +- 0.006 from Doran and Lilley's fits for WMAP's
    parameters; it is applied that way here, to Planck's angle. The shift is itself a fit, tuned to
    models of where the peaks fall, so this agreement is not independent: what it shows is that the
    angle and the shift together land on the peak, and that the angle alone does not.
    """
    # Pi over the angle, without the shift.
    naive = pi / angle_measured
    return (
        first_peak(first_peak_measured, angle_measured, peak_shift)
        and not first_peak(first_peak_measured, angle_measured, exact(0))
        and abs(naive / first_peak_measured - 1) > exact("0.35")
    )


@theorem
def the_spots_hold_the_sky_flat_to_a_hundredth():
    """Planck with BAO: 0.0007 +- 0.0019, so its bounds (3 errors, up to 0.0064) are under 0.01.

    That is what `flat_space` asks, and all that is tested: 0.0019 is the error of the
    measurement, not a limit that the theorem holds it to. The CMB alone gave -0.044, which
    lensing took away.
    """
    return (
        flat_space(curvature_measured)
        and abs(curvature_measured).most < exact("1/100")
        and not flat_space(exact("-0.044"))
    )


@theorem
def a_closed_universe_would_make_the_spots_6_percent_larger():
    """Close space to -0.044 with the rest fixed, and distance shrinks by 6%: the angle grows.

    Only the angle is held against: other changes to the matter and expansion would undo it,
    which is why the CMB alone cannot fix the curvature.
    """
    z = middle(last_scattering)

    # Flat space, closed to -0.044, and closed a little, to -0.01.
    flat, closed = comoving_distance(z), comoving_distance(z, exact("-0.044"))
    slight = comoving_distance(z, exact("-0.01"))
    return (
        exact("0.92") * flat < closed < exact("0.95") * flat
        and slight < exact("0.99") * flat  # 1.5% off, where the angle is known to 0.03%
        and not flat_space(exact("-0.044"))
    )


# Hot electrons in a cluster of galaxies scatter the glow passing through them up in frequency,
# taking light from the low frequencies and adding it at the high: the thermal
# Sunyaev-Zeldovich effect. Up to this electron temperature the series in kT_e/m_e c^2, to second
# order, is expected to be very accurate (Challinor and Lasenby 1998, abstract and section 5).
_HOTTEST_FOR_THE_SERIES = quantity("10 keV")


def _electron_share(electron_energy):
    """kT_e/m_e c^2, the share of its energy that a photon gains in one scattering."""
    if not electron_energy > 0 * _HOTTEST_FOR_THE_SERIES:
        raise ChemError(f"the electrons' energy must be above zero: it is {electron_energy}")
    return electron_energy / (_electron * _c**2)


def compton_y(electron_energy, optical_depth):
    """The Compton y of gas at one temperature: its optical depth to Thomson scattering times
    kT_e/m_e c^2 (Carlstrom, Holder and Reese 2002, eq. 1)."""
    if not optical_depth > 0:
        raise ChemError(f"the optical depth must be above zero: it is {optical_depth}")
    return optical_depth * _electron_share(electron_energy)


def sz_shape(x):
    """How the glow's temperature shifts per unit y at x = h nu/k T, for electrons far below
    m_e c^2: x (e^x + 1)/(e^x - 1) - 4 (Carlstrom, Holder and Reese 2002, eq. 2; Chluba and Sunyaev
    2012, eq. 33). It tends to -2 at low frequency and crosses zero near x = 3.83."""
    if not x > 0:
        raise ChemError(f"x = h nu/k T must be above zero: it is {x}")
    return x * (exp(x) + 1) / (exp(x) - 1) - 4


def rayleigh_jeans_shift(y, electron_energy):
    """The share by which the glow's temperature drops at low frequency behind gas of Compton
    `y` whose electrons have energy kT_e: -2y (1 - 17/10 theta + 123/40 theta^2), theta =
    kT_e/m_e c^2 (Challinor and Lasenby 1998, eq. 5-2). For cool electrons it is -2y."""
    theta = _electron_share(electron_energy)
    return -2 * y * (1 - exact("17/10") * theta + exact("123/40") * theta**2)


def _hot_gas_in_a_cluster(shift, y, electron_energy):
    """The Compton y is above zero, and the electrons are above zero and at most 10 keV, where
    the series to second order is very accurate."""
    return y > 0 and 0 * electron_energy < electron_energy <= _HOTTEST_FOR_THE_SERIES


@law(
    when=_hot_gas_in_a_cluster,
    source=(
        "Challinor and Lasenby, Relativistic corrections to the Sunyaev-Zel'dovich effect, "
        "ApJ 499, 1 (1998), eq. 5-2, arXiv:astro-ph/9711161"
    ),
)
def hot_gas_dims_the_low_frequencies(shift, y, electron_energy):
    """Behind gas of Compton `y`, the glow at low frequency, in the Rayleigh-Jeans region, is
    cooler by the share `rayleigh_jeans_shift`: -2y, made a little smaller by the electrons' speed.

    Approximate: the series stops at the second order in kT_e/m_e c^2. Challinor and Lasenby
    found the third order negligible at 10 keV over the whole spectrum. A cluster as hot as
    1E 0657-56, about 17 keV (Carlstrom, Holder and Reese 2002), lies outside, and the law says
    nothing about it.
    """
    return agrees(shift, rayleigh_jeans_shift(y, electron_energy))


@theorem
def the_thermal_effect_vanishes_near_218_gigahertz():
    """With the glow at 2.7255 K, the shift is negative at 217 GHz and positive at 219 GHz: the
    null that Carlstrom, Holder and Reese put at about 218 GHz, where the dip turns to a rise.

    At x = 1/1000 the shape is within a millionth of -2, the Rayleigh-Jeans dip of -2y."""

    def at(gigahertz):
        frequency = gigahertz * quantity("1e9 s^-1")
        return sz_shape(_h * frequency / (_k * _background))

    return at(217) < 0 < at(219) and abs(sz_shape(exact("1/1000")) + 2) < exact("1e-6")


@theorem
def an_8_kev_cluster_lowers_the_hubble_constant_by_5_percent():
    """Challinor and Lasenby: at 8 keV the relativistic correction lowers the Hubble constant
    from the dip and the X-rays by about 5 percent.

    The distance found from them goes as y squared, so the Hubble constant goes as the square
    of the series' factor, 0.974 at 8 keV: 0.949, 5.1% lower.
    """
    factor = rayleigh_jeans_shift(1, quantity("8 keV")) / -2
    return exact("0.94") < factor**2 < exact("0.96")


@theorem
def the_series_refuses_a_cluster_as_hot_as_1e_0657():
    """A cluster at 10 keV is inside the range; 1E 0657-56 at 17 keV is not."""
    y = exact("1e-4")
    inside = hot_gas_dims_the_low_frequencies.applies(-2 * y, y, quantity("10 keV"))
    hot = hot_gas_dims_the_low_frequencies.applies(-2 * y, y, quantity("17 keV"))
    return inside and not hot

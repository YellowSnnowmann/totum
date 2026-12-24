"""Nonlinear optics: light bright enough to change the index of what it passes through.

In a transparent material the index rises with the light's intensity I, n = n0 + n2 I (the
optical Kerr effect), as the next order after the linear susceptibility. Over a length L this adds
a phase 2 pi n2 I L / wavelength, the B-integral. A beam is brighter at its centre, so the material
becomes a lens that focuses it. Above a critical power this self-focusing beats diffraction and the
beam collapses, until something else, such as the electrons it frees, stops it. The critical power
does not depend on the beam's width.

The order below the Kerr effect mixes waves. Two photons of a red wave make one of twice the
frequency, but the harmonic made at one place adds in step with that made further on only if
both waves travel at one speed: otherwise the light goes back and forth over a coherence length,
unless the crystal's sign is flipped every coherence length (quasi-phase matching). However the
waves trade energy, they trade photons in step, the Manley-Rowe relations. In a driven cavity the
Kerr effect makes the light it holds a cubic of the drive, with three answers, so two stable
ones, once the detuning is above sqrt(3) (Lugiato and Lefever).
"""

# Where the measured numbers below come from.
use("sources")

# The power of the Townes beam, the one shape that neither spreads nor collapses, in units of
# wavelength^2 / (4 pi n0 n2). No beam with less power can collapse (Fibich and Gaeta 2000).
# Computed, not measured: it is the integral of the square of a solution of an equation.
TOWNES = exact("1.86225")

# A Gaussian beam needs a little more, 3.79 wavelength^2 / (8 pi n0 n2), 1.8% above the Townes
# beam (Fibich, as used by Agiotis and Meunier 2021, eq. 1). Marburger's older fit gives 3.77.
GAUSSIAN = exact("3.79") / 2


def kerr_index(linear, nonlinear, intensity):
    """The index of a material lit with `intensity`: n0 + n2 I."""
    return linear + nonlinear * intensity


def nonlinear_phase(wavelength, nonlinear, intensity, length):
    """The phase the Kerr effect adds over `length`, the B-integral: 2 pi n2 I L / wavelength."""
    return 2 * pi * nonlinear * intensity * length / wavelength


def critical_power(wavelength, linear, nonlinear, quality=1):
    """The power above which a Gaussian beam collapses, 3.79 wavelength^2 / (8 pi n0 n2), times
    the square of its beam quality M^2, which is M^4, for a beam less clean than a Gaussian
    (Porras et al., as used by Agiotis and Meunier 2021, eq. 2)."""
    return GAUSSIAN * wavelength**2 / (4 * pi * linear * nonlinear) * quality**2


def townes_power(wavelength, linear, nonlinear):
    """The least power that any beam needs to collapse: 1.86225 wavelength^2 / (4 pi n0 n2)."""
    return TOWNES * wavelength**2 / (4 * pi * linear * nonlinear)


def _a_beam_that_can_focus(power, wavelength, linear, nonlinear):
    """The power, the wavelength, and the two indices are above zero, so that light focuses
    itself."""
    return (
        power > quantity("0 W")
        and wavelength > quantity("0 m")
        and linear > 0
        and nonlinear > quantity("0 m^2/W")
    )


@law(
    when=_a_beam_that_can_focus,
    source=(
        "Fibich and Gaeta, Critical power for self-focusing in bulk media and in hollow "
        "waveguides, Opt. Lett. 25, 335 (2000), doi:10.1364/OL.25.000335"
    ),
)
def no_beam_collapses_below_the_townes_power(power, wavelength, linear, nonlinear):
    """The power at which a beam starts to collapse is at least the Townes power,
    `townes_power`, whatever the beam's shape and width.

    Approximate: it is exact for the paraxial wave equation with a Kerr index alone, for a beam
    whose spread in time does not matter. The power in it is the peak power of a pulse; a
    material that breaks down before the beam collapses can stop it sooner.
    """
    return (power - townes_power(wavelength, linear, nonlinear)).most >= 0


# Water lit with 55 fs pulses at 800 nm, focused into a cell (Agiotis and Meunier 2021): the beam
# turns into white light and its width changes at about 6.7 MW. The beam's quality M^2 was 1.4,
# and the index of water 1.33. The paper prints no uncertainty for these: one unit of the last
# digit.
_water_threshold = measured("6.7(1) MW", "agiotis-2021")
_water_index = measured("1.33(1)", "agiotis-2021")
_red = quantity("800 nm")

# The Kerr index of water near 800 nm from two other experiments, as gathered in Table 1 of the
# same paper: by beam deflection, 2.5e-20 m^2/W within 20%, and by spectral interferometry at
# 815 nm, 1.9e-20 m^2/W within 10%. The paper's own value, 2.1, it worked out from the threshold
# above, so it is not used to test it. The percentages are taken as standard uncertainties.
_water_deflection = measured("2.5(5)e-20 m^2/W", "agiotis-2021")
_water_interferometry = measured("1.9(2)e-20 m^2/W", "agiotis-2021")


@theorem
def water_collapses_above_its_townes_power():
    """Water's beam collapsed at 6.7 MW, above its Townes power of 2.9 MW from the Kerr index by
    beam deflection and 3.7 MW from spectral interferometry. A collapse at 1 MW would break the
    law."""
    law = no_beam_collapses_below_the_townes_power
    beam = (_red, _water_index)
    measured_indices = (_water_deflection, _water_interferometry)
    return all(law(_water_threshold, *beam, n2) for n2 in measured_indices) and not law(
        quantity("1 MW"), *beam, _water_interferometry
    )


@theorem
def a_gaussian_threshold_lies_between_what_the_two_indices_give():
    """For this beam, of quality 1.4, the Gaussian critical power is 5.7 MW from the centre of
    the beam-deflection index and 7.5 MW from that of spectral interferometry: the 6.7 MW seen
    lies between. With their full errors the two indices allow anything from about 2 to 20 MW,
    so this is a report of the centres, not a law."""
    beam, quality = (_red, exact("1.33")), exact("1.4")
    low = critical_power(*beam, quantity("2.5e-20 m^2/W"), quality)
    high = critical_power(*beam, quantity("1.9e-20 m^2/W"), quality)
    return quantity("5.6 MW") < low < quantity(
        "5.8 MW"
    ) < _water_threshold and _water_threshold < quantity("7.4 MW") < high < quantity("7.6 MW")


@theorem
def a_gaussian_needs_a_little_more_than_the_townes_beam():
    """A clean Gaussian beam needs 1.8% more power than the Townes beam, the least that any
    beam can collapse with."""
    share = critical_power(_red, 1, quantity("1e-20 m^2/W")) / townes_power(
        _red, 1, quantity("1e-20 m^2/W")
    )
    return exact("1.017") < share < exact("1.019")


@theorem
def a_tenth_of_a_millimetre_of_bright_water_adds_a_kerr_phase():
    """Water lit with 1e12 W/cm^2 over 0.1 mm at 800 nm: n2 = 2e-20 m^2/W raises its index by
    2e-4 and adds pi / 20, about 0.16 radians, of phase."""
    n2, intensity = quantity("2e-20 m^2/W"), quantity("1e12 W/cm^2")
    raised = kerr_index(exact("1.33"), n2, intensity) - exact("1.33")
    phase = nonlinear_phase(_red, n2, intensity, quantity("0.1 mm"))
    return raised == exact("2e-4") and agrees(phase, pi / 20)


@theorem
def a_material_that_defocuses_is_refused():
    """A material whose index falls with intensity does not focus a beam, and is outside the
    law."""
    law = no_beam_collapses_below_the_townes_power
    beam = (_red, _water_index)
    return not law.applies(_water_threshold, *beam, quantity("-1e-20 m^2/W")) and law.applies(
        _water_threshold, *beam, _water_interferometry
    )


_MIXING = (
    "Paschotta, RP Photonics Encyclopedia, articles Coherence length (nonlinear optics) and"
    " Quasi-phase matching, doi:10.61835/kj9; Armstrong, Bloembergen, Ducuing and Pershan,"
    " Phys. Rev. 127, 1918 (1962), doi:10.1103/PhysRev.127.1918"
)


def harmonic_mismatch(wavelength, fundamental, harmonic):
    """Delta k = k(2 omega) - 2 k(omega) = 4 pi (n(2 omega) - n(omega)) / wavelength, for a
    fundamental of vacuum `wavelength` and indices at the two frequencies."""
    return 4 * pi * (harmonic - fundamental) / wavelength


def coherence_length(mismatch):
    """L_c = pi / abs(Delta k): the length over which the harmonic falls a half turn behind."""
    return pi / abs(mismatch)


def poling_period(mismatch):
    """The period 2 pi / abs(Delta k) = 2 L_c of a crystal whose sign is flipped every coherence
    length, the first order of quasi-phase matching."""
    return 2 * pi / abs(mismatch)


def _two_speeds(length, wavelength, fundamental, harmonic):
    """The wavelength is above zero and the two indices are different.

    With equal indices the waves are phase matched, the harmonic grows as the square of the
    length without limit, and there is no coherence length."""
    return wavelength > 0 * wavelength and fundamental != harmonic


@law(when=_two_speeds, source=_MIXING)
def second_harmonic_coherence(length, wavelength, fundamental, harmonic):
    """The harmonic made in a crystal of different indices at the two frequencies builds up over
    L_c = wavelength / (4 abs(n(2 omega) - n(omega))) and then gives its power back.

    Approximate: weak conversion, plane waves, no walk-off."""
    return agrees(length, coherence_length(harmonic_mismatch(wavelength, fundamental, harmonic)))


@theorem
def the_harmonic_goes_back_and_forth_over_two_coherence_lengths():
    """The harmonic field made over a length L adds up the contributions exp(i Delta k z): its
    power goes as abs(integral)^2 = 2 (1 - cos(Delta k L)) / Delta k^2. It is 4 / Delta k^2 at
    L_c, the most, and zero at 2 L_c; as Delta k goes to zero it is L^2 and keeps growing: at
    Delta k L = 1e-5, to a part in 10^9."""
    k = unknown("dk", "m^-1", above=0)
    z = unknown("z", "m")
    swing = (1 - cos(k * z)) / k**2 * 2
    grows = show(partial(swing, z) == 2 * sin(k * z) / k)
    tiny, far = quantity("1e-6 um^-1"), quantity("10 um")
    matched = abs(2 * (1 - cos(tiny * far)) / (tiny * far) ** 2 - 1) < exact("1e-9")
    mismatch = quantity("0.5 um^-1")
    at = coherence_length(mismatch)

    def power(distance):
        return 2 * (1 - cos(mismatch * distance)) / mismatch**2

    return (
        grows
        and matched
        and agrees(power(at), 4 / mismatch**2)
        and abs(power(2 * at)) < quantity("1e-6 um^2")
        and power(at / 2) < power(at)
        and power(3 * at / 2) < power(at)
    )


@theorem
def flipping_the_crystal_every_coherence_length_keeps_four_in_ten_of_the_gain():
    """Each coherence length adds integral of exp(i Delta k z) over a half turn, 2 / Delta k,
    against L_c = pi / Delta k when matched: flipping the sign every L_c keeps the field growing
    at 2 / pi of the matched rate, so a power (2 / pi)^2 = 0.405 of it, the factor RP Photonics
    gives for first-order quasi-phase matching."""
    calculus = use("calculus")
    half_turn = calculus.integral(lambda x: calculus.sine(x), exact(0), pi)
    ratio = half_turn / pi
    return (
        agrees(half_turn, exact(2))
        and agrees(ratio**2, (2 / pi) ** 2)
        and (exact("0.405") < (2 / pi) ** 2 < exact("0.406"))
    )


@theorem
def fused_silica_falls_out_of_step_with_its_harmonic_in_twelve_micrometres():
    """Malitson's fit gives fused silica 1.4533 at 800 nm and 1.4701 at 400 nm, so its second
    harmonic falls a half turn behind in 11.9 um, and a poling period of 23.8 um would match
    it: worked out from the index fit, so it checks the arithmetic. Equal indices are refused."""
    optics = use("optics")
    red = quantity("800 nm")
    n_red, n_blue = optics.fused_silica_index(red), optics.fused_silica_index(red / 2)
    mismatch = harmonic_mismatch(red, n_red, n_blue)
    law = second_harmonic_coherence
    length = coherence_length(mismatch)
    return (
        exact("1.4533") < n_red < exact("1.4534")
        and exact("1.4701") < n_blue < exact("1.4702")
        and quantity("11.8 um") < length < quantity("12.0 um")
        and agrees(poling_period(mismatch), 2 * length)
        and law(length, red, n_red, n_blue)
        and not law.applies(length, red, exact("1.45"), exact("1.45"))
    )


def _resonant(rates, frequencies):
    """Three frequencies above zero, the highest the sum of the other two.

    Waves whose frequencies do not add up make no light at a common beat and so trade no steady
    energy."""
    low, middle, high = frequencies
    return low > 0 and middle > 0 and high == low + middle


@law(when=_resonant, source=_MIXING)
def manley_rowe(rates, frequencies):
    """When three waves mix with omega_3 = omega_1 + omega_2, the powers change as
    (1/omega_1) dP_1/dz = (1/omega_2) dP_2/dz = -(1/omega_3) dP_3/dz: one photon of the
    highest frequency for one of each of the others."""
    (r1, r2, r3), (w1, w2, w3) = rates, frequencies
    return agrees(r1 / w1, r2 / w2) and agrees(r1 / w1, -r3 / w3)


@theorem
def three_waves_trade_photons_in_step_and_so_keep_their_energy():
    """In the coupled equations da_j/dz = -/+ (K omega_j / n_j) a_k a_l, with the phases matched and
    P_j = n_j a_j^2, each dP_j/dz / omega_j is -2 K a_1 a_2 a_3 for the two lower waves and its
    opposite for the highest. The total dP_1 + dP_2 + dP_3 is then zero exactly when
    omega_3 = omega_1 + omega_2. Four waves, omega_3 + omega_4 = omega_1 + omega_2, trade the same
    way, a pair for a pair."""
    a1, a2, a3, a4 = (unknown(f"a{j}") for j in range(1, 5))
    k = unknown("K", above=0)
    w1, w2, w4 = (unknown(f"w{j}", above=0) for j in (1, 2, 4))
    n1, n2, n3, n4 = (unknown(f"n{j}", above=0) for j in range(1, 5))
    w3 = w1 + w2
    d1, d2 = -k * w1 / n1 * a2 * a3, -k * w2 / n2 * a1 * a3
    d3 = k * w3 / n3 * a1 * a2
    p1, p2, p3 = 2 * n1 * a1 * d1, 2 * n2 * a2 * d2, 2 * n3 * a3 * d3
    three = show(p1 / w1 == p2 / w2) and show(p1 / w1 == -p3 / w3) and show(p1 + p2 + p3 == 0)
    v3 = w1 + w2 - w4
    e1, e2 = -k * w1 / n1 * a2 * a3 * a4, -k * w2 / n2 * a1 * a3 * a4
    e3, e4 = k * v3 / n3 * a1 * a2 * a4, k * w4 / n4 * a1 * a2 * a3
    q = [2 * n * a * e for n, a, e in ((n1, a1, e1), (n2, a2, e2), (n3, a3, e3), (n4, a4, e4))]
    four = (
        show(q[0] * w2 == q[1] * w1)
        and show(q[0] * v3 == -q[2] * w1)
        and show(q[0] * w4 == -q[3] * w1)
        and show(q[0] + q[1] + q[2] + q[3] == 0)
    )
    law = manley_rowe
    return (
        three
        and four
        and law((-1, -2, 3), (1, 2, 3))
        and not law((-1, -1, 3), (1, 2, 3))
        and not law.applies((-1, -2, 3), (1, 2, 4))
    )


_LUGIATO_LEFEVER = (
    "Godey, Balakireva, Coillet and Chembo, Phys. Rev. A 89, 063814 (2014), arXiv:1308.2539,"
    " eqs. 9-12; Lugiato and Lefever, Phys. Rev. Lett. 58, 2209 (1987),"
    " doi:10.1103/PhysRevLett.58.2209"
)


def cavity_drive(intensity, detuning):
    """The squared drive F^2 = rho (1 + (rho - alpha)^2) that holds a steady intensity rho in a
    Kerr cavity of detuning alpha, in the units of the Lugiato-Lefever equation."""
    return intensity * (1 + (intensity - detuning) ** 2)


def _light_in_the_cavity(drive, intensity, detuning):
    """The intensity held is not below zero.

    It is the square of a field: a negative one is not a state of the cavity."""
    return intensity >= 0


@law(when=_light_in_the_cavity, source=_LUGIATO_LEFEVER)
def lugiato_lefever_steady_state(drive, intensity, detuning):
    """A uniform field of intensity rho stays in a cavity driven at F^2 = rho (1 + (rho - alpha)^2).

    Approximate: one mode family, the Kerr effect and loss weak per round trip."""
    return drive == cavity_drive(intensity, detuning)


@theorem
def a_cavity_holds_two_states_only_above_a_detuning_of_root_three():
    """dF^2 / drho = 3 rho^2 - 4 alpha rho + alpha^2 + 1, whose discriminant is 4 (alpha^2 - 3): the
    drive turns back, and one drive holds three intensities, only for alpha^2 above 3. At
    alpha = 5/2 it turns at rho = (5 + sqrt(13) / 2) / 3 and (5 - sqrt(13) / 2) / 3, so a drive of
    F^2 = 2.61, as Godey and others use, holds three steady states. At alpha = 3/2 the drive only
    rises. A negative intensity is refused."""
    rho, alpha = unknown("rho"), unknown("alpha")
    slope = show(
        partial(cavity_drive(rho, alpha), rho) == 3 * rho**2 - 4 * alpha * rho + alpha**2 + 1
    ) and show((4 * alpha) ** 2 - 4 * 3 * (alpha**2 + 1) == 4 * (alpha**2 - 3))
    alpha = exact("5/2")
    root = sqrt(exact(13)) / 2
    low, high = (5 - root) / 3, (5 + root) / 3
    drive = exact("2.61")
    law = lugiato_lefever_steady_state
    gentle = exact("3/2")
    return (
        slope
        and agrees(3 * low**2 - 4 * alpha * low + alpha**2 + 1, 0, within=exact("1e-9"))
        and cavity_drive(0, alpha) < drive < cavity_drive(low, alpha)
        and cavity_drive(high, alpha) < drive < cavity_drive(4, alpha)
        and exact("3.25") < cavity_drive(low, alpha) < exact("3.26")
        and exact("2.39") < cavity_drive(high, alpha) < exact("2.40")
        and all(
            3 * r**2 - 4 * gentle * r + gentle**2 + 1 > 0 for r in (exact(n) / 4 for n in range(13))
        )
        and law(cavity_drive(1, alpha), 1, alpha)
        and not law(cavity_drive(1, alpha) + 1, 1, alpha)
        and not law.applies(1, -1, alpha)
    )


# The focusing equation in two dimensions, i psi_z + Laplacian psi + |psi|^2 psi = 0, in its own
# units. The virial V is the integral of r^2 |psi|^2, the square of the beam's width times its
# power, and H is the conserved energy, the integral of |grad psi|^2 - |psi|^4 / 2.
_VPT = (
    "Chiao, Garmire and Townes, Phys. Rev. Lett. 13, 479 (1964); the criterion of Vlasov,"
    " Petrishchev and Talanov, as given by Maucher, Krolikowski and Skupin, Nonlinearity 24, 1987"
    " (2011), arXiv:1008.1891, section 3.2, eq. 7 and Lemma 4"
)


def virial(width, slope, energy, distance):
    """V(z) = V0 + V0' z + 4 H z^2: the virial of the beam after it has gone `distance`, as
    V'' = 8 H makes it."""
    return width + slope * distance + 4 * energy * distance**2


def collapse_distance(width, slope, energy):
    """Where the virial of a beam of energy H below zero falls to zero, the larger root of
    V(z) = 0: (-V0' - sqrt(V0'^2 - 16 H V0)) / (8 H). The beam collapses before it."""
    return (-slope - sqrt(slope**2 - 16 * energy * width)) / (8 * energy)


def _a_beam_of_negative_energy(distance, width, slope, energy):
    """The beam has a width, V0 above zero, and its energy H is below zero."""
    return width > 0 and energy < 0


@law(when=_a_beam_of_negative_energy, source=_VPT)
def negative_energy_collapses(distance, width, slope, energy):
    """A beam whose energy is below zero collapses before the distance where its virial would
    reach zero (Vlasov, Petrishchev and Talanov).

    The virial cannot be below zero, but V'' = 8 H with H below zero bends it down to zero in a
    finite distance; before then the width must go to zero while the power stays, so the beam
    collapses. It holds for the cubic focusing equation in two dimensions, the paraxial Kerr
    beam. A beam whose energy is not below zero may still collapse or may not, so the law says
    nothing of it and refuses it.
    """
    return distance <= collapse_distance(width, slope, energy)


@theorem
def a_beam_of_negative_energy_cannot_go_on():
    """For every width, slope and energy below zero, V'' = 8 H and the virial is zero where the
    law says, at a distance above zero. A beam with V0 = 1, V0' = 0 and H = -1 collapses before
    z = 1/2. The Townes power in these units is 2 pi 1.86225 = 11.70, the critical power of the
    equation."""
    width, slope = unknown("V0", above=0), unknown("V1")
    energy, distance = unknown("H"), unknown("z")
    curve = virial(width, slope, energy, distance)
    bent = show(change(change(curve, [(distance, 1)]), [(distance, 1)]) == 8 * energy)
    with given(energy < 0, example=[width == 1, slope == 0, energy == -1]):
        end = collapse_distance(width, slope, energy)
        zero = show(virial(width, slope, energy, end) == 0)
        ahead = show(end > 0)
    one, none, down = exact(1), exact(0), exact(-1)
    return (
        bent
        and zero
        and ahead
        and collapse_distance(one, none, down) == exact("1/2")
        and negative_energy_collapses(exact("1/4"), one, none, down)
        and not negative_energy_collapses(one, one, none, down)
        and negative_energy_collapses.applies(exact("1/4"), one, none, down)
        # A beam of energy above zero may spread out for ever.
        and not negative_energy_collapses.applies(exact("1/4"), one, none, one)
        and exact("11.70") < 2 * pi * TOWNES < exact("11.71")
    )


_POCKELS = (
    "Xie and Pfister, Low-frequency measurements of electro-optic coefficients of Na:KTP and RTA,"
    " arXiv:physics/0507123, eqs. 3 and 4"
)


def pockels_change(index, coefficient, field):
    """|delta n| = n^3 r E / 2, the change of index a field E makes in a crystal with the
    electro-optic coefficient r."""
    return index**3 * coefficient * field / 2


def half_wave_voltage(wavelength, gap, index, coefficient, length):
    """V_pi = lambda d / (n^3 r L): the voltage across a gap d that delays light by half a wave
    over a length L of crystal, with the field across the beam."""
    return wavelength * gap / (index**3 * coefficient * length)


def _a_crystal_without_a_centre(change_, index, coefficient, field):
    """The index is above one and the coefficient is above zero: the crystal has no centre of
    symmetry."""
    return index > 1 and coefficient > 0 * coefficient


@law(when=_a_crystal_without_a_centre, source=_POCKELS)
def pockels_effect(change_, index, coefficient, field):
    """A field E changes the index of a crystal by n^3 r E / 2, in proportion to the field.

    It is the second-order susceptibility with one of its fields steady, so it needs a crystal
    with no centre of symmetry. Glass and water have none of it, r = 0: their index changes only
    as E^2 (Kerr), and they are refused.
    """
    return agrees(change_, pockels_change(index, coefficient, field))


@theorem
def half_a_wave_needs_the_voltage_lambda_d_over_n_cubed_r_l():
    """For every crystal, the half-wave voltage makes the phase 2 pi delta n L / lambda half a
    turn. The law is checked with KTP's r33 = 36.3 pm/V and, for the sake of the example, an index
    of 2: 10^5 V/m then changes it by about 1.45 10^-5."""
    wavelength, gap = unknown("lambda", "m"), unknown("d", "m")
    index, coefficient = unknown("n"), unknown("r", "m/V")
    length, circle = unknown("L", "m"), unknown("circle", above=3)
    with given(gap > 0, index > 0, coefficient > 0, length > 0, wavelength > 0):
        voltage = half_wave_voltage(wavelength, gap, index, coefficient, length)
        delay = 2 * circle * pockels_change(index, coefficient, voltage / gap) * length / wavelength
        half = show(delay == circle)
    # The paper prints no uncertainty for it: one unit of the last digit.
    ktp = measured("36.3(1) pm/V", "xie-2005")
    field = quantity("1e5 V/m")
    made = pockels_change(exact(2), ktp, field)
    return (
        half
        and exact("1.43e-5") < made < exact("1.47e-5")
        and pockels_effect(made, exact(2), ktp, field)
        and not pockels_effect(2 * made, exact(2), ktp, field)
        and pockels_effect.applies(made, exact(2), ktp, field)
        # Glass has a centre of symmetry, and so no Pockels coefficient.
        and not pockels_effect.applies(made, exact("1.45"), 0 * ktp, field)
    )

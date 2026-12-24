"""Metals that carry current without any loss, because their electrons move as one.

When some metals are cold, the electrons form pairs, and all pairs share one quantum state. An
energy gap then protects them from every small disturbance (Bardeen, Cooper, and Schrieffer,
1957). What follows can be seen with the naked eye: currents that never stop, and magnets that
float.
"""

use("sources")

# Constants of nature: Boltzmann's constant, the charge of a proton, how a
# vacuum carries a magnetic field, and Planck's constant, with h-bar, Planck's
# constant over 2 pi.
_calculus = use("calculus")
_constants = use("constants")
_counting = use("counting")
_boltzmann, _e = _constants.boltzmann, _constants.elementary_charge
_magnetic = _constants.vacuum_permeability
_hbar, _planck = _constants.reduced_planck, _constants.planck
_electron = use("particles").electron
_superposition = use("superposition")

# Where the measured gaps below come from.
_TABLE = "Schmueser, Superconductivity, https://doi.org/10.3204/PUBDB-2026-00742"

flux_quantum = _planck / (2 * _e)
"""The smallest step of magnetic flux through a ring. The 2 is there because charges pair up."""

josephson_constant = 2 * _e / _planck
"""How many times a second a junction swings, for each volt across it."""


def field_depth(pairs_per_volume):
    """How deep a magnetic field gets into a superconductor (London, 1935)."""
    return sqrt(2 * _electron.mass / (_magnetic * pairs_per_volume * (2 * _e) ** 2))


def _a_field_and_a_depth(field, inside, depth):
    """The depth is above zero."""
    return depth > 0 * depth


@law(
    when=_a_field_and_a_depth,
    source="London and London, Proc. R. Soc. A 149, 71 (1935), doi:10.1098/rspa.1935.0048",
)
def fields_stay_outside(field, inside, depth):
    """The field obeys B'' = B / depth^2, so it dies away within a thin skin (London)."""
    return agrees(_calculus.slope(field, inside, 2), _calculus.slope(field, inside, 0) / depth**2)


_GL = (
    "A. J. Leggett, PHYS 598 SC, lecture 3, sections 3-4, "
    "https://courses.physics.illinois.edu/phys598sc1/fa2015/Lectures/Lecture3.pdf"
)
_a, _b, _g, _n, _gradient, _magnetic_energy, _energy = (
    unknown(name) for name in ("a", "b", "g", "n", "gradient", "magnetic_energy", "energy")
)


def _gl_range(a, b, g, n, gradient, magnetic_energy, energy):
    """Positive quartic and gradient coefficients and nonnegative squared magnitudes."""
    return b > 0, g > 0, n >= 0, gradient >= 0


@law(when=_gl_range, over=(_a, _b, _g, _n, _gradient, _magnetic_energy, _energy), source=_GL)
def gl_free_energy_density(a, b, g, n, gradient, magnetic_energy, energy):
    """The single-component isotropic Ginzburg-Landau functional near the critical temperature.

    Integrate this density over the sample. The order density n is |psi|² and gradient is
    |(-i ∇ - q A / hbar) psi|², where A is the vector potential and q is the signed pair charge.
    The gradient coefficient g is hbar²/(2 m_pair). The Helmholtz magnetic term is B²/(2 mu0)
    with B = curl A. At specified applied field use the magnetic Gibbs term
    (B - B_applied)²/(2 mu0), up to an additive constant. Supply all values in consistent units.

    This is a local continuum expansion near the continuous transition. It retains fourth
    order in the order parameter and second order in spatial gradients. Its mathematical
    range describes the polynomial model, with no universal numerical temperature window.
    """
    return energy == a * n + b * n**2 / 2 + g * gradient + magnetic_energy


_xi, _depth, _charge_scale, _c, _kappa, _field = (
    unknown(name) for name in ("xi", "depth", "charge_scale", "c", "kappa", "field")
)


def _gl_ordered(a, b, g, n, c, field, energy):
    """Below the transition with positive coefficients, bulk equilibrium and positive field."""
    return a < 0, b > 0, g > 0, n > 0, b * n == -a, c > 0, field > 0


@law(
    when=_gl_ordered,
    over=(_a, _b, _g, _n, _c, _field, _energy),
    from_=[
        (gl_free_energy_density, (_a, _b, _g, _n, 0, _c * _field**2, _energy)),
        (gl_free_energy_density, (_a, _b, _g, 0, 0, 0, _energy)),
    ],
    example=[_a == -2, _b == 2, _g == 1, _n == 1, _c == 1, _field == 1, _energy == 0],
)
def gl_thermodynamic_critical_field(a, b, g, n, c, field, energy):
    """At equal bulk Gibbs energies the induction B_c obeys c B_c² = a²/(2 b).

    Here c = 1/(2 mu0) in SI and the thermodynamic applied field is H_c = B_c / mu0.
    Both phases use the same normal-state energy zero. The uniform superconducting amplitude
    minimizes the bulk potential since its energy gap to a trial density u is b (u - n)²/2.
    The superconducting bulk expels the applied field and the normal bulk admits it.
    In type II this energy-balance field lies inside the mixed state.
    """
    return 2 * b * c * field**2 == a**2


def _gl_coherence_range(a, b, g, xi, energy):
    """Below the transition with positive quartic coefficient, stiffness and coherence length."""
    return a < 0, b > 0, g > 0, xi > 0


@law(
    when=_gl_coherence_range,
    over=(_a, _b, _g, _xi, _energy),
    from_=[
        (gl_free_energy_density, (_a, _b, _g, _xi**2, 1, 0, _energy)),
        (gl_free_energy_density, (0, _b, _g, _xi**2, 0, 0, _energy)),
    ],
    example=[_a == -1, _b == 2, _g == 1, _xi == 1, _energy == 1],
)
def gl_coherence_length(a, b, g, xi, energy):
    """The GL length xi balances quadratic bulk and gradient energies, so |a| xi² = g.

    Compare a real amplitude xi with unit spatial slope to its quartic term alone.
    This balance fixes the spatial scale in the zero-field GL equation. The decay length
    from linearizing around the ordered minimum is xi / sqrt(2).
    """
    return -a * xi**2 == g


def _gl_screening_range(a, b, g, n, charge_scale, c, depth, energy):
    """Positive quartic coefficient, stiffness, density, charge scale, magnetic cost and depth."""
    return b > 0, g > 0, n > 0, charge_scale > 0, c > 0, depth > 0


@law(
    when=_gl_screening_range,
    over=(_a, _b, _g, _n, _charge_scale, _c, _depth, _energy),
    from_=[
        (gl_free_energy_density, (_a, _b, _g, _n, _charge_scale * _n * _depth**2, 0, _energy)),
        (gl_free_energy_density, (_a, _b, _g, _n, 0, _c, _energy)),
    ],
    example=[
        _a == -1,
        _b == 2,
        _g == 1,
        _n == 1,
        _charge_scale == 1,
        _c == 1,
        _depth == 1,
        _energy == 1,
    ],
)
def gl_penetration_depth(a, b, g, n, charge_scale, c, depth, energy):
    """At uniform order, the magnetic and gauge terms set the London screening depth.

    The charge scale is (q / hbar)² and c is 1/(2 mu0). A transverse vector potential
    decaying over depth has magnetic gradient of magnitude A/depth. Its Euler equation
    balances the coefficients of those quadratic terms. The resulting squared depth is
    c / (g n charge_scale), or m_pair/(mu0 q² n).
    """
    return g * n * charge_scale * depth**2 == c


_coherence_energy = unknown("coherence_energy")


def _gl_ratio_range(a, b, g, n, charge_scale, c, xi, depth, kappa, energy, coherence_energy):
    """Below the transition with positive coefficients and lengths, and depth = kappa xi."""
    return (
        a < 0,
        b > 0,
        g > 0,
        n > 0,
        charge_scale > 0,
        c > 0,
        xi > 0,
        depth > 0,
        kappa > 0,
        depth == kappa * xi,
    )


@law(
    when=_gl_ratio_range,
    over=(_a, _b, _g, _n, _charge_scale, _c, _xi, _depth, _kappa, _energy, _coherence_energy),
    from_=[
        (gl_coherence_length, (_a, _b, _g, _xi, _coherence_energy)),
        (gl_penetration_depth, (_a, _b, _g, _n, _charge_scale, _c, _depth, _energy)),
    ],
    example=[
        _a == -1,
        _b == 2,
        _g == 1,
        _n == 1,
        _charge_scale == 1,
        _c == 1,
        _xi == 1,
        _depth == 1,
        _kappa == 1,
        _energy == 1,
        _coherence_energy == 1,
    ],
)
def gl_length_ratio(a, b, g, n, charge_scale, c, xi, depth, kappa, energy, coherence_energy):
    """The ratio kappa = depth / xi is constant in the model when n = -a / b.

    The general identity is g² n charge_scale kappa² = -a c. At uniform bulk equilibrium
    it gives kappa² = b c / (g² charge_scale), independent of a.
    """
    return g**2 * n * charge_scale * kappa**2 == -a * c


_f, _slope, _vector, _induction = (unknown(name) for name in ("f", "slope", "vector", "induction"))


def _interface_range(kappa, f, slope, vector, induction, energy):
    """The GL ratio kappa is positive."""
    return kappa > 0


@law(
    when=_interface_range,
    over=(_kappa, _f, _slope, _vector, _induction, _energy),
    from_=[
        (
            gl_free_energy_density,
            (
                -2 * _kappa**2,
                2 * _kappa**2,
                2,
                _f**2,
                _slope**2 + _kappa**2 * _vector**2 * _f**2 / 2,
                _kappa**2 * (_induction - 1) ** 2,
                _energy,
            ),
        )
    ],
    example=[_kappa == 1, _f == 0, _slope == 1, _vector == 0, _induction == 1, _energy == 2],
)
def gl_interface_energy(kappa, f, slope, vector, induction, energy):
    """The planar wall energy at B_c is two squares, a derivative and a slope correction.

    Measure distance in penetration depths, f in units of the bulk amplitude, and the vector
    potential in B_c times the penetration depth, so induction = d(vector)/dx. The comparison
    multiplies the Gibbs density by kappa² and divides by the condensation energy density.
    The derivative -2 (vector f²)' integrates to zero at the bulk ends. The remaining slope
    correction changes sign at kappa = 1/sqrt(2).
    """
    squares = (2 * slope + vector * f) ** 2 + (induction - 1 + f**2) ** 2
    derivative = induction * f**2 + 2 * vector * f * slope
    return energy == kappa**2 * (squares - 2 * derivative) + (2 - 4 * kappa**2) * slope**2


def _positive_kappa_squared(kappa_squared, kind):
    """The squared GL ratio kappa² is a positive number."""
    _counting.no_truth_values(kappa_squared=kappa_squared)
    return kappa_squared > 0


@law(
    when=_positive_kappa_squared,
    source=(
        "Wikipedia, Type-II superconductor, https://en.wikipedia.org/wiki/Type-II_superconductor"
    ),
)
def gl_superconductor_type(kappa_squared, kind):
    """The isotropic single-component GL model has type I below 1/sqrt(2) and type II above.

    At equality the planar interface has zero energy and the kind is 'boundary'. Its minimized
    energy has the sign of 1 - 2 kappa². The wall connects the Meissner bulk
    (f = 1, vector = induction = 0) to the normal bulk (f = 0, induction = 1),
    with vector f² tending to zero at both ends. At the boundary a profile
    solving the first-order equations sets both squares in gl_interface_energy
    to zero. Used as a trial profile it has negative energy above the boundary.
    Below it, the slope term is strictly positive for a minimizing wall. The
    classification follows Leggett, lecture 3, section 4. It is stated pending certificates
    for existence and minimization over wall profiles (tinyhumansai/totum#321).
    """
    if kappa_squared > 1 / 2:
        return kind == "II"
    if kappa_squared < 1 / 2:
        return kind == "I"
    return kind == "boundary"


@theorem
def the_gl_density_gives_lengths_fields_and_an_interface_decomposition():
    """Exact GL cases reproduce both lengths, their ratio, bulk coexistence and wall energy."""
    return (
        gl_free_energy_density(-2, 2, 1, 1, 1, 1, 1)
        and not gl_free_energy_density.applies(-2, 0, 1, 1, 1, 1, 1)
        and gl_thermodynamic_critical_field(-2, 2, 1, 1, 1, 1, 0)
        and not gl_thermodynamic_critical_field.applies(-2, 2, 1, 1, 1, 0, 0)
        and gl_coherence_length(-1, 2, 1, 1, 1)
        and not gl_coherence_length.applies(1, 2, 1, 1, 1)
        and gl_penetration_depth(-1, 2, 1, 1, 1, 1, 1, 1)
        and not gl_penetration_depth.applies(-1, 2, 1, 1, 0, 1, 1, 0)
        and gl_length_ratio(-1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1)
        and not gl_length_ratio.applies(-1, 2, 1, 1, 1, 1, 1, 1, 2, 1, 1)
        and gl_interface_energy(1, 1 / 2, 1, 1, 0, 45 / 16)
        and not gl_interface_energy.applies(0, 0, 1, 0, 1, 2)
        and gl_superconductor_type(1 / 4, "I")
        and gl_superconductor_type(1 / 2, "boundary")
        and gl_superconductor_type(1, "II")
        and not gl_superconductor_type.applies(0, "I")
    )


@theorem
def niobium_samples_have_different_margins_to_the_type_boundary():
    """A niobium crystal with a measured mixed state is 0.59 above the GL boundary.

    Kozhevnikov et al. report kappa = 1.3 near Tc from the crystal's magnetometry, using
    H_c2/(sqrt(2) H_c). Their reversible intermediate-field moment probes the mixed state.
    An assumed standard uncertainty of 0.02 gives a 0.06 bound in Totum,
    covering rounding to the reported decimal.

    McFadden et al. obtain intrinsic kappa = 0.70(5) from muon spin spectroscopy, using
    nonlocal screening and the Gor'kov conversion of the fitted lengths. Neither that
    extraction nor the magnetometry uses the classification threshold. The intrinsic
    estimate is 0.0071 below the boundary and its uncertainty spans both types.
    The GL model needs sample-specific coefficients and gives no universal niobium kappa.
    """
    crystal = measured("1.30(2)", "kozhevnikov-niobium")
    intrinsic = measured("0.70(5)", "mcfadden-2511-02913")
    threshold = sqrt(1 / 2)
    margin = crystal - threshold
    intrinsic_offset = intrinsic - threshold
    return (
        gl_superconductor_type(crystal**2, "II")
        and exact("0.53") < margin < exact("0.66")
        and agrees(intrinsic_offset, 0)
        and -exact("0.0072") < intrinsic_offset.value < -exact("0.0070")
    )


def gap_sum_at_zero(reach):
    """What the pairs add up to at zero temperature: the integral of 1 / sqrt(x^2 + 1).

    `reach` is the highest energy that still takes part, in units of the gap.
    """
    return log(reach + sqrt(reach**2 + 1))


def warm_gap_sum(reach):
    """The same at the temperature where the gap closes: the integral of tanh(x / 2) / x.

    `reach` is in units of k T. Close to zero the part summed is between 0.499 and 0.5.
    """

    def part(x):
        """tanh(x / 2) / x, written with the exponential that `calculus` can
        bound.
        """
        return (1 - 2 / (1 + _calculus.exponential(x))) / x

    # From 0 to 1/100 the part lies between 0.499 and 0.5, so that piece is
    # bounded by hand.
    start = exact("1/100")
    first = start * Quantity.bounded(exact("0.4995"), (0,) * 7, exact("0.0005"))
    steps = [
        start,
        # Then integrate the rest in pieces that widen as the part changes more
        # slowly.
        exact("1/30"),
        exact("1/10"),
        exact("1/3"),
        exact(1),
        *(exact(x) for x in range(3, reach + 1, 3)),
    ]
    return first + sum(
        _calculus.integral(part, steps[k], steps[k + 1], 6) for k in range(len(steps) - 1)
    )


# Both sums must equal the same number, which is one over the strength of the attraction. With
# far-reaching attraction, the gap at zero is then a fixed multiple of the critical temperature.
_REACH = 15
gap_ratio = 2 * _REACH * exp(-warm_gap_sum(_REACH))
"""The gap at zero temperature divided by k T_c: 1.764, the same for every metal."""


def _weak_coupling(gap, critical_temperature):
    """The attraction is weak: the gap is below 2 k T_c, which leaves out lead and mercury."""
    return gap / (_boltzmann * critical_temperature) < 2


@law(
    when=_weak_coupling,
    source=(
        "Bardeen, Cooper and Schrieffer, Phys. Rev. 108, 1175 (1957), doi:10.1103/PhysRev.108.1175"
    ),
)
def one_ratio_for_all(gap, critical_temperature):
    """The gap is 1.764 k T_c. Approximate: to 5%, if the attraction is weak."""
    # The gap measured in units of k T_c, against the 1.764 found above.
    ratio = gap / (_boltzmann * critical_temperature)
    return abs(ratio / gap_ratio - 1) < exact("0.05")


# The gap divided by k T_c, from the table in Schmueser's lectures (DESY).
_RATIOS = {
    "tin": "1.75",
    "indium": "1.8",
    "thallium": "1.8",
    "tantalum": "1.75",
    "niobium": "1.75",
    "mercury": "2.3",
    "lead": "2.15",
}


def gap_of(strength, top_energy):
    """The gap for an attraction of this strength between electrons within `top_energy`."""
    # This is top_energy / sinh(1 / strength), the answer to the sum at zero
    # temperature.
    return 2 * top_energy / (exp(1 / strength) - exp(-1 / strength))


def flow_between(first, second, coupling):
    """The rate at which pairs pass a thin barrier between two superconductors (Josephson).

    Each side is an amplitude. The Schrodinger equation for the two sides, i hbar a' = K b,
    gives the change of the chance to be on the first side.
    """
    change = -_i * second * coupling / _hbar  # Dividing by i is the same as times -i.
    return 2 * (first.conjugate * change).re


def two_junction_current(flux):
    """The largest current through two equal junctions side by side, as a share of the most.

    The flux between them turns the phase of one against the other, so their currents are
    sin(x) and sin(x + turn). Their sum is largest where it is 2 |cos(turn / 2)|.
    """
    return abs(cos(pi * flux / flux_quantum))


# The imaginary unit, i, as an amplitude.
_i = amplitude(0, 1)


@theorem
def the_gap_is_1_764_times_the_critical_temperature():
    """Found by adding up the pairs at both temperatures, without any measured number."""
    return exact("1.7635") < gap_ratio < exact("1.7642")


@theorem
def five_metals_share_the_ratio():
    """Measured for tin, indium, thallium, tantalum, and niobium."""
    temperature = quantity("5 K")  # It cancels out.
    metals = {name: exact(x) for name, x in _RATIOS.items()}

    # The gaps of the weakly coupled metals must fit the law; those of mercury
    # and lead are outside its range, so the law must refuse them.
    good = [x * _boltzmann * temperature for x in metals.values() if x < 2]
    strong = [x * _boltzmann * temperature for x in metals.values() if x >= 2]
    return (
        len(good) == 5
        and all(one_ratio_for_all(gap, temperature) for gap in good)
        and not any(one_ratio_for_all.applies(gap, temperature) for gap in strong)
    )


@theorem
def even_a_faint_attraction_makes_a_gap():
    """The gap falls as e^(-1 / strength), which no power series can give.

    Halving the strength from 0.2 makes the gap 148 times smaller, yet it never reaches zero.
    """
    # The energy below which electrons attract: about that of the shaking of the
    # atoms.
    top = quantity("0.03 eV")
    strong, weak = gap_of(exact("0.2"), top), gap_of(exact("0.1"), top)

    # At zero temperature, the sum of the pairs up to `top` must be one over the
    # strength.
    reach = top / strong
    return (
        148 < strong / weak < 149
        and weak > 0 * top
        and agrees(gap_sum_at_zero(reach), 1 / exact("0.2"))
    )


@theorem
def a_magnet_floats_because_the_field_stays_out():
    """In a metal with 2.5e28 pairs per cubic metre, the field fades within about 24 nm."""
    depth = field_depth(quantity("2.5e28 m^-3"))

    def field(x):
        """A field of 0.01 T at the surface, fading with the London depth below
        it.
        """
        return quantity("0.01 T") * _calculus.exponential(-x / depth)

    return (
        quantity("23 nm") < depth < quantity("25 nm")
        and fields_stay_outside(field, quantity("10 nm"), depth)
        # A field that fades at twice the depth does not obey the law.
        and not fields_stay_outside(field, quantity("10 nm"), 2 * depth)
    )


@theorem
def flux_comes_in_steps():
    """CODATA 2022 lists 2.067833848e-15 Wb. The state must return to itself after one turn."""
    # A pair of charge 2e going once around a ring with one flux quantum gains a
    # whole turn of phase. A single electron would gain only half a turn, and
    # its state would change sign.
    turn = phase(2 * _e * flux_quantum / _hbar)
    half = phase(_e * flux_quantum / _hbar)
    listed = quantity("2.067833848e-15 V s")
    return (
        abs(flux_quantum - listed) < quantity("1e-24 V s")
        and agrees(turn.re, 1)
        and agrees(half.re, -1)
    )


@theorem
def volts_can_be_counted():
    """One microvolt makes a junction swing 483.6 million times a second, in any metal."""
    swings = josephson_constant * quantity("1 uV")
    return quantity("483.597 MHz") < swings < quantity("483.598 MHz")


def shapiro_step(order, frequency):
    """The voltage of step `order` of a junction driven by microwaves at `frequency`:
    order times the flux quantum times the frequency, V = n h f / 2e."""
    if not isinstance(order, int) or isinstance(order, bool):
        raise ChemError(f"the step is a whole number, not {order!r}")
    return order * flux_quantum * frequency


def _a_driven_junction(voltage, order, frequency):
    """Microwaves drive the junction: the frequency is above zero. Without them there are no
    microwave-induced steps; the junction can still carry current at finite voltage."""
    return frequency > quantity("0 Hz")


@law(
    when=_a_driven_junction,
    source=(
        "Shapiro, Phys. Rev. Lett. 11, 80 (1963); measured as V_m = Phi_0 f m by Shaikhaidarov "
        "et al., Appl. Phys. Lett. 125, 122602 (2024), arXiv:2410.11018"
    ),
)
def shapiro_steps(voltage, order, frequency):
    """A junction driven by microwaves locks its swing to theirs, so its voltage sits on steps
    `shapiro_step`, a whole number of flux quanta times the frequency, in any metal.

    It is the swinging of `volts_can_be_counted` run backwards, and on it rests the volt. A
    voltage between two steps is not one.
    """
    return agrees(voltage, shapiro_step(order, frequency))


@theorem
def a_current_flows_without_any_voltage():
    """It follows the sine of the phase between the two sides (Josephson, 1962)."""
    # Half the chance on each side, with the second side turned by each angle
    # against the first.
    coupling, share = quantity("1e-6 eV"), 1 / sqrt(2)
    angles = [exact(x) for x in ("0", "1/2", "1", "2")]
    return all(
        agrees(
            flow_between(amplitude(1) * share, phase(x) * share, coupling) * _hbar / coupling,
            sin(x),
        )
        for x in angles
    )


@theorem
def two_junctions_measure_tiny_fields():
    """Half a flux step stops the current of both, and a whole one brings it back.

    The currents add like amplitudes: the square of the largest is the chance for two paths. No
    start of the phase gives more than the formula, and the best one gives just that.
    """

    def both(flux, start):
        """The current of both junctions, as a share of the most, for this phase
        of the first.
        """
        return (sin(start) + sin(start + 2 * pi * flux / flux_quantum)) / 2

    def holds(flux):
        """Whether the formula gives the largest current for this flux, checked
        three ways.
        """
        largest, turn = two_junction_current(flux), 2 * pi * flux / flux_quantum

        # Sixteen phases around the circle, nudged so that none falls just on
        # the best one.
        starts = [pi * k / 8 + exact("1/100") for k in range(16)]
        return (
            agrees(largest**2, _superposition.chance([amplitude(1) / 2, phase(turn) / 2]))
            and all(abs(both(flux, x)) < largest for x in starts)
            and agrees(abs(both(flux, (pi - turn) / 2)), largest)
        )

    return (
        all(holds(flux_quantum * exact(x)) for x in ("1/10", "1/4", "2/3"))
        and agrees(two_junction_current(flux_quantum / 2), 0)
        and agrees(two_junction_current(flux_quantum), 1)
    )


@theorem
def heavier_atoms_lower_the_temperature():
    """So the shaking of atoms ties the pairs. It slows as the root of the mass.

    Mercury with an average mass of 199.5 turns at 4.185 K, and with 203.4 at 4.146 K (Kittel).
    """
    # If T_c goes as mass to the power -p, then p is the log of the ratio of T_c
    # over that of mass.
    power = log(exact("4.185") / exact("4.146")) / log(exact("203.4") / exact("199.5"))
    return abs(power - exact("0.5")) < exact("0.03")


@theorem
def two_quantum_effects_give_the_kilogram():
    """Volts from junctions and ohms from the quantum Hall effect measure h and e together."""
    # The quantum Hall effect gives the resistance h / e^2, the von Klitzing
    # constant.
    hall = _planck / _e**2
    return agrees(4 / (josephson_constant**2 * hall), _planck)


@theorem
def a_skin_has_a_depth_above_zero():
    """A depth of nothing, or a negative one, is refused, not found to break the equation."""
    field, inside = lambda x: x, quantity("10 nm")
    return fields_stay_outside.applies(field, inside, quantity("100 nm")) and not any(
        fields_stay_outside.applies(field, inside, depth)
        for depth in (quantity("0 nm"), quantity("-100 nm"))
    )


# The mixed state. Above a field B_c1, a superconductor of type II lets the field in as vortices,
# each a tube of normal metal about a coherence length xi across carrying one flux quantum,
# and screened by currents out to the penetration depth lambda. As the field grows the vortices
# crowd together on a triangular lattice (Abrikosov), until at B_c2 their cores fill the metal.
_ABRIKOSOV = (
    "Abrikosov, Rev. Mod. Phys. 76, 975 (2004), doi:10.1103/RevModPhys.76.975; "
    "Kozhevnikov et al., J. Supercond. Nov. Magn. (2018): kappa = H_c2 / (sqrt 2 H_c) and "
    "the hexagonal lattice b = (2 Phi_0 / (sqrt 3 H))^(1/2)"
)


def upper_critical_field(coherence):
    """B_c2 = Phi_0 / (2 pi xi^2): the field at which the vortex cores, one coherence length
    xi (of Ginzburg and Landau) across, fill the metal and the mixed state ends."""
    return flux_quantum / (2 * pi * coherence**2)


def thermodynamic_field(depth, coherence):
    """B_c = Phi_0 / (2 sqrt 2 pi lambda xi): the field whose energy pays for the condensation,
    written with the two Ginzburg-Landau lengths."""
    return flux_quantum / (2 * sqrt(2) * pi * depth * coherence)


def lower_critical_field(depth, coherence):
    """B_c1 = Phi_0 ln(kappa) / (4 pi lambda^2), kappa = lambda / xi: the field at which the first
    vortex gets in. Approximate: it needs kappa well above 1."""
    return flux_quantum * log(depth / coherence) / (4 * pi * depth**2)


def vortex_spacing(induction):
    """a = sqrt(2 Phi_0 / (sqrt 3 B)): the distance between neighbouring vortices of a
    triangular lattice at induction B, one flux quantum to each cell."""
    return sqrt(2 * flux_quantum / (sqrt(3) * induction))


def _type_two(field, depth, coherence):
    """The two lengths are above zero and kappa = lambda / xi is above 1 / sqrt 2: type II.

    A metal of type I has no mixed state: the whole field breaks in at B_c, above the B_c2 it
    would have, so there is no upper field to find."""
    return (
        coherence > 0 * coherence and depth > 0 * depth and (depth / coherence) ** 2 > exact("1/2")
    )


@law(when=_type_two, source=_ABRIKOSOV)
def vortices_fill_the_metal_at_the_upper_field(field, depth, coherence):
    """The mixed state ends at B_c2 = Phi_0 / (2 pi xi^2), which is sqrt 2 kappa B_c.

    Approximate: it uses the Ginzburg-Landau coherence length, so it holds near the transition;
    a crystal whose lengths differ along its axes has a B_c2 for each direction."""
    return agrees(field, upper_critical_field(coherence))


def _a_mixed_state(spacing, induction):
    """The induction is above zero: there are vortices to space. With none, the metal is in its
    Meissner state and has no lattice."""
    return induction > 0 * induction


@law(when=_a_mixed_state, source=_ABRIKOSOV)
def vortices_form_a_triangular_lattice(spacing, induction):
    """Vortices sit on a triangular lattice with spacing sqrt(2 Phi_0 / (sqrt 3 B)).

    Approximate: an ideal lattice, far from the edges and with no pinning; some crystals choose
    a square lattice instead."""
    return agrees(spacing, vortex_spacing(induction))


@theorem
def each_vortex_brings_one_flux_quantum():
    """A cell of the triangular lattice, sqrt 3 / 2 times the spacing squared, holds exactly one
    flux quantum. At B_c2 the spacing is sqrt(4 pi / sqrt 3) = 2.69 coherence lengths, so the cores
    touch. With no field there is no lattice."""
    induction = quantity("0.2 T")
    spacing = vortex_spacing(induction)
    coherence = quantity("10 nm")
    crowded = vortex_spacing(upper_critical_field(coherence))
    law = vortices_form_a_triangular_lattice
    return (
        agrees(induction * sqrt(3) / 2 * spacing**2, flux_quantum)
        and exact("2.69") < crowded / coherence < exact("2.70")
        and law(spacing, induction)
        and not law.applies(spacing, quantity("0 T"))
    )


@theorem
def the_upper_field_is_root_two_kappa_times_the_thermodynamic_field():
    """B_c2 = sqrt 2 kappa B_c, so B_c2 is above B_c exactly for type II, and B_c1 B_c2 = B_c^2
    ln kappa. A metal with kappa = 1/2, of type I, is refused: it has no mixed state."""
    depth, coherence = quantity("200 nm"), quantity("2 nm")
    kappa = depth / coherence
    upper = upper_critical_field(coherence)
    thermodynamic = thermodynamic_field(depth, coherence)
    law = vortices_fill_the_metal_at_the_upper_field
    return (
        agrees(upper, sqrt(2) * kappa * thermodynamic)
        and agrees(lower_critical_field(depth, coherence) * upper, thermodynamic**2 * log(kappa))
        and law(upper, depth, coherence)
        and not law.applies(upper, coherence / 2, coherence)
    )


@theorem
def clean_niobium_ends_its_mixed_state_at_its_thermodynamic_field():
    """McFadden et al. measure lambda_L = 29.1(10) nm and xi_0 = 39.9(25) nm in niobium; with
    Gor'kov's kappa = 0.957 lambda_L / xi_0 they find kappa = 0.70(5). Then B_c2 / B_c = sqrt 2
    kappa is 0.99. The errors are too wide to tell the types apart: 1 / sqrt 2 lies inside the
    range of kappa, and 1 inside that of the ratio, so clean niobium sits on the boundary
    between the types, where the upper field and the thermodynamic field meet."""
    depth = measured("29.1(10)", "mcfadden-2511-02913")
    coherence = measured("39.9(25)", "mcfadden-2511-02913")
    kappa = exact("0.957") * depth / coherence
    ratio = sqrt(2) * kappa
    return (
        exact("0.69") < kappa.value < exact("0.70")
        and kappa.least < sqrt(exact("1/2")) < kappa.most
        and ratio.least < 1 < ratio.most
        and exact("0.98") < ratio.value < exact("0.99")
    )


# How deep a field gets in at low temperature. The superfluid density is lambda(0)^2 / lambda(T)^2;
# warming breaks pairs, and how fast the depth grows tells whether the gap has nodes.
_PROZOROV = (
    "Prozorov and Giannetta, Supercond. Sci. Technol. 19, R41 (2006), "
    "doi:10.1088/0953-2048/19/8/R01, eqs. 12, 19, 21, 22 and 24"
)

# The gap of a weak-coupling d-wave superconductor, in units of k T_c, at its largest; fits to
# the copper oxides approximately obey it (Panagopoulos and Xiang, as cited by Prozorov and
# Giannetta).
_d_wave_gap_ratio = exact("2.14")


def superfluid_density(zero_depth, depth):
    """The share of the pairs still carrying the screening current: lambda(0)^2 / lambda(T)^2."""
    return (zero_depth / depth) ** 2


def full_gap_depth_change(gap, temperature):
    """(lambda(T) - lambda(0)) / lambda(0) for a gap that is the same in every direction:
    sqrt(pi Delta / (2 k T)) exp(-Delta / k T), exponentially small when cold."""
    x = gap / (_boltzmann * temperature)
    return sqrt(pi * x / 2) * exp(-x)


def line_node_depth_change(gap, temperature):
    """(lambda(T) - lambda(0)) / lambda(0) for a gap Delta_0 cos(2 phi), which vanishes along four
    lines: ln 2 k T / Delta_0, growing in step with the temperature."""
    return log(2) * _boltzmann * temperature / gap


def _cold(change, gap, temperature, critical_temperature):
    """The gap and T_c are above zero, and the temperature is above zero and at most T_c / 4.

    Below T_c / 4 the gap itself has hardly changed (Prozorov and Giannetta, figure 1); warmer,
    the gap shrinks and these forms no longer hold. A dirty sample also bends to T^2 below an
    impurity temperature of its own, which no argument here gives."""
    return (
        gap > 0 * gap
        and critical_temperature > quantity("0 K")
        and quantity("0 K") < temperature <= critical_temperature / 4
    )


@law(when=_cold, source=_PROZOROV)
def line_nodes_deepen_the_field_in_step_with_the_temperature(
    change, gap, temperature, critical_temperature
):
    """With a d-wave gap Delta_0 cos(2 phi), lambda grows by lambda(0) ln 2 k T / Delta_0.

    Approximate: a clean crystal with a cylindrical Fermi surface, at low temperature."""
    return agrees(change, line_node_depth_change(gap, temperature))


@law(when=_cold, source=_PROZOROV)
def a_full_gap_hides_the_change_in_depth(change, gap, temperature, critical_temperature):
    """With a gap the same in every direction, lambda grows by lambda(0) sqrt(pi Delta / (2 k T))
    exp(-Delta / k T).

    Approximate: the leading term when k T is well below the gap."""
    return agrees(change, full_gap_depth_change(gap, temperature))


@theorem
def the_pairs_thin_twice_as_fast_as_the_depth_grows():
    """When the depth grows by a small share x, the superfluid density falls by 2 x, to within
    3 x^2: rho = (1 + x)^-2."""
    x = exact("1/1000")
    rho = superfluid_density(quantity("100 nm"), quantity("100 nm") * (1 + x))
    error = rho - (1 - 2 * x)
    return 0 < error < 3 * x**2


@theorem
def a_linear_depth_shows_nodes_in_the_gap():
    """At a tenth of T_c, a full BCS gap of 1.764 k T_c lets the depth grow by only 1.2e-7 of
    itself, while a d-wave gap of 2.14 k T_c lets it grow by 3.2e-2, and twice that at twice the
    temperature. At half of T_c the gap itself has changed, and both laws refuse."""
    critical = quantity("10 K")
    cold, warm = critical / 10, critical / 5
    full = gap_ratio * _boltzmann * critical
    nodal = _d_wave_gap_ratio * _boltzmann * critical
    s_change = full_gap_depth_change(full, cold)
    d_change = line_node_depth_change(nodal, cold)
    line = line_nodes_deepen_the_field_in_step_with_the_temperature
    whole = a_full_gap_hides_the_change_in_depth
    return (
        exact("1.1e-7") < s_change < exact("1.2e-7")
        and exact("0.032") < d_change < exact("0.033")
        and agrees(line_node_depth_change(nodal, warm), 2 * d_change)
        and line(d_change, nodal, cold, critical)
        and whole(s_change, full, cold, critical)
        and not line.applies(d_change, nodal, critical / 2, critical)
        and not whole.applies(s_change, full, critical / 2, critical)
    )


@theorem
def a_junction_driven_at_10_gigahertz_steps_by_20_67_microvolts():
    """Shaikhaidarov et al. saw steps at 10 GHz of about 20.67 uV, as h f / 2e gives: 20.678.
    Half a step, 10.34 uV, is not one."""
    ten = quantity("10 GHz")
    first = shapiro_step(1, ten)
    return (
        quantity("20.67 uV") < first < quantity("20.68 uV")
        and shapiro_steps(first, 1, ten)
        and shapiro_steps(3 * first, 3, ten)
        and not shapiro_steps(first / 2, 1, ten)
    )


@theorem
def without_microwaves_there_are_no_steps():
    """Driven at 6.695 GHz the junction has steps; with the microwaves off it has none."""
    voltage = shapiro_step(1, quantity("6.695 GHz"))
    return shapiro_steps.applies(voltage, 1, quantity("6.695 GHz")) and not shapiro_steps.applies(
        voltage, 1, quantity("0 Hz")
    )


# The Pauli (Clogston-Chandrasekhar) limit: a field that acts on spin alone breaks the pairs
# once its Zeeman energy reaches gap / sqrt 2.
_bohr = use("magnetic_moments").bohr_magneton


def _pauli_range(field, gap):
    """Spin-singlet pairs in a field that acts only on spin, at zero temperature: the gap is
    above zero."""
    return gap > quantity("0 J")


def pauli_field(gap):
    """The field at which the Zeeman energy of one spin, mu_B H, reaches gap / sqrt 2.

    `gap` is the zero-temperature, zero-field gap Delta_0. At finite temperature the formula
    does not hold."""
    return gap / (sqrt(2) * _bohr)


@law(
    when=_pauli_range,
    source=(
        "Clogston, Phys. Rev. Lett. 9, 266 (1962), doi:10.1103/PhysRevLett.9.266; "
        "Chandrasekhar, Appl. Phys. Lett. 1, 7 (1962), doi:10.1063/1.1777362"
    ),
)
def clogston_chandrasekhar_limit(field, gap):
    """A field above this breaks the pairs, and the metal goes normal: the spins can no longer
    pair up in one state. It holds for spin-singlet pairs in a field that acts on spin alone,
    at zero temperature and in the weak-coupling approximation."""
    return agrees(field, pauli_field(gap))


@theorem
def weak_coupling_gives_1_86_tesla_for_each_kelvin_of_critical_temperature():
    """With the BCS gap, the Pauli field is about 1.86 T for each kelvin of T_c."""
    gap = gap_ratio * _boltzmann * quantity("1 K")
    field_per_kelvin = pauli_field(gap)
    return (
        quantity("1.85 T") < field_per_kelvin < quantity("1.87 T")
        and clogston_chandrasekhar_limit.applies(field_per_kelvin, gap)
        and not clogston_chandrasekhar_limit.applies(field_per_kelvin, quantity("0 J"))
        and clogston_chandrasekhar_limit(field_per_kelvin, gap)
        and not clogston_chandrasekhar_limit(2 * field_per_kelvin, gap)
    )

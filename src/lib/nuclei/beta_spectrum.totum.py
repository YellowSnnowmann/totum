"""How the energy of beta decay is shared, and how fast it happens (Fermi).

A neutron, or a nucleus, decays into three bodies, so the electron can carry any energy up to
a limit. The invisible rest goes to the neutrino, which is how Pauli guessed that it exists.

Energies and momenta here are in units of the electron: `total` is its energy with its mass,
divided by m c^2, and `momentum` is p / (m c).

The Gamow-Teller strength that flips a nucleon's spin as it turns over obeys the Ikeda sum
rule: beta minus less beta plus is three times the neutron excess.
"""

# Other programs of the library that this one builds on.
_calculus = use("calculus")
_constants = use("constants")
_counting = use("counting")
_decay = use("decay")
_hbar, _c = _constants.reduced_planck, _constants.speed_of_light
_interactions = use("interactions")
_isotopes = use("isotopes")
_particles = use("particles")

# The rest energy of the electron, m c^2: the unit of energy in this program.
_rest = _particles.electron.mass * _c**2

# Where the measured numbers come from.
_CODATA = use("sources").codata_2022

# The strength of the weak force at low energy, G / (hbar c)^3.
fermi_constant = measured("1.1663787(6)e-5 GeV^-2", _CODATA)

# How strongly an up quark turns into a down quark, and the pull on spin next to that on charge.
up_down_mixing = measured("0.97367(32)", "pdg-2025")
axial_ratio = measured("1.2754(13)", "pdg-2025")

# The measured mean life of a free neutron: about a quarter of an hour.
neutron_mean_life = measured("878.4(5) s", "pdg-2025")

# Photons that come and go during the decay speed it up by this factor (Czarnecki et al. 2018).
_PHOTON_CORRECTION = exact("1.0390")


def limit(energy):
    """The highest total energy of the electron, when the decay releases this much energy."""
    return 1 + energy / _rest


def pull(total, momentum, protons):
    """How much the charge of the nucleus helps a slow electron out (Fermi's function).

    This is the form for slow electrons. Give a negative number of protons for positrons.
    """
    _counting.no_truth_values(protons=protons)
    # The electric pull next to the electron's speed: large when it is slow.
    wave = 2 * pi * _constants.fine_structure * protons * total / momentum
    return wave / (1 - _calculus.exponential(-wave))


def shape(momentum, most):
    """The relative number of electrons at each momentum, leaving out the pull of the nucleus.

    It counts the ways to share the energy: p^2 for the electron times q^2 for the neutrino.
    """
    total = _calculus.root(1 + momentum * momentum)
    return momentum**2 * (most - total) ** 2


def phase_space(most, protons=0):
    """The number of ways to share the energy, summed over every momentum of the electron.

    For a light nucleus the pull is y / (1 - e^-y), which lies between 1 + y / 2 and
    1 + y / 2 + y^2 / 12 for either sign of charge. Both ends are summed, and the answer covers
    everything in between.
    """
    _counting.no_truth_values(protons=protons)
    # The fastest electron's momentum, and 2 pi alpha Z, where alpha is the
    # fine-structure constant.
    highest = sqrt(most**2 - 1)
    small = 2 * pi * _constants.fine_structure * protons

    def total(p):
        """The energy of the electron with its mass, at momentum p."""
        return _calculus.root(1 + p * p)

    def added(f):
        """The integral of f over every momentum of the electron, from rest to
        the fastest."""
        return _calculus.integral(f, exact(0), highest, pieces=8, order=8)

    plain = added(lambda p: shape(p, most))
    if not protons:
        return plain

    # With y = small * total / p, the pull lies between 1 + y / 2 and
    # 1 + y / 2 + y^2 / 12. Each term times the shape is summed on its own.
    lower = plain + small / 2 * added(lambda p: p * total(p) * (most - total(p)) ** 2)
    extra = small**2 / 12 * added(lambda p: (total(p) * (most - total(p))) ** 2)

    # The true sum lies between lower and lower + extra, so give extra / 2, give
    # or take as much.
    return lower + extra / 2 * (1 + Quantity.bounded(exact(0), (0,) * 7, exact(1)))


def _light(mean_life, most, protons, strength):
    """The nucleus has at most 10 protons, so that its pull on the electron is gentle."""
    return abs(protons) <= 10


def decay_time(most, protons, strength):
    """The mean life from Fermi's golden rule.

    `strength` is the squared size of the change inside the nucleus: 1 + 3 (axial ratio)^2 for
    a free neutron, 2 for a decay between two matching states of spin 0.
    """
    _counting.no_truth_values(protons=protons)
    # The rate grows as the square of the weak strength, and as the fifth
    # power of m c^2.
    rate = (fermi_constant * up_down_mixing) ** 2 * _rest**5 / (2 * pi**3 * _hbar)
    return 1 / (rate * strength * phase_space(most, protons) * _PHOTON_CORRECTION)


@law(
    when=_light,
    source=("Fermi, Versuch einer Theorie der Beta-Strahlen (1934), doi:10.1007/BF01351864"),
)
def fermi_rule(mean_life, most, protons, strength):
    """How fast beta decay happens follows from the energy and one universal strength.

    Approximate: to 1% for the neutron, and to 5% up to 10 protons, because the form of the pull
    used here is the one for slow electrons.
    """
    expected = decay_time(most, protons, strength)

    # Within 5%, or one part in 20.
    return abs(mean_life - expected) < expected / 20


# The highest total energy of the electron from a free neutron, from the masses
# it loses.
neutron_limit = limit(
    _interactions.energy_released(
        [_particles.neutron],
        [
            _particles.proton,
            _particles.electron,
        ],
    )
)


@theorem
def a_free_neutron_lives_as_long_as_fermi_says():
    """Nothing here is fitted to the neutron's life, yet it comes out within 1% of 878 seconds."""
    # The pull on charge counts once, and the pull on spin three times, once for
    # each direction.
    strength = 1 + 3 * axial_ratio**2
    found = decay_time(neutron_limit, 1, strength)
    return fermi_rule(neutron_mean_life, neutron_limit, 1, strength) and abs(
        found / neutron_mean_life - 1
    ) < exact("0.01")


@theorem
def the_phase_space_of_the_neutron_is_about_1_69():
    """It would be 1.636 if the proton did not pull on the electron."""
    plain, pulled = phase_space(neutron_limit), phase_space(neutron_limit, 1)
    return abs(plain - exact("1.636")) < exact("0.001") and abs(pulled - exact("1.69")) < exact(
        "0.005"
    )


@theorem
def the_bound_on_the_pull_holds():
    """Compare both ends with Fermi's function itself, at a few energies."""

    def within(momentum):
        """Fermi's function for a proton lies between the two ends."""
        total = sqrt(1 + momentum**2)
        y = 2 * pi * _constants.fine_structure * total / momentum
        return 1 + y / 2 < pull(total, momentum, 1) < 1 + y / 2 + y**2 / 12

    return all(within(exact(p)) for p in ("0.05", "0.5", "1", "2"))


@theorem
def tritium_gives_its_electron_at_most_18_6_kiloelectronvolts():
    """The very end of this spectrum is where KATRIN looks for the mass of the neutrino."""
    energy = _decay.beta_energy(_isotopes.isotope(H, 3))
    return abs(energy - quantity("18.592 keV")) < quantity("0.001 keV")


@theorem
def no_electron_comes_out_at_either_end():
    """No electrons come out at rest, nor at the very top, where the neutrino
    would get nothing.

    So the spectrum rises from zero and falls back to it, as sharing among three
    bodies does.
    """
    most = neutron_limit
    highest = sqrt(most**2 - 1)
    return agrees(shape(highest, most), 0) and shape(exact(0), most) == 0


@theorem
def oxygen_14_decays_by_the_same_strength():
    """It goes to a matching state of nitrogen-14, 2312.8 keV up, and gives a positron.

    Both states have spin 0, so only the pull on charge counts, and its square is 2. The same
    constant that fits the neutron fits a nucleus that lives for 71 seconds.
    """
    oxygen = _isotopes.isotope(O, 14)

    # The positron gets the energy left after the nitrogen is raised to its
    # matching state. The mean life is the half-life over ln 2, and -7 is the
    # charge of nitrogen, for a positron.
    energy = _decay.positron_energy(oxygen) - quantity("2312.8 keV")
    return fermi_rule(oxygen.half_life / log(2), limit(energy), -7, 2)


@theorem
def a_heavy_nucleus_is_not_covered():
    """With 55 protons the pull is too strong for the slow-electron form.

    So the rule makes no claim.
    """
    return not fermi_rule.applies(quantity("1 s"), exact(2), 55, exact(1))


# Gamow-Teller strength flips a nucleon's spin as it turns a neutron into a proton (beta minus)
# or back (beta plus). Its two totals differ by 3 (N - Z) whatever the forces between nucleons:
# the Ikeda sum rule. Configuration mixing pushes part of the strength from the giant resonance,
# below about 16 MeV of excitation, up into the continuum at 20 to 50 MeV, so a total must be
# counted at least that high (Yako et al. 2005).
_SUMMED_HIGH_ENOUGH = quantity("50 MeV")


def ikeda_sum(neutrons, protons):
    """3 (N - Z), what the beta-minus Gamow-Teller strength exceeds the beta-plus by."""
    for name, count in (("neutrons", neutrons), ("protons", protons)):
        if not isinstance(count, int) or isinstance(count, bool) or count < 0:
            raise ChemError(f"the number of {name} must be a whole number from 0 up: {count!r}")
    return 3 * (neutrons - protons)


def _counted_through_the_continuum(beta_minus, beta_plus, neutrons, protons, summed_to):
    """The strengths are counted up to at least 50 MeV of excitation, past the 20 to 50 MeV
    where configuration mixing moves strength out of the giant resonance."""
    return summed_to >= _SUMMED_HIGH_ENOUGH


@law(
    when=_counted_through_the_continuum,
    source=(
        "Ikeda, Fujii and Fujita, Phys. Lett. 3, 271 (1963); measured on 90Zr by Yako et al., "
        "Phys. Lett. B 615, 193 (2005), arXiv:nucl-ex/0411011"
    ),
)
def ikeda_sum_rule(beta_minus, beta_plus, neutrons, protons, summed_to):
    """The beta-minus Gamow-Teller strength of a nucleus less its beta-plus strength is
    3 (N - Z), `ikeda_sum`, in units in which a free neutron's decay has 3.

    The rule is exact for the whole strength; what is measured is the strength up to
    `summed_to`. Counted only through the giant resonance, below about 16 MeV, the strength
    looked about half of the rule across the periodic table in the 1980s, 61% for zirconium-90:
    the "quenching" of Gamow-Teller strength. That count is outside the range. The measurement
    errors may add up to a fifth of the rule; zirconium-90's, at three standard errors, come to
    17% of it, before the 16% of the unit cross section that scales every strength alike.
    """
    rule = ikeda_sum(neutrons, protons)
    if rule == 0:
        return agrees(beta_minus - beta_plus, rule)
    return agrees(beta_minus - beta_plus, rule, within=abs(exact(rule)) / 5)


# Zirconium-90, 50 neutrons and 40 protons, counted to 50 MeV with (p,n) and (n,p) at 300 MeV
# and the spin-monopole strength taken off (Yako et al. 2005). Each error adds the statistical,
# the decomposition and the spin-monopole errors in quadrature; the 16% unit cross section,
# common to both and left out of the paper's quenching factor too, is left out.
_zirconium_beta_minus = measured("29.3(11)", "yako-2005")
_zirconium_beta_plus = measured("2.9(6)", "yako-2005")

# The 1980s count of the beta-minus strength through the giant resonance only, below 16 MeV,
# which fixes the unit cross section (Yako et al. 2005, quoting Gaarde 1981).
_zirconium_resonance_only = measured("18.3(30)", "yako-2005")


@theorem
def zirconium_90_holds_its_sum_rule_once_the_continuum_is_counted():
    """29.3 less 2.9 is 26.4, 0.88 of the rule's 30 and within three standard errors of all of
    it. Yako et al. ascribe the tenth or so still missing to the Delta resonance, far above.

    The 18.3 of the resonance alone would not agree if it were all there is.
    """
    counted = (_zirconium_beta_minus, _zirconium_beta_plus, 50, 40, quantity("50 MeV"))
    resonance = (_zirconium_resonance_only, exact(0), 50, 40, quantity("50 MeV"))
    return ikeda_sum_rule(*counted) and not ikeda_sum_rule(*resonance)


@theorem
def a_count_that_stops_at_the_giant_resonance_is_outside_the_rule():
    """Counted to 50 MeV the rule applies; counted to 16 MeV, the top of the giant resonance,
    it does not."""
    strengths = (_zirconium_resonance_only, exact(0), 50, 40)
    return ikeda_sum_rule.applies(*strengths, quantity("50 MeV")) and not ikeda_sum_rule.applies(
        *strengths, quantity("16 MeV")
    )

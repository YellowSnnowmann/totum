"""Matter made only of protons and neutrons, as in the middle of a large nucleus, or a dead star.

Nucleons attract each other when they are close, and repel each other when they are closer still.
To work out that force for many of them from first principles takes a supercomputer. But the middle
of every large nucleus has the same density, so there the two balance. Experiments say how much
energy it takes to move away from that balance, by squeezing, or by having more neutrons than
protons. Five such numbers fix a pull that grows with the density, and a push that grows faster.

None of the five comes from stars, so `neutron_stars` can be held against what telescopes see.

Here `crowd` is the density next to that in the middle of a large nucleus. Around 1 the numbers rest
on measurements. Further up, the shape of the formula is a guess that has not been tested on Earth,
and the spread between soft and stiff matter shows how much hangs on it.

A heavy nucleus has more neutrons than protons, and they stand out past the protons in a skin. The
droplet formula of Myers and Swiatecki, as Centelles, Roca-Maza, Vinas and Warda (2009) write it,
gives the skin from the symmetry energy of the matter at two densities: in the middle, and at the
lower density that a whole nucleus has on average (`neutron_skin`). So the skin of lead measures
the same slope that sets apart soft and stiff matter.
"""

use("sources")

# Other programs of the library that this one builds on.
_binding = use("binding")
_calculus = use("calculus")
_constants = use("constants")

# The speed of light, and Planck's constant over 2 pi.
_c, _hbar = _constants.speed_of_light, _constants.reduced_planck

# The energy of particles that cannot share a state, the particles
# themselves, and `middle`.
_identical = use("identical_particles")
_particles = use("particles")
_simulation = use("simulation")

# The middle of a measured number, which leaves its error behind.
_middle = _simulation.middle
_neutron, _electron = _particles.neutron, _particles.electron

# Energies here are plain numbers of MeV. The neutron's own rest energy is about
# 940 of them.
_MEV = quantity("1 MeV")
_rest = _neutron.mass * _c**2 / _MEV

# Where the measured numbers come from.

# How many nucleons there are per volume in the middle of a large nucleus, from many models that
# were fitted to nuclei, and how much energy holds each of them.
usual_density = measured("0.155(5) fm^-3", "margueron-2018")
usual_binding = measured("15.8(3) MeV", "margueron-2018")

# How hard it is to squeeze, from nuclei that ring like a bell after a hit.
usual_stiffness = measured("240(20) MeV", "garg-colo-2018")


def _power(base, exponent):
    """The base raised to the exponent, and zero for a base of zero."""
    # With the functions of `calculus`, so that slopes can be taken.
    return _calculus.exponential(exponent * _calculus.logarithm(base)) if base else exact(0)


def matter(neutron_cost, neutron_slope, stiffness=usual_stiffness):
    """Work out the pull and the push between nucleons from what nuclei show.

    `neutron_cost` is the energy for each nucleon when all protons are turned into neutrons, and
    `neutron_slope` is three times how fast that grows with the density. `stiffness` is nine times
    the curve of the energy at its lowest point. The middles of the measured numbers are used, so no
    result that rests on this says how far the doubt about them reaches.

    Refused if the push would not outgrow the pull, as such matter falls together without end.
    """
    # The middles of the measured numbers, as plain numbers of MeV.
    density, held = _middle(usual_density), _middle(usual_binding) / _MEV
    cost, slope, hard = (_middle(x) / _MEV for x in (neutron_cost, neutron_slope, stiffness))

    # In nuclei, spins come in pairs for protons and for neutrons, so each kind has half.
    half, whole = (
        3 * _middle(_identical.fermi_energy(density * share, _neutron.mass)) / _MEV / 5
        for share in (exact("1/2"), 1)
    )

    # With E = moving u^(2/3) - pull u + push u^grows: at u = 1 it is the lowest, and -held.
    grows = (hard / 9 + 2 * half / 9) / (held + half / 3)
    if not grows > 1:
        raise ChemError(
            f"matter with a stiffness of {_middle(stiffness).show('MeV')} would pull nucleons "
            "together without end, so use a higher one"
        )

    # Even matter: the lowest point lies at u = 1, so the slope there is zero.
    push = (held + half / 3) / (grows - 1)

    # Neutrons alone: at u = 1 their energy is `cost` above that of even matter,
    # and three times its slope there is `slope`.
    lone = cost - held
    lone_push = (slope / 3 - lone + whole / 3) / (grows - 1)
    if not lone_push > 0:
        raise ChemError(
            "neutrons alone would fall together in this matter, so use a higher slope or a "
            "lower cost"
        )

    # The pull and push of even matter, and of neutrons alone, with the energy
    # of motion.
    return thing(
        "nuclear matter",
        density=density,
        grows=_middle(grows),
        moving=_middle(whole),
        pull=_middle(half + push + held),
        push=_middle(push),
        lone_pull=_middle(whole + lone_push - lone),
        lone_push=_middle(lone_push),
    )


# The two ends of what nuclei allow, which the paper gives without an error of their own, so each
# has a 1 in its last digit. The two numbers of a row go up and down together.
_low = (
    measured("30.2(1) MeV", "danielewicz-lee-2014"),
    measured("35(1) MeV", "danielewicz-lee-2014"),
)
_high = (
    measured("33.7(1) MeV", "danielewicz-lee-2014"),
    measured("70(1) MeV", "danielewicz-lee-2014"),
)

# Matter at the two ends of what nuclei allow, and the usual matter halfway
# between them.
soft, stiff = matter(*_low), matter(*_high)
_between = [(one + other) / 2 for one, other in zip(_low, _high, strict=True)]
usual = matter(*_between)


def _check(made, crowd):
    """Refuse what is not made by `matter`, and a density not above zero."""
    if getattr(made, "lone_push", None) is None:
        raise ChemError(
            f"the matter comes from `matter`, or is `soft`, `usual`, or `stiff`: {made!r}"
        )
    if not crowd > 0:
        raise ChemError(f"the density must be above zero, not {crowd}")


def energy(made, crowd, protons=0):
    """The energy of each nucleon in MeV, without that of its mass. `protons` is their share.

    Approximate: the nucleons are slow. The fastest reach half the speed of light at 6 times the
    density of nuclei, and 0.55 to 0.62 of it at 7 to 12 times. There the energy of their motion is
    up to about a tenth too high, and nothing here makes up for that. Any density is taken, also
    where the formula means nothing: `sound_is_slower_than_light` says where that begins.
    """
    _check(made, crowd)
    if not 0 <= protons <= 1:
        raise ChemError(f"the share of protons must be from 0 to 1, not {protons}")
    return _energy(made, crowd, protons)


def _energy(made, crowd, protons=0):
    """The same without the checks, as `calculus` puts more than plain numbers into it."""
    # 1 for equal numbers, and 0 for neutrons alone; the pull and the push are
    # blended by it. Each kind fills its own states, so the energy of motion is
    # a sum over the two.
    mixed = 4 * protons * (1 - protons)
    moving = made.moving * (_power(protons, exact("5/3")) + _power(1 - protons, exact("5/3")))
    pull = mixed * made.pull + (1 - mixed) * made.lone_pull
    push = mixed * made.push + (1 - mixed) * made.lone_push
    return moving * _power(crowd, exact("2/3")) - pull * crowd + push * _power(crowd, made.grows)


def neutron_push(made, crowd):
    """How hard neutrons alone push back, in MeV for each neutron: the pressure over the density.

    Like `energy`, it takes any density.
    """
    _check(made, crowd)

    # The density times the slope of the energy of neutrons alone, term by term.
    return (
        2 * made.moving * _power(crowd, exact("2/3")) / 3
        - made.lone_pull * crowd
        + made.grows * made.lone_push * _power(crowd, made.grows)
    )


def pressure(made, crowd):
    """The pressure of neutrons alone. Like `energy`, it takes any density."""
    # Times the number of neutrons per volume.
    return neutron_push(made, crowd) * crowd * made.density * _MEV


def sound_speed_squared(made, crowd):
    """How fast sound runs through neutrons, squared, next to the speed of light.

    It may come out above 1, which is how `sound_is_slower_than_light` knows where to stop.
    """
    _check(made, crowd)

    # How fast the pressure grows with the density, over how fast the energy per
    # volume grows, with the mass of the neutrons counted in it.
    stiff_ = (
        10 * made.moving * _power(crowd, exact("2/3")) / 9
        - 2 * made.lone_pull * crowd
        + made.grows * (made.grows + 1) * made.lone_push * _power(crowd, made.grows)
    )
    return stiff_ / (_rest + energy(made, crowd) + neutron_push(made, crowd))


def proton_share(made, crowd):
    """The share of protons once neutrons have decayed as far as they can, with their electrons.

    A neutron turns into a proton and an electron as long as that frees energy. The electrons fill
    up from the lowest state, until one more costs as much as it frees. Muons are left out. The
    share is found to within 0.00002, and one under 0.0002 counts as none.
    """
    _check(made, crowd)
    crowd = _middle(crowd)

    # hbar c, in MeV fm: the energy of an electron fast enough that its mass
    # hardly counts.
    edge = _middle(_hbar * _c / _MEV / quantity("1 fm"))

    def frees(share):
        """Turning a neutron into a proton here frees more than it costs.

        The cost is that of the new electron.
        """
        # The energy freed per neutron turned, from the slope of the energy with
        # the share.
        step = exact("1/10000")
        gain = (_energy(made, crowd, share - step) - _energy(made, crowd, share + step)) / (
            2 * step
        )

        # The newest electron sits on top of all the others, at
        # hbar c (3 pi^2 n)^(1/3).
        count = 3 * pi**2 * made.density * crowd * share * quantity("1 fm^3")
        electron = edge * _power(count, exact("1/3"))
        return _middle(gain - electron) > 0

    # Halve the range 14 times, keeping the side where the answer lies.
    low, high = exact("1/5000"), exact("1/2") - exact("1/5000")
    if not frees(low):
        return exact(0)
    for _ in range(14):
        share = (low + high) / 2
        low, high = (share, high) if frees(share) else (low, share)
    return (low + high) / 2


def _matter_at_a_density(made, crowd):
    """The matter is made by `matter`, or is `soft`, `usual`, or `stiff`, and the density is above
    zero.
    """
    return getattr(made, "lone_push", None) is not None and crowd > 0


@law(
    when=_matter_at_a_density,
    source=(
        "Bedaque and Steiner, Sound Velocity Bound and Neutron Stars (2015), "
        "doi:10.1103/PhysRevLett.114.031103"
    ),
)
def sound_is_slower_than_light(made, crowd):
    """Nothing that is squeezed may answer faster than light.

    A push that grows faster than the density must break this somewhere, and there the formula
    has stopped describing anything. So this says how far it can be used at most.
    """
    return sound_speed_squared(made, crowd) < 1


@theorem
def equal_numbers_rest_at_the_density_of_nuclei():
    """The formula gives back the three numbers of even matter: where it rests, how deep, how hard.

    The slope and the curve are worked out from `energy` by `calculus`, which knows no formula here.
    """

    def even(crowd):
        """The energy of matter with equal numbers of protons and neutrons."""
        return _energy(usual, crowd, exact("1/2"))

    # The slope must be zero, the depth 15.8 MeV, and nine times the curve
    # 240 MeV.
    flat = _calculus.slope(even, exact(1))
    curve = _calculus.slope(even, exact(1), times=2)
    return (
        abs(flat) < exact("0.001")
        and abs(-even(exact(1)) * _MEV / _middle(usual_binding) - 1) < exact("0.0001")
        and abs(9 * curve * _MEV / _middle(usual_stiffness) - 1) < exact("0.0001")
    )


@theorem
def neutrons_cost_what_nuclei_say():
    """This alone sets soft, usual, and stiff matter apart, so each is held to its own numbers.

    The cost is the energy with neutrons only, less that with equal numbers. Its slope is taken by
    `calculus`, which does not know how `matter` found the pull and the push.
    """

    def holds(made, cost, slope):
        """Neutrons alone cost `cost` here, and 3 times its slope is `slope`."""

        def more(crowd):
            """How much more energy neutrons alone have than equal numbers."""
            return _energy(made, crowd) - _energy(made, crowd, exact("1/2"))

        steep = 3 * _calculus.slope(more, exact(1))
        return abs(more(exact(1)) * _MEV / _middle(cost) - 1) < exact("0.0001") and abs(
            steep * _MEV / _middle(slope) - 1
        ) < exact("0.0001")

    return holds(soft, *_low) and holds(stiff, *_high) and holds(usual, *_between)


@theorem
def the_push_is_the_slope_of_the_energy():
    """For neutrons alone, at the usual density and at four times that."""

    def holds(crowd):
        """`neutron_push` agrees with u times the slope of the energy."""
        by_slope = crowd * _calculus.slope(lambda x: _energy(usual, x), crowd)
        return abs(by_slope / neutron_push(usual, crowd) - 1) < exact("0.0001")

    return holds(exact(1)) and holds(exact(4))


@theorem
def the_drop_formula_found_the_same_binding():
    """Its first number, for a nucleus without surface or charge, is 15.75 MeV per nucleon.

    It was fitted to the masses of nuclei, as this was, so the two are not fully independent.
    """
    # A lump of a million million nucleons, half of them protons.
    many, large = exact(10) ** 12, exact(10) ** 12 // 2

    # Without the charge, which would tear such a lump apart, and with next to no surface.
    charge = exact("0.711") * large * (large - 1) / _power(many, exact("1/3")) * _MEV
    return agrees((_binding.estimated_binding(large, many) + charge) / many, usual_binding)


@theorem
def neutrons_alone_never_hold_together():
    """They push back at every density tried, so there is no nucleus of neutrons only.

    What holds a neutron star together is gravity.
    """
    # From a tenth of the density of nuclei to five times it, for all three
    # kinds of matter.
    return all(
        neutron_push(made, exact(n) / 10) > 0
        for made in (soft, usual, stiff)
        for n in (1, 2, 3, 5, 7, 10, 20, 50)
    )


@theorem
def the_force_first_helps_squeezing_and_then_resists_it():
    """Next to neutrons that only avoid each other's states, they push less at half the density of
    nuclei, and over twice as hard at four times that density."""

    def free(crowd):
        """The push of neutrons with no force between them.

        They only avoid each other's states.
        """
        return 2 * usual.moving * _power(crowd, exact("2/3")) / 3

    thin, dense = exact("1/2"), exact(4)
    return neutron_push(usual, thin) < free(thin) and (neutron_push(usual, dense) > 2 * free(dense))


@theorem
def one_in_twenty_is_a_proton():
    """At the density of nuclei. A lone neutron decays, but here the electrons have no room left."""
    return all(exact("0.03") < proton_share(made, 1) < exact("0.06") for made in (soft, stiff))


@theorem
def the_speed_of_sound_needs_matter_and_a_density():
    """No matter and no density are refused, which is not the same as sound outrunning light."""
    return sound_is_slower_than_light.applies(stiff, exact(9)) and not any(
        sound_is_slower_than_light.applies(*case)
        for case in ((stiff, exact(0)), (exact(1), exact(9)))
    )


@theorem
def the_formula_breaks_down_when_sound_outruns_light():
    """For stiff matter between 9 and 12 times the density of nuclei."""
    return sound_is_slower_than_light(stiff, exact(9)) and (
        not sound_is_slower_than_light(stiff, exact(12))
    )


# --- The neutron skin of a heavy nucleus ----------------------------------------------------

_CENTELLES = (
    "Centelles, Roca-Maza, Vinas and Warda, PRL 102, 122502 (2009), arXiv:0806.2886, equations 1 to"
    " 4, from the droplet model of Myers and Swiatecki"
)

# e^2 = alpha hbar c, in MeV fm, for the push of the protons on each other.
_charge2 = _middle(_constants.fine_structure * _hbar * _c / _MEV / quantity("1 fm"))

# Centelles and others find that a nucleus of 208 nucleons has the symmetry energy of matter at
# 0.1 nucleons per fm^3, in each of the models of their table 1, from 0.093 to 0.105.
_LEAD_DENSITY = quantity("0.1 fm^-3")


def symmetry_energy(made, crowd):
    """How much more energy, for each nucleon, neutrons alone have than equal numbers, in MeV.

    At the density of nuclei it is the `neutron_cost` that `matter` was made from."""
    _check(made, crowd)
    return _energy(made, crowd) - _energy(made, crowd, exact("1/2"))


def _cube_root(number):
    """The cube root of a number above zero."""
    return _power(number, exact("1/3"))


def nucleon_radius():
    """The radius r0 of the room of each nucleon in the middle of a nucleus, in fm: 4/3 pi r0^3 is
    one over the density, so a nucleus of A of them has the radius r0 A^(1/3)."""
    return _cube_root(3 / (4 * pi * _middle(usual_density) * quantity("1 fm^3")))


def nucleus_density(nucleons):
    """The density at which matter has the symmetry energy of a nucleus of this many nucleons, next
    to that in the middle of a large nucleus.

    1 - 1 / (1 + c A^(1/3)), with c set so that 208 nucleons give 0.1 fm^-3 (Centelles and others,
    equation 4). Smaller nuclei have more of their nucleons near the surface, where the density
    falls, and so a lower one."""
    share = _LEAD_DENSITY / _middle(usual_density)
    c = (1 / (1 - share) - 1) / _cube_root(208)
    return 1 - 1 / (1 + c * _cube_root(nucleons))


def droplet_skin(neutrons, protons, bulk, nucleus):
    """The neutron skin R_n - R_p of a nucleus, from the symmetry energy J of matter and a_sym of
    the nucleus, both in MeV (Centelles and others, equations 2 and 3).

    The surfaces of the neutrons and of the protons lie t = (2 r0 / 3 J)(J - a_sym) A^(1/3)
    (I - I_C) apart, with I = (N - Z) / A and I_C = e^2 Z / (20 J R) for the push of the protons,
    and R = r0 A^(1/3). The root mean squares of the radii then differ by sqrt(3/5)(t - e^2 Z /
    (70 J)). Both surfaces are taken to be as wide, as in the droplet model; Centelles and others
    find that a difference in width adds 0.15 to 0.31 fm times I in the models they tried."""
    nucleons = neutrons + protons
    size, root = nucleon_radius(), _cube_root(nucleons)
    excess = (neutrons - protons) / nucleons
    coulomb = _charge2 * protons / (20 * bulk * size * root)
    apart = 2 * size / (3 * bulk) * (bulk - nucleus) * root * (excess - coulomb)
    return sqrt(exact("3/5")) * (apart - _charge2 * protons / (70 * bulk)) * quantity("1 fm")


def neutron_skin(made, neutrons, protons):
    """The neutron skin of a nucleus in this matter, by the droplet formula."""
    nucleons = neutrons + protons
    return droplet_skin(
        neutrons,
        protons,
        symmetry_energy(made, exact(1)),
        symmetry_energy(made, nucleus_density(nucleons)),
    )


def _a_heavy_nucleus(skin, neutrons, protons, bulk, nucleus):
    """The nucleus has from 40 to 238 nucleons and no fewer neutrons than protons, and its symmetry
    energy is above zero and below that of matter.

    The droplet formula is a series in A^(-1/3), for a surface thin next to the radius, and
    Centelles and others hold it to the nuclei from 40 to 238 nucleons. Oxygen 16 is refused:
    with 16 nucleons A^(-1/3) is 0.4, too large for the first terms of the series to be enough."""
    return (
        isinstance(neutrons, int)
        and isinstance(protons, int)
        and 40 <= neutrons + protons <= 238
        and neutrons >= protons > 0
        and 0 < nucleus < bulk
    )


@law(when=_a_heavy_nucleus, source=_CENTELLES)
def droplet_neutron_skin(skin, neutrons, protons, bulk, nucleus):
    """The neutrons of a heavy nucleus stand out past its protons by the droplet formula.

    Neutrons pay the symmetry energy where they are many. Near the surface the matter is thinner
    and the symmetry energy lower, so the extra neutrons gather there, the more so the faster the
    symmetry energy falls with the density. The push of the protons on each other moves them out
    too and takes a little off."""
    return agrees(skin, droplet_skin(neutrons, protons, bulk, nucleus))


@theorem
def matter_that_nuclei_allow_gives_lead_the_same_symmetry_energy():
    """Soft, usual and stiff matter have symmetry energies 3.5 MeV apart at the density of nuclei,
    30.2 and 33.7 MeV at the ends. At 0.1 fm^-3, where lead's lies, they are within 0.2 MeV of
    24.6: all the matter that nuclei allow crosses there, as Centelles and others find for their
    models. That lies in the 23.3 to 24.9 MeV that they cite from the giant dipole resonance of
    lead."""
    lead = nucleus_density(208)
    ends = [symmetry_energy(made, exact(1)) for made in (soft, stiff)]
    inside = [symmetry_energy(made, lead) for made in (soft, usual, stiff)]
    return (
        abs(ends[1] - ends[0] - exact("3.5")) < exact("0.01")
        and max(inside) - min(inside) < exact("0.2")
        and all(exact("23.3") < x < exact("24.9") for x in inside)
    )


@theorem
def the_skin_grows_with_the_slope_of_the_symmetry_energy():
    """J - a_sym is L epsilon (1 - epsilon K_sym / (2 L)) for a symmetry energy J - L epsilon +
    K_sym epsilon^2 / 2 near the density of nuclei, with epsilon = (1 - rho / rho_0) / 3
    (Centelles and others, equation 5). So the skin goes with the slope L, and lead's is 0.079 fm
    in soft matter, 0.110 in usual and 0.138 in stiff."""
    bulk, slope, curve = unknown("J"), unknown("L", above=0), unknown("K")
    epsilon = unknown("epsilon", above=0)
    with given(
        example=[
            bulk == exact(32),
            slope == exact(50),
            curve == exact(-100),
            epsilon == exact("1/9"),
        ]
    ):
        series = show(
            bulk - (bulk - slope * epsilon + curve * epsilon**2 / 2)
            == slope * epsilon * (1 - epsilon * curve / (2 * slope))
        )
    lead = [neutron_skin(made, 126, 82) for made in (soft, usual, stiff)]
    fm = quantity("1 fm")
    return (
        series
        and lead[0] < lead[1] < lead[2]
        and abs(lead[0] - exact("0.079") * fm) < quantity("0.001 fm")
        and abs(lead[2] - exact("0.138") * fm) < quantity("0.001 fm")
    )


@theorem
def prex_2_finds_more_skin_on_lead_than_the_droplet_gives_in_any_matter_that_nuclei_allow():
    """Parity-violating electron scattering gives lead 208 a skin of 0.283(71) fm (PREX-2, 2021).
    The droplet formula gives 0.079 to 0.138 fm, so each of soft, usual and stiff matter lies more
    than 2 and fewer than 3 standard errors below it: stiff by 2.0, soft by 2.9. A difference in
    the widths of the two surfaces, 0.03 to 0.07 fm in lead by Centelles and others, would not
    close the gap to the middle."""
    seen = measured("0.283(71) fm", "adhikari-2021-prex-2")
    one = _middle(seen) * seen.error / seen.value / 3
    below = [_middle(seen) - neutron_skin(made, 126, 82) for made in (soft, usual, stiff)]
    return all(2 * one < gap < 3 * one for gap in below)


@theorem
def crex_finds_on_calcium_48_the_skin_that_the_droplet_gives():
    """Calcium 48 has a skin of 0.121 fm, with errors of 0.026 from the experiment and 0.024 from
    the model (CREX, 2022). The droplet formula gives 0.083 fm in soft matter, 0.100 in usual and
    0.116 in stiff, each closer to it than the two errors added."""
    seen = _middle(measured("0.121(26) fm", "adhikari-2022-crex"))
    errors = quantity("0.026 fm") + quantity("0.024 fm")
    return all(abs(neutron_skin(made, 28, 20) - seen) < errors for made in (soft, usual, stiff))


@theorem
def the_droplet_skin_holds_for_lead_and_not_for_oxygen():
    """Lead 208 is in the range of the droplet formula and its skin there is the law's. Oxygen 16 is
    refused: 16 nucleons are too few for the series in A^(-1/3)."""
    bulk, lead = symmetry_energy(usual, exact(1)), symmetry_energy(usual, nucleus_density(208))
    skin = droplet_skin(126, 82, bulk, lead)
    oxygen = symmetry_energy(usual, nucleus_density(16))
    return (
        droplet_neutron_skin.applies(skin, 126, 82, bulk, lead)
        and droplet_neutron_skin(skin, 126, 82, bulk, lead)
        and not droplet_neutron_skin.applies(droplet_skin(8, 8, bulk, oxygen), 8, 8, bulk, oxygen)
    )

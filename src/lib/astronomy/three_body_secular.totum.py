"""A wide third body, averaged over many orbits, trades an inner orbit's tilt for its stretch.

A planet or a star that circles one member of a wide pair on a tilted orbit does not keep its
shape. Averaged over both orbits, the outer body's pull feeds the inner orbit's tilt into its
eccentricity and back: the orbit stretches as it settles towards the outer plane, and rounds again
as it tilts away. Kozai (1962) found this for asteroids pushed by Jupiter and Lidov (1962) for
satellites, and it is why a planet on a tilted wide orbit can end up skimming its star. The cycle
only runs if the orbit starts tilted by more than about 39 degrees from the outer plane.

Everything here is the quadrupole order of the averaged pull, with the inner body too light to
count (the test-particle limit) and the outer orbit circular. Outside that limit the inner orbit's
own share of the angular momentum matters, the part of it along the outer orbit stops being
conserved, and the eccentric Kozai-Lidov effect can turn the orbit right over; none of that is
here. The tilt is given throughout as its cosine, which is what the averaged motion is rational
in, and the claims are made about squares, because the conserved quantity itself carries a square
root and would not be exact.

The averaged energy itself is here too, in the vector form of Katz, Dong and Malhotra (2011),
Phi = 1 - 6 e^2 - 3 j_z^2 + 15 e_z^2, and in the elements of Kozai: eta = sqrt(1 - e^2), the inner
orbit's spin over that of a round orbit of the same size; h = eta cos i, its part along the outer
orbit's axis; and sin omega, for the closest point measured from the line of nodes. Its unit is
G m3 a^2 / (8 a3^3 (1 - e3^2)^(3/2)). So are its slopes, written out, and the motion they give by
Hamilton's equations in Delaunay's elements: eta' = -k Phi_omega, omega' = k Phi_eta and
Omega' = k Phi_h, with k = G m3 a^2 / (8 a3^3 (1 - e3^2)^(3/2) sqrt(G (m1 + m2) a)) (Holman, Touma
and Tremaine 1997). The energy is held against the mean, over both orbits, of the quadrupole term
of `far_body_tides` at each point; that is where it comes from.

What this does not do: it is checked against the closed forms of the paper it comes from and
against the mean of the pointwise tide, and not against an observed triple or against the
unaveraged three bodies of `interacting_bodies`. One cycle runs over thousands of inner orbits,
which is far too long to follow step by step here, so no `@reduction` holds the averaged motion
against the motion it replaces. For the Moon the first order is not enough: it turns the perigee
half as fast as it is seen to turn.
"""

_tides = use("far_body_tides")
use("sources")
_ESPENAK = "espenak-moon-orbit"

# cos^2 of the tilt that the cycle needs, from Naoz (2016) eq. (21). The angles themselves,
# 39.2 and 140.77 degrees, are the Kozai angles.
kozai_tilt_squared = exact("3/5")


def _a_cosine(**named):
    """Refuse a tilt that is not the cosine of an angle."""
    for name, value in named.items():
        if not -1 <= value <= 1:
            raise ChemError(f"the {name.replace('_', ' ')} is a cosine, from -1 to 1, not {value}")


def _an_eccentricity(**named):
    """Refuse an eccentricity that is not that of a closed orbit."""
    for name, value in named.items():
        if not 0 <= value < 1:
            raise ChemError(
                f"the {name.replace('_', ' ')} is that of a closed orbit, from 0 below 1,"
                f" not {value}"
            )


def tilt_constant(eccentricity, tilt):
    """The square of what the cycle keeps: (1 - e^2) cos^2 i.

    Naoz (2016) eq. (17) keeps sqrt(1 - e^2) cos i, the part of the inner orbit's angular momentum
    along the outer orbit. That root is not exact, so claims are made about this square of it.
    """
    _an_eccentricity(eccentricity=eccentricity)
    _a_cosine(tilt=tilt)
    return (1 - eccentricity**2) * tilt**2


def greatest_eccentricity_squared(start_tilt):
    """The square of the furthest an orbit that starts round is stretched: 1 - (5/3) cos^2 i_0.

    Naoz (2016) eq. (20), for an orbit that starts round with its closest point along the line of
    nodes. The eccentricity itself is a square root, which is not exact, so claims are made about
    this. It is negative, and the cycle does not run, for a tilt whose cosine squared is above 3/5.
    """
    _a_cosine(start_tilt=start_tilt)
    return 1 - 5 * start_tilt**2 / 3


def _two_moments_of_one_cycle(eccentricity, tilt, start_eccentricity, start_tilt):
    """Both eccentricities are those of a closed orbit, from 0 below 1, and both tilts are
    cosines, from -1 to 1.
    """
    return (
        0 <= eccentricity < 1
        and 0 <= start_eccentricity < 1
        and -1 <= tilt <= 1
        and -1 <= start_tilt <= 1
    )


@law(
    when=_two_moments_of_one_cycle,
    source=(
        "Naoz, The Eccentric Kozai-Lidov Effect and Its Applications (2016), "
        "doi:10.1146/annurev-astro-081915-023315, eq. (17)"
    ),
)
def a_cycle_trades_tilt_for_stretch(eccentricity, tilt, start_eccentricity, start_tilt):
    """Through the cycle (1 - e^2) cos^2 i does not change: an orbit buys stretch with tilt.

    So the orbit is at its most stretched just as it is at its least tilted. For the test-particle
    limit at quadrupole order, with the outer orbit circular; outside it this is not conserved.
    """
    return agrees(tilt_constant(eccentricity, tilt), tilt_constant(start_eccentricity, start_tilt))


def _tilted_enough_to_run(greatest, start_tilt):
    """The orbit is tilted far enough for the cycle to run, so the cosine of the starting tilt
    squared is under 3/5, and the greatest eccentricity is that of a closed orbit, from 0 below 1.
    """
    return -1 <= start_tilt <= 1 and start_tilt**2 < kozai_tilt_squared and 0 <= greatest < 1


@law(
    when=_tilted_enough_to_run,
    source=(
        "Naoz, The Eccentric Kozai-Lidov Effect and Its Applications (2016), "
        "doi:10.1146/annurev-astro-081915-023315, eq. (20)"
    ),
)
def a_round_start_fixes_the_greatest_stretch(greatest, start_tilt):
    """An orbit that starts round stretches to e^2 = 1 - (5/3) cos^2 i_0 and no further.

    For an orbit that starts round with its closest point along the line of nodes; starting with
    some stretch already, or at another angle, the cycle reaches somewhere else.
    """
    return agrees(greatest**2, greatest_eccentricity_squared(start_tilt))


@theorem
def the_cycle_needs_a_tilt_of_39_2_degrees():
    """The Kozai angles: cos^2 i = 3/5 is 39.2 and 140.77 degrees, as Naoz (2016) eq. (21) says.

    Totum has no inverse cosine, so each quoted angle is bracketed instead: the cosine squared is
    taken at both ends of the rounding of the figure in the paper, 39.2 give or take half of the
    last digit and 140.77 give or take half of its last, and 3/5 is shown to lie between them.
    Right at the critical tilt an orbit that starts round stays round, and beyond it the cycle has
    no greatest stretch to reach, so the law refuses the case.
    """
    half_circle = 180

    # 39.2 degrees, at the half-digit each side of the figure as the paper quotes it. The cosine
    # squared falls as the angle grows, so the wider angle gives the smaller value.
    near_small = cos(exact("39.25") * pi / half_circle) ** 2
    near_large = cos(exact("39.15") * pi / half_circle) ** 2

    # 140.77 degrees, the same way. Past the critical angle the cosine grows in size again, so
    # here it is the wider angle that gives the larger value.
    far_small = cos(exact("140.765") * pi / half_circle) ** 2
    far_large = cos(exact("140.775") * pi / half_circle) ** 2

    brackets = (
        near_small.most < kozai_tilt_squared < near_large.least
        and far_small.most < kozai_tilt_squared < far_large.least
    )

    # At the critical tilt an orbit that starts round stays round. Its cosine is the root of 3/5,
    # which is not exact, so the greatest stretch there is only shown to be consistent with zero.
    stays_round = agrees(greatest_eccentricity_squared(sqrt(kozai_tilt_squared)), 0)

    # Tilted further than that, at a cosine of 1/2, the orbit does stretch, to 7/12.
    inside = a_round_start_fixes_the_greatest_stretch(sqrt(exact("7/12")), exact("1/2"))

    return (
        brackets
        and stays_round
        and inside
        and not a_round_start_fixes_the_greatest_stretch(0, exact("1/2"))
        and not a_round_start_fixes_the_greatest_stretch.applies(0, exact("4/5"))
    )


@theorem
def an_orbit_that_starts_round_is_most_stretched_at_the_kozai_angle():
    """Whatever tilt it starts from, a round orbit reaches its greatest stretch at cos^2 i = 3/5.

    This holds the two laws against each other. Keeping (1 - e^2) cos^2 i from a round start gives
    cos^2 i_0, and eq. (20) gives 1 - e_max^2 = (5/3) cos^2 i_0, so the tilt at the greatest
    stretch is 3/5 exactly and does not depend on where the cycle began. Checked at three starting
    tilts, with the perpendicular case, where the orbit stretches all the way to a fall straight
    in, shown to be refused as an orbit that is no longer closed.
    """
    for start_tilt in (exact("1/2"), exact("3/5"), exact("1/5")):
        greatest_squared = greatest_eccentricity_squared(start_tilt)

        # The tilt at the greatest stretch, from what the cycle keeps.
        kept = tilt_constant(0, start_tilt)
        tilt_there_squared = kept / (1 - greatest_squared)
        if tilt_there_squared != kozai_tilt_squared:
            return False

        # The two laws agree about that moment.
        greatest = sqrt(greatest_squared)
        if not a_round_start_fixes_the_greatest_stretch(greatest, start_tilt):
            return False
        if not a_cycle_trades_tilt_for_stretch(greatest, sqrt(tilt_there_squared), 0, start_tilt):
            return False

    # Straight up from the outer plane the orbit stretches to a fall straight in, which is no
    # longer a closed orbit, so neither law will take that moment.
    return (
        greatest_eccentricity_squared(0) == 1
        and not a_round_start_fixes_the_greatest_stretch.applies(1, 0)
        and not a_cycle_trades_tilt_for_stretch.applies(1, 0, 0, 0)
    )


# ---- The averaged energy, its slopes and its motion ----


def secular_energy(stretch_squared, spin_along_squared, stretch_along_squared):
    """The quadrupole tide of a far body, averaged over both orbits: 1 - 6 e^2 - 3 j_z^2 + 15 e_z^2.

    `stretch_squared` is e^2, the inner orbit's eccentricity squared; `spin_along_squared` is
    j_z^2, with j_z = sqrt(1 - e^2) cos i the inner orbit's spin along the outer orbit's axis per
    that of a round orbit; and `stretch_along_squared` is e_z^2 = e^2 sin^2 i sin^2 omega. Only the
    squares enter, so no root is needed. The unit is G m3 a^2 / (8 a3^3 (1 - e3^2)^(3/2)), per unit
    of the inner pair's reduced mass. It holds at quadrupole order, for an inner body too light to
    count, and when both orbits are averaged: the outer one far and quick against the time the
    inner one takes to change (Katz, Dong and Malhotra 2011; Kozai 1962; Lidov 1962). Exact, for
    numbers and for unknowns.
    """
    return 1 - 6 * stretch_squared - 3 * spin_along_squared + 15 * stretch_along_squared


def secular_energy_in_elements(spin, spin_along_squared, turn_sine):
    """The averaged energy in Kozai's elements, -5 + 6 eta^2 - 3 h^2 + 15 e^2 (1 - h^2 / eta^2) S^2.

    `spin` is eta = sqrt(1 - e^2), above zero; `spin_along_squared` is h^2, with h = eta cos i;
    `turn_sine` is S = sin omega. It is `secular_energy` with e^2 = 1 - eta^2 and e_z^2 =
    e^2 sin^2 i S^2, where sin^2 i = 1 - h^2 / eta^2. Same unit and the same range.
    """
    stretch_squared = 1 - spin**2
    tilt_sine_squared = 1 - spin_along_squared / spin**2
    return secular_energy(
        stretch_squared, spin_along_squared, stretch_squared * tilt_sine_squared * turn_sine**2
    )


def spin_slope(spin, spin_along_squared, turn_sine):
    """How the averaged energy changes with eta while h and omega stay: Phi_eta.

    It is 12 eta + 30 S^2 (h^2 / eta^3 - eta), with the arguments of `secular_energy_in_elements`.
    Written out; `the_slopes_are_the_energys_own` shows that it is that energy's derivative for
    every case.
    """
    return 12 * spin + 30 * turn_sine**2 * (spin_along_squared / spin**3 - spin)


def turn_slope(spin, spin_along_squared, turn_sine, turn_cosine):
    """How the averaged energy changes with omega: Phi_omega = 30 (1 - eta^2)(1 - h^2 / eta^2) S C.

    `turn_cosine` is C = cos omega. Written out, as `spin_slope` is.
    """
    return 30 * (1 - spin**2) * (1 - spin_along_squared / spin**2) * turn_sine * turn_cosine


def node_slope(spin, spin_along, turn_sine):
    """How the averaged energy changes with h while eta and omega stay: Phi_h.

    It is -6 h - 30 h S^2 (1 - eta^2) / eta^2. Here `spin_along` is h itself, not its square.
    Written out, as `spin_slope` is. It turns the line of nodes.
    """
    return -6 * spin_along - 30 * spin_along * turn_sine**2 * (1 - spin**2) / spin**2


def secular_motion(spin, spin_along_squared, turn_sine, turn_cosine, pace):
    """How eta, sin omega and cos omega change under the averaged tide: rates for `lasts` or `goes`.

    eta' = -k Phi_omega and omega' = k Phi_eta, Hamilton's equations in Delaunay's elements, with
    omega carried by its sine and cosine (S' = C omega', C' = -S omega'). `pace` is k = G m3 a^2 /
    (8 a3^3 (1 - e3^2)^(3/2) sqrt(G (m1 + m2) a)), above zero for time that runs forwards. h does
    not change, and the node turns at Omega' = k Phi_h, which no rate here needs. Pass unknowns.
    """
    turn_rate = pace * spin_slope(spin, spin_along_squared, turn_sine)
    return [
        (spin, -pace * turn_slope(spin, spin_along_squared, turn_sine, turn_cosine)),
        (turn_sine, turn_cosine * turn_rate),
        (turn_cosine, -turn_sine * turn_rate),
    ]


def _averaged_by_sampling(eccentricity, tilt, turn):
    """Put the inner body at 6 points of its orbit and the far body at 4 points of its circle,
    and average the quadrupole term of far_body_tides over all 24 pairs, each inner point weighted
    by the time spent there.
    """
    tilt_sine, spin = sqrt(1 - tilt**2), sqrt(1 - eccentricity**2)
    closest = (cos(turn), sin(turn) * tilt, sin(turn) * tilt_sine)
    across = (-sin(turn), cos(turn) * tilt, cos(turn) * tilt_sine)
    total = 0
    for j in range(6):
        # Even steps of the eccentric anomaly E, each weighted by 1 - e cos E, the time it takes.
        angle = 2 * pi * j / 6
        place = [
            (cos(angle) - eccentricity) * closest[i] + spin * sin(angle) * across[i]
            for i in range(3)
        ]
        weight = 1 - eccentricity * cos(angle)
        for k in range(4):
            far_angle = 2 * pi * k / 4
            towards = (cos(far_angle), sin(far_angle), 0)
            along = sum(place[i] * towards[i] for i in range(3))
            inner = sum(place[i] ** 2 for i in range(3))
            total = total + weight * _tides.multipole(2, along, inner, 1)
    # The tide is -G m3 r^2 P_2 / a3^3 at each point; in the unit of the averaged energy, -8 times.
    return -8 * total / 24


def _a_closed_tilted_orbit(eccentricity, tilt, turn):
    """The eccentricity is that of a closed orbit, from 0 below 1, and the tilt is a cosine, from -1
    to 1.
    """
    return 0 <= eccentricity < 1 and -1 <= tilt <= 1


@reduction(
    of=_averaged_by_sampling,
    when=_a_closed_tilted_orbit,
    # A round orbit in the outer plane; a tilted stretched one; one across the outer plane and
    # nearly a line; one tilted backwards; and one at the critical tilt of the cycle.
    tried=[
        (exact(0), exact(1), 0 * pi),
        (exact("1/2"), exact("1/2"), pi / 3),
        (exact("9/10"), exact(0), pi / 2),
        (exact("3/10"), exact("-4/5"), exact(1)),
        (exact("3/5"), exact("4/5"), pi / 4),
    ],
    within=exact("1e-12"),
)
def averaged_energy(eccentricity, tilt, turn):
    """The averaged energy of an inner orbit of eccentricity e, tilt cosine cos i and turn omega.

    `secular_energy` with e^2, j_z^2 = (1 - e^2) cos^2 i and e_z^2 = e^2 (1 - cos^2 i) sin^2 omega.
    The mean of the pointwise quadrupole over both orbits is a trigonometric sum of low degree, so
    the 24 points give it exactly, and the two differ by the rounding of sines and cosines alone.
    """
    stretch_squared = eccentricity**2
    return secular_energy(
        stretch_squared,
        (1 - stretch_squared) * tilt**2,
        stretch_squared * (1 - tilt**2) * sin(turn) ** 2,
    )


_eta, _h = unknown("eta", above=0), unknown("h")
_s, _c = unknown("S"), unknown("C")


@theorem
def the_slopes_are_the_energys_own():
    """The three slopes are the averaged energy's own derivatives, for every eta, h and omega.

    `change` takes them from the energy: in eta and in h with the others held, and in omega with
    S' = C and C' = -S. eta is above zero.
    """
    energy = secular_energy_in_elements(_eta, _h**2, _s)
    return (
        show(change(energy, [(_eta, 1)]) == spin_slope(_eta, _h**2, _s))
        and show(change(energy, [(_h, 1)]) == node_slope(_eta, _h, _s))
        and show(change(energy, [(_s, _c), (_c, -_s)]) == turn_slope(_eta, _h**2, _s, _c))
    )


@theorem
def the_motion_has_the_published_rates():
    """The rates of omega and of e are those of Holman, Touma and Tremaine (1997), for every case.

    In the unit 8 k: omega' = 6 [2 (1 - e^2) + 5 sin^2 omega (e^2 - sin^2 i)] / sqrt(1 - e^2), and
    e e' = -eta eta' = 30 e^2 eta sin^2 i sin omega cos omega, which is e times their
    (15/8) e sqrt(1 - e^2) sin 2 omega sin^2 i. Here e^2 = 1 - eta^2 and sin^2 i = 1 - h^2 / eta^2.
    """
    pace = unknown("k", above=0)
    stretch_squared, tilt_sine_squared = 1 - _eta**2, 1 - _h**2 / _eta**2
    [(_, spin_rate), (_, sine_rate), _] = secular_motion(_eta, _h**2, _s, _c, pace)
    turn_rate = pace * spin_slope(_eta, _h**2, _s)
    published = 6 * (2 * (1 - stretch_squared) + 5 * _s**2 * (stretch_squared - tilt_sine_squared))
    return (
        show(turn_rate == pace * published / _eta)
        and show(sine_rate == _c * turn_rate)
        and show(
            -_eta * spin_rate == 30 * pace * stretch_squared * _eta * tilt_sine_squared * _s * _c
        )
    )


@theorem
def a_round_start_and_its_greatest_stretch_have_one_energy():
    """An orbit that starts round, and the same orbit at its greatest stretch, have one energy.

    The greatest stretch is e^2 = 1 - (5/3) h^2 at omega = 90 degrees, as Naoz (2016) eq. (20) and
    `greatest_eccentricity_squared` have it; there sin^2 i = 1 - h^2 / eta^2 = 2/5. So the averaged
    energy, which the motion keeps, gives eq. (20), for every h with h^2 below 3/5.
    """
    with given(3 - 5 * _h**2 > 0):
        greatest = 1 - 5 * _h**2 / 3
        round_start = secular_energy(0, _h**2, 0)
        stretched = secular_energy(greatest, _h**2, greatest * exact("2/5"))
        return show(round_start == stretched)


# The Moon's sidereal and anomalistic months, as Espenak (NASA GSFC) gives them, and the Earth's
# sidereal year from the NASA Earth Fact Sheet, each to its last digit.
moon_sidereal_month = measured("27.32166(1) day", _ESPENAK)
moon_anomalistic_month = measured("27.55455(1) day", _ESPENAK)
earth_sidereal_year = measured("365.256(1) day", "nasa-earth-fact-sheet")


@theorem
def at_first_order_the_moons_perigee_turns_half_as_fast_as_it_does():
    """The averaged tide of the Sun turns the Moon's perigee half as fast as it is seen to turn.

    For a round orbit in the outer plane, eta = h = 1, the closest point turns at omega' + Omega' =
    k (Phi_eta + Phi_h) = 6 k. With the Sun far heavier than the Earth and the Moon, 8 k / n is
    (n_sun / n)^2 to a part in 300,000, so the turn per month is (3/4) m^2 with m the month over the
    year: 0.0042 of a turn. The perigee is seen to turn 1 - (sidereal / anomalistic month) = 0.0084
    of a turn each month, once in 8.85 years. The outer orbit is taken as round; the Earth's
    eccentricity would add 0.04 per cent. Nature disagrees with the first order by a factor
    of two, as Newton found and Clairaut explained in 1749: the Sun is not far enough for it. The
    next orders of m, which this program does not have, make up the rest.
    """
    month, year = moon_sidereal_month, earth_sidereal_year
    first_order = (month / year) ** 2 * (spin_slope(1, 1, 0) + node_slope(1, 1, 0)) / 8
    seen = 1 - month / moon_anomalistic_month
    share = first_order / seen
    return (
        spin_slope(1, 1, 0) == 12
        and node_slope(1, 1, 0) == -6
        and exact("0.49") < share.least
        and share.most < exact("0.50")
    )


@theorem
def an_orbit_that_is_no_longer_closed_has_no_averaged_energy():
    """An eccentricity of 1 is a fall straight in, not an orbit, and the averaged energy refuses it.

    So does a tilt whose cosine is above 1. A round orbit in the outer plane is inside the range,
    and its energy is -2: the mean of P_2 over two circles in one plane is 1/4.
    """
    return (
        not averaged_energy.applies(exact(1), exact(0), 0 * pi)
        and not averaged_energy.applies(exact(0), exact("5/4"), 0 * pi)
        and averaged_energy(exact(0), exact(1), 0 * pi) == -2
    )

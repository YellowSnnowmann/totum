"""Black holes that turn, and why they are warm.

A black hole has only a mass, a turn, and a charge. It drags space around with it. Its edge
never shrinks in a collision, just as disorder never shrinks, and quantum mechanics says that
this is no accident: a black hole has an entropy, a temperature, and an end.

Where no units are given, G = c = 1 and lengths are in units of the mass. The energy of
an equatorial timelike circle is least at the last stable orbit. For light, the Kerr
geodesic rates give an equatorial ring in each direction at every subextremal spin.

The four laws of black holes are proved here for every mass above zero and every turn below the
mass, not at chosen holes: the first law, the formula of Smarr, the irreducible mass of
Christodoulou, and the third law in its static form. The proofs take the area of the edge divided
by 8 pi, which is M r+, so that pi never enters them. Where the area itself is needed, pi is an
unknown above 3, which stands for every number in its place, and so for pi. The root in the edge,
r+ = M + sqrt(M^2 - a^2), is the root of a formula, and the proofs hold for every value under it.
"""

from totum.numbers.units import middle

use("sources")

_calculus = use("calculus")
_causal = use("causal_structure")
_constants = use("constants")
_boltzmann, _c = _constants.boltzmann, _constants.speed_of_light
_gravity, _hbar = _constants.gravitational, _constants.reduced_planck
_curved = use("curved_spacetime")
_einstein = use("einstein_equations")
_expansion = use("expansion")
_geodesics = use("geodesics")
_orbits = use("orbits")
_stars = use("stars")

# The Sun's mass, where the measurements come from, and a year.
_solar = _stars.solar_mass
_year = quantity("1 yr")
_mas = _constants.arcsecond / 1000
"""A thousandth of an arcsecond."""


def horizon(mass_, turn):
    """How far out the edge is. `turn` is the angular momentum divided by the mass."""
    # The outer root of r^2 - 2 M r + a^2 = 0, the Delta of Kerr's metric.
    return mass_ + sqrt(mass_**2 - turn**2)


def area_over_8pi(mass_, turn):
    """The area of the edge divided by 8 pi, which is M r+ at the edge.

    The laws of black holes only ever use the area through this number. It has no pi in it, so
    they can be proved for every case with it.
    """
    # The area is 4 pi (r^2 + a^2), which is 8 pi M r at the edge.
    return mass_ * horizon(mass_, turn)


def edge_area(mass_, turn, circle=pi):
    """The area of the edge. Give an unknown above 3 as `circle` to prove for every value of pi."""
    return 8 * circle * area_over_8pi(mass_, turn)


def irreducible_mass(mass_, turn):
    """The mass that is left when all the turning is taken out and the edge is kept (Christodoulou).

    It is defined by the area, A = 16 pi M_irr^2, so M_irr^2 is half of A / 8 pi.
    """
    return sqrt(area_over_8pi(mass_, turn) / 2)


def drag_at_edge(mass_, turn):
    """How fast the edge goes round, which everything that falls in must follow."""
    return turn / (2 * mass_ * horizon(mass_, turn))


def edge_gravity(mass_, turn):
    """The pull at the edge, as measured by a rope held from far away."""
    return (horizon(mass_, turn) - mass_) / (2 * mass_ * horizon(mass_, turn))


def orbit_pace(distance, turn):
    """The angle per time of a circular orbit around one unit of mass, over the equator."""
    return 1 / (sqrt(distance) ** 3 + turn)


def _orbit_energy_terms(root, turn):
    """The numerator and squared denominator of the circular orbit energy."""
    return root**3 - 2 * root + turn, root**3 * (root**3 - 3 * root + 2 * turn)


def orbit_energy(distance, turn):
    """The energy of an equatorial timelike circular orbit, as a share of m c^2."""
    numerator, radicand = _orbit_energy_terms(_calculus.root(distance), turn)
    return numerator / _calculus.root(radicand)


def _last_orbit_turn(root, other_root):
    """The Bardeen, Press and Teukolsky branch in terms of the two positive roots."""
    return root * (4 - other_root) / 3


def turn_with_last_orbit(distance):
    """The signed spin for a last equatorial orbit, with 1 <= distance <= 9 for Kerr."""
    return _last_orbit_turn(sqrt(distance), sqrt(3 * distance - 2))


def _still_temperature(mass_, gravity, light_speed, hbar, boltzmann, circle):
    return hbar * light_speed**3 / (8 * circle * gravity * mass_ * boltzmann)


def temperature(mass_):
    """How warm a black hole without turn looks from far away (Hawking, 1974)."""
    return _still_temperature(mass_, _gravity, _c, _hbar, _boltzmann, pi)


def entropy(mass_):
    """The disorder of a black hole: a quarter of its edge, in the smallest areas (Bekenstein)."""
    # The Schwarzschild radius, and the Planck area, hbar G / c^3.
    radius = 2 * _gravity * mass_ / _c**2
    smallest = _hbar * _gravity / _c**3
    return _boltzmann * 4 * pi * radius**2 / (4 * smallest)


def _blackbody_lifetime(mass_, gravity, light_speed, hbar, circle):
    return 5120 * circle * gravity**2 * mass_**3 / (hbar * light_speed**4)


def life_left(mass_):
    """Blackbody lifetime for a positive mass without spin or accretion."""
    return _blackbody_lifetime(mass_, _gravity, _c, _hbar, pi)


def heat_per_entropy(mass_, turn, share, circle):
    """The energy that one unit of entropy costs a hole whose entropy is `share` times its area.

    This is the temperature, T = dM / dS, found by adding mass at a fixed angular momentum
    J = M a. It takes unknowns for the mass and the turn, which it changes. With G = c = 1 the
    area is 8 `circle` times its part over 8 pi, and `circle` is pi, or an unknown above 3.
    """
    keeping_turning = [(mass_, 1), (turn, -turn / mass_)]
    return 1 / (share * 8 * circle * change(area_over_8pi(mass_, turn), keeping_turning))


def entropy_given_to_the_world(heat, hole, room):
    """The entropy of the world gains when heat leaves a room and enters a hole.

    The room loses heat / room_temperature, and the hole gains heat / hole_temperature.
    """
    return heat / hole - heat / room


def _merger_area_range(early_area, carried_area, late_area, margin):
    """The early and carried areas and the margin are positive. If the carried area fell,
    the margin is at most the loss. The late cut contains at least the carried area.
    """
    loss = early_area - carried_area
    return (
        early_area > 0,
        carried_area > 0,
        margin > 0,
        loss * (loss - margin) >= 0,
        late_area >= carried_area,
    )


_early, _carried, _late, _margin = (
    unknown(name) for name in ("early_area", "carried_area", "late_area", "focusing_margin")
)


@law(
    when=_merger_area_range,
    over=(_early, _carried, _late, _margin),
    from_=[(_causal.transported_horizon_area_never_shrinks, (_early, _carried, _margin))],
    example=[_early == 2, _carried == 2, _late == 3, _margin == 1],
)
def edges_never_shrink(early_area, carried_area, late_area, margin):
    """The total area of the horizon cuts cannot go down in a merger (Hawking, 1971).

    Supply the early total area, the area of its image in the late cut under generator
    transport, the late total area, and the finite focusing margin. All four can use
    the same normalization, such as division by 8 pi. For settled Kerr cuts compute
    the early and late totals with area_over_8pi, for positive masses and turns of
    magnitude at most the mass. Use exact scalar inputs or symbolic formulas. Generic
    numeric Kerr roots carry bounds, so those totals require a separate bounded
    comparison if supplied as numbers.

    Assume the null energy condition, smooth achronal horizon generators with no
    future end points continuing through the focusing lookahead, and disjoint images
    of the early components in the late cut. The late cut is at or to the future
    along every transported generator. The generator map and its area measure
    are supplied by the geometry. The early and carried areas and the margin are
    positive. If the carried area fell, the margin is at most the loss. The late cut
    contains at least the carried area. Hawking radiation can violate the null energy
    condition, as shown by the effective flux in causal_structure.
    """
    return late_area >= early_area


_mass_change = unknown("dM")
_pull = unknown("k")
_area_change = unknown("dA_over_8pi")
_pace = unknown("W")
_turning_change = unknown("dJ")
_first = (_mass_change, _pull, _area_change, _pace, _turning_change)


@law(
    always=(
        "It is the first law of black hole mechanics, which holds for every black hole that has "
        "settled."
    ),
    over=_first,
    source="Bardeen, Carter and Hawking, Commun. Math. Phys. 31, 161 (1973)",
)
def small_changes_balance(mass_change, pull, area_change, pace, turning_change):
    """Energy in = warmth in + work of turning: dM = k dA / 8 pi + W dJ.

    It is the first law of thermodynamics, with the pull k at the edge in place of temperature.
    Here `area_change` is the change of the area over 8 pi, so that pi does not enter. It is a
    law of all black holes that have settled. The first theorem below shows that it holds for the
    holes of Kerr, for every change of mass and turn.
    """
    return mass_change == pull * area_change + pace * turning_change


_whole = unknown("M")
_area = unknown("A_over_8pi")
_momentum = unknown("J")


@law(
    always=(
        "It follows from the first law and a change of scale, so it holds for every black hole "
        "that has settled."
    ),
    over=(_whole, _pull, _area, _pace, _momentum),
    from_=[(small_changes_balance, (_whole, _pull, 2 * _area, _pace, 2 * _momentum))],
    example=[_whole == 4, _pull == 1, _area == 1, _pace == 1, _momentum == 1],
)
def smarrs_formula(mass_, pull, area, pace, momentum):
    """M = 2 W J + k A / 4 pi, with the area over 8 pi as `area` (Smarr, 1973).

    It follows from the first law and a change of scale. A hole twice as large has four times the
    area and four times the angular momentum, and G = c = 1 has no length of its own to tell them
    apart. So along the change of scale, dM = M, dA / 8 pi = 2 A / 8 pi, and dJ = 2 J.
    """
    return mass_ == 2 * pace * momentum + 2 * pull * area


@theorem
def circles_follow_from_the_curvature():
    """An orbit at 4 and one at 9, around a hole with turn 3/5. No force is left over, exactly."""

    def left_over(distance, root):
        """The force left on a circle at this distance, the square of `root`."""
        turn = exact("3/5")
        pace = 1 / (exact(root) ** 3 + turn)
        paths = _einstein.Curvature(_einstein.kerr(1, turn), (0, distance, 0, 0)).paths[1]

        # The outward part of the path equation, for a circle at this pace.
        return paths[0][0] + 2 * pace * paths[0][3] + pace**2 * paths[3][3]

    return left_over(4, 2) == 0 == left_over(9, 3) and agrees(
        orbit_pace(exact(4), exact("3/5")), 1 / exact("8.6")
    )


def _energy_slope_numerator(numerator, radicand, rates):
    """Clear 2 D sqrt(D) from the derivative of N / sqrt(D)."""
    return 2 * change(numerator, rates) * radicand - numerator * change(radicand, rates)


def _last_orbit_polynomial(s, turn):
    """The zero of the fixed-spin energy slope, with s = sqrt(r)."""
    return s**4 - 6 * s**2 + 8 * turn * s - 3 * turn**2


@theorem
def the_energy_derivatives_reduce_to_the_last_orbit_polynomial():
    """Clear the positive denominators in the first and second energy derivatives.

    Write E = N / sqrt(D) and r = s^2, with s > 0 and D > 0. A prime differentiates
    in s at fixed spin. Then E' = H / (2 D sqrt(D)), with H = 2 N' D - N D'.
    At H = 0, the sign of the radial second derivative is the sign of H', since
    dE/dr = E' / (2 s). The polynomial identities give H = 2 s^2 P and
    H' = 4 s P + 8 D / s, where P is the last-orbit polynomial.
    """
    s, turn = unknown("s", above=0), unknown("a")
    rates = [(s, 1)]
    numerator, radicand = _orbit_energy_terms(s, turn)
    polynomial = _last_orbit_polynomial(s, turn)
    gradient = _energy_slope_numerator(numerator, radicand, rates)
    return show(gradient == 2 * s**2 * polynomial) and show(
        change(gradient, rates) == 4 * s * polynomial + 8 * radicand / s
    )


@theorem
def the_last_orbit_is_least_energy_for_every_radius():
    """The last orbit locally minimizes energy at fixed spin for 1 < r <= 9 in units of M.

    Name s = sqrt(r) and q = sqrt(3 r - 2). At a = s (4 - q) / 3 the energy slope
    vanishes, its second derivative is positive, and E^2 = 1 - 2 / (3 r).
    These polynomial identities also hold for r > 9, where the spin has magnitude
    greater than one. At r = 1 the positive denominator vanishes. See
    `the_last_orbit_at_full_prograde_spin_is_a_boundary` for that endpoint.
    Bardeen, Press and Teukolsky (1972), ApJ 178, 347, equations (2.12) and (2.20).
    """
    s, q = unknown("s", above=1), unknown("q", above=1)
    with given(q**2 == 3 * s**2 - 2, example=[s == 3, q == 5]):
        turn = _last_orbit_turn(s, q)
        numerator, radicand = _orbit_energy_terms(s, turn)
        delta = (s**2 - 1) ** 2 + turn**2 - 1
        return (
            show(_last_orbit_polynomial(s, turn) == 0)
            and show(radicand > 0, using=[radicand == s**4 * (q - 1) ** 2 / 3])
            and show(3 * s**2 * numerator**2 == (3 * s**2 - 2) * radicand)
            and show(delta > 0, using=[delta == 4 * s**2 * (q - 1) ** 2 / 9])
            and show(1 - turn**2 == (q - 1) ** 3 * (5 - q) / 27)
        )


@theorem
def the_last_orbit_at_full_prograde_spin_is_a_boundary():
    """At r = a = 1, the timelike formula is singular and its exterior limit is least.

    At fixed a = 1, cancel a common factor s - 1 outside the horizon. The resulting
    energy extends to s = 1 with square 1/3 and a strictly positive one-sided slope.
    The cancellation gives equation (2.14) of Bardeen, Press and Teukolsky (1972).
    """
    s = unknown("s")
    with given(s >= 1):
        numerator, radicand = _orbit_energy_terms(s, 1)
        reduced_numerator, reduced_radicand = s**2 + s - 1, s**3 * (s + 2)
        rates = [(s, 1)]
        gradient = _energy_slope_numerator(reduced_numerator, reduced_radicand, rates)
        turn = turn_with_last_orbit(exact(1))
        return (
            turn == 1
            and _last_orbit_polynomial(exact(1), turn) == 0
            and show(numerator == (s - 1) * reduced_numerator)
            and show(radicand == (s - 1) ** 2 * reduced_radicand)
            and show(reduced_radicand > 0)
            and show(gradient > 0, using=[gradient == 2 * s**2 * (s + 3)])
        )


@theorem
def falling_in_frees_more_than_fusion():
    """Gas that spirals in gives up 5.7% of its m c^2, and 42% at full turn. Fusion gives 0.7%."""
    # Gas on the last orbit, at r, keeps sqrt(1 - 2 / (3 r)) of its m c^2.
    still, full = (1 - sqrt(1 - 2 / (3 * exact(r))) for r in (6, 1))
    four_protons = 4 * use("particles").proton.mass * _c**2
    fusion = _stars.fusion_energy() / four_protons
    return (
        exact("0.057") < still < exact("0.058")
        and exact("0.42") < full < exact("0.43")
        and fusion < still / 8
    )


@theorem
def space_itself_is_dragged_round():
    """A thing dropped without any turn still goes round, and at the edge it keeps its pace."""
    # A hole of mass 5 and turn 3, whose edge is at 9, and a place just outside.
    hole, turn = exact(5), exact(3)
    near = 9 + exact("1e-9")
    table = _einstein.kerr(hole, turn)(0, near, exact(0), 0)

    # A thing with no turning of its own goes round at this pace.
    pace = -table[0][3] / table[3][3]
    return agrees(horizon(hole, turn), 9) and abs(pace - drag_at_edge(hole, turn)) < exact("1e-9")


@theorem
def the_first_law_holds_for_every_mass_and_spin():
    """For every mass above zero and every turn below it, and every small change of both.

    The area, the pull and the pace of the edge are formulas of the mass M and the turn a, with
    the angular momentum J = M a. The area changes by the slopes of that formula, with nothing
    measured at two holes. Where the turn grows to the mass the root under the edge vanishes,
    and the slope of the area is no longer finite, so the proof stops short of it.
    """
    # The mass and the turn, and how fast each changes.
    mass_, turn = unknown("M", above=0), unknown("a")
    mass_rate, turn_rate = unknown("dM"), unknown("da")
    with given(
        turn**2 < mass_**2,
        example=[mass_ == 2, turn == 1, mass_rate == 1, turn_rate == 1],
    ):
        rates = [(mass_, mass_rate), (turn, turn_rate)]
        return show(
            small_changes_balance(
                mass_rate,
                edge_gravity(mass_, turn),
                change(area_over_8pi(mass_, turn), rates),
                drag_at_edge(mass_, turn),
                change(mass_ * turn, rates),
            )
        )


@theorem
def smarrs_formula_holds_for_every_mass_and_spin():
    """M = 2 W J + k A / 4 pi for every mass above zero and every turn below it."""
    mass_, turn = unknown("M", above=0), unknown("a")
    with given(turn**2 < mass_**2, example=[mass_ == 2, turn == 1]):
        return show(
            smarrs_formula(
                mass_,
                edge_gravity(mass_, turn),
                area_over_8pi(mass_, turn),
                drag_at_edge(mass_, turn),
                mass_ * turn,
            )
        )


@theorem
def the_first_law_along_a_change_of_scale_is_smarrs_formula():
    """Make mass and turn grow together: the area and the angular momentum grow as the square.

    So the two numbers that `smarrs_formula` takes from a change of scale are those of Kerr's
    holes, and the first law along it is Smarr's formula.
    """
    mass_, turn = unknown("M", above=0), unknown("a")
    with given(turn**2 < mass_**2, example=[mass_ == 2, turn == 1]):
        scale = [(mass_, mass_), (turn, turn)]
        area, momentum = area_over_8pi(mass_, turn), mass_ * turn
        return (
            show(change(area, scale) == 2 * area)
            and show(change(momentum, scale) == 2 * momentum)
            and show(
                small_changes_balance(
                    mass_,
                    edge_gravity(mass_, turn),
                    change(area, scale),
                    drag_at_edge(mass_, turn),
                    change(momentum, scale),
                )
            )
        )


@theorem
def the_irreducible_mass_is_what_the_edge_leaves():
    """M^2 = M_irr^2 + J^2 / (4 M_irr^2), and M_irr is from M / sqrt(2) up to M (Christodoulou).

    Turning gives a hole at most half of its mass squared more than its edge accounts for, and
    nothing at all if it does not turn. The edge cannot shrink, so M_irr cannot fall: the turning
    energy, M - M_irr, is all that can be taken out.
    """
    mass_, turn = unknown("M", above=0), unknown("a")
    with given(turn**2 < mass_**2, example=[mass_ == 2, turn == 1]):
        least = irreducible_mass(mass_, turn)
        momentum = mass_ * turn
        return (
            show(mass_**2 == least**2 + momentum**2 / (4 * least**2))
            and show(least**2 <= mass_**2)
            and show(2 * least**2 >= mass_**2)
        )


@theorem
def a_turning_hole_stores_energy():
    """Slowing it down at a fixed area frees up to 29% of its mass (Penrose; Christodoulou).

    At full turn, a = M, the irreducible mass squared is half of M squared, for every mass. So
    the mass left is 1 / sqrt(2) = 0.7071, and 29% of it can be taken out.
    """
    mass_, turn = unknown("M", above=0), unknown("a")
    with given(turn == mass_, example=[mass_ == 2, turn == 2]):
        half = show(irreducible_mass(mass_, turn) ** 2 == mass_**2 / 2)

    # The mass left once a hole at full turn is slowed, with its area kept.
    left = irreducible_mass(exact(1), exact(1))
    return half and exact("0.292") < 1 - left < exact("0.293")


@theorem
def the_pull_at_the_edge_is_above_zero_until_full_turn():
    """The third law in its static form: k > 0 for every turn below M, and k = 0 at a = M.

    Turning a hole faster lowers the pull at its edge, which reaches zero at a = M and there
    only. This is how the state of a hole with no pull looks, an extreme hole. The law of
    Israel (1986) says more, that no finite steps get there, and that is not shown here.
    """
    mass_, turn = unknown("M", above=0), unknown("a")
    with given(turn**2 < mass_**2, example=[mass_ == 2, turn == 1]):
        above = show(edge_gravity(mass_, turn) > 0)
    with given(turn == mass_, example=[mass_ == 2, turn == 2]):
        gone = show(edge_gravity(mass_, turn) == 0)

    # The turn, between none and the mass, which only ever lowers the pull.
    spin = unknown("s", above=0)
    with given(spin < mass_, example=[mass_ == 2, spin == 1]):
        falls = show(change(edge_gravity(mass_, spin), [(spin, 1)]) < 0)
    return above and gone and falls


@theorem
def shining_shrinks_the_edge_of_a_turning_hole():
    """A hole that gives out power L and keeps its angular momentum has an edge that shrinks.

    By the first law, dA / 8 pi = (dM - W dJ) / k = -L / k, which is below zero where the pull k
    is above zero. This is why Hawking radiation breaks the area law of `edges_never_shrink`.
    """
    # Mass, turn, and the power that goes out. The turn grows so that M a stays the same.
    mass_, turn, power = unknown("M", above=0), unknown("a"), unknown("L", above=0)
    with given(turn**2 < mass_**2, example=[mass_ == 2, turn == 1, power == 1]):
        rates = [(mass_, -power), (turn, power * turn / mass_)]
        return show(change(mass_ * turn, rates) == 0) and show(
            change(area_over_8pi(mass_, turn), rates) < 0
        )


@theorem
def the_area_law_checks_transport_and_lookahead():
    """Refuse insufficient lookahead or a transported image larger than the late cut."""
    return (
        edges_never_shrink(2, 2, 3, 1)
        and not edges_never_shrink(2, 1, 1, 1)
        and not edges_never_shrink.applies(2, 1, 1, 2)
        and not edges_never_shrink.applies(2, 2, 1, 1)
    )


@theorem
def an_entropy_makes_a_black_hole_warm():
    """With entropy eta A, for any eta above zero, the hole has a temperature k / (8 pi eta) > 0.

    Temperature is how much energy it takes to add a unit of entropy: T = dM / dS. This holds
    for every mass, every turn below it, and every number in place of pi above 3.
    The mode mixing in `hawking_quanta` fixes eta at one quarter.
    """
    # The mass and the turn of the hole, the entropy of each unit of its area, and pi.
    mass_, turn, share = unknown("M", above=0), unknown("a"), unknown("eta", above=0)
    circle = unknown("circle", above=3)
    with given(turn**2 < mass_**2, example=[mass_ == 2, turn == 1, share == 1, circle == 4]):
        warmth = heat_per_entropy(mass_, turn, share, circle)
        pull = edge_gravity(mass_, turn)
        return show(warmth == pull / (8 * circle * share)) and show(warmth > 0)


@theorem
def a_quarter_of_the_area_makes_the_temperature_the_pull_over_two_pi():
    """With eta = 1/4 the temperature is k / 2 pi, which is Hawking's, for every mass and turn."""
    mass_, turn = unknown("M", above=0), unknown("a")
    circle = unknown("circle", above=3)
    with given(turn**2 < mass_**2, example=[mass_ == 2, turn == 1, circle == 4]):
        warmth = heat_per_entropy(mass_, turn, exact("1/4"), circle)
        return show(warmth == edge_gravity(mass_, turn) / (2 * circle))


@theorem
def a_warm_hole_that_never_shines_breaks_the_second_law():
    """In a room colder than the hole, a hole that only takes in heat lowers the world's entropy.

    Heat Q leaves the room, which loses Q / T_room of entropy, and enters the hole, which gains
    only Q / T_hole. With T_room below T_hole the world loses entropy, so the hole must give out
    heat. This holds for every mass and turn of the hole, and for every entropy eta A.
    """
    # The mass and the turn, the entropy of each unit of area, pi, the heat, and the room.
    mass_, turn, share = unknown("M", above=0), unknown("a"), unknown("eta", above=0)
    circle, heat, room = (
        unknown("circle", above=3),
        unknown("Q", above=0),
        unknown("T_room", above=0),
    )
    with given(
        turn**2 < mass_**2,
        example=[
            mass_ == 2,
            turn == 1,
            share == 1,
            circle == 4,
            heat == 1,
            room == exact("1/1000"),
        ],
    ):
        hole = heat_per_entropy(mass_, turn, share, circle)
        with given(room < hole):
            return show(entropy_given_to_the_world(heat, hole, room) < 0)


@theorem
def the_first_collision_seen_obeyed_the_area_law():
    """GW150914: 35.8 and 29.1 suns made 62.0 with a turn of 0.67 (PRL 116, 241102).

    The edges grew even if the first two did not turn, when they are largest. If all that was
    sent out had been the most that the law allows, only 46 suns would be left.
    """
    # Before, taken without turn, and after, with its turn in units of mass.
    before = [(exact("35.8"), 0), (exact("29.1"), 0)]
    after = (exact("62.0"), exact("0.67") * 62)

    # The least mass with the area of the first two.
    least = sqrt(exact("35.8") ** 2 + exact("29.1") ** 2)
    return (
        sum(area_over_8pi(*hole) for hole in before) < area_over_8pi(*after)
        and area_over_8pi(exact(45), 0) < sum(area_over_8pi(*hole) for hole in before)
        and exact(46) < least < exact(47)
    )


@theorem
def a_black_hole_of_one_sun_is_colder_than_space():
    """62 billionths of a kelvin. So today it takes in more than it gives out."""
    warmth = temperature(_solar)
    return quantity("6.1e-8 K") < warmth < quantity("6.2e-8 K") and (
        warmth < _expansion.background_temperature
    )


@theorem
def entropy_and_temperature_fit_together():
    """Adding energy E to a hole adds E / T to its entropy, as for anything warm."""
    slope = _calculus.slope(entropy, _solar)
    return agrees(slope * temperature(_solar) / _c**2, 1)


@theorem
def a_smaller_black_hole_is_hotter():
    """Of two nonrotating holes of positive mass, the lighter one has higher Hawking temperature."""
    light, heavy = unknown("m", "kg", above=0), unknown("M", "kg", above=0)
    with given(light < heavy, example=[light == quantity("1 kg"), heavy == quantity("2 kg")]):
        gravity = unknown("G", "m^3 kg^-1 s^-2", above=0)
        light_speed = unknown("c", "m/s", above=0)
        hbar = unknown("hbar", "J s", above=0)
        boltzmann = unknown("k", "J/K", above=0)
        circle = unknown("circle", above=3)
        return show(
            _still_temperature(light, gravity, light_speed, hbar, boltzmann, circle)
            > _still_temperature(heavy, gravity, light_speed, hbar, boltzmann, circle)
        )


@theorem
def blackbody_mass_cubed_falls_at_a_constant_rate():
    """For a still hole of positive mass, blackbody emission drives M cubed to zero at a fixed rate.

    Take the emitting surface to be the Schwarzschild horizon and the temperature to be
    Hawking's. Assume emission into vacuum without accretion. The result extrapolates
    this model to zero mass. It omits exterior scattering and other particle species.
    """
    mass_ = unknown("M", "kg", above=0)
    gravity = unknown("G", "m^3 kg^-1 s^-2", above=0)
    light_speed = unknown("c", "m/s", above=0)
    hbar = unknown("hbar", "J s", above=0)
    boltzmann = unknown("k", "J/K", above=0)
    circle = unknown("circle", above=3)
    radius = 2 * gravity * mass_ / light_speed**2
    warmth = _still_temperature(mass_, gravity, light_speed, hbar, boltzmann, circle)
    stefan = circle**2 * boltzmann**4 / (60 * hbar**3 * light_speed**2)
    power = stefan * (4 * circle * radius**2) * warmth**4
    lifetime = _blackbody_lifetime(mass_, gravity, light_speed, hbar, circle)
    mass_rate = -power / light_speed**2
    return show(change(mass_**3, [(mass_, mass_rate)]) * lifetime == -(mass_**3)) and show(
        mass_ * light_speed**2 / (3 * power) == lifetime
    )


@theorem
def black_holes_fade_away():
    """The life follows from shining as a black body with the area of the edge.

    One of one sun lasts 2e67 years. One of 170 million tonnes, made at the beginning, would
    be ending about now.
    """

    def shining(mass_):
        """The light of a black body as large as the edge, and as warm."""
        return _stars.brightness(_curved.schwarzschild_radius(_gravity * mass_), temperature(mass_))

    # With a power that grows as 1 / M^2, it lasts M c^2 / (3 L).
    added = _solar * _c**2 / (3 * shining(_solar))

    # A hole of 170 million tonnes.
    small = life_left(quantity("1.7e11 kg"))
    return (
        agrees(added / life_left(_solar), 1)
        and exact("2.0e67") < life_left(_solar) / _year < exact("2.2e67")
        and quantity("1.2e10 day") * 365 < small < quantity("1.5e10 day") * 365
    )


def _light_ring_polynomial(root, signed_turn):
    """The Kerr equatorial light ring equation, with turn signed along the circle."""
    return root**3 - 3 * root + 2 * signed_turn


@theorem
def kerr_light_rings_for_every_spin():
    """For each direction, the light-ring cubic has one exterior root at r/M = s².

    For M > 0 and |a| < M, use signed turn a/M for increasing azimuth and -a/M for
    decreasing azimuth. The cubic is strictly increasing for s > 1. The signs at the
    ends certify a root with 1 < s < 2. For positive a the increasing-azimuth circle
    is prograde. For negative a the decreasing-azimuth circle is prograde.
    """
    # The lower end exceeds 1, so the slope has a strictly positive lower bound on
    # the closed root-search interval even when the turn is very close to extremal.
    gap = unknown("gap", above=0)
    s, ring = unknown("s"), unknown("ring")
    signed_turn = 1 - gap
    start = 1 + gap / 4
    with given(gap < 2):
        show(_light_ring_polynomial(2, signed_turn) > 0)
        root_between(
            _light_ring_polynomial(s, signed_turn),
            by=s,
            start=start,
            end=2,
            rising_by=gap,
            at=ring,
        )
        high = unknown("high")
        with given(high > s, s > 1):
            return show(
                _light_ring_polynomial(high, signed_turn) > _light_ring_polynomial(s, signed_turn),
                using=[(high - s) * (high**2 + high * s + s**2 - 3) > 0],
            )


def _equatorial_geodesic_numerators(distance, turn, energy, angular):
    """Return the radial potential, its slope, and the time and azimuthal numerators."""
    edge = distance**2 - 2 * distance + turn**2
    pull = (distance**2 + turn**2) * energy - turn * angular
    offset = angular - turn * energy
    potential = pull**2 - edge * offset**2
    slope = 4 * distance * energy * pull - (2 * distance - 2) * offset**2
    time = (distance * (distance**2 + turn**2) + 2 * turn**2) * energy - 2 * turn * angular
    azimuth = 2 * turn * energy + (distance - 2) * angular
    return potential, slope, time, azimuth


@theorem
def the_equatorial_light_rings_follow_the_geodesic_rates():
    """A root of the light-ring cubic gives a future-directed, equatorial null circle.

    Write s for the square root of r/M, and d = 1 or -1 for the sign of its azimuthal
    motion. At each root with 1 < s < 2, the normalized spin is d s (3 - s²)/2 and
    the circle is in the exterior. In mass units, set the photon energy to 1 and its
    axial angular momentum to a + d s³. Its radial potential and its radial slope at
    fixed momenta vanish, so the mass shell is null and the affine rates keep the
    radius and all four momenta constant.

    Rescaling lengths and time by M changes the metric by an overall constant M².
    The paths therefore apply for any positive M, with t and r in units of M.
    """
    coordinates = tuple(unknown(name) for name in ("t", "r", "u", "phi"))
    _, r, u, _ = coordinates
    momenta = tuple(unknown(name) for name in ("p_t", "p_r", "p_u", "p_phi"))
    p_t, p_r, p_u, p_phi = momenta
    turn = unknown("a")
    metric = _einstein.kerr(1, turn)
    edge = r**2 - 2 * r + turn**2

    def equator(t, r, u, phi):
        """The Kerr metric on the equator, extended with zero polar slopes."""
        return metric(t, r, exact(0), phi)

    # The equatorial extension has the same metric and first derivatives at u = 0.
    # The affine rates use only these, so the extension gives the full rates there.
    with given(r > 1, edge > 0):
        with given(u == 0):
            for row in metric(*coordinates):
                for entry in row:
                    show(change(entry, [(u, 1)]) == 0)
        determinant = det(matrix(*equator(*coordinates)))
        show(determinant == -(r**4))
        show(determinant < 0, using=[determinant == -(r**4)])
        with given(determinant < 0):
            shell = _geodesics.mass_shell(equator, coordinates, momenta)
            dt, dr, du, dphi, dpt, dpr, dpu, dpphi = (
                rate for _, rate in _geodesics.rates(equator, coordinates, momenta)
            )
            potential, slope, time, azimuth = _equatorial_geodesic_numerators(r, turn, -p_t, p_phi)
            weight = r**2 * edge
            transverse = edge**2 * p_r**2 + edge * p_u**2
            value = transverse - potential
            show(weight * shell == value)
            show(r * edge * dt == time)
            show(r**2 * dr == edge * p_r)
            show(r**2 * du == p_u)
            show(r * edge * dphi == azimuth)
            value_slope = change(transverse, [(r, 1)]) - slope
            radial = value * change(weight, [(r, 1)]) - weight * value_slope
            show(2 * weight**2 * dpr == radial)
            show(dpt == 0)
            show(dpu == 0)
            show(dpphi == 0)

    # Write r = s² after taking its slope. The turn and angular momentum stay fixed
    # when differentiating with respect to r.
    s = unknown("s", above=1)
    radius = s**2
    with given(s < 2):
        for way in (1, -1):
            spin = way * s * (3 - s**2) / 2
            show(_light_ring_polynomial(s, way * spin) == 0)
            angular = spin + way * s**3
            delta = radius**2 - 2 * radius + spin**2
            show(radius > 1)
            show(delta == radius * (radius - 1) ** 2 / 4)
            show(delta > 0, using=[delta == radius * (radius - 1) ** 2 / 4])
            potential, radial_slope, time, azimuth = _equatorial_geodesic_numerators(
                radius, spin, 1, angular
            )
            show(potential == 0)
            show(radial_slope == 0)
            show(time * (radius - 1) == radius * delta * (radius + 3))
            show(azimuth * s * (radius - 1) == 2 * way * radius * delta)
    return True


@theorem
def the_picture_of_m87_has_the_right_size():
    """Stars that circle it say 6.2 billion suns (+1.1, -0.6), at 16.8(8) megaparsecs.

    That makes a shadow of 38 millionths of an arcsecond, give or take 10. Seen: a ring of 42(3).
    The gap is less than one standard error. The better known 6.5 billion suns come from the
    picture, so they cannot be used to test it.
    """
    mass_ = measured("6.2(11)e9", "eht-m87-2019") * _solar  # The larger of the two errors.
    distance = measured("16.8(8)", "eht-m87-2019") * _expansion.megaparsec

    # The shadow is sqrt(27) G M / c^2 in radius, in millionths of an arcsecond.
    across = 2 * sqrt(27) * _gravity * mass_ / (_c**2 * distance) / _mas * 1000
    seen = measured("42(3)", "eht-m87-2019")

    # What is measured carries three standard errors.
    return 37 < middle(across) < 39 and abs(middle(across - seen)) < across.error / 3


@theorem
def gyroscopes_felt_the_earth_turn():
    """Gravity Probe B flew 642 km up from 2004 to 2005, with four balls that kept spinning.

    Curved space should tilt them by 6606 thousandths of an arcsecond a year, and the dragging
    by 39. Seen: 6601.8 and 37.2.
    """
    earth = _orbits.earth
    r = quantity("7027.4 km")  # Half the length of its orbit, from the press kit of the mission.

    # How fast curved space tilts a gyroscope in orbit at r.
    tilt = sqrt(earth.pull / r**3) * 3 * earth.pull / (2 * _c**2 * r)

    # How hard the Earth is to turn is 0.3307 M R^2 (IERS Conventions 2010).
    # Use the WGS 84 reference rotation rate.
    spin = exact("0.3307") * earth.pull * earth.radius**2 * _constants.earth_wgs84_angular_velocity
    star = cos(exact("16.84") * pi / 180)  # The guide star is this far from the equator.

    # How fast the Earth's turning drags the gyroscope round.
    drag = spin / (2 * _c**2 * r**3) * star
    return (
        agrees(tilt * _year / _mas, measured("6601.8(183)", "everitt-2011"))
        and abs(tilt * _year / _mas - exact("6606.1")) < 20
        and agrees(drag * _year / _mas, measured("37.2(72)", "everitt-2011"), within=22)
        and abs(drag * _year / _mas - exact("39.2")) < exact("0.5")
    )


_BZ = (
    "Blandford and Znajek, Mon. Not. R. Astron. Soc. 179, 433 (1977); Tchekhovskoy, Narayan and"
    " McKinney, Astrophys. J. 711, 50 (2010), arXiv:0911.2228, eqs. 5 and 7 and appendix A;"
    " Tchekhovskoy, Narayan and McKinney, Mon. Not. R. Astron. Soc. 418, L79 (2011),"
    " arXiv:1108.0412, eqs. 1 and 2"
)
_PENROSE = (
    "Penrose, Ann. N. Y. Acad. Sci. 224, 125 (1973); Mars, Class. Quantum Grav. 26, 193001"
    " (2009), arXiv:0906.5566, eq. 1 and section 1"
)
_mu0 = _constants.vacuum_permeability


def horizon_rate(mass_, spin):
    """Omega_H = a c / (2 r_H), how fast the edge of a hole of mass M and spin a = J c / (G M^2)
    turns, in radians a second. It is drag_at_edge, with lengths in G M / c^2."""
    return drag_at_edge(exact(1), spin) * _c**3 / (_gravity * mass_)


def jet_power(flux, mass_, spin, share):
    """P = kappa Phi^2 Omega_H^2 / (mu0 c): the power a field of flux Phi through one half of the
    edge carries off a turning hole. kappa is set by the shape of the field."""
    return share * flux**2 * horizon_rate(mass_, spin) ** 2 / (_mu0 * _c)


def _a_hole_that_turns_but_not_too_fast(power, flux, mass_, spin, share):
    """The mass and the shape factor are above zero and the spin is from 0 to 0.95."""
    return share > 0 and mass_ > 0 * mass_ and 0 <= spin <= exact("0.95")


@law(when=_a_hole_that_turns_but_not_too_fast, source=_BZ)
def blandford_znajek(power, flux, mass_, spin, share):
    """A hole of spin a with a magnetic flux Phi through each half of its edge gives up its turning
    as a jet of power P = kappa Phi^2 Omega_H^2 / (mu0 c), Omega_H = a c / (2 r_H).

    kappa is about 0.053 for a field that leaves the edge straight out, and 0.044 for one that
    bends round like a paraboloid. Blandford and Znajek found the power for slow holes, as a^2;
    written with Omega_H it stays right up to a = 0.95 in the simulations of Tchekhovskoy, Narayan
    and McKinney. Faster holes give less than this, and need terms in Omega_H^4 and Omega_H^6,
    so they are refused.
    """
    return agrees(power, jet_power(flux, mass_, spin, share))


def jet_efficiency(share, flux_share, spin, correction=1):
    """The jet power over the rest mass that falls in, P / (Mdot c^2) =
    (kappa / 4 pi) (Omega_H r_g / c)^2 phi^2 f, where phi = Phi / sqrt(Mdot r_g^2 c) in Gaussian
    units is the flux the disc piles on the hole, and f the correction for fast holes."""
    pace = drag_at_edge(exact(1), spin)
    return share / (4 * pi) * pace**2 * flux_share**2 * correction


def fast_hole_correction(spin):
    """f = 1 + 1.38 x^2 - 9.2 x^4 with x = Omega_H r_g / c: the sixth-order fit of Tchekhovskoy,
    Narayan and McKinney (2010) to the power of a fast hole."""
    pace = drag_at_edge(exact(1), spin)
    return 1 + exact("1.38") * pace**2 - exact("9.2") * pace**4


@theorem
def a_spinning_hole_can_give_back_more_than_falls_in():
    """With Phi^2 = (mu0 / 4 pi) phi^2 Mdot r_g^2 c, the jet power over Mdot c^2 is
    (kappa / 4 pi) (Omega_H r_g / c)^2 phi^2, for every flux, rate and spin. A hole at a = 0.99
    with the flux phi = 47 that its disc piles on it and kappa = 0.044 gives back 1.3 to 1.4 times
    the rest mass that falls in; the simulation found about 1.35 from the jet and 1.4 in all. A hole
    that does not turn gives nothing."""
    share, phi, rate = unknown("kappa"), unknown("phi"), unknown("Mdot", "kg s^-1")
    reach, pace = unknown("r_g", "m"), unknown("Omega_H", "s^-1")
    permeability, circle = unknown("mu0", "N A^-2"), unknown("circle", above=3)
    with given(share > 0, rate > 0, reach > 0, permeability > 0, circle > 0):
        flux_squared = permeability / (4 * circle) * phi**2 * rate * reach**2 * _c
        power = share * flux_squared * pace**2 / (permeability * _c)
        ratio = show(
            power / (rate * _c**2) == share / (4 * circle) * (pace * reach / _c) ** 2 * phi**2
        )
    share_n, phi_n, fast = exact("0.044"), exact(47), exact("0.99")
    efficiency = jet_efficiency(share_n, phi_n, fast, fast_hole_correction(fast))
    ten_suns = 10 * _solar
    flux = quantity("1e12 Wb")
    power = jet_power(flux, ten_suns, exact("0.9"), share_n)
    return (
        ratio
        and exact("1.3") < efficiency < exact("1.4")
        and jet_efficiency(share_n, phi_n, exact(0)) == 0
        and blandford_znajek(power, flux, ten_suns, exact("0.9"), share_n)
        and not blandford_znajek(2 * power, flux, ten_suns, exact("0.9"), share_n)
        and blandford_znajek.applies(power, flux, ten_suns, exact("0.9"), share_n)
        # Near full turn the a^2 power is no longer the whole of it.
        and not blandford_znajek.applies(power, flux, ten_suns, fast, share_n)
    )


@theorem
def the_edge_of_a_hole_turns_at_most_at_c_over_two_r_g():
    """At full turn the edge of a hole of ten suns goes round 10^4 times a second, c^3 / (2 G M),
    and Omega_H r_g / c rises from 0 to 1/2 as the spin goes from 0 to 1."""
    ten_suns = 10 * _solar
    full = horizon_rate(ten_suns, exact(1))
    return (
        agrees(full, _c**3 / (2 * _gravity * ten_suns))
        and quantity("1e4 s^-1") < full < quantity("1.03e4 s^-1")
        and drag_at_edge(exact(1), exact(0)) == 0
        and drag_at_edge(exact(1), exact(1)) == exact("1/2")
    )


def _a_slice_with_a_horizon(mass_, area, circle=pi):
    """The slice holds a horizon, of area above zero."""
    return area > 0


@law(when=_a_slice_with_a_horizon, source=_PENROSE)
def penrose_inequality(mass_, area, circle=pi):
    """The mass of a slice of space is at least the mass its horizon accounts for:
    M >= sqrt(A / 16 pi), in G = c = 1.

    Penrose found it from cosmic censorship: a hole settles to Kerr, whose edge is never more than
    16 pi M^2, and its edge only grows. For a slice that does not move in time, with no negative
    energy on it, Huisken and Ilmanen, and then Bray, proved it. For a slice of no horizon it says
    only that the mass is not negative, which is the positive mass theorem, and it is refused.
    """
    return 16 * circle * mass_**2 >= area


@theorem
def every_kerr_hole_obeys_the_penrose_inequality():
    """For every mass above zero and turn up to the mass, the edge of Kerr is at most 16 pi M^2,
    and it is 16 pi M^2 only if the hole does not turn. A hole of mass 1 and turn 0.6 has 0.9 of
    the area its mass allows."""
    mass_, turn, circle = unknown("M", above=0), unknown("a"), unknown("circle", above=3)
    with given(turn**2 <= mass_**2, example=[mass_ == 2, turn == 1]):
        bound = show(edge_area(mass_, turn, circle) <= 16 * circle * mass_**2)
    with given(turn == 0, example=[mass_ == 2, turn == 0]):
        still = show(edge_area(mass_, turn, circle) == 16 * circle * mass_**2)
    one, turn_n = exact(1), exact("0.6")
    area = edge_area(one, turn_n)
    return (
        bound
        and still
        and agrees(area / (16 * pi), exact("0.9"))
        and penrose_inequality(one, area)
        and not penrose_inequality(exact("0.9"), area)
        and penrose_inequality.applies(one, area)
        and not penrose_inequality.applies(one, 0 * area)
    )

"""Phases that depend on the way taken, and not on the time it took.

Take a state slowly around a closed loop. It comes back as itself, but for a phase, and a part of
that depends only on the shape of the loop (Berry). A charge that passes around a hidden magnetic
field gets such a phase too, though it never feels a force (Aharonov and Bohm).
"""

from itertools import pairwise as _pairwise

from totum.numbers.units import middle

_calculus = use("calculus")
_constants = use("constants")
_counting = use("counting")
_matrices = use("matrices")
_metals = use("superconductivity")
_superposition = use("superposition")
_half = exact("1/2")


def facing(tilt, around):
    """A spin one half that points at `tilt` from upright, and `around` from the x axis.

    Both are shares of a whole turn, so the state is exact.
    """
    # A spin that leans by an angle has cos and sin of half that angle: a spin
    # one half turns at half speed.
    lean = turn(tilt * _half)
    return {"up": lean.re, "down": lean.im * turn(around)}


def loop_amplitude(states):
    """The overlaps of each state with the next, all the way around, multiplied.

    Its phase, with the sign reversed, is the geometric one. In steps that are large the size
    falls below 1, as some of each state is lost.
    """
    total = turn(0)

    # The last state is joined back to the first, to close the loop.
    for one, other in _pairwise([*states, states[0]]):
        total = total * _superposition.overlap(one, other)
    return total


def _angle(x):
    """The phase of an amplitude, from 0 up to half a turn, which is where its i part is above 0."""
    if not x.im > 0:
        raise ChemError("this phase is not between 0 and half a turn")

    # arctan(re / im) is measured from the i axis, so a quarter turn less it is
    # the phase.
    return pi / 2 - _calculus.arctangent(x.re / x.im)


def _narrow(tilt):
    """The field leans from upright by more than nothing and less than a sixth of a turn."""
    return 0 < tilt < 1 / 6


# The directions of the field, in steps around the circle.
_places = [
    (middle(cos(pi * k / 1000)).value, middle(sin(pi * k / 1000)).value) for k in range(2000)
]


def _turn_the_field_around(tilt):
    """Lead a spin by a slowly turning field, once each way, and compare the two phases.

    The energy turns the phase as well, by the same amount both ways, so the gap is the loop's.
    """
    # The field goes 20 times around, each time in 1000 steps, and leans by
    # `tilt` of a turn.
    slow, steps = 20, len(_places) // 2
    step = middle(2 * pi * slow / steps)
    lean = 2 * pi * tilt
    c, s = middle(cos(step / 2)), middle(sin(step / 2))
    z, flat = middle(cos(lean)), middle(sin(lean))

    # The spin starts along the field, as the real and i parts of its up and
    # down amplitudes.
    start = (middle(cos(lean / 2)), exact(0), middle(sin(lean / 2)), exact(0))

    def led(way):
        """The overlap of the spin, led around once in this direction (1 or -1),
        with its start."""
        ar, ai, br, bi = start
        for k in range(steps):
            x, y = (flat * part for part in _places[way * (2 * k + 1) % (2 * steps)])

            # The spin turns around the field by a small angle: cos - i sin (n . sigma).
            ar, ai, br, bi = (
                middle(value)
                for value in (
                    c * ar + s * (z * ai + x * bi - y * br),
                    c * ai - s * (z * ar + x * br + y * bi),
                    c * br + s * (x * ai + y * ar - z * bi),
                    c * bi - s * (x * ar - y * ai - z * br),
                )
            )
        return amplitude(start[0] * ar + start[2] * br, start[0] * ai + start[2] * bi)

    # The phase from energy cancels between the two ways; half the gap is the
    # loop's own.
    return _angle(led(1).conjugate * led(-1)) / 2


# The formula is compared with leading the spin for three cones, and may be off
# by 0.005.
@reduction(
    of=_turn_the_field_around,
    when=_narrow,
    tried=[(exact("1/24"),), (exact("1/8"),), (exact("4/25"),)],
    within=exact("0.005"),
)
def phase_of_a_round_trip(tilt):
    """The phase a spin one half gets when the field that holds it goes once around a cone.

    It is half the part of the sky that the field has circled (Berry), in radians.
    """
    return pi * (1 - cos(2 * pi * tilt))


def potential(flux, x, y):
    """The vector potential around a long thin coil along z, which holds all the field inside."""
    # The flux is spread evenly around each circle, and thins as 1 over the
    # distance.
    size = flux / (2 * pi) / (x * x + y * y)
    return -y * size, x * size


def way_sum(corners, flux):
    """The potential added up along a closed way with straight sides, given by its corners."""
    if len(corners) < 2:
        raise ChemError("a closed way needs at least two corners")

    def along(one, other):
        """The potential added up along the straight side from `one` to
        `other`."""
        dx, dy = other[0] - one[0], other[1] - one[1]

        def slope(t):
            """The part of the potential along the side, at a share t of the
            way."""
            a_x, a_y = potential(flux, one[0] + dx * t, one[1] + dy * t)
            return a_x * dx + a_y * dy

        return _calculus.integral(slope, exact(0), exact(1), pieces=12)

    return sum(along(one, other) for one, other in _pairwise([*corners, corners[0]]))


def hidden_phase(charge_, flux):
    """The phase between two ways that pass on either side of a magnetic flux."""
    return charge_ * flux / _constants.reduced_planck


def _a_loop_that_misses_the_flux(corners, flux, rounds):
    """The loop has at least two corners, and no side of it passes through the flux, which sits at
    the origin."""
    if len(corners) < 2:
        return False
    sides = zip(corners, [*corners[1:], corners[0]], strict=True)

    # A side passes through the origin if the origin lies on the line through
    # its ends, between them.
    return not any(
        a[0] * b[1] - a[1] * b[0] == 0 and a[0] * b[0] + a[1] * b[1] <= 0 for a, b in sides
    )


@law(
    when=_a_loop_that_misses_the_flux,
    source=(
        "Y. Aharonov and D. Bohm, Significance of Electromagnetic Potentials in the "
        "Quantum Theory, Phys. Rev. 115, 485 (1959), doi:10.1103/PhysRev.115.485"
    ),
)
def only_the_flux_inside_counts(corners, flux, rounds):
    """The potential added up around a loop is the flux, times how often the loop goes around.

    The shape of the loop does not matter, nor how far away it passes.
    """
    _counting.no_truth_values(rounds=rounds)
    return agrees(way_sum(corners, flux), rounds * flux, within=abs(flux) / 10**6)


@theorem
def three_right_angles_make_an_eighth_of_a_turn():
    """Up, along x, along y, and back up circles an eighth of the sky. Half of that is the phase."""
    loop = loop_amplitude([facing(0, 0), facing(1 / 4, 0), facing(1 / 4, 1 / 4)])
    return loop == _matrices.root(1 / 8) * turn(1 / 8)


@theorem
def the_phase_belongs_to_the_loop_and_not_to_its_states():
    """Each state may be given any phase of its own, and the product does not notice."""
    loop = [facing(1 / 8, exact(k) / 5) for k in range(5)]
    other = [
        {name: x * turn(exact(k * k + 1) / 7) for name, x in state.items()}
        for k, state in enumerate(loop)
    ]
    return loop_amplitude(loop) == loop_amplitude(other)


@theorem
def going_back_undoes_it():
    """Around the other way the phase is reversed, and there and back it is gone."""
    loop = [facing(1 / 8, exact(k) / 5) for k in range(5)]
    there, back = loop_amplitude(loop), loop_amplitude(loop[::-1])
    return back == there.conjugate and there != back and (there * back).is_real


@theorem
def a_flat_circle_reverses_the_sign():
    """Once around the equator circles half the sky, so the phase is half a turn.

    This is the same sign that a spin one half gets from a whole turn.
    """
    loop = loop_amplitude([facing(1 / 4, exact(k) / 12) for k in range(12)])
    return loop.is_real and loop < 0


@theorem
def many_small_steps_come_close_to_a_smooth_loop():
    """The overlaps around a cone give the same phase as the field that is led around it."""
    steps, tilt = 120, exact("1/12")

    # Each small step turns the phase by the same amount, so one step is enough
    # to find it.
    each = _superposition.overlap(facing(tilt, 0), facing(tilt, exact(1) / steps))
    found = steps * _calculus.arctangent(each.im / each.re)
    return abs(found - phase_of_a_round_trip(tilt)) < exact("0.001")


@theorem
def a_wide_cone_needs_more_care():
    """From a sixth of a turn on, the two ways differ by half a turn or more, which looks less."""
    return not phase_of_a_round_trip.applies(1 / 6) and not phase_of_a_round_trip.applies(0)


# A flux of one volt second, and a square of side 2 around the coil.
_flux = quantity("1 V s")
_square = [(exact(x), exact(y)) for x, y in ((1, 1), (-1, 1), (-1, -1), (1, -1))]


@theorem
def there_is_no_field_where_the_charge_goes():
    """The potential is not zero there, but nothing turns in it, so there is no force."""

    def field(at):
        """The magnetic field along z at this place: how much the potential
        turns there."""
        x, y = _calculus.variables(*at)
        a_x, a_y = potential(exact(1), x, y)
        return _calculus.derivative(a_y, 0).value - _calculus.derivative(a_x, 1).value

    places = ((exact(1), exact(2)), (exact(-3), exact("1/2")))
    return all(agrees(field(at), 0) for at in places)


@theorem
def any_way_around_the_coil_gives_the_same():
    """A square, a lopsided loop, two rounds, and one that leaves the coil outside."""
    lopsided = [(exact(x), exact(y)) for x, y in ((3, 0), (0, 1), (-1, 0), (0, -2))]
    outside = [(x + 3, y) for x, y in _square]
    return (
        only_the_flux_inside_counts(_square, _flux, 1)
        and only_the_flux_inside_counts(lopsided, _flux, 1)
        and only_the_flux_inside_counts(_square * 2, _flux, 2)
        and only_the_flux_inside_counts(_square[::-1], _flux, -1)
        and only_the_flux_inside_counts(outside, _flux, 0)
        and not only_the_flux_inside_counts(_square, _flux, 2)
    )


@theorem
def the_flux_step_of_a_superconductor_turns_bright_to_dark():
    """It is h / 2e, as charges pair up there. For one electron that is half a turn."""
    # A step of flux h / 2e gives one electron half a turn, so bright stripes
    # turn dark; two steps give a whole turn, and nothing changes.
    charge_ = _constants.elementary_charge
    one, two = (phase(hidden_phase(charge_, n * _metals.flux_quantum)) for n in (1, 2))
    return agrees(one.re, -1) and agrees(two.re, 1)


@theorem
def a_loop_cannot_pass_through_the_flux_or_have_one_corner():
    """A side through the coil, and a loop with one corner, are refused, not found to fail."""
    through = [(exact(-1), exact(0)), (exact(1), exact(0)), (exact(1), exact(1))]
    return (
        only_the_flux_inside_counts.applies(_square, _flux, 1)
        and not only_the_flux_inside_counts.applies(through, _flux, 1)
        and not only_the_flux_inside_counts.applies(_square[:1], _flux, 1)
    )


_METRIC = (
    "Provost and Vallee, Commun. Math. Phys. 76, 289 (1980); Cheng, arXiv:1012.1337, eqs. 5, 6,"
    " 12, 13 and 16; Roy, Phys. Rev. B 90, 165139 (2014), arXiv:1208.2055, eqs. 9 and 12"
)


def geometric_tensor(state, first, second):
    """The metric and the curvature of a family of states at one point, from the state and how it
    changes along two of its settings: Q_mn = <d_m u|d_n u> - <d_m u|u><u|d_n u>, whose real part
    is the metric g and whose i part is minus half the Berry curvature. Gives g_11, g_22, g_12
    and F."""
    overlap = _superposition.overlap

    def q(one, other):
        return overlap(one, other) - overlap(one, state) * overlap(state, other)

    mixed = q(first, second)
    return q(first, first).re, q(second, second).re, mixed.re, -2 * mixed.im


def _a_metric_of_states(first, second, mixed, curvature):
    """Neither length along the settings is below zero, as a distance between states cannot be."""
    return first >= 0 and second >= 0


@law(when=_a_metric_of_states, source=_METRIC)
def metric_bounds_curvature(first, second, mixed, curvature):
    """The quantum metric bounds the Berry curvature: det g >= F^2 / 4, so sqrt(det g) >= |F| / 2.

    Both come from one tensor, Q, made of the parts of the changes of the state that leave it,
    so Q cannot be negative and neither can its determinant, det g - F^2 / 4. A state with two
    levels meets the bound, as its states make a sphere. A metric with a length below zero is not
    one of states, and it is refused.
    """
    return first * second - mixed**2 >= curvature**2 / 4


def _spin_and_its_changes(tilt, around):
    """A spin one half facing (tilt, around), as in facing, and its changes with the angle from
    upright and the angle around, in radians."""
    lean = turn(tilt * _half)
    state = facing(tilt, around)
    down_tilt = {"up": -lean.im * _half, "down": lean.re * _half * turn(around)}
    down_around = {"down": lean.im * turn(around) * turn(exact("1/4"))}
    return state, down_tilt, down_around


@theorem
def a_spin_meets_the_bound_that_the_metric_sets():
    """For every unit Bloch vector n and changes a and b at right angles to it, the metric
    a.b / 4 and the curvature n.(a x b) / 2 of a spin one half meet det g = F^2 / 4. A spin at 60
    degrees from upright has g = diag(1/4, 3/16) and F = sqrt(3) / 4. Real states of three levels
    have no curvature and a metric above zero, so they are inside the bound."""
    n = [unknown(f"n{k}") for k in range(3)]
    a = [unknown(f"a{k}") for k in range(3)]
    b = [unknown(f"b{k}") for k in range(3)]

    def dot(x, y):
        return sum(p * q for p, q in zip(x, y, strict=True))

    cross = [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]]
    with given(dot(n, n) == 1, dot(n, a) == 0, dot(n, b) == 0):
        met = show(dot(a, a) * dot(b, b) / 16 - dot(a, b) ** 2 / 16 == (dot(n, cross) / 2) ** 2 / 4)
    g11, g22, g12, curvature = geometric_tensor(*_spin_and_its_changes(exact("1/6"), exact(0)))
    quarter = turn(exact("1/8"))
    real = {"0": quarter.re, "1": quarter.im}
    along = {"0": -quarter.im, "1": quarter.re}
    out = {"2": quarter.im}
    r11, r22, r12, flat = geometric_tensor({**real, "2": exact(0)}, along, out)
    return (
        met
        and g11 == exact("1/4")
        and g22 == exact("3/16")
        and g12 == 0
        and curvature**2 == exact("3/16")
        and metric_bounds_curvature(g11, g22, g12, curvature)
        and not metric_bounds_curvature(g11, g22 / 2, g12, curvature)
        and metric_bounds_curvature(r11, r22, r12, flat)
        and r11 * r22 - r12**2 > flat**2 / 4
        and metric_bounds_curvature.applies(g11, g22, g12, curvature)
        # A length below zero is not a distance between states.
        and not metric_bounds_curvature.applies(-g11, g22, g12, curvature)
    )

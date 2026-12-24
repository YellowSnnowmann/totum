"""Motion whose far future cannot be foretold: the logistic map, a double pendulum, a kicked rotor,
and the Lorenz system.

The logistic map is the simplest rule that doubles its period on the way to chaos, and at r = 4 it
can be solved. A double pendulum is the same story for a real swinging thing: tiny swings are
regular, large ones chaotic. Both are followed in whole numbers rounded after every step, because
exact fractions would double in length each time. A path here is the path of the rounded rule, not
of the true one: its rounding error doubles each step like any other doubt, so a logistic path at
r = 4 (rounded at 10^-60, about 2^-199) has left the true path after about 200 steps, and a
pendulum path leaves its true one once the error of its steps has grown to about 1. Every claim
below compares two paths of the same rounded rule that start far apart compared with the
rounding, uses cycles that come back to the same point before the doubt grows, or is exact. The
weather is the same sum with no numbers: a doubt that keeps doubling is spent after a while, and a
better start buys only a little more time.
"""

use("sources")

_oscillations = use("oscillations")
_constants = use("constants")
_counting = use("counting")

# Both are followed in whole numbers: a number x stands for x / _S or x / _P.
# That keeps every step exact, and the rounding is the only error, at the 60th
# or 30th decimal.
_S = 10**60  # The logistic map counts in units of 1 / _S, rounding down.
_P = 10**30  # The pendulum counts in units of 1 / _P, rounding down.

# Pi to 30 decimals, in units of 1 / _P.
_PI = 3141592653589793238462643383279


def _fixed(x, scale=_S):
    """An exact number as a whole number of units of 1 / scale, rounded down.

    A quantity, a float, or anything that is not a whole number or fraction is refused: the
    pendulum has no units, as its time is in units of the square root of length over gravity.
    """
    if isinstance(x, bool) or not (hasattr(x, "numerator") and hasattr(x, "denominator")):
        raise ChemError(
            f"expected an exact number without units (a whole number or a fraction), not {x!r}"
        )

    # Multiply before dividing, so that only the last unit is lost.
    return (x.numerator * scale) // x.denominator


def _step(r, x):
    """One step of x -> r x (1 - x), in units of 1 / _S."""
    return (r * x // _S) * (_S - x) // _S


def _isqrt(n):
    """The whole-number square root, rounded down, by Newton's method."""
    # Start from a power of two at or above the root, so each guess comes down
    # towards it.
    x = 1 << ((n.bit_length() + 1) // 2)

    # Average the guess with n over the guess, until that stops making it
    # smaller.
    while True:
        y = (x + n // x) // 2
        if y >= x:
            return x
        x = y


def _return_to_the_top(r, doublings):
    """How far the middle of the map is from itself after 2^doublings steps, in units of 1 / _S."""
    # The middle, x = 1/2, is the top of the map. Its sign of return changes at
    # each value sought.
    x = _S // 2
    for _ in range(2**doublings):
        x = _step(r, x)
    return x - _S // 2


def doubling_parameters(count):
    """The values of r where the cycle through the middle of the map has length 1, 2, 4, 8, ...

    At the n-th, the middle point is on a cycle of length 2^n, as stable as a cycle gets. The
    first two are r = 2 and r = 1 + sqrt(5). Each later one is searched for 3 to 8 times closer
    than the last gap says, and it is an error if the sign of the return does not change across
    that interval. The middle point is on a cycle with slope 0, so rounding does not grow along
    it, and the values are good to a few units of 1 / _S.
    """
    if count < 2:
        raise ChemError("ask for at least two values: the first two are known without searching")

    # r = 2 and r = 1 + sqrt(5), in units of 1 / _S.
    found = [2 * _S, _S + _isqrt(5 * _S * _S)]
    for doublings in range(2, count):
        # The gaps shrink by about 4.7 each time, so the next value is a third
        # to an eighth of the last gap further on.
        gap = found[-1] - found[-2]
        low, high = found[-1] + gap // 8, found[-1] + gap // 3
        below = _return_to_the_top(low, doublings) > 0
        if below == (_return_to_the_top(high, doublings) > 0):
            raise ChemError(f"no single cycle of length {2**doublings} where it was expected")

        # Halve the interval 200 times, keeping the change of sign inside it:
        # 2^-200 of a gap is far below one unit of 1 / _S.
        for _ in range(200):
            middle = (low + high) // 2
            if (_return_to_the_top(middle, doublings) > 0) == below:
                low = middle
            else:
                high = middle
        found.append((low + high) // 2)
    return [exact(x) / _S for x in found]


def _gaps_are_small(first, second, third):
    """The last gap, between the second and third values, is below a two-hundredth."""
    return third - second < exact("0.005")


@law(
    when=_gaps_are_small,
    source=(
        "Feigenbaum, Quantitative universality for a class of nonlinear transformations "
        "(1978), doi:10.1007/BF01020332"
    ),
)
def feigenbaum_scaling(first, second, third):
    """Each gap between successive period doublings is about 4.669 times smaller than the last.

    Approximate: to 0.002, which is 0.04%, once the last gap is below a two-hundredth. For the
    values computed here, the ratio is 0.006 off at a last gap of 0.012 and 0.0006 off at 0.0026,
    and the error falls about tenfold with each doubling, so 0.002 holds below 0.005.
    """
    return abs((second - first) / (third - second) - exact("4.669")) < exact("0.002")


def cycle_exponent(r, x, length):
    """The Lyapunov exponent of a cycle: the log of its slope, per step.

    Two nearby paths on the cycle part by a factor of `exp` of this each step. `x` is a point of
    the cycle, and `length` is the number of steps back to it.
    """
    _counting.no_truth_values(length=length)
    if not 0 < r <= 4:
        raise ChemError(
            f"the map keeps its points in 0 to 1 only for r above 0 and up to 4: r is {r}"
        )
    if not 0 <= x <= 1:
        raise ChemError(f"a point of the map is from 0 to 1: it is {x}")
    if length < 1 or length != int(length):
        raise ChemError(f"a cycle has a whole number of steps, 1 or more: it is {length}")

    # The slope of r x (1 - x) is r (1 - 2x). Round the cycle, the slopes
    # multiply, exactly.
    slope = exact(1)
    for _ in range(length):
        slope *= abs(r * (1 - 2 * x))
        x = r * x * (1 - x)
    if slope == 0:
        raise ChemError(
            "the cycle goes through the top of the map, where the slope is 0, so the log is endless"
        )
    return log(slope) / length


def _on_a_cycle_of_the_full_map(r, k, length):
    """r is 4, and k is between 0 and 2^length - 1."""
    return r == 4 and 0 < k < 2**length - 1


@law(when=_on_a_cycle_of_the_full_map)
def full_map_exponent(r, k, length):
    """At r = 4 every cycle has the exponent log 2, which is the most the map can have.

    The point sin^2(k pi / (2^n - 1)) is on a cycle of n steps or fewer, because one step doubles
    the angle and 2^n times the angle is the angle again, less whole turns. The slope at a point
    is 4 cos(2 angle), which is not the same at each step. Only the product of the slopes round
    the cycle is 2^n, as the product of the cosines of an angle doubled over and over is
    sin(2^n angle) / (2^n sin(angle)). So the average of their logarithms is log 2.
    """
    _counting.no_truth_values(k=k, length=length)
    # The point of the cycle, from its angle; its exponent is computed by
    # following the map.
    point = sin(k * pi / (2**length - 1)) ** 2
    return agrees(cycle_exponent(r, point, length), log(exact(2)))


def _raw_steps_to_part(start, limit):
    """Follow two paths of the map at r = 4 that start `start` apart until they are `limit` apart.

    It starts from four points and gives the average number of steps. It knows no exponent.
    """
    total = 0

    # Four starts across the map: 0.3, 1/7, 5/8 and 0.9.
    for first in (_S * 3 // 10, _S // 7, _S * 5 // 8, _S * 9 // 10):
        one, other, steps = first, first + _fixed(start), 0

        # Step both paths with the rounded map until they have parted by the
        # limit.
        while abs(one - other) < _fixed(limit):
            one, other, steps = _step(4 * _S, one), _step(4 * _S, other), steps + 1
        total += steps
    return exact(total) / 4


def _a_small_start(start, limit):
    """The start is from 2^-160 up, and below 2^-30 of the limit, and the limit is below a tenth.

    Below 2^-160 the start is lost in the rounding of 1e-60. A start nearer the limit than 2^-30
    gives under 30 steps, and the count of whole steps then differs from the formula's by more
    than a tenth of itself.
    """
    return exact(1) / 2**160 <= start and start * 2**30 < limit and limit * 10 < 1


# The formula below is held against the raw count above, at these starts and
# limits, to a tenth.
@reduction(
    of=_raw_steps_to_part,
    when=_a_small_start,
    tried=[
        (exact(1) / 2**40, exact(1) / 64),
        (exact(1) / 2**37, exact(1) / 100),
        (exact(1) / 2**50, exact(1) / 16),
        (exact(1) / 2**160, exact(1) / 11),
        (exact(1) / 2**36, exact(1) / 11),
    ],
    within=exact("0.1"),
)
def steps_to_part(start, limit):
    """Two paths of the map at r = 4, `start` apart, are `limit` apart after this many steps.

    The gap doubles each step, so it is log(limit / start) over log 2. This is an average over
    four starts, since the map stretches more in some places than in others, and each count is a
    whole number of steps. Approximate: to 10% of the count. The raw count is off from the
    formula's by one to two steps, so the formula is held only for counts of 30 or more. Over a
    grid of starts and limits in that range the gap was 7.3% at worst, and for 12 steps it
    would be 12%, which is why the range stops at 2^-30 of the limit.
    """
    return log(limit / start) / log(exact(2))


def _still_small(first, later, time, rate):
    """The first gap is above zero, the later one below a hundredth of a radian, and time is not
    negative."""
    return first > 0 and later < exact("0.01") and time >= 0


@law(
    when=_still_small,
    source=(
        "Eckmann and Ruelle, Ergodic theory of chaos and strange attractors (1985), "
        "doi:10.1103/RevModPhys.57.617"
    ),
)
def grows_exponentially(first, later, time, rate):
    """While a gap between two paths is small, it has grown by at least e^(rate x time).

    That is what chaos means: the exponent is positive, and the gap is multiplied, not added to.
    """
    return later >= first * exp(rate * time)


# A double pendulum: two equal arms of length 1, two equal bobs of mass 1, in a gravity of 1. Time
# is in units of the square root of length over gravity, which is 0.32 s for one metre. Angles are
# in radians from straight down.


def _sine_and_cosine(x):
    """Both, for an angle in units of 1 / _P: a series for a quarter of it, then doubled twice."""
    # Bring the angle into -pi to pi, and take a quarter, at most pi / 4, for a
    # quick series.
    y = ((x + _PI) % (2 * _PI) - _PI) // 4
    sine, cosine, up, down = y, _P, y, _P

    # Taylor series: each term is the last times -y^2 over the next two whole
    # numbers.
    for k in range(1, 12):
        up = -up * y // _P * y // _P // (2 * k * (2 * k + 1))
        down = -down * y // _P * y // _P // ((2 * k - 1) * 2 * k)
        sine, cosine = sine + up, cosine + down

    # sin 2a = 2 sin a cos a, and cos 2a = cos^2 a - sin^2 a, twice, give back
    # the whole angle.
    for _ in range(2):
        sine, cosine = 2 * sine * cosine // _P, cosine * cosine // _P - sine * sine // _P
    return sine, cosine


def _accelerations(one, two, speed_one, speed_two):
    """How fast the two turning speeds change, from the Lagrangian."""
    s1, c1 = _sine_and_cosine(one)
    s2, c2 = _sine_and_cosine(two)

    # The sine and cosine of the angle between the arms, from those of each arm.
    sine, cosine = (s1 * c2 - c1 * s2) // _P, (c1 * c2 + s1 * s2) // _P
    mixed = (s1 * (c2 * c2 // _P - s2 * s2 // _P) - c1 * (2 * s2 * c2 // _P)) // _P  # sin(1 - 2 2)
    share = 3 * _P - (2 * cosine * cosine // _P - _P)
    w1, w2 = speed_one * speed_one // _P, speed_two * speed_two // _P

    # Each arm is pulled by gravity, by the other arm, and by the turning of the
    # other arm.
    first = (-3 * s1 - mixed - 2 * sine * (w2 + w1 * cosine // _P) // _P) * _P // share
    second = (2 * sine * (2 * w1 + 2 * c1 + w2 * cosine // _P) // _P) * _P // share
    return first, second


def _runge_kutta(state, step):
    """One step of the fourth-order Runge-Kutta method."""

    def rates(s):
        """How fast each part of the state changes: angles by their speeds,
        speeds by the pull."""
        a, b = _accelerations(*s)
        return (s[2], s[3], a, b)

    def moved(s, k, share):
        """The state s moved on at rates k for a time `share`,
        in units of 1 / _P."""
        return tuple(x + y * share // _P for x, y in zip(s, k, strict=True))

    # Four looks at the rates: at the start, twice half way, and at the end.
    # Their weighted mean, 1 2 2 1 over 6, is right up to the fourth power of
    # the step.
    k1 = rates(state)
    k2 = rates(moved(state, k1, step // 2))
    k3 = rates(moved(state, k2, step // 2))
    k4 = rates(moved(state, k3, step))
    return tuple(
        x + step * (a + 2 * b + 2 * c + d) // (6 * _P)
        for x, a, b, c, d in zip(state, k1, k2, k3, k4, strict=True)
    )


# A step of at most 1/20 of a time unit, and at most a million of them in one
# call.
_LARGEST_STEP = _P // 20
_MOST_STEPS = 10**6


def _state_after(state, time, step):
    """The state after `time`, in whole steps and then one short one, all in units of 1 / _P.

    The step must be above zero and at most 1/20, and the time not negative, and there are at
    most a million steps. At a step of 1/20 a wide swing is 0.02% off in its angles after 10
    units, against a step of 1/100; at 1/10 it is 0.5% off, and at 1/5 it is lost.
    """
    if step <= 0:
        raise ChemError(f"the step must be above zero: it is {exact(step) / _P}")
    if step > _LARGEST_STEP:
        raise ChemError(
            f"the step must be at most 1/20, or the path is lost: it is {exact(step) / _P}"
        )
    if time < 0:
        raise ChemError(f"the time must not be negative: it is {exact(time) / _P}")
    if time // step > _MOST_STEPS:
        raise ChemError(f"that would take {time // step} steps; ask for at most {_MOST_STEPS}")
    for _ in range(time // step):
        state = _runge_kutta(state, step)
    return _runge_kutta(state, time % step) if time % step else state


def double_pendulum(first, second, time, step):
    """Both angles and both turning speeds after `time`, let go at rest from two angles.

    The path is that of the Runge-Kutta method with this step, an estimate with no bound. A chaotic
    start leaves the true path once its gap has grown to about 1.
    """
    # The state is the two angles and the two turning speeds, which start at 0.
    start = (_fixed(first, _P), _fixed(second, _P), 0, 0)
    after = _state_after(start, _fixed(time, _P), _fixed(step, _P))
    return tuple(exact(x) / _P for x in after)


def gap_history(first, second, nudge, every, count, step):
    """The larger difference of angle between two pendulums, `count` times, `every` apart.

    The second starts from the same angles with the first larger by `nudge`.
    """
    _counting.no_truth_values(count=count)
    if count < 1 or count != int(count):
        raise ChemError(f"ask for a whole number of times, 1 or more: it is {count}")
    one = (_fixed(first, _P), _fixed(second, _P), 0, 0)
    other = (_fixed(first, _P) + _fixed(nudge, _P), _fixed(second, _P), 0, 0)
    size, gaps = _fixed(step, _P), []

    # Move both on by `every`, then note the larger of the two gaps in angle.
    for _ in range(count):
        one = _state_after(one, _fixed(every, _P), size)
        other = _state_after(other, _fixed(every, _P), size)
        gaps.append(exact(max(abs(one[0] - other[0]), abs(one[1] - other[1]))) / _P)
    return gaps


def energy_of_pendulum(first, second, speed_one, speed_two):
    """The energy of the double pendulum: moving plus the height of the bobs."""
    s1, c1 = _sine_and_cosine(_fixed(first, _P))
    s2, c2 = _sine_and_cosine(_fixed(second, _P))
    cosine = (c1 * c2 + s1 * s2) // _P
    w1, w2 = _fixed(speed_one, _P), _fixed(speed_two, _P)

    # Moving energy of both bobs; the lower one moves with both arms, so the
    # arms' angle enters.
    moving = w1 * w1 // _P + w2 * w2 // (2 * _P) + w1 * w2 // _P * cosine // _P

    # Height energy: the upper bob is cos 1 below the pivot, the lower one cos 1
    # + cos 2 below it.
    return exact(moving - 2 * c1 - c2) / _P


# Where the measured and published numbers come from.
_WIKIPEDIA = "Wikipedia, Feigenbaum constants: https://en.wikipedia.org/wiki/Feigenbaum_constants"
# Libchaber, Laroche and Fauve, J. Physique Lett. 43 (1982) 211, abstract: delta = 4.4, with
# the error +-0.1 and four doublings from Davies, Encyclopaedia of Nonlinear Science (2005),
# Period Doubling, Table 1, https://maths-people.anu.edu.au/~briand/NL2754_Davies_art.pdf
_FEIGENBAUM = exact("4.669201609")  # _WIKIPEDIA: 4.669 201 609 102 990 671 853 ...

# MathWorld, Logistic Map, table of cycles: where cycles of length 2, 4, 8, 16 stop being stable.
_BIFURCATIONS = [exact("3.449490"), exact("3.544090"), exact("3.564407"), exact("3.568750")]
_ACCUMULATION = exact("3.569945672")  # The same table: where the doublings end and chaos begins.

# The first ten values of r found here, and the ratio of each gap between them
# to the next.
_values = doubling_parameters(10)
_ratios = [(_values[n - 1] - _values[n - 2]) / (_values[n] - _values[n - 1]) for n in range(2, 10)]


def _first_return(r):
    """The number of steps before the middle of the map is back where it started, or 0."""
    x = _fixed(exact(1) / 2)
    for count in range(1, 600):
        x = _step(_fixed(r), x)

        # Back to within 1e-40 of the middle counts as back, far above the
        # rounding of 1e-60.
        if abs(x - _S // 2) < 10**20:
            return count
    return 0


@theorem
def the_middle_returns_after_twice_as_many_steps_each_time():
    """At each value found, the middle of the map comes back after 2, 4, 8, 16,
    32, then 64 steps.

    So the values really are where the cycle doubles, which the search only
    assumed."""
    return [_first_return(_values[n]) for n in range(1, 7)] == [2, 4, 8, 16, 32, 64]


@theorem
def the_published_bifurcations_fall_between_the_computed_values():
    """Each cycle loses its stability between its most stable r and that of the next cycle."""
    return all(_values[n] < _BIFURCATIONS[n - 1] < _values[n + 1] for n in range(1, 5))


@theorem
def the_computed_ratio_is_the_published_feigenbaum_number():
    """Nine doublings in, the ratio is off by 2e-6. After the first it was off by 0.04.

    The published number was found by other means (Wikipedia, Feigenbaum constants), so this
    does not rest on the formula it checks."""
    return (
        abs(_ratios[-1] - _FEIGENBAUM) < exact("1e-5")
        and abs(_ratios[0] - _FEIGENBAUM) > exact("0.01")
        and abs(_ratios[-1] - _FEIGENBAUM) < abs(_ratios[-2] - _FEIGENBAUM) / 4
    )


@theorem
def a_convection_experiment_found_a_ratio_near_that_but_not_within_its_error():
    """Libchaber, Laroche and Fauve measured 4.4 in liquid mercury, from the last three of four
    doublings. The paper's abstract gives no error; 0.1 is from the table of Davies.

    That is 0.27 below 4.669, which is 2.7 times that error, so it is a tension and not a
    confirmation. `measured` allows three times the error, which is why `agrees` is true, but the
    two differ at one error, and the digits are not tested. This program does not explain the
    gap. It does not separate a flaw of the experiment from a failure of the idea for a real fluid.
    """
    mercury = measured("4.4(1)", "libchaber-laroche-fauve-1982")
    return (
        agrees(mercury, _ratios[-1])
        and abs(exact("4.4") - _ratios[-1]) > exact("0.1")
        and abs(exact("4.4") - _ratios[-1]) < exact("0.3")
    )


@theorem
def the_gaps_shrink_as_the_law_says_and_run_out_at_the_published_end():
    """The sum of the gaps is finite, and ends at 3.569945672 (MathWorld)."""
    # The gaps after the last one found shrink by the ratio each time, so they
    # add up to the last gap over (ratio - 1).
    ends = _values[9] + (_values[9] - _values[8]) / (_ratios[-1] - 1)
    return (
        feigenbaum_scaling(_values[6], _values[7], _values[8])
        and feigenbaum_scaling(_values[3], _values[4], _values[5])
        and not feigenbaum_scaling.applies(_values[2], _values[3], _values[4])
        and not feigenbaum_scaling.applies(_values[0], _values[1], _values[2])
        and not feigenbaum_scaling(_values[6], _values[7], _values[7] + 1 / 1000)
        and abs(ends - _ACCUMULATION)
        < exact("1e-9")  # the table has 9 digits, and this is off 1.3e-10
    )


@theorem
def every_cycle_at_r_equals_four_has_exponent_log_two():
    """Cycles of 3, 5, and 7 steps at r = 4 all part nearby paths by a factor of
    2 each step.

    The law is refused at r = 3.9, and at k = 0, which is the fixed point 0 and
    not a cycle."""
    return all(full_map_exponent(exact(4), k, length) for length in (3, 5, 7) for k in (1, 2)) and (
        not full_map_exponent.applies(exact("3.9"), 1, 3)
        and not full_map_exponent.applies(exact(4), 0, 3)
    )


@theorem
def a_thousand_times_better_start_buys_ten_more_steps():
    """Weather in miniature: precision is paid for in time at a fixed rate, not in proportion."""
    # 2^-50 is about a thousand times smaller than 2^-40: the raw counts, then
    # the formula's.
    more = _raw_steps_to_part(exact(1) / 2**50, exact(1) / 64)
    less = _raw_steps_to_part(exact(1) / 2**40, exact(1) / 64)
    gain = steps_to_part(exact(1) / 2**50, exact(1) / 64) - steps_to_part(
        exact(1) / 2**40, exact(1) / 64
    )
    return (
        abs(more - less - 10) < 2
        and abs(gain - 10) < exact("1e-9")
        and not steps_to_part.applies(exact(1) / 10, exact(1) / 20)
    )


# The double pendulum. A wide start: both arms high, let go at rest. A gentle one: both near down.
# Angles of 3 and 1.5 radians, and a nudge of 1e-10 to the upper one. Gaps are
# noted every 5 units, 7 times; the fine run checks the gap at 25 units with
# half the step.
_UP, _LOW, _NUDGE = exact(3), exact("1.5"), exact("1e-10")
_big = gap_history(_UP, _LOW, _NUDGE, 5, 7, exact("0.02"))
_big_fine = gap_history(_UP, _LOW, _NUDGE, 25, 1, exact("0.01"))
_small = gap_history(exact("0.1"), exact("0.1"), _NUDGE, 5, 7, exact("0.02"))


@theorem
def a_tiny_nudge_of_a_wide_swing_grows_a_hundred_thousand_times():
    """The gaps at 5 and 25 time units. The growth rate is about 0.64 a unit, above 0.5."""
    return grows_exponentially(_big[0], _big[4], 20, exact("0.5")) and _big[4] > _big[0] * 10**5


@theorem
def a_gap_that_is_large_is_out_of_the_law():
    """By 35 units the gap is of the order of the swing, and it cannot grow exponentially more."""
    return _big[6] > exact("0.01") and not grows_exponentially.applies(_big[0], _big[6], 30, 1)


@theorem
def the_growth_does_not_depend_on_the_step():
    """Halving the step moves the gap at 25 units by under 2%. The path itself leaves it later."""
    return abs(_big_fine[0] - _big[4]) < _big[4] / 50


@theorem
def a_gentle_swing_stays_regular():
    """Both arms at 0.1 radians: the nudge of 1e-10 stays below 5e-10 for 35
    units, not growing.

    Small swings are regular, so chaos needs a wide swing."""
    return max(_small) < 5 * _NUDGE and not grows_exponentially(
        _small[0], _small[4], 20, exact(1) / 2
    )


@theorem
def the_wide_swing_keeps_its_energy_while_chaotic():
    """The real thing conserves energy, so the drift over 40 units measures the steps."""
    start = energy_of_pendulum(_UP, _LOW, exact(0), exact(0))
    later = energy_of_pendulum(*double_pendulum(_UP, _LOW, exact(40), exact("0.02")))
    return abs(later - start) < exact("1e-4")


@theorem
def small_swings_have_the_period_of_a_single_pendulum_over_a_root():
    """In the slow mode the lower arm goes root 2 times as far as the upper, and the period is the
    single pendulum's over sqrt(2 - sqrt(2)). A quarter on, the upper arm is straight down."""
    # The period in seconds for one metre, then a quarter of it in the
    # pendulum's own time units.
    length, g = quantity("1 m"), _constants.standard_gravity
    period = _oscillations.pendulum_period(length, g, exact("0.001")) / sqrt(2 - sqrt(exact(2)))
    quarter = (period / sqrt(length / g) / 4).value

    # Start in the slow mode: the lower arm at root 2 times the upper's tiny
    # angle.
    swing, root = exact("0.001"), exact(_isqrt(2 * _P * _P)) / _P

    # After a quarter period the upper arm is at 0; after half, at minus its
    # start.
    one = double_pendulum(swing, swing * root, quarter, exact("0.01"))[0]
    half = double_pendulum(swing, swing * root, quarter * 2, exact("0.01"))[0]
    return abs(one) < swing / 100000 and abs(half + swing) < swing / 1000


@theorem
def a_pendulum_asked_for_nonsense_is_refused_with_a_message():
    """A step of 0 used to be a bare ZeroDivisionError, a negative step or time gave back the
    start, a step of 50 gave 1e100, and a quantity was an AttributeError. Each is refused now."""
    start, time = exact("0.1"), exact(1)
    refused = 0

    # Twelve bad calls, each of which must raise ChemError.
    for call in (
        lambda: double_pendulum(start, start, time, exact(0)),
        lambda: double_pendulum(start, start, time, exact("-0.01")),
        lambda: double_pendulum(start, start, -time, exact("0.01")),
        lambda: double_pendulum(start, start, time, exact(50)),
        lambda: double_pendulum(start, start, time, exact("0.06")),
        lambda: double_pendulum(quantity("0.1 rad"), start, time, exact("0.01")),
        lambda: double_pendulum(start, start, quantity("1 s"), exact("0.01")),
        lambda: gap_history(start, start, _NUDGE, 1, 1, exact(0)),
        lambda: gap_history(start, start, _NUDGE, 1, 0, exact("0.01")),
        lambda: cycle_exponent(exact(5), exact("0.3"), 2),
        lambda: cycle_exponent(exact(4), exact("1/2"), 1),
        lambda: cycle_exponent(exact(4), exact("0.3"), 0),
    ):
        try:
            call()
        except ChemError:
            refused += 1

    # The laws refuse a start of 0 or below and a negative time, and the largest
    # step still runs.
    return (
        refused == 12
        and not steps_to_part.applies(exact(0), exact(1) / 64)
        and not steps_to_part.applies(-exact(1) / 2**40, exact(1) / 64)
        and steps_to_part.applies(exact(1) / 2**40, exact(1) / 64)
        and not grows_exponentially.applies(exact(0), exact("0.005"), 1, 1)
        and not grows_exponentially.applies(exact("0.001"), exact("0.005"), -1, 1)
        and double_pendulum(start, start, time, exact("0.05"))[2] != 0
    )


# A rotor kicked once a turn: the standard map of Chirikov. Between kicks the angle grows by the
# momentum; each kick adds K sin(theta) to the momentum. The step keeps area, as every
# frictionless motion does, so its fixed points are either saddles or centres, by the trace of
# its matrix of derivatives. Each whole momentum 2 pi n is a resonance, around which the
# rotor swings like a pendulum in a band 2 sqrt(K) wide on each side; when neighbouring bands
# touch, at 4 sqrt(K) = 2 pi, a path can wander from one to the next (Chirikov's overlap).


def standard_map(strength, angle, momentum):
    """One kick and one turn: p' = p + K sin(theta), theta' = theta + p'."""
    kicked = momentum + strength * sin(angle)
    return angle + kicked, kicked


def standard_map_slopes(strength, cosine):
    """The matrix of derivatives of (theta', p') by (theta, p), at a point where cos(theta) is
    `cosine`: ((1 + K c, 1), (K c, 1))."""
    return ((1 + strength * cosine, 1), (strength * cosine, 1))


def resonance_half_width(strength):
    """How far the momentum swings from a resonance on its widest closed orbit: 2 sqrt(K), the
    top of the separatrix of the pendulum p^2 / 2 - K cos(theta)."""
    return 2 * sqrt(strength)


def overlap_strength():
    """The kick at which the bands of two neighbouring resonances, 2 pi apart, touch: pi^2 / 4."""
    return pi**2 / 4


def fixed_point_is_stable(trace):
    """Whether a fixed point of a map that keeps area is stable: its two multipliers have
    product 1 and sum `trace`, so they lie on the unit circle exactly when -2 < trace < 2."""
    return -2 < trace < 2


def _a_fixed_point(trace, strength, side):
    """The kick is above zero, and the side is 0 for the fixed point at theta = 0 or 1 for the
    one at theta = pi, where cos(theta) is (-1)^side."""
    return strength > 0 and side in (0, 1)


@law(
    when=_a_fixed_point,
    source=(
        "Chirikov, A universal instability of many-dimensional oscillator systems, Phys. Rep. 52, "
        "263 (1979), doi:10.1016/0370-1573(79)90023-1; Chirikov and Shepelyansky, Chirikov "
        "standard map, Scholarpedia 3, 3550 (2008), doi:10.4249/scholarpedia.3550"
    ),
)
def kicked_rotor_fixed_points(trace, strength, side):
    """The trace of the matrix of derivatives of the standard map at its fixed point on `side`
    is 2 + K cos(theta): 2 + K at theta = 0, 2 - K at theta = pi.

    Exact. With `fixed_point_is_stable` it says that the point at 0 is never stable and the one
    at pi is stable for K below 4.
    """
    (a, _), (_, d) = standard_map_slopes(strength, (-1) ** side)
    return trace == a + d


@theorem
def the_standard_map_keeps_area():
    """The determinant of its matrix of derivatives is 1 for every kick and every angle: here
    for kicks 1/2, 1, and 5 and cosines -1, -1/3, 0, and 1."""
    for strength in (exact("1/2"), exact(1), exact(5)):
        for cosine in (exact(-1), exact("-1/3"), exact(0), exact(1)):
            (a, b), (c, d) = standard_map_slopes(strength, cosine)
            if a * d - b * c != 1:
                return False
    return True


@theorem
def the_rotor_at_rest_stays_and_the_upright_one_falls():
    """theta = 0 with no momentum stays where it is. The fixed point at pi is stable for K = 1
    and K = 3.9 and unstable at K = 4.1; the one at 0 is a saddle for any kick."""
    law = kicked_rotor_fixed_points
    angle, momentum = standard_map(exact(1), exact(0), exact(0))

    def stable(strength, side):
        (a, _), (_, d) = standard_map_slopes(strength, (-1) ** side)
        return law(a + d, strength, side) and fixed_point_is_stable(a + d)

    return (
        agrees(angle, 0)
        and agrees(momentum, 0)
        and law(exact(-1), exact(3), 1)
        and law(exact(5), exact(3), 0)
        and stable(exact(1), 1)
        and stable(exact("3.9"), 1)
        and not stable(exact("4.1"), 1)
        and not stable(exact("0.01"), 0)
    )


# The kick at which the last unbroken curve, the golden one, breaks (Greene 1979, MacKay 1983),
# and a proof that no curve survives past 63/64 (MacKay and Percival 1985), as Chirikov and
# Shepelyansky give them.
_golden_border = measured("0.971635(1)", "chirikov-shepelyansky-2008")


@theorem
def overlapping_resonances_overestimate_the_border_two_and_a_half_times():
    """Neighbouring bands touch at K = pi^2 / 4 = 2.47, where each reaches 2 sqrt(K) = pi to
    each side, so the two together span the 2 pi between them;
    the momentum is in fact free to wander from K = 0.971635, below the proven bound 63/64.
    The simple overlap is 2.5 times too high."""
    k = overlap_strength()
    return (
        agrees(2 * resonance_half_width(k), 2 * pi)
        and exact("2.46") < k < exact("2.47")
        and _golden_border < exact("63/64") < k
        and exact("2.5") < k / _golden_border < exact("2.6")
    )


@theorem
def a_fixed_point_needs_a_kick_and_a_side():
    """With no kick nothing moves at all, and the fixed points are only at 0 and pi."""
    law = kicked_rotor_fixed_points
    return (
        law.applies(exact(1), exact(1), 1)
        and not law.applies(exact(2), exact(0), 1)
        and not law.applies(exact(3), exact(1), 2)
    )


# The Lorenz system: three modes of a layer of fluid heated from below,
# x' = sigma (y - x), y' = x (r - z) - y, z' = x y - b z, with sigma the Prandtl number, r the
# Rayleigh number over its critical value, and b a shape of the cell (Lorenz 1963, eqs. 25-27).
# For r above 1 the fluid turns over steadily, in either direction, at x = y = +-sqrt(b (r - 1)),
# z = r - 1.
def lorenz_coefficients(sigma, r, b):
    """The coefficients of lambda^2, lambda and 1 in the characteristic equation of a small
    disturbance to steady convection: lambda^3 + (sigma + b + 1) lambda^2 + (r + sigma) b lambda
    + 2 sigma b (r - 1) = 0 (Lorenz 1963, eq. 33)."""
    return sigma + b + 1, (r + sigma) * b, 2 * sigma * b * (r - 1)


def lorenz_critical(sigma, b):
    """The Rayleigh number, in units of its critical value, at which steady convection becomes
    unstable: sigma (sigma + b + 3) / (sigma - b - 1) (Lorenz 1963, eq. 34)."""
    if not sigma > b + 1:
        raise ChemError(
            f"steady convection never loses its stability unless sigma > b + 1: {sigma}"
        )
    return sigma * (sigma + b + 3) / (sigma - b - 1)


def _steady_convection(stable: bool, sigma, r, b):
    """The fluid turns over steadily, so r is above 1; b is above zero; and sigma is above b + 1,
    without which steady convection never loses its stability."""
    return b > 0 and sigma > b + 1 and r > 1


@law(
    when=_steady_convection,
    source=(
        "Lorenz, Deterministic Nonperiodic Flow, J. Atmos. Sci. 20, 130 (1963), eqs. 33-34, "
        "doi:10.1175/1520-0469(1963)020<0130:DNF>2.0.CO;2"
    ),
)
def steady_convection_holds_below_the_critical_rayleigh_number(stable: bool, sigma, r, b):
    """Steady convection in the Lorenz system is `stable` exactly when r is below
    `lorenz_critical`.

    A disturbance dies away when every root of the characteristic equation has a negative real
    part. Its coefficients are all positive, so by Hurwitz's test that holds when the product of
    the first two exceeds the third, and it fails past the r where they are equal: Lorenz's
    eq. 34. Below r = 1 the fluid does not turn over at all, and the law says nothing.
    """
    first, second, third = lorenz_coefficients(sigma, r, b)
    return stable == (first * second > third) and stable == (r < lorenz_critical(sigma, b))


@theorem
def lorenz_found_steady_convection_unstable_past_470_over_19():
    """With sigma = 10 and b = 8/3, as Lorenz took from Saltzman, steady convection fails at
    r = 470/19 = 24.74; at r = 28, where Lorenz followed his famous path, it is unstable, and at
    r = 20 it is stable. At 470/19 the product of the first two coefficients equals the third."""
    sigma, b = exact(10), exact("8/3")
    critical = lorenz_critical(sigma, b)
    first, second, third = lorenz_coefficients(sigma, critical, b)
    return (
        critical == exact("470/19")
        and first * second == third
        and steady_convection_holds_below_the_critical_rayleigh_number(False, sigma, exact(28), b)
        and steady_convection_holds_below_the_critical_rayleigh_number(True, sigma, exact(20), b)
    )


@theorem
def the_jacobian_at_lorenzs_steady_state_gives_his_characteristic_equation():
    """At r = 28 Lorenz's steady state is (6 sqrt 2, 6 sqrt 2, 27). The matrix of the flow's
    derivatives there has trace -(sigma + b + 1), principal minors summing to (r + sigma) b, and
    determinant -2 sigma b (r - 1): the coefficients of eq. 33."""
    sigma, r, b = exact(10), exact(28), exact("8/3")
    x = sqrt(b * (r - 1))
    jacobian = matrix([-sigma, sigma, 0], [r - (r - 1), -1, -x], [x, x, -b])
    first, second, third = lorenz_coefficients(sigma, r, b)
    minors = sigma * b + (b + x * x) + (sigma - sigma * (r - (r - 1)))
    trace = -sigma - 1 - b
    return (
        agrees(x * x, exact(72))
        and trace == -first
        and agrees(minors, second)
        and agrees(det(jacobian), -third)
    )


@theorem
def below_the_onset_there_is_no_steady_convection_to_test():
    """At r = 20 the law applies; at r = 1/2 the fluid does not turn over, and it does not."""
    sigma, b = exact(10), exact("8/3")
    law = steady_convection_holds_below_the_critical_rayleigh_number
    return law.applies(True, sigma, exact(20), b) and not law.applies(True, sigma, exact("1/2"), b)

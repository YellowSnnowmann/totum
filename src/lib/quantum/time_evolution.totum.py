"""How quantum states change in time, for any system with a finite number of states.

The energy is a matrix H, and the state obeys i hbar d(psi)/dt = H psi (Schroedinger). If H is
steady, the answer is exp(-i H t / hbar) applied to the state. Here that is summed as a series, with
a proven bound on what is left out, so a result can be trusted as far as its error says.

Energies and times may have units, with `hbar` from `constants`. With plain numbers hbar is 1.
"""

from totum.numbers.units import _provenance, middle

_constants = use("constants")
_m = use("matrices")
_magnetic = use("magnetic_moments")
_perturbation = use("perturbation")
_schrodinger = use("schrodinger")
_half = exact("1/2")

# The dimension of a plain number: no power of any of the seven base units.
_NONE = (0,) * 7

MOST_TURNING = 400
"""The most radians that a state is followed for. More would take several seconds.

They are counted as the largest sum of sizes along a row of the energy matrix, times time over hbar.
No level turns faster than that, and often all of them are slower.
"""

# The most that a piece of the series may leave out, and a zero that is a
# `Quantity`.
_LEFT_OUT = exact("1e-25")
_ZERO = quantity("0")

# One, give or take 1e-45. Exact fractions grow at every step, and a tiny error stops that.
_ROUND = Quantity.bounded(exact(1), _NONE, exact("1e-45"))


def _parts(x):
    """The real and the imaginary part of a number, which need not be exact."""
    whole = x * amplitude(1) * _ROUND
    return whole.re, whole.im


def _centre(x):
    """The exact centre of the bounds of a number. `middle` would round it, which is an error."""
    return Quantity(x.value, _NONE, measured=x.measured)


def _size(x):
    """A number that is surely at least the size of an entry."""
    return sum(abs(part).most for part in _parts(x))


def _must_be_matrices(*given):
    """Nothing, if each of these is a `Matrix`; otherwise a `ChemError`."""
    if not all(isinstance(one, _m.Matrix) for one in given):
        raise ChemError("states and energies are each a `Matrix`, as made by `matrices`")


def _must_be_above_zero(hbar):
    """Nothing, if hbar is above zero; otherwise a `ChemError` that says how
    to go back in time."""
    if not hbar > 0 * hbar:
        raise ChemError(
            f"hbar is above zero, not {hbar}; to go back in time, use a time below zero"
        )


def _turning(energy, time, hbar):
    """The middle of what H t / hbar may be, row by row, then how large that is and how far off.

    The middle is made to equal its own dagger, as the true one does. Both sizes are the largest
    sum along a row: a matrix like these makes no state longer than by that factor. The last answer
    carries the citations and conditions from the quantities used.
    """
    _must_be_matrices(energy)
    _must_be_above_zero(hbar)
    if not _m.observable(energy):
        raise ChemError("only a matrix equal to its own dagger can be an energy")
    by = time / hbar
    parts = {
        (i, j): _parts(x * by)
        for i, row in enumerate(energy.rows)
        for j, x in enumerate(row)
        if not _m.is_zero(x)
    }
    if any(x.dimension != _NONE for pair in parts.values() for x in pair):
        raise ChemError(
            "energy times time over hbar must be a plain number: with units, give the "
            "`reduced_planck` of `constants` as hbar"
        )

    # Average each entry with the mirror image of the one across the diagonal,
    # conjugated, so that the middle equals its own dagger. Half the errors of
    # both are how far off that is.
    rows, sizes, gaps = ([[] for _ in energy.rows], *([exact(0)] * energy.shape[0] for _ in "ab"))
    none = (_ZERO, _ZERO)
    for i, j in {*parts, *((j, i) for i, j in parts)}:
        (a, b), (c, d) = parts.get((i, j), none), parts.get((j, i), none)
        re, im = (a.value + c.value) / 2, (b.value - d.value) / 2
        rows[i].append((j, re * _ROUND, im * _ROUND))
        sizes[i] += abs(re) + abs(im)
        gaps[i] += (a.error + b.error + c.error + d.error) / 2
    provenance = _provenance(Quantity(exact(0)), *(x for pair in parts.values() for x in pair))
    return rows, max(sizes), max(gaps), provenance


def evolved(state, energy, time, hbar=1):
    """The state, as a column, after a time in which the energy matrix stays the same.

    The time is cut into pieces, and the series of the exponential is summed for each. After the
    term of order n, the rest is below its size times r + r^2 + ..., with r the turning of one
    piece over n + 1. What rounding adds in a piece is known from the bounds of its sums. Errors of
    earlier pieces do not grow, as the true change keeps the length of every state, and so also of
    the gap between two. So all of them are simply added up, and given to each number at the end.

    If the energy or the time has an error, the state is followed for the middle of both. Two
    energies A and B, times time over hbar, lead to states that are at most as far apart as A - B is
    large, and never further than twice their length. So an energy of 1.000(1) after 10 radians
    adds 0.03 to the error, as its bounds are three times the stated uncertainty.
    """
    _must_be_matrices(state, energy)
    rows, size, gap, energy_provenance = _turning(energy, time, hbar)
    if size > MOST_TURNING:
        raise ChemError(
            f"this state turns by up to {float(size):.4g} radians, and at most {MOST_TURNING} can "
            "be followed; measure energies from the middle of the levels, or take a shorter time"
        )
    if energy.shape[1] != state.shape[0] or state.shape[1] != 1:
        raise ChemError(f"a state for this energy is a column of {energy.shape[1]} rows")

    # Cut the time into pieces that each turn by at most 8 radians, so that the
    # series is short.
    pieces = int(size // 8) + 1
    each = size / pieces
    now = [_parts(x) for (x,) in state.rows]
    provenance = _provenance(
        Quantity(exact(0)), energy_provenance, *(x for pair in now for x in pair)
    )

    # The error so far: that of the state, and what the error of the energy can
    # add.
    length = sqrt(sum(abs(x).most ** 2 for pair in now for x in pair)).most
    off = sum(re.error + im.error for re, im in now) + min(gap, 2) * length

    # Each piece adds the terms (-i H t / hbar)^n / n! of the series until what
    # is left is tiny.
    for _ in range(pieces):
        term = [(_centre(re), _centre(im)) for re, im in now]
        total, order = list(term), 0
        bound = sum(abs(x).value for pair in term for x in pair)  # At least its length.
        while True:
            order += 1
            bound = bound * each / order
            turned_ = (_row_times(row, term) for row in rows)

            # Times -i: the real part becomes the imaginary one, with its sign reversed.
            term = [(im / (pieces * order), -re / (pieces * order)) for re, im in turned_]
            total = [(a + c, b + d) for (a, b), (c, d) in zip(total, term, strict=True)]
            ratio = each / (order + 1)
            if ratio < _half and 2 * ratio * bound < _LEFT_OUT:
                break

        # What the series left out, and what rounding added.
        off += 2 * ratio * bound + sum(re.error + im.error for re, im in total)
        now = total

    # The bound applies to each coordinate. The errors can have different signs.
    def bounded(part):
        return _provenance(Quantity(part.value, _NONE, off), provenance)

    after = ([Amplitude(bounded(re), bounded(im))] for re, im in now)

    # The energy may link the parts of a system, but does not change which states belong to which.
    return _m.Matrix(after, (_m.cuts_that_fit(state.cuts[0], energy.cuts[0]), ()))


def moves_as_schrodinger_says(state, derivative, energy, hbar=1):
    """Check i hbar dψ/dt = H(t)ψ for a finite state at a supplied instant."""
    _must_be_matrices(state, derivative, energy)
    _must_be_above_zero(hbar)
    if not _m.observable(energy):
        raise ChemError("only a matrix equal to its own dagger can be an energy")
    if state.shape != (energy.shape[1], 1) or derivative.shape != state.shape:
        raise ChemError("the state and its derivative must be columns that fit the energy")
    turning = (energy @ state) * amplitude(0, -1)
    pairs = zip(derivative.rows, turning.rows, strict=True)
    for (rate,), (right,) in pairs:
        rate, right = (rate * amplitude(1)) * hbar, right * amplitude(1)
        for actual, expected in ((rate.re, right.re), (rate.im, right.im)):
            if (
                actual.dimension != expected.dimension
                and not _m.is_zero(actual)
                and not _m.is_zero(expected)
            ):
                raise ChemError(
                    "hbar times the derivative must have the same unit as H times the state"
                )
            # Compare in common units. A vanishing entry is zero in any unit.
            if not _schrodinger.time_dependent_equation(
                Quantity(actual.value, _NONE, actual.error, measured=actual.measured),
                Quantity(expected.value, _NONE, expected.error, measured=expected.measured),
            ):
                return False
    return True


def _dyson_schedule(segments, hbar):
    """Give a nonempty list or tuple of pairs of a Hermitian energy matrix and duration,
    in chronological order. The matrices have the same size, the durations are nonnegative,
    and hbar is positive.
    """
    if not isinstance(segments, list | tuple) or not segments or not hbar > 0 * hbar:
        return False
    if not all(isinstance(segment, list | tuple) and len(segment) == 2 for segment in segments):
        return False
    first, _ = segments[0]
    return (
        isinstance(first, _m.Matrix)
        and first.shape[0] == first.shape[1]
        and all(
            isinstance(energy, _m.Matrix)
            and energy.shape == first.shape
            and _m.observable(energy)
            and time >= 0 * time
            for energy, time in segments
        )
    )


def dyson_second_order(segments, hbar=1):
    """The time-ordered propagator through degree two, and its operator-norm remainder bound.

    Give a nonempty list or tuple of (Hermitian energy matrix, duration) pairs in chronological
    order. Each segment is constant. For A(t) = -i H(t)/hbar the two terms are the integrals
    of A(t) and A(t) A(s) over s < t. Later matrices act on the left.

    Iterate the integral equation for U twice. The remainder integrates
    A(t) A(s) A(r) U(r) over r < s < t. Since U(r) is unitary, the integrand's norm is at most
    the product of three norms of A. Its integral is at most B^3/6, where B bounds the
    time integral of the norm of A. This argument works also for integrable time-varying H.
    """
    if not _dyson_schedule(segments, hbar):
        raise ChemError(_dyson_schedule.__doc__)
    first = second = None
    bound, inputs = exact(0), []
    for energy, time in segments:
        _, size, gap, provenance = _turning(energy, time, hbar)
        factor = amplitude(0, -1) * (time / hbar)
        scaled = _m.Matrix(
            ([0 if _m.is_zero(x) else x * factor for x in row] for row in energy.rows),
            energy.cuts,
        )
        if first is None:
            first = second = scaled * 0
        second = second + scaled @ (first + scaled / 2)
        first = first + scaled
        bound += size + gap
        inputs.append(provenance)
    return _m.identity(first.shape[0]) + first + second, _provenance(
        Quantity(bound**3 / 6, _NONE), *inputs
    )


def _dyson_comparison(segments, hbar):
    """Give a nonempty list or tuple of pairs of a Hermitian energy matrix and duration,
    in chronological order. The matrices have the same size, the durations are nonnegative,
    and hbar is positive. The centre of each segment turns by at most 400 radians.
    """
    return _dyson_schedule(segments, hbar) and all(
        _turning(energy, time, hbar)[1] <= MOST_TURNING for energy, time in segments
    )


@law(when=_dyson_comparison)
def dyson_remainder(segments, hbar):
    """The second-order Dyson operator differs from exact evolution by at most B³/6.

    The concrete check independently composes the constant-H propagators. It rejects an entry
    whose entire enclosure lies past the bound. The stronger operator-norm result follows from
    ordered integrals and unitarity, as in dyson_second_order. Its certificate awaits time-ordered
    matrix integrals in https://github.com/tinyhumansai/totum/issues/321.
    """
    order_two, bound = dyson_second_order(segments, hbar)
    raw = _m.identity(order_two.shape[0])
    for energy, time in segments:
        raw = change(energy, time, hbar) @ raw
    return all(
        (entry * amplitude(1)).probability.least <= (bound**2).most
        for row in (raw - order_two).rows
        for entry in row
    )


def _in_a_linear_sweep(link, speed):
    """The link and sweep speed are positive. Use hbar = 1."""
    return link > 0 and speed > 0


def adiabatic_jump_bound(link, speed):
    """Bound the chance of leaving the lower level in a finite linear sweep, with hbar = 1.

    The Hamiltonian is link X + speed t Z / 2. Start in the lower eigenstate. The
    bound holds for any start and finish times, as long as the sweep proceeds forward.
    """
    if not (link > 0 and speed >= 0):
        raise ChemError("the link must be positive and the sweep speed nonnegative")
    bound = quantity("1") * (speed / link**2) ** 2
    if bound.dimension != _NONE:
        raise ChemError("give the sweep in units with hbar = 1")
    return Quantity(min(exact(1), bound.most), _NONE, measured=bound.sources or bound.measured)


def _adiabatic_case(link, speed, chance):
    """The link is positive, the sweep speed nonnegative, and the transition chance
    from zero to one. Use hbar = 1.
    """
    return link > 0 and speed >= 0 and 0 <= chance <= 1


@law(
    when=_adiabatic_case,
    source=(
        "David Tong, Topics in Quantum Mechanics lecture notes, "
        "https://davidtong.org/teaching/topics-in-quantum-mechanics/, §2.3.3, The "
        "Adiabatic Approximation"
    ),
)
def follows_the_lower_level(link, speed, chance):
    """Check the adiabatic bound for the upper-level chance at the end of a finite linear sweep.

    In the instantaneous eigenbasis, E = sqrt(link² + (speed t/2)²), the phase gap is 2E,
    and the off-diagonal rotation rate has magnitude f = link speed/(4E²). Integrate the
    excited amplitude by parts against the gap phase. The endpoint and total variation terms
    are at most 4 max(f/(2E)), because f/(2E) rises to its peak and then falls. The term with
    the derivative of the lower amplitude is at most max(f/(2E)) times the integral of f,
    which is at most pi/2. Since max(f/(2E)) = speed/(8 link²), the amplitude is bounded
    by speed/link², and the chance by its square.

    The certificate from Schrödinger's equation awaits oscillatory integration by parts
    along an evolving state in https://github.com/tinyhumansai/totum/issues/321.
    """
    return chance <= adiabatic_jump_bound(link, speed)


def _row_times(row, state):
    """One row of the energy times a state, as a real and an imaginary part."""
    re, im = _ZERO, _ZERO
    for j, a, b in row:
        c, d = state[j]
        if a.value or a.error:
            re, im = re + a * c, im + a * d
        if b.value or b.error:
            re, im = re - b * d, im + b * c
    return re, im


def change(energy, time, hbar=1):
    """The matrix exp(-i H t / hbar), which takes every state to what it becomes."""
    _must_be_matrices(energy)
    size = energy.shape[0]
    columns = [
        evolved(_m.column(*(int(i == k) for i in range(size))), energy, time, hbar)
        for k in range(size)
    ]
    rows = ([column.rows[i][0] for column in columns] for i in range(size))
    return _m.Matrix(rows, energy.cuts)  # It acts on the same parts as the energy.


def chances(state):
    """The chance to find each of the states that the column is written in."""
    return [(x * turn(0)).probability for (x,) in state.rows]


def changing(observable, energy, hbar=1):
    """The observable whose average is the rate of change of this one: i [H, A] / hbar."""
    _must_be_above_zero(hbar)
    return _m.commutator(energy, observable) * (amplitude(0, 1) / hbar)


def _a_state_and_the_energy_that_moves_it(observable, energy, state, time, hbar):
    """The observable and the energy are matrices, the state is a matrix, and hbar is above zero."""
    return all(isinstance(x, _m.Matrix) for x in (observable, energy, state)) and hbar > 0 * hbar


@law(
    when=_a_state_and_the_energy_that_moves_it,
    source=(
        "D. Tong, Lectures on Quantum Field Theory (Cambridge Part III), section 2.6, "
        "eqs (2.77)-(2.78): dO_H/dt = i[H, O_H] with hbar = 1, "
        "https://www.damtp.cam.ac.uk/user/tong/qft/qft.pdf"
    ),
)
def averages_change_by_commutators(observable, energy, state, time, hbar):
    """The average of A changes at the rate of the average of i [H, A] / hbar (Ehrenfest).

    The case is compared with the gap between a moment before and a moment after. Such a gap
    differs from the rate by at most a sixth of the moment squared times the third derivative.
    """
    return _moves_with(observable, changing(observable, energy, hbar), energy, state, time, hbar)


def _moves_with(observable, rate_of_it, energy, state, time, hbar):
    """Whether the average of one observable changes at the rate that another one says."""
    _, turning, _, _ = _turning(energy, time, hbar)
    moment = exact("1e-8")
    before, now, after = (
        evolved(state, energy, time * (1 + sign * moment), hbar) for sign in (-1, 0, 1)
    )
    gap = _m.average(observable, after) - _m.average(observable, before)
    rate = _m.average(rate_of_it, now) * time
    unit = max(sum(_size(x) for x in row) for row in observable.rows)
    missing = Quantity.bounded(exact(0), _NONE, moment**2 * (2 * turning) ** 3 * unit)
    return agrees(gap / (2 * moment) + missing, rate, within=exact("1e-3"))


def _an_observable_and_an_energy_of_one_size(observable, energy):
    """The observable and the energy are square matrices of one size."""
    return (
        all(isinstance(x, _m.Matrix) for x in (observable, energy))
        and observable.shape == energy.shape
        and observable.shape[0] == observable.shape[1]
    )


@law(
    when=_an_observable_and_an_energy_of_one_size,
    source=(
        "R. Fitzpatrick, Quantum Mechanics (2010), "
        "https://farside.ph.utexas.edu/teaching/qmech/Quantum/Quantum.html, section "
        "4.12, Stationary States, after eq (299): an operator with no explicit time "
        "dependence that commutes with H has time-independent expectation values"
    ),
)
def stays_the_same(observable, energy):
    """What commutes with the energy never changes its average, in any state."""
    nothing = observable * 0
    return _m.same(_m.commutator(energy, observable) * amplitude(1), nothing * amplitude(1))


def earlier_view(observable, energy, time, hbar=1):
    """The same physics with states that stand still and observables that move (Heisenberg)."""
    step = change(energy, time, hbar)
    return step.dagger @ observable @ step


# The Pauli matrices, a spin that points up, and one that points sideways, along
# x.
_x, _y, _z = _m.pauli
_up = _m.column(1, 0)
_sideways = _m.column(_m.root(1 / 2), _m.root(1 / 2))


def driven(drive, offset):
    """The energy of a spin near resonance, as seen while turning along with the radio wave."""
    return (_x * drive + _z * offset) * _half


# Runaway into a crowd of levels, for the golden rule.

# How many levels the crowd has.
_CROWD = 81


def _short_enough(link, spacing, time):
    """At most two lifetimes, below pi / spacing, and over 20 / width; the width is 20 rates."""
    if not spacing > 0:
        return False
    width = _CROWD * spacing
    rate = _perturbation.continuum_rate(link, 1 / spacing, 1)
    return rate * 20 < width and 20 / width < time < pi / spacing and rate * time < 2


def _leak_into_the_crowd(link, spacing, time, crowd=_CROWD):
    """Follow one level that is linked to each of 81 others, by Schroedinger's equation."""
    # Level 0 is linked to each level of the crowd, which lie at even steps
    # around it.
    rows = [[exact(0)] * (crowd + 1) for _ in range(crowd + 1)]
    for k in range(1, crowd + 1):
        rows[0][k] = rows[k][0] = link
        rows[k][k] = (k - 1 - crowd // 2) * spacing
    start = _m.column(1, *[0] * crowd)
    return chances(evolved(start, _m.Matrix(rows), time))[0]


@reduction(
    of=_leak_into_the_crowd,
    when=_short_enough,
    tried=[
        (exact("1/2"), exact(1), exact(1)),
        (exact("1/4"), exact(1), exact(1)),
        # The furthest off that a scan of the whole range found.
        (exact("3/4"), exact(1), exact("0.348")),
    ],
    within=exact("0.03"),
)
def chance_to_stay(link, spacing, time):
    """The chance that a level has not yet leaked into a crowd of others (Fermi's golden rule).

    The levels of the crowd are evenly spaced and each is linked to it alike. With hbar = 1, and
    with a crowd of 81 levels, which is what the range is about. In a wider one the rule holds
    better, and from an earlier time on.
    """
    return exp(-_perturbation.continuum_rate(link, 1 / spacing, 1) * time)


# Two levels that sweep past each other.


def _sweep_is_wide(link, speed):
    """The link is not zero, the energies sweep, and the chance to jump is over a thousandth."""
    return link > 0 and speed > 0 and 2 * pi * link**2 / speed < exact("6.9")


def _sweep_two_levels(link, speed):
    """Start in the lower level, sweep the energies past each other in small steps, and look."""
    # Sweep from 24 units of time before the crossing to 24 after, in 1600
    # steps.
    reach, steps = exact(24), 1600

    # One unit of time in which the sweep changes the energies as much as the link does.
    scale = middle(sqrt(speed)).value
    g, step = exact(link) / scale, 2 * reach / steps

    def lower(time):
        """The state of least energy while the two levels are `time` apart."""
        tilt = time / 2
        whole = sqrt(tilt**2 + g**2)
        size = sqrt(2 * whole * (whole + abs(tilt)))
        parts = (
            (-g / size, (whole + tilt) / size) if tilt > 0 else ((tilt - whole) / size, g / size)
        )
        return tuple(middle(x) for x in parts)

    # Start in the lower level, as the real part and the imaginary part of two
    # amplitudes.
    a, b = lower(-reach)
    now = [a, 0 * a, b, 0 * b]
    for k in range(steps):
        tilt = (-reach + (k + _half) * step) / 2
        whole = middle(sqrt(tilt**2 + g**2))
        c, s = middle(cos(whole * step)), middle(sin(whole * step) / whole)

        # cos - i sin (H / whole) keeps the chances adding up to 1, whatever the step.
        ar, ai, br, bi = now
        now = [
            middle(x)
            for x in (
                c * ar + s * (tilt * ai + g * bi),
                c * ai - s * (tilt * ar + g * br),
                c * br + s * (g * ai - tilt * bi),
                c * bi - s * (g * ar - tilt * br),
            )
        ]

    # What is still in the lower level at the end stayed; the rest jumped.
    a, b = lower(reach)
    stayed = (a * now[0] + b * now[2]) ** 2 + (a * now[1] + b * now[3]) ** 2
    return 1 - stayed


def landau_zener_chance(link, speed):
    """The upper-level chance for the same linear sweep from minus to plus infinity."""
    if not _in_a_linear_sweep(link, speed):
        raise ChemError(_in_a_linear_sweep.__doc__)
    return exp(-2 * pi * link**2 / speed)


def _landau_zener_case(link, speed, chance):
    """The link and sweep speed are positive and the transition chance is from zero to one.
    Use hbar = 1.
    """
    return _in_a_linear_sweep(link, speed) and 0 <= chance <= 1


@law(
    when=_landau_zener_case,
    source=(
        "C. Zener, Non-adiabatic crossing of energy levels, Proc. R. Soc. A 137, 696 "
        "(1932), doi:10.1098/rspa.1932.0165. The asymptotic proof waits on "
        "special-function asymptotics, tinyhumansai/totum#321."
    ),
)
def landau_zener(link, speed, chance):
    """The exact asymptotic upper-level chance for a linear sweep starting in the lower level.

    The finite-duration counterpart is follows_the_lower_level. The asymptotic
    derivation from Schrödinger's equation awaits special-function asymptotics in
    https://github.com/tinyhumansai/totum/issues/321.
    """
    return agrees(chance, landau_zener_chance(link, speed))


@reduction(
    of=_sweep_two_levels,
    when=_sweep_is_wide,
    tried=[
        (exact("1/4"), exact(1)),
        (exact("1/2"), exact(1)),
        (exact("1/2"), exact("1/2")),
        # Next to the edge of the range, where it is furthest off.
        (exact(1), exact("0.912")),
    ],
    within=exact("0.01"),
)
def chance_to_jump(link, speed):
    """The chance to end in the other level when two linked levels sweep past each other.

    `speed` is how fast their energies move apart. Swept slowly, the system stays in the lower one
    and so changes its character; swept fast, it has no time to (Landau and Zener). With hbar = 1.
    """
    return landau_zener_chance(link, speed)


@theorem
def a_steady_wave_flips_a_spin_as_rabi_found():
    """`magnetic_moments` has the formula. Here the same comes from Schroedinger's equation."""
    # Each case is the strength of the drive, how far off resonance it is, and
    # the time.
    cases = (("3", "4", "1/2"), ("1", "0", "5"), ("2", "1/3", "7"))
    return all(
        agrees(
            chances(evolved(_up, driven(drive, offset), time))[1],
            _magnetic.flip_chance(drive, offset, time),
        )
        for drive, offset, time in (tuple(exact(x) for x in case) for case in cases)
    )


@theorem
def nothing_is_lost_and_it_can_be_run_back():
    """The change keeps every chance, and the same time with its sign reversed undoes it."""
    energy = _m.Matrix([[1, amplitude(0, 2), 0], [amplitude(0, -2), -1, 3], [0, 3, exact("1/2")]])
    there, back = change(energy, exact(2)), change(energy, exact(-2))
    one = _m.identity(3)
    return _m.unitary(there) and _m.same(back @ there, one) and _m.same(there.dagger, back)


@theorem
def a_state_of_definite_energy_only_turns_its_phase():
    """All its chances stay as they are. This is why atoms do not wear out."""
    after = evolved(_sideways, _x * 3, exact(1))
    expected = _sideways * phase(-3)
    return _m.same(after, expected) and all(agrees(p, _half) for p in chances(after))


@theorem
def two_energies_beat_at_their_gap():
    """With energies 0.1 eV apart, a mixture of both is back after 41 fs, and opposite halfway."""
    hbar, electronvolt = _constants.reduced_planck, quantity("1 eV")

    # Two levels at plus and minus 0.05 eV, so 0.1 eV apart; h / 0.1 eV is
    # 41.357 fs.
    energy = _z * (electronvolt / 20)
    round_trip = _constants.planck / (electronvolt / 10)
    there, back = (_m.average(_x, evolved(_sideways, energy, round_trip / k, hbar)) for k in (2, 1))
    return (
        agrees(there, -1)
        and agrees(back, 1)
        and abs(round_trip - quantity("41.357 fs")) < quantity("0.001 fs")
    )


@theorem
def either_the_state_or_the_question_may_move():
    """Schroedinger moves the states, and Heisenberg the observables. No average can tell."""
    energy, time = driven(exact(2), exact(1)), exact("3/2")
    return all(
        agrees(
            _m.average(a, evolved(_sideways, energy, time)),
            _m.average(earlier_view(a, energy, time), _sideways * amplitude(1)),
            within=exact("1e-20"),
        )
        for a in (_x, _y, _z)
    )


@theorem
def a_spin_turns_around_its_field():
    """The rates of the three averages follow from commutators, and the part along it stays."""
    energy, time = _z * exact("3/2"), exact("2/3")
    return (
        all(averages_change_by_commutators(a, energy, _sideways, time, 1) for a in (_x, _y))
        and not _moves_with(_x, _y * 3, energy, _sideways, time, 1)
        and _m.same(changing(_x, energy), _y * -3)
        and stays_the_same(_z, energy)
        and not stays_the_same(_x, energy)
        and stays_the_same(energy, energy)
    )


@theorem
def the_golden_rule_fails_when_the_crowd_answers():
    """Levels at regular steps all come back into step after 2 pi over the spacing.

    Then the level fills up again, and the rule, which says that it stays empty, is refused.
    """
    link, spacing, late = exact("1/2"), exact(1), middle(2 * pi).value
    again = _leak_into_the_crowd(link, spacing, late + exact("3/5"), crowd=21)
    return again > exact("0.2") and not chance_to_stay.applies(link, spacing, late)


@theorem
def the_decay_rate_is_fermis():
    """`perturbation` states the rule with units. A state per 1 eV means a spacing of 1 eV.

    This shows only that the two write the same rule. That the rule is right is what
    `chance_to_stay` is held against Schroedinger's equation for.
    """
    electronvolt, hbar = quantity("1 eV"), _constants.reduced_planck
    rate = _perturbation.golden_rule(electronvolt / 2, 1 / electronvolt)
    unit = hbar / electronvolt
    return (
        _perturbation.fermi_golden_rule(electronvolt / 2, 1 / electronvolt, rate)
        and agrees(rate * unit, pi / 2)
        and agrees(exp(-rate * unit), chance_to_stay(_half, exact(1), exact(1)))
    )


@theorem
def a_slow_sweep_stays_low_and_a_fast_one_jumps():
    """Swept slowly, the system nearly always stays in the lower level; swept
    fast, it jumps.

    A link so strong that the chance to jump would be below a thousandth is out
    of range.
    """
    link = exact("1/2")
    slow, fast = chance_to_jump(link, exact("1/4")), chance_to_jump(link, exact(100))
    return (
        slow < exact("0.002") and fast > exact("0.98") and not chance_to_jump.applies(exact(2), 1)
    )


@theorem
def later_drives_act_on_the_left():
    """Two noncommuting pulses agree with the ordered expansion and its bound."""
    step = exact("1/10")
    segments = ((_x, step), (_z, step))
    return dyson_remainder(segments, 1) and not dyson_remainder.applies(((_x, -step),), 1)


@theorem
def the_finite_sweep_has_a_rate_bound():
    """On the slow side, the bound vanishes quadratically as the sweep speed goes to zero."""
    link, speed = exact(1), exact("1/10")
    jumped = _sweep_two_levels(link, speed)
    return (
        follows_the_lower_level(link, speed, jumped)
        and adiabatic_jump_bound(link, speed / 2) == adiabatic_jump_bound(link, speed) / 4
        and follows_the_lower_level(link, 0, 0)
        and not follows_the_lower_level.applies(0, speed, jumped)
        and landau_zener(link, speed, landau_zener_chance(link, speed))
        and not landau_zener.applies(link, 0, jumped)
    )


@theorem
def the_instantaneous_rate_uses_the_current_energy():
    """An x drive starts to move population amplitude into the other basis state."""
    rate = _m.column(0, amplitude(0, -1))
    return moves_as_schrodinger_says(_up, rate, _x) and not moves_as_schrodinger_says(_up, rate, _z)


@theorem
def averages_need_matrices_and_a_constant_that_is_above_zero():
    """A number for the energy, and a hbar of zero, are refused, and not found to fail."""
    energy, time = _z * exact("3/2"), exact("2/3")
    return (
        averages_change_by_commutators.applies(_x, energy, _sideways, time, 1)
        and not averages_change_by_commutators.applies(_x, exact(1), _sideways, time, 1)
        and not averages_change_by_commutators.applies(_x, energy, _sideways, time, 0)
        and stays_the_same.applies(_z, energy)
        and not stays_the_same.applies(_z, exact(1))
        and not stays_the_same.applies(_z, _m.identity(3))
    )


_MARGOLUS_LEVITIN = (
    "Margolus and Levitin, The maximum speed of dynamical evolution, Physica D 120, 188 (1998),"
    " equation (4), arXiv:quant-ph/9710043, doi:10.1016/S0167-2789(98)00054-2"
)
_DEFFNER_CAMPBELL = (
    "Deffner and Campbell, Quantum speed limits: from Heisenberg's uncertainty principle to"
    " optimal quantum control, J. Phys. A 50, 453001 (2017), equations (12), (16) and (17),"
    " arXiv:1705.08023, doi:10.1088/1751-8121/aa86c6"
)


def mandelstam_tamm_time(spread, hbar):
    """The soonest a state whose energy is this uncertain can turn into an orthogonal one.

    Equation (12) of the review, which reads pi hbar over twice the spread of the energy.
    """
    _must_be_above_zero(hbar)
    if not spread > 0 * spread:
        raise ChemError(
            f"an energy eigenstate only gathers a phase and never turns orthogonal, so the spread "
            f"must be above zero, not {spread}"
        )
    return pi * hbar / (2 * spread)


def margolus_levitin_time(mean_energy, hbar):
    """The soonest a state carrying this much energy above the ground state can turn into an
    orthogonal one.

    Margolus and Levitin write it as h over four times the energy, having put the zero of energy at
    the ground state; with h as two pi hbar that is pi hbar over twice the energy.
    """
    _must_be_above_zero(hbar)
    if not mean_energy > 0 * mean_energy:
        raise ChemError(
            f"a system resting in its ground state never leaves it, so the mean energy above that "
            f"state must be above zero, not {mean_energy}"
        )
    return pi * hbar / (2 * mean_energy)


def speed_limit_time(spread, mean_energy, hbar):
    """The later of the two speed limits, which is the one that binds.

    Equation (17) of the review, which Levitin and Toffoli showed is tight: neither bound implies
    the other, and the pair of them is attained only by an equal mixture of the ground state and
    one excited level.

    Both bounds are pi hbar over twice an energy, so the later one is the one with the smaller
    energy beneath it. The choice is made on those energies and not on the two times, because the
    times carry the bound that pi brings and comparing them would be refused in just the case that
    matters most, the one where the two bounds coincide.
    """
    by_spread = mandelstam_tamm_time(spread, hbar)
    by_mean = margolus_levitin_time(mean_energy, hbar)
    return by_spread if spread < mean_energy else by_mean


def _a_state_that_turns_orthogonal(orthogonal_time, spread, mean_energy, hbar):
    """The energy spread and the mean energy above the ground state are both above zero, hbar is
    positive, and the state does reach an orthogonal one after a nonnegative time.

    A spread of zero is refused because an energy eigenstate only gathers a phase: it never becomes
    orthogonal to itself, so there is no time for a bound to hold. A mean energy of zero is refused
    for the same reason, since with the ground state as the zero of energy a system of no energy is
    resting in that state.
    """
    return (
        spread > 0 * spread
        and mean_energy > 0 * mean_energy
        and hbar > 0 * hbar
        and orthogonal_time >= 0 * orthogonal_time
    )


@law(when=_a_state_that_turns_orthogonal, source=_DEFFNER_CAMPBELL)
def no_state_turns_orthogonal_before_the_speed_limit(orthogonal_time, spread, mean_energy, hbar):
    """A state needs at least pi hbar over twice its energy spread, and at least as long again over
    twice its mean energy above the ground state, to turn into an orthogonal state.

    Both are lower bounds, so whichever is later is the one that binds. The evolution is by a
    Hamiltonian that does not change with time, and the target is a state orthogonal to the first,
    not merely a distant one.

    The bound is tight, and a tight bound is undecidable by a plain comparison in exactly the case
    that matters: the state that attains it sits on the bound, where two values that both carry
    the bound pi brings cannot be told apart. So the law rejects only a time whose whole enclosure
    falls short of the limit, which is the reading `dyson_remainder` takes of its own bound.
    """
    limit = speed_limit_time(spread, mean_energy, hbar)
    return limit.least <= (limit * 0 + orthogonal_time).most


@theorem
def an_equal_pair_of_levels_meets_both_speed_limits_at_once():
    """An equal mixture of the ground state and one excited level turns orthogonal at exactly the
    speed limit, and meets the two bounds together.

    This is the only state that attains the pair of them. With the ground state as the zero of
    energy and a gap of two, the chances read off the state give a mean energy of one and a spread
    of one, so both bounds come to pi halves. Following the state for that long by summing the
    series, rather than by the phase this theorem is about to claim, leaves it orthogonal to where
    it began. The mean and the spread are taken from the state, not from the bound they go on to
    check.
    """
    gap = exact(2)
    energy = _m.diagonal(0, gap)
    start = _m.column(_m.root(_half), _m.root(_half))
    weights = chances(start)
    mean_energy = sum(w * e for w, e in zip(weights, (0, gap), strict=True))
    second = sum(w * e**2 for w, e in zip(weights, (0, gap), strict=True))
    spread = sqrt(second - mean_energy**2)
    soonest = speed_limit_time(spread, mean_energy, 1)
    overlap = (start.dagger @ evolved(start, energy, soonest, 1)).rows[0][0]
    case = (soonest, spread, mean_energy, 1)
    eigenstate = (soonest, 0 * spread, mean_energy, 1)
    bound = no_state_turns_orthogonal_before_the_speed_limit
    return (
        mean_energy == 1
        and spread == 1
        and agrees(soonest, pi / 2)
        and agrees(mandelstam_tamm_time(spread, 1), margolus_levitin_time(mean_energy, 1))
        and (overlap * amplitude(1)).probability.least < exact("1e-20")
        and bound(*case)
        and bound.applies(*case)
        and not bound.applies(*eigenstate)
    )

"""The rule `encloses`: a motion followed in boxes, its rates worked out again in whole numbers.

`_check_encloses` goes through each box, takes each rate over the box with exact intervals, and
asks that the motion stays in the next box. Each number that it keeps has at most
`intervals._MOST_BITS` bits a part (ADR 128).

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

from collections.abc import Sequence
from fractions import Fraction

from .atoms import Atom, _atoms_in
from .core import _MOST_POWER, Interval, Json, Polynomial, _ask
from .formulas import _change
from .intervals import _exact, _exp_point, _fraction, _interval_of, _log_point
from .polynomials import _number
from .statements import Statement
from .stream import _StreamSteps
from .work import _add_numbers, _number_work, _spend


def _flow_derivatives(
    atoms: Sequence[Atom], rates: dict[int, Polynomial]
) -> tuple[dict[int, dict[int, Polynomial]], dict[int, Polynomial]]:
    """The Jacobian and the derivative of each rate along the solution."""
    partials = {
        n: {k: _change(atoms, rate, {k: _number(1)}, set()) for k in rates}
        for n, rate in rates.items()
    }
    second = {n: _change(atoms, rate, rates, set()) for n, rate in rates.items()}
    return partials, second


def _flow_box(atoms: Sequence[Atom], box: dict[int, Interval]) -> dict[int, Interval]:
    """Extend a state box with independent bounds on its derived atoms."""
    found = dict(box)
    for n, atom in enumerate(atoms):
        if atom.kind == "unknown":
            continue
        low, high = _interval_of(atom.of, found, most_power=_MOST_POWER)
        if atom.kind == "inverse":
            _ask(low > 0 or high < 0, "a denominator may be zero")
            _spend(_number_work(1, high) + _number_work(1, low))
            found[n] = (1 / high, 1 / low)
        else:
            _ask(atom.kind in ("exp", "log"), "a rate uses an unsupported function")
            point = _exp_point if atom.kind == "exp" else _log_point
            found[n] = (point(low, 1 << 96)[0], point(high, 1 << 96)[1])
    return found


def _check_encloses(s: Statement, data: Json, before: Sequence[Statement]) -> None:
    """A motion from an exact start, in boxes that are shown to hold it: Picard and Lindelof.

    Every state variable begins at one exact number. Rates are smooth where their exp, log and
    reciprocal atoms have values. Each step has a time h above 0 and a box B, with a part for
    each unknown that changes. Derived atoms must be defined throughout B. Let S be where the
    step begins: the exact start for the first step, and the previous step's end after that.
    Let F hold each rate at every point of B, and L be the greatest,
    over the unknowns, of the sum over the unknowns that change of the largest size of the slope of
    its rate in that one, as far as B goes. All of it is worked out here, with whole numbers, by
    intervals. The checker asks:

    1. S is in B.
    2. For each unknown, S plus h times F, and S itself, are in B. So the map that takes a path x
       in B to `y + integral of the rates of x`, from 0 to t, takes it to a path in B, for each
       place y in S and each t from 0 to h.
    3. h L is below 1. Each rate is smooth on B, so by the mean value theorem it
       changes by at most L times the largest change of a place. So that map shrinks the distance
       between paths, in the largest distance of a place, by h L, and by Banach it has one fixed
       path. That path is a solution from y that is in B for all of the step.
    4. The rates are smooth on their domain, so two solutions that meet are one from there on,
       and no other solution begins at y. The solutions of the steps join, as each step ends
       in the S of the next. So there is one solution from the start, for the sum of the times,
       which has to be
       the `time` that is said. At the end of a step it is in S plus h F, and in B: that is its end.

    `goal` is each claim true of the last end, and `always` each claim true of all of the boxes
    together, each as far as an interval for its formula shows. Nothing is said of the time
    between, or of the place at it, but that it is in the box of its step. `joined` may use an
    enclosure as its first temporal link: its `goal` and `always` are known at the certified
    endpoint, but `always` is not carried beyond that endpoint.
    """
    _ask(not (s.given or s.throughout or s.limits or s.each or s.large or s.varies), "not for this")
    _ask(
        all(a.kind in ("unknown", "inverse", "exp", "log") for a in s.atoms),
        "a rate uses an unsupported function",
    )
    unknowns = {n for n, atom in enumerate(s.atoms) if atom.kind == "unknown"}
    moving = sorted(s.rates)
    _ask(
        all(
            s.atoms[atom].above is None
            and s.atoms[atom].below is None
            and s.atoms[atom].range is None
            for atom in moving
        ),
        "a moving unknown has no bound of its own",
    )
    _ask(bool(moving), "nothing moves")
    _ask(unknowns == s.fixed | s.rates.keys(), "an unknown has no rate or start")
    value = _starts(s)
    for atom in s.fixed:
        one = s.atoms[atom]
        start = value[atom]
        _ask(one.above is None or start > one.above, "a fixed start is not above its bound")
        _ask(one.below is None or start < one.below, "a fixed start is not below its bound")
        _ask(
            one.range is None or one.range[0] <= start <= one.range[1],
            "a fixed start is outside its range",
        )
    for polynomial in [*s.rates.values(), *(of for _, of in [*s.goal, *s.always])]:
        _ask(all(p <= _MOST_POWER for m in polynomial for _, p in m), "a power is too high")
    _ask(all(kind in (">", ">=") for kind, _ in [*s.goal, *s.always]), "a claim is not a bound")
    _ask(
        all(_atoms_in(of) <= unknowns for _, of in [*s.goal, *s.always]),
        "a bound needs a polynomial",
    )
    steps = data["steps"]
    _ask(isinstance(steps, (list, _StreamSteps)) and bool(steps), "there are no steps")
    partials, second = _flow_derivatives(s.atoms, s.rates)
    place: dict[int, Interval] = {atom: (value[atom], value[atom]) for atom in value}
    hull = dict(place)
    elapsed = Fraction(0)
    for step in steps:
        h = _fraction(step["time"], "a time is not an exact number")
        _ask(h > 0, "a step does not take time")
        corners = step["box"]
        _ask(isinstance(corners, list) and len(corners) == len(moving), "a box is of other size")
        box = dict(place)
        for atom, pair in zip(moving, corners, strict=True):
            _ask(isinstance(pair, list) and len(pair) == 2, "a part of a box is not two numbers")
            low = _fraction(pair[0], "a bound is not an exact number")
            high = _fraction(pair[1], "a bound is not an exact number")
            _ask(low <= high, "a box has its ends the wrong way round")
            box[atom] = (low, high)
        extended = _flow_box(s.atoms, box)
        rates = {atom: _interval_of(s.rates[atom], extended) for atom in moving}
        for atom in moving:
            low, high = place[atom]
            # Two comparisons with the box, and the two ends a step of h may reach, each two
            # operations on the place and h times the rate, and a comparison with the box.
            _spend(10 * _number_work(h, rates[atom][1]) + 10 * _number_work(high, box[atom][1]))
            _ask(box[atom][0] <= low and high <= box[atom][1], "a step does not begin in its box")
            _ask(
                low + h * min(Fraction(0), rates[atom][0]) >= box[atom][0]
                and high + h * max(Fraction(0), rates[atom][1]) <= box[atom][1],
                "a path may leave the box in a step",
            )
        most = max(
            sum(
                max(abs(end) for end in _interval_of(partials[one][other], extended))
                for other in moving
            )
            for one in moving
        )
        _ask(h * most < 1, "the step is too long for the law to be followed with the box")
        worked = _end_of_step(s.rates, second, place, box, rates, h, atoms=s.atoms)
        _ask(worked is not None, "a step ends in no place")
        assert worked is not None
        ends = step["end"]
        _ask(isinstance(ends, list) and len(ends) == len(moving), "an end is of other size")
        end = dict(place)
        for atom, pair in zip(moving, ends, strict=True):
            _ask(isinstance(pair, list) and len(pair) == 2, "a part of an end is not two numbers")
            low = _fraction(pair[0], "a bound is not an exact number")
            high = _fraction(pair[1], "a bound is not an exact number")
            _ask(low <= worked[atom][0] and worked[atom][1] <= high, "an end is too narrow")
            end[atom] = (low, high)
        for atom in moving:
            _spend(2 * _number_work(hull[atom][1], box[atom][1]))
            hull[atom] = (min(hull[atom][0], box[atom][0]), max(hull[atom][1], box[atom][1]))
        # The bottom of the sum of the times may grow with each step that has a bottom of its own.
        place, elapsed = end, _exact(_add_numbers(elapsed, h))
    _ask(elapsed == s.time, "the steps take another time than the one that is said")
    for claims, where in ((s.goal, place), (s.always, hull)):
        for kind, of in claims:
            low = _interval_of(of, where)[0]
            _ask(low > 0 or (kind == ">=" and low >= 0), "a claim is not shown by the boxes")
    s.sure = True


def _end_of_step(
    rates: dict[int, Polynomial],
    second: dict[int, Polynomial],
    place: dict[int, Interval],
    box: dict[int, Interval],
    speeds: dict[int, Interval],
    h: Fraction,
    *,
    atoms: Sequence[Atom] = (),
) -> dict[int, Interval] | None:
    """Where a step ends, if it begins in `place` and the path is in `box`. None if nowhere.

    Say x is the path and y its place at the start, in `place`. Then x(h) is y plus h times what x
    changes by, on average. That is in y plus h times `speeds`, which hold the rates in all of
    `box`. And x(h) is y + h x'(0) + (the integral from 0 to h of (h - s) x''(s) ds) by Taylor,
    where x'(0) is the rate at y, and x'' is the change of the rate along the path, which is in
    `box` as well. The integral of h - s is h^2 / 2. So x(h) is in y + h (the rate at y) + h^2 / 2
    times the change. Each is shown by an interval, and x(h) is in all of them and in `box`.
    """
    end = dict(place)
    initial, extended = _flow_box(atoms, place), _flow_box(atoms, box)
    for atom in rates:
        # The ends a step of h reaches, by its speed and by Taylor: about twenty operations on the
        # place, h, its square and the intervals, and the comparisons of them.
        _spend(40 * _number_work(h, place[atom][1]) + 20 * _number_work(h, speeds[atom][1]))
        low = max(box[atom][0], place[atom][0] + h * speeds[atom][0])
        high = min(box[atom][1], place[atom][1] + h * speeds[atom][1])
        here = _interval_of(rates[atom], initial)
        bend = _interval_of(second[atom], extended)
        low = max(low, place[atom][0] + h * here[0] + h * h / 2 * bend[0])
        high = min(high, place[atom][1] + h * here[1] + h * h / 2 * bend[1])
        if low > high:
            return None
        end[atom] = (low, high)
    return end


def _starts(s: Statement) -> dict[int, Fraction]:
    """The number at which each unknown begins. All of `start` has to say that, and nothing more."""
    found: dict[int, Fraction] = {}
    for kind, of in s.start:
        atoms = _atoms_in(of)
        _ask(kind == "==" and len(atoms) == 1, "the start is not one number for each unknown")
        [atom] = atoms
        alone = ((atom, 1),)
        _ask(set(of) <= {(), alone}, "the start is not one number for each unknown")
        _ask(atom not in found, "an unknown begins at two numbers")
        _spend(_number_work(of.get((), Fraction(0)), of[alone]))
        found[atom] = -of.get((), Fraction(0)) / of[alone]
    _ask(
        found.keys() == {n for n, atom in enumerate(s.atoms) if atom.kind == "unknown"},
        "an unknown has no start",
    )
    return found

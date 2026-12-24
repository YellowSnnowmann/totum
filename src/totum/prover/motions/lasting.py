"""What a motion keeps: `lasts`, `gronwall`, `lift_angle`, and `no_closed_orbit`.

`lasts` shows that claims stay true along a motion while they hold at the start, by the rates of
what they say (`_lasts`). `gronwall` shows a bound of Gronwall's kind, `lift_angle` gives the point
in the plane a continuous angle about the origin, and `no_closed_orbit` shows by Bendixson and
Dulac that a planar motion has none in a region.
"""

import sys
from collections.abc import Container, Iterator, Mapping, Sequence
from contextlib import contextmanager
from dataclasses import replace
from fractions import Fraction
from types import CodeType

from totum.checking.evidence import assume, keep_shown
from totum.errors import ChemError
from totum.prover.core.cases import _a_case, _spoken
from totum.prover.core.claims import Claim, _choices_hold
from totum.prover.core.domains import _is_defined
from totum.prover.core.given import (
    _as_claims,
    _ask_for_a_start,
    _has_a_case,
    _listed,
    _proof_with,
    _use_if_defined,
    _without_pi_bounds,
)
from totum.prover.core.placement import Help, _help_from, _refuse_wave_placement, _wave_angles_in
from totum.prover.core.state import _PLAIN, _names, _now
from totum.prover.core.unknowns import (
    Unknown,
    _all_names_in,
    _alone,
    _formula,
    _is_ordinary_name,
    _key,
    _mentions,
    _parts_of,
)
from totum.prover.core.waves import wave
from totum.prover.events import Event, _after, _events, _keep_through
from totum.prover.motion import Jump, Shown, _about_motion, _refuse_numbers_said
from totum.prover.motions.eventually import InProportion, _in_proportion
from totum.prover.motions.follows import meeting
from totum.prover.motions.system import _rates, _said_of_fixed, _taken_as_fixed
from totum.prover.proofs import ByRates, Proof


def lasts(
    rates: object,
    always: Sequence[object],
    never_falls: Sequence[object] = (),
    throughout: Sequence[object] = (),
    using: Sequence[object] = (),
    example: Sequence[object] = (),
    events: Sequence[object] = (),
    so: Sequence[object] = (),
    when: Sequence[object] = (),
    meets: Sequence[object] = (),
) -> bool:
    """Show that something true at the start stays true for as long as the motion goes on.

    `rates` says how the unknowns change. `always` holds claims with `>`, and `never_falls` claims
    with `>=`. If all are true at the start, then they are true at every later time. This shows:

    1. While every claim in `always` is true, what is in `never_falls` does not fall: its change is
       at least zero. Each may build on those before it.
    2. If every claim in `always` were only just true, with `>=` for `>`, then those in
       `never_falls` would make it true with room to spare.

    **Why that is enough.** Take the first time at which a claim in `always` is not true. Until
    then nothing in `never_falls` fell, so each is still true at that time, as it changes without a
    jump. At that time those in `always` are at least just true, for the same reason. So by 2 they
    are true. And each still has a value a moment later, as it has one from `throughout` and from
    those before it in `always`, which this puts in such an order. As each is above zero then and
    changes without a jump, all stay true a while longer, so there is no such time. A claim in
    `never_falls` gives none of them a value, as it may be true at that time only: with
    `-x^2 >= 0`, `1 + sqrt(-x^2) > 0` is true where x is 0 and has no value anywhere else. An
    integral whose value is not known may not move in a claim of `always`, as it may jump.

    A claim `p > 0` in `always`, such as `a > 0` for an amount that a reaction uses up, or
    `T - room > 0` for a cup that cools, may last in another way. Its change is written as `p`
    times a share, plus a rest: `-k a b` is `a` times `-k b`, plus nothing, and `-k (T - room)` is
    `T - room` times `-k`. It lasts if

    2a. while every claim in `always` is true, the rest is at least zero, and
    2b. the share has a value even where the claims in `always` are only just true.

    **Why that is enough.** Until the first time at which a claim in `always` is not true, `p`
    changes at least at its share of itself. So it is at least what it was at the start, times e to
    the sum of its share over that time. The share has a value up to that time and changes without a
    jump, so the sum is a number, and `p` is still above zero there. For this, what is in the share
    and has no rate is taken to be fixed: with `v' = -d v` and a `d` that may be any number at each
    moment, `v = (1 - t)^2` would get to zero. So would one with an integral in it whose value is
    not known, and that moves. Its share being only bounded where `p` is near zero
    is what 2b asks: a change of `-sqrt(x)`, or `-1/x`, empties `x` in a finite time. This is the
    rule for Darboux inequalities of differential dynamic logic (Platzer and Tan, J. ACM 67, 2020).
    For one unknown, the share is what is left of each term with it in it. For a claim about more,
    a search looks for a share, as it looks for any other proof, and nothing trusts what it finds.

    `throughout` holds what nature makes true at every moment, such as a bound on a force. It is
    assumed, and not shown. An unknown that moves in a way nobody knows needs a rate too, such as
    `(width, unknown("width'", "m/s"))`, and is taken to change without a jump. One without a rate
    is taken to be fixed if it is in `always`, in `never_falls`, or in a share, if something is
    given about it, or if it is `above` a number. Any other may be another number at each moment.

    `using` holds claims that help. Each is shown first, wherever it can be, from those before it.
    With `r != 0` there, for an `r` that a rate divides by, `r > 0` may last where it else would
    not: a motion obeys its rates for as long as it goes on, so it ends before `r` gets to zero.
    That is why one has to ask for it. With `x' = -1/x`, what lasts is true, and soon over.

    At least one state has to meet all of these at once, or they would show anything. It is looked
    for, and `example` names one as it does for `given`.

    What is given and has an unknown that changes is not used, as it may be true only at the start.
    Nor is what such an unknown is `above`. If nature keeps it there, say so in `throughout`.

    `events` holds sudden changes, each made by `event`, such as a bounce. The motion is then a row
    of flights. In a flight the unknowns change at their rates, without a jump. Between two flights
    one event happens, and the next flight starts from what it makes of the last state. For each
    event this shows one more thing:

    3. If every claim is true just before the event, with all of `throughout` and of its `when`,
       then every claim is true of what the event makes of that state.

    **Why that is enough.** The claims are true at the start of the first flight. By 1 and 2 they
    are true at every moment of a flight that starts with them true, its last moment too. By 3 the
    next flight starts with them true. So they hold in every flight, after any number of events.

    This says nothing about whether or when an event happens: it holds for every mix of flights and
    events. All of `throughout` is assumed at every moment of every flight, the first and the last
    too. So what keeps a flight inside its bounds, such as a floor, is in `throughout`. If events
    pile up, as the bounces of a ball that comes to rest do, the claims hold at every moment before
    they have all happened, and nothing is said of what comes after. An unknown that an event
    changes needs a rate, which can be 0.

    An event made with `first=g >= 0` has to happen: at the first moment after the start at which
    `g >= 0`, and again at the first moment after each event, and at no other moment. It is then
    the only event. `g` is below zero at the start, which is assumed as `always` is. This shows:

    4. `g` and its change have a value at every moment, from `given` and `throughout` alone.
    5. If every claim is true just before the event, with `g == 0` and the change of `g` at least
       zero, then of what the event makes of that state `g` is below zero, or it is not above zero
       and its change is below zero.

    **Why that is enough.** By 5 each flight starts with `g` below zero, or at zero and falling, so
    `g` is below zero for a while, and by 4 it has no jump. So the first moment at which `g >= 0`
    is a while after the start of the flight, and up to it `g <= 0`. So 1 to 3 may take `g <= 0` as
    if it were in `throughout`, and they do. At that moment `g` is zero and was below zero just
    before, so its change there is at least zero. That is what is true just before the event, and
    the next flight starts as this one did. A clock that the event sets to 0 is then the time since
    the last event. If the events pile up, as the bounces of a ball that comes to rest do, nothing
    is said from that moment on. Each unknown in `g` and in its change has a rate or is fixed.

    `so` holds claims that follow from the others at every moment, such as a height that is at most
    what the energy allows. Each is shown from `always`, `never_falls`, and `throughout`, which are
    true at every moment. It does not have to be true with room to spare, or to never fall. With
    `when`, each is said only at the moments at which all of `when` is true, and shown from it too,
    as in `so=[speed >= launch - pull * 2], when=[clock <= 2]`. It does not then help an event.

    A claim may speak of a number that a motion defines, such as `H - top.y(y, v) >= 0` with `top`
    made by `follow` (ADR 126), but not with events, nor in `when`. Its proofs at a moment get
    facts about it from `ends(...)` and `at_end(...)` in `using`, at the state; its change, as its
    arguments move, needs its derivatives in them, which `follow(..., along=...)` gives. No case
    can work such a number out, so `example` names the start, and `meets` holds theorems about
    numbers that show each such claim at that start, with its numbers put in, as
    `show(1 - top.y(0, 1) >= 0, using=[ends(top, at=[0, 1], ...)])`.

    The evidence of the theorem says what has to be true at the start, what is assumed, and which
    unknowns are taken to be fixed.
    """
    return _lasts(
        sys._getframe(1).f_code,
        rates,
        always,
        never_falls,
        throughout,
        using,
        example,
        events,
        so,
        when,
        meets,
    )


_LASTS = "all claims of `always`, `never_falls`, and `throughout`"


@contextmanager
def _told_at_this_moment(helps: Sequence[Help], caller: CodeType) -> Iterator[str]:
    """While a claim is shown at a moment: what `ends` and the like say of the numbers at the
    state then, from what is so then. Each may build on those before it, as `at_end` does on
    `ends`. Gives why one does not fit, for the message; all they said is gone after."""
    here = len(_now.given)
    missing = ""
    for help_ in helps:
        try:
            _now.given.extend(help_.facts(caller))
        except ChemError as error:
            missing = f"; `ends` does not fit there: {error}"
    try:
        yield missing
    finally:
        del _now.given[here:]


def _lasts(
    caller: CodeType,
    rates: object,
    always: Sequence[object],
    never_falls: Sequence[object] = (),
    throughout: Sequence[object] = (),
    using: Sequence[object] = (),
    example: Sequence[object] = (),
    events: Sequence[object] = (),
    so: Sequence[object] = (),
    when: Sequence[object] = (),
    meets: Sequence[object] = (),
) -> bool:
    """`lasts`, for the theorem that `caller` is in: a rule that is built on it asks in its name."""
    changing = _rates(rates)
    strict, weak = _as_claims(always, "always"), _as_claims(never_falls, "never_falls")
    if any(c.kind != ">" for c in strict) or any(c.kind != ">=" for c in weak):
        raise ChemError("`always` takes claims with > or <, and `never_falls` those with >= or <=")
    if not strict and not weak:
        raise ChemError("say what lasts, as in always=[x > 0]")
    _refuse_numbers_said(_as_claims(when, "when"))
    if events:
        _refuse_numbers_said(
            [*strict, *weak, *_as_claims(throughout, "throughout"), *_as_claims(so, "so")]
        )
    helps = [one for one in _listed(using, "using", "claims") if isinstance(one, Help)]
    using = [one for one in _listed(using, "using", "claims") if not isinstance(one, Help)]
    nature, helpers = _as_claims(throughout, "throughout"), _as_claims(using, "using")
    _choices_hold("lasts", changing, nature)
    helpers, divided_by = _not_zero_by_rates(helpers, changing)
    follows = _as_claims(so, "so")
    moments = _as_claims(when, "when")
    if moments and not follows:
        raise ChemError("`when` says at which moments what is in `so` is true, so give `so` too")
    jumps = _events(events, changing)
    level, jumps = _has_to_happen(jumps, changing, nature)
    # What is true at every moment of a flight: `throughout`, and that the level is not above zero.
    below = [] if level is None else [Claim(-level, ">=")]
    flight = [*nature, *below]
    started = [] if level is None else [Claim(-level, ">")]
    with meeting(meets, caller):
        _ask_for_a_start(
            [*nature, *strict, *weak, *started], _as_claims(example, "example"), changing, _LASTS
        )
    starts = [f"at the start: '{claim}'" for claim in [*strict, *weak, *started]]
    starts += [f"at every moment: '{claim}'" for claim in nature]
    event_claims = [
        *strict,
        *weak,
        *nature,
        *follows,
        *moments,
        *helpers,
        *_now.given,
        *(claim for one in jumps for claim in one.when),
    ]
    event_angles = _wave_angles_in(*event_claims, *changing.values(), *(one.steps for one in jumps))
    for one in jumps:
        _refuse_wave_placement(one.steps, event_angles, "events")
    starts += [
        f"just before the event '{one}': '{claim}'"
        for one in jumps
        if one.first is None
        for claim in one.when
    ]
    starts += [
        f"the event '{one}' happens at the first moment at which '{one.first}', after the start and"
        " after each event, and at no other moment"
        for one in jumps
        if one.first is not None
    ]
    followed = [claim.of for claim in [*strict, *weak]]
    if level is not None:
        # The level has to change without a jump, and so has its change at the event.
        followed += [level, *(claim.of for claim in jumps[0].when)]
    # What an event makes, and what holds just before it, is about one moment, as `throughout` is.
    # So is what follows at each moment, and when.
    seen = [claim.of for claim in [*nature, *follows, *moments]]
    seen += [part for one in jumps for part in [*one.steps.values(), *(c.of for c in one.when)]]
    assume(starts, caller)
    was_moving = _now.moving
    before = _now.given[:]
    _now.given[:] = [claim for claim in before if not _mentions(claim.of, changing)]
    fixed = _now.given[:]
    _now.moving = was_moving | changing.keys()
    rated = _now.rated
    _now.rated = rated | {
        name.number
        for rate in changing.values()
        for name in _all_names_in(*_parts_of(rate))
        if name.follow is not None
    }
    both = (*strict, *weak)
    kept: list[Jump] = []
    value = None
    try:
        if level is not None:
            value = _has_a_level(level, jumps[0], fixed, nature, helpers)
        _now.given.extend([*nature, *strict, *weak, *started])
        with meeting(meets, caller):
            met = _has_a_case(_as_claims(example, "example"))
        if not met:
            raise ChemError(
                "no state was found that meets all claims of `always`, `never_falls`, and "
                "`throughout`. If there is one, name it with example=[x == 2, ...]"
            )
        # Each claim with > has a value from those before it, and they are written in that order.
        strict = _in_order_of_values(strict, fixed, flight, changing)
        both = (*strict, *weak)
        _now.given[:] = [*fixed, *divided_by]
        _now.given.extend(strict)
        _use_if_defined(flight)
        proofs: list[Proof | InProportion] = []
        for claim in weak:
            rate = Claim(claim.of.change(changing, _field_partial=True), ">=")
            # A help may need a claim that comes later, and then it helps a later one.
            with _told_at_this_moment(helps, caller) as missing:
                proof = _proof_with(rate, helpers) if _is_defined(claim.of) else None
            if not proof:
                raise ChemError(
                    f"cannot show that '{claim}' does not fall: its change is {rate.of}{missing}"
                )
            proofs.append(proof)
            _now.given.append(claim)
            _use_if_defined(flight)
        while_true = _now.given[:]
        # At that one time, a formula may divide by what has just become zero. It says nothing then.
        _now.given[:] = [*fixed, *divided_by]
        just_true = [Claim(claim.of, ">=") for claim in strict]
        for _ in range(len(strict) + len(weak) + len(flight)):
            _use_if_defined([*just_true, *weak, *flight])
        if not all(_is_defined(claim.of) for claim in strict):
            raise ChemError("a claim in `always` may come to divide by zero, so multiply it out")
        waiting = [*strict]
        while waiting:
            tried = [(claim, claim.proof(quickly=True)) for claim in waiting]
            if not any(proof for _, proof in tried):
                with _without_pi_bounds():
                    tried = [(claim, _proof_with(claim, helpers)) for claim in waiting]
            settled = [claim.once_shown(proof) for claim, proof in tried if proof]
            proofs += [proof for _, proof in tried if proof]
            done = [claim for claim, proof in tried if proof]
            if not settled:
                with _without_pi_bounds():
                    why = {id(c): _in_proportion(c, changing, while_true, helpers) for c in waiting}
                shares = [one for one in why.values() if isinstance(one, InProportion)]
                for found in shares:
                    # It is added up over time, so it may not jump.
                    _refuse_moving_integrals(found.share, changing)
                # Such a claim is taken as it is by those after it, which the checker allows.
                done = [one.claim for one in shares]
                proofs += shares
                settled = done
                if not done:
                    # No way without them is left, so the bounds of the angle pi may be used.
                    tried = [(claim, claim.proof_by_pi_bounds()) for claim in waiting]
                    settled = [claim.once_shown(proof) for claim, proof in tried if proof]
                    proofs += [proof for _, proof in tried if proof]
                    done = [claim for claim, proof in tried if proof]
                if not done:
                    # One that cannot be shown may be why another cannot, so all of them are named.
                    more = "".join(f"; nor that '{c}' lasts{why[id(c)]}" for c in waiting[1:])
                    raise ChemError(
                        f"cannot show that '{waiting[0]}' lasts{why[id(waiting[0])]}{more}"
                    )
            _now.given.extend(settled)
            waiting = [claim for claim in waiting if not any(claim is one for one in done)]
        # All that is given now was shown from what is true at each moment of a flight, the last
        # one too. What follows is shown from that, as it is written down: from each claim, and
        # from all of `throughout` that has a value. With `when`, from that too, and then it is
        # not true at each moment, so an event may not use it.
        _now.given[:] = fixed
        _now.given.extend([*strict, *weak])
        _use_if_defined(flight)
        at_each_moment = _now.given[:]
        for _ in moments:
            _use_if_defined(moments)
        for claim in moments:
            if not _is_defined(claim.of):
                raise ChemError(
                    f"'{claim}' in `when` may divide by zero, so say in `always` or `throughout` "
                    "why not"
                )
        for claim in follows:
            # What lasts is so at each moment, and so is what the helps say of it then.
            with _told_at_this_moment(helps, caller) as missing:
                if not _is_defined(claim.of):
                    raise ChemError(
                        f"'{claim}' may divide by zero, so say in `always` or `throughout` why not"
                        + missing
                    )
                proof = _proof_with(claim, helpers)
                if not proof:
                    case = _a_case([*_now.given, claim.opposite()])
                    raise ChemError(
                        f"cannot show that '{claim}' follows at every moment"
                        + (f": it fails for {_spoken(case)}" if case else "")
                        + missing
                    )
            proofs.append(proof)
            _now.given.append(claim.once_shown(proof))
        if not moments:
            at_each_moment = _now.given[:]
        for one in jumps:
            _now.given[:] = at_each_moment
            jump = _keep_through(one, both, flight, helpers)
            if level is not None:
                leaves = _leaves(one, level, helpers)
                jump = replace(jump, level=level, below=below[0], value=value, leaves=leaves)
            kept.append(jump)
    finally:
        _now.given[:], _now.moving, _now.rated = before, was_moving, rated
    # A share is added up over time, so what is in it is followed as well. One that could be any
    # number at each moment could grow without bound, and the sum with it.
    followed += [proof.share for proof in proofs if isinstance(proof, InProportion)]
    still = _taken_as_fixed(changing, followed, seen)
    assume(_said_of_fixed(still), caller)
    ends = [str(claim.of) for claim in divided_by]
    assume(
        [f"the motion ends before '{one}' gets to zero, as a rate divides by it" for one in ends],
        caller,
    )
    keep_shown(
        _about_motion(
            "lasts",
            changing,
            still,
            fixed,
            start=both,
            throughout=nature,
            always=(*both, *follows),
            proofs=proofs,
            events=kept,
            so_when=moments,
        )
    )
    return True


def _has_to_happen(
    jumps: Sequence[Event], changing: Mapping[int, Unknown], nature: Sequence[Claim]
) -> tuple[Unknown | None, list[Event]]:
    """The level of the event that has to happen, if there is one, and the events with its `when`.

    Just before it, the level is zero, and its change is at least zero, as it was below zero just
    before. That is what the event takes for true, and nothing more. The change is worked out
    where what is given of what is fixed, and `throughout`, are true, as a root in the level may
    need them. That it has a value there is shown later, by `_has_a_level`.
    """
    musts = [one for one in jumps if one.first is not None]
    if not musts:
        return None, list(jumps)
    if len(jumps) > 1:
        raise ChemError(
            "an event with `first` has to be the only event of its motion: another one could take "
            "its level above zero where nothing has happened"
        )
    [one] = musts
    assert one.first is not None
    level = one.first.of
    _refuse_moving_integrals(level, changing)
    before = _now.given[:]
    _now.given[:] = [claim for claim in before if not _mentions(claim.of, changing)]
    try:
        for _ in nature:
            _use_if_defined(nature)
        rate = level.change(changing)
    finally:
        _now.given[:] = before
    return level, [replace(one, when=(Claim(level, "=="), Claim(rate, ">=")))]


def _has_a_level(
    level: Unknown,
    one: Event,
    fixed: Sequence[Claim],
    nature: Sequence[Claim],
    helpers: Sequence[Claim],
) -> Proof | None:
    """Why the level of an event that has to happen, and its change, have a value at every moment.

    That is shown from what is given of what is fixed, and from `throughout`, and not from what the
    level is: it has to hold at the moment that the level comes to zero, and after it. None, if
    they have a value with nothing known, such as a polynomial whose square is hard to show.
    """
    _now.given[:] = list(fixed)
    for _ in nature:  # One may divide by what another says is not zero.
        _use_if_defined(nature)
    [_, rising] = one.when
    if not _is_defined(level) or not _is_defined(rising.of):
        raise ChemError(
            f"'{level}' or its change may have no value at a moment of the motion, so say in "
            "`throughout` why it has: the event happens at the first moment at which it is not "
            "below zero, and that has to be a moment at which it comes to zero"
        )
    exists = _proof_with(Claim(level * level, ">="), helpers)
    _now.given[:] = []
    # With nothing known, each has a value: the file then needs no steps for it.
    plain = _is_defined(level) and _is_defined(rising.of)
    _now.given[:] = list(fixed)
    if not exists and not plain:
        raise ChemError(f"cannot show that '{level}' has a value at every moment")
    return exists


def _leaves(
    one: Event, level: Unknown, helpers: Sequence[Claim]
) -> tuple[tuple[Claim, Proof], ...]:
    """Why the level is below zero just after the event: it is, or it is zero and falls.

    What is given now is all that is true just before the event: each claim, all of `throughout`,
    and its `when`, which `_keep_through` took.
    """
    plain = Claim(-level, ">")
    below = _after(plain, one, "`always` or `throughout`")
    with _without_pi_bounds():
        proof = _proof_with(below, helpers)
    if proof:
        return ((plain, proof),)
    # Not above zero, and falling: then it is below zero for a while.
    rate = one.when[1].of
    found = []
    for claim in (Claim(-level, ">="), Claim(-rate, ">")):
        later = _after(claim, one, "`always` or `throughout`")
        shown = _proof_with(later, helpers)
        if not shown:
            proof = below.proof_by_pi_bounds()
            if proof:
                return ((plain, proof),)
            case = _a_case([*_now.given, later.opposite()])
            raise ChemError(
                f"cannot show that '{level}' is below zero just after the event '{one}', as it has "
                f"to be for the next flight: of what the event makes of the state, neither is it "
                f"below zero, nor is it at most zero and falling"
                + (f". It fails if the event happens at {_spoken(case)}" if case else "")
                + ". If it comes to zero with no change, as a swing at rest does, the event would "
                "happen at every moment"
            )
        found.append((claim, shown))
    return tuple(found)


def _not_zero_by_rates(
    helpers: Sequence[Claim], changing: Mapping[int, Unknown]
) -> tuple[list[Claim], list[Claim]]:
    """The claims that help, without those that the rates show, and then these.

    The rates show that what moves and is divided by in them is not zero at any moment. A rate of 0
    divides by nothing, however it was written: `0 / x` has a value where `x` is zero.
    """
    dividing = [rate for rate in changing.values() if rate.top]
    bases = {_key(key.base): key.base for rate in dividing for key in rate.below}
    others, shown = [], []
    for claim in helpers:
        base = bases.get(_key(claim.of.top)) if claim.kind == "!=" and not claim.of.below else None
        if base is None or not _mentions(claim.of, changing):
            others.append(claim)
        else:
            shown.append(Claim(Unknown(base, {}, _PLAIN), "!=").once_shown(ByRates()))
    return others, shown


def _in_order_of_values(
    strict: Sequence[Claim],
    fixed: Sequence[Claim],
    nature: Sequence[Claim],
    changing: Mapping[int, Unknown],
) -> list[Claim]:
    """The claims of `always` in an order in which each has a value where those before it are true.

    Just after the first moment at which a claim is only just true, each claim with > has to have
    a value, or being true then says nothing of a moment later: `1 + sqrt(-x^2) > 0` is true where
    x is 0, and has no value anywhere else. So the first has a value from what is true at every
    moment, the next also from the first, and so on. None from itself, from one after it, or from
    one in `never_falls`, which may be true at that moment only. Of those that can come next, the
    first in `always` does. And no integral in one whose value is not known moves, as it may jump.
    """
    ordered: list[Claim] = []
    waiting = list(strict)
    while waiting:
        _now.given[:] = [*fixed, *ordered]
        _use_if_defined(nature)
        found = next((claim for claim in waiting if _is_defined(claim.of)), None)
        if found is None:
            raise ChemError(
                f"cannot show that '{waiting[0]}' has a value at every moment, from `throughout` "
                "and the other claims in `always`. Without one, it may stop being true just after "
                "one of them is only just true. Add a claim that gives it one, as x > 0 does for "
                "1 / x"
            )
        _refuse_moving_integrals(found.of, changing)
        ordered.append(found)
        waiting = [claim for claim in waiting if claim is not found]
    return ordered


def _refuse_moving_integrals(formula: Unknown, changing: Mapping[int, Unknown]) -> None:
    """Refuse an integral whose value is not known, in a formula, if the motion moves it.

    Its rate is refused in the same way, so this asks for that rate and drops it.
    """
    for name in _all_names_in(formula.top, *(key.base for key in formula.below)):
        if name.integral is not None or name.opened is not None:
            Unknown({((name.number, 1),): Fraction(1)}, {}, name.dimension).change(changing)


def gronwall(
    formula: object,
    rates: object,
    grows_by: object,
    adds: object,
    starts_below: object,
    growth: object,
    total: object,
    always: Sequence[object] = (),
    never_falls: Sequence[object] = (),
    throughout: Sequence[object] = (),
    using: Sequence[object] = (),
    example: Sequence[object] = (),
) -> bool:
    """Show that a formula grows at most as Gronwall's inequality says, if it starts below a number.

    Say `g` is the formula. At every moment `g' <= K g + c`, with `K = grows_by` and `c = adds`,
    both fixed. Then, if `g` starts below `a = starts_below`, it stays below `a E + W`. `E` is
    `growth` and `W` is `total`: two unknowns that this gives the rates `E' = K E` and `W' = c E`.
    With `E = 1` and `W = 0` at the start, `E` is e^(K t) and `W` is (c / K) (e^(K t) - 1), or c t
    if K is 0. So `g(t) < a e^(K t) + (c / K) (e^(K t) - 1)`, which is the bound of Gronwall (1919)
    and of Lean's `gronwallBound`. Nothing here divides by K, and K may be 0.

    `g' <= K g + c` is not told to this rule. The rates of `rates` give the change of `g`, and
    what makes it at most `K g + c` is shown from `throughout` and `using`, as `lasts` shows any
    rest: a bound on a force, or that a law is Lipschitz.

    **Why it is sound.** It is `lasts`, and the second checker takes it as that. In `E' = K E` and
    `W' = c E`, `c (E - 1) - K W` has the change 0, so it is kept, which `never_falls` has for
    both directions. Take `p = a E + W - g`. Its change is
    `K p + (K g + c - g') - (c (E - 1) - K W)`. The first part is `K` times `p`, which is what
    rule 2a of `lasts` asks, with a share that is fixed. The rest is at least 0 by `throughout`
    and by the kept claim. So `p`, which is above 0 at the start, never gets to 0: `p e^(-K t)`
    does not fall. This is the proof of Gronwall, with `E` for the exponential in place of a
    function that the prover does not have. **Nothing needs K or c to be above 0**, nor g to be:
    the bound holds for any fixed numbers.

    What it does not say. That `E` is e^(K t) rests on `E = 1` and `W = 0` at the start, which is
    for you to show, in `joined`, and on a linear equation having one answer, which is not shown
    here. The bound is strict: for `g <= a` at the start, take `a` a little more. It says nothing
    for a `K`, `c`, or `a` that changes, so one with a rate is refused, and so is a formula in
    which an unknown has one.

    `always`, `never_falls`, `using`, and `example` are as in `lasts`, for what else is needed.
    """
    changing = _rates(rates)
    _choices_hold("gronwall", changing, _as_claims(throughout, "throughout"))
    made = {"formula": formula, "grows_by": grows_by, "adds": adds, "starts_below": starts_below}
    mine: dict[str, Unknown] = {}
    for word, value in made.items():
        found = _formula(value)
        if found is None:
            raise ChemError(f"`{word}` takes a formula or a number, not {value!r}")
        mine[word] = found
    for word in ("grows_by", "adds", "starts_below"):
        if _mentions(mine[word], changing):
            raise ChemError(
                f"`{word}` has to be fixed, for the bound to be e^(K t) and not another function: "
                f"'{mine[word]}' has an unknown in it that has a rate"
            )
    ours: list[Unknown] = []
    for word, one in (("growth", growth), ("total", total)):
        name = _alone(one) if isinstance(one, Unknown) else None
        if name is None or not isinstance(one, Unknown):
            raise ChemError(f'`{word}` is one unknown of its own, such as unknown("E")')
        if name.number in changing:
            raise ChemError(f"`{word}` gets its rate here, so it cannot have one in `rates`")
        ours.append(one)
    e, s = ours
    if _alone(e) is _alone(s):
        raise ChemError("`growth` and `total` are two unknowns")
    claims = [
        *_as_claims(always, "always"),
        *_as_claims(never_falls, "never_falls"),
        *_as_claims(throughout, "throughout"),
        *_as_claims(using, "using"),
    ]
    numbers = {name.number for name in (_alone(e), _alone(s)) if name is not None}
    if any(_mentions(one, numbers) for one in [*mine.values(), *(c.of for c in claims)]):
        raise ChemError(
            f"'{e}' and '{s}' are made here, so nothing else can be about them: "
            "leave them out of the formula, of the numbers, and of what is given"
        )
    k, c, a, g = mine["grows_by"], mine["adds"], mine["starts_below"], mine["formula"]
    kept = c * (e - 1) - k * s
    return _lasts(
        sys._getframe(1).f_code,
        [*(list(rates) if isinstance(rates, list | tuple) else [rates]), (e, k * e), (s, c * e)],
        [*always, a * e + s - g > 0],
        [kept >= 0, -kept >= 0, *never_falls],
        throughout,
        using,
        example,
    )


def lift_angle(
    x: object,
    z: object,
    rates: object,
    theta: object,
    throughout: Sequence[object],
    always: Sequence[object] = (),
    never_falls: Sequence[object] = (),
    using: Sequence[object] = (),
    example: Sequence[object] = (),
    so: Sequence[object] = (),
) -> bool:
    """Show that a point `(x, z)` that never reaches the origin has an angle that moves with it.

    Along the motion `rates`, `theta` is given the rate `(x z' - z x') / (x^2 + z^2)`, with `x'` and
    `z'` the changes of `x` and `z`. If `theta` matches `(x, z)` exactly at the start, so that
    `x = e cos(theta)` and `z = e sin(theta)` with `e = sqrt(x^2 + z^2)`, then it matches at every
    later moment, and `e > 0`. So `theta` is a continuous angle of the point, as the point goes
    round the origin any number of times. It is the lift of a path in the plane without the origin.

    `throughout` has to show that `x^2 + z^2` is above 0: say `x^2 + z^2 >= c` with `c > 0`
    given. **It is assumed, and not shown**, as in `lasts`. Nothing says when or whether it holds.

    **Why it is sound.** It is `lasts`, and the second checker takes it as that. It has no rule of
    its own. With `c = cos(theta)`, `s = sin(theta)`, take

    ```text
    F = (x c + z s) / e - 1        G = (x s - z c) / e
    ```

    They are `cos(a - theta) - 1` and `sin(a - theta)`, for `a` the angle of the point. Where
    `x^2 + z^2` is above 0, the chain rule, `c' = -s theta'`, `s' = c theta'`, `s^2 + c^2 = 1`, and
    `e^2 = x^2 + z^2` make the change of both exactly 0, as a formula. The checker works that out
    itself. So `lasts` has `F >= 0`, `-F >= 0`, `G >= 0`, and `-G >= 0` in `never_falls`, and each
    does not fall. At the start `F = G = 0` is the same as `x = e c` and `z = e s`. Then at every
    moment `F = G = 0` and `x - e c = c e F + s e G`, `z - e s = s e F - c e G`, which are 0.

    **The start is not found.** The match at the start is what the theorem takes for true, as the
    first claims of `lasts`: `at first: F >= 0` and the rest. Nothing says that an angle that
    matches exists, that is, that every point other than the origin is `e (cos a, sin a)` for some
    `a`. Say that it does match in `joined`, with `start=[x == e cos(theta), ...]`.

    `theta` is one unknown of its own: it has no rate in `rates`, and it is not in `x` or `z`. It
    may be in the rates of other unknowns. `always`, `never_falls`, `using`, `example`, and `so` are
    as in `lasts`, for what else is needed. They may use `theta` and its rate.
    """
    changing = _rates(rates)
    xs, zs = _formula(x), _formula(z)
    if xs is None or zs is None:
        raise ChemError(f"`lift_angle` takes two formulas for the point, not {x!r} and {z!r}")
    name = _alone(theta) if isinstance(theta, Unknown) else None
    if (
        name is None
        or name.trig is not None
        or name.pi_symbol
        or name.whole
        or name.whole_turn
        or name.square is not None
        or name.inverse is not None
        or name.integral is not None
        or name.above is not None
        or not isinstance(theta, Unknown)
    ):
        raise ChemError('`theta` is one unknown angle of its own, such as angle("theta")')
    if name.number in changing:
        raise ChemError(f"'{theta}' gets its rate here, so it cannot have one in `rates`")
    if _mentions(xs, {name.number}) or _mentions(zs, {name.number}):
        raise ChemError(f"'{theta}' is the angle of the point, so it cannot be in the point")
    if xs.dimension != zs.dimension:
        raise ChemError(f"the point '({xs}, {zs})' has two units, and no angle")
    nature = _as_claims(throughout, "throughout")
    _choices_hold("lift_angle", {*changing, name.number}, nature)
    # The nonvanishing has to come from what is true at every moment, as `lasts` takes it, and not
    # from what is given of an unknown that moves, which may be true only at the start.
    moving = {*changing, name.number}
    before = _now.given[:]
    _now.given[:] = [claim for claim in before if not _mentions(claim.of, moving)]
    try:
        _now.given.extend(nature)
        size = xs * xs + zs * zs
        if not Claim(size, ">").holds():
            raise ChemError(
                f"cannot show that '{size}' is above 0 from `throughout`. Say why the point never "
                "reaches the origin, as in throughout=[x**2 + z**2 >= c] with c > 0 given"
            )
        root = size.square_root()
        cosine, sine = wave(theta, "cos"), wave(theta, "sin")
        assert cosine is not None and sine is not None
        rate = (xs * zs.change(changing) - zs * xs.change(changing)) / size
        along = (xs * cosine + zs * sine) / root - 1
        across = (xs * sine - zs * cosine) / root
        kept = [along >= 0, -along >= 0, across >= 0, -across >= 0]
        follows = [
            xs - root * cosine >= 0,
            root * cosine - xs >= 0,
            zs - root * sine >= 0,
            root * sine - zs >= 0,
            root > 0,
        ]
        above = size > 0
    finally:
        _now.given[:] = before
    return _lasts(
        sys._getframe(1).f_code,
        [*(list(rates) if isinstance(rates, list | tuple) else [rates]), (theta, rate)],
        always,
        [*kept, *never_falls],
        [*nature, above],
        using,
        example,
        (),
        [*follows, *so],
    )


def _linear_in_the_plane(claim: Claim, plane: Container[int]) -> bool:
    """Whether a claim is a half-plane of the two names in `plane`: at most degree 1 in them, and
    nothing else in it made of them."""
    if claim.kind not in (">", ">=") or claim.of.below:
        return False
    names = _all_names_in(*_parts_of(claim.of))
    for name in names:
        if name.number not in plane and (
            name.square is not None
            or name.inverse is not None
            or name.exp is not None
            or name.log is not None
            or name.trig is not None
            or name.integral is not None
            or name.opened is not None
            or name.least is not None
            or name.whole
            or name.pi_symbol
            or name.whole_turn
        ):
            return False
    for monomial in claim.of.top:
        if sum(power for number, power in monomial if number in plane) > 1:
            return False
    return True


def no_closed_orbit(
    rates: object,
    weight: object = 1,
    where: Sequence[object] = (),
    using: Sequence[object] = (),
) -> bool:
    """Show that a motion in the plane has no closed orbit in a region (Bendixson and Dulac).

    `rates` is `[(x, p), (y, q)]`: how fast `x` and `y` change, as formulas of both. `weight` is a
    formula `B` of both, one by default. The divergence is the slope of `B p` in `x` plus the
    slope of `B q` in `y`. If it is above zero at every place of the region, or below zero at
    every one, then no closed orbit lies in the region. `where` says what the region is: each claim
    is a half-plane, such as `x > 0`, or `x + y <= c`, linear in `x` and `y`, and what else is in
    it is a number that does not change. What is given of those numbers is taken as it stands.

        no_closed_orbit([(x, y), (y, -x - x**3 - drag * y)])

    **Why it is sound.** A path that closes is the boundary of a patch of the plane, and a patch
    inside a region that has no holes lies in the region. A half-plane is convex, and so is their
    overlap, so the region has none. Along a closed orbit, the field `(B p, B q)` has no part
    across the path, as the path goes along `(p, q)`. Green's theorem turns that flux into the
    integral of the divergence over the patch. If the divergence is above zero everywhere in it,
    the integral is above zero, and the flux is zero: a contradiction. Likewise below zero. `B`,
    `p`, and `q` have to have a value and be smooth where they are used, which is asked here as for
    `lasts`, and `B` is not asked to be above zero.

    **What is assumed, and not shown.** Green's theorem is the usual one of analysis, and the
    second checker takes it as a rule of its own, `_check_no_closed_orbit`. Its divergence is
    worked out there again, from the formulas that it was written with. The region has to be
    given by half-planes, so that it has no hole: a ring, or a plane with a hole, is refused. The
    divergence has to have a sign that is shown for every case: zero somewhere, or both signs, is
    refused, as the search then finds no proof.
    """
    caller = sys._getframe(1).f_code
    changing = _rates(rates)
    if len(changing) != 2:
        raise ChemError("`no_closed_orbit` takes the rates of two unknowns, as [(x, p), (y, q)]")
    (xn, p), (yn, q) = changing.items()
    for number in (xn, yn):
        name = _names[number]
        if not _is_ordinary_name(name) or name.above is not None:
            raise ChemError(
                f"{name.text} is a place of the plane: give an unknown without a bound, and say "
                "where it may be in `where`"
            )
    weighed = _formula(weight)
    if weighed is None:
        raise ChemError(f"`weight` is a formula of x and y, and not {weight!r}")
    region = _as_claims(where, "where")
    plane = {xn, yn}
    for claim in region:
        if not _linear_in_the_plane(claim, plane):
            raise ChemError(
                f"'{claim}' is not a half-plane: each claim of `where` is `>` or `>=` and linear "
                "in the two places, so that the region has no hole"
            )
    _choices_hold("no_closed_orbit", plane)
    before = _now.given[:]
    fixed = [claim for claim in before if not _mentions(claim.of, plane)]
    _now.given[:] = fixed
    try:
        _now.given.extend(region)
        for formula in (p, q, weighed):
            if not _is_defined(formula):
                raise ChemError(
                    f"'{formula}' may have no value somewhere in the region, as it divides by what "
                    "could be zero, or takes a root of what could be below it. Say in `where` "
                    "why not"
                )
        one = _formula(1)
        assert one is not None
        spread = (weighed * p).change({xn: one}) + (weighed * q).change({yn: one})
        if not _is_defined(spread):
            raise ChemError("the divergence may have no value somewhere in the region")
        squares = _help_from(using, caller)
        found = None
        for claim in (Claim(spread, ">"), Claim(-spread, ">")):
            proof = claim.proof(squares)
            if proof:
                found = claim, proof
                break
        if found is None:
            case = _a_case([*_now.given, Claim(spread, ">=").opposite()])
            raise ChemError(
                f"the divergence '{spread}' is not above zero everywhere in the region, or below "
                "it"
                + (f": it is not so at {_spoken(case)}" if case else ", or that cannot be shown")
            )
    finally:
        _now.given[:] = before
    claim, proof = found
    keep_shown(
        Shown(
            "no_closed_orbit",
            given=tuple(fixed),
            always=(claim,),
            rates=changing,
            throughout=tuple(region),
            proofs=(proof,),
            weight=weighed,
        )
    )
    return True

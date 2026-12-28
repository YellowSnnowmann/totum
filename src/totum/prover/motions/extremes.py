"""The least or greatest of a formula over a window of a motion: `over_window`, `in_window`.

`follow(..., at_time=t1, least={"m": y})` names the least of y over the motion's window, every
moment from the start to the moment at which the clock is t1 (ADR 148), and `d.bound("m")(u, t)`
is that number at the arguments (u, t). In `using` of `show`, `over_window(d, "m", at=[u, t],
by=thm)` gives it a value and two facts from a `lasts` about the motion, and `in_window(...)`
one more from a `lasts_for` that shows a moment of it. `certificates/extremes.py` checks all of
it again; the facts here are made as the checker makes them (`witness/at_the_end.py`).
"""

from collections.abc import Sequence
from dataclasses import dataclass
from types import CodeType

from totum.checking.evidence import use_theorem
from totum.errors import ChemError
from totum.prover.core.claims import Claim
from totum.prover.core.placement import Help, Usable, _need
from totum.prover.core.state import _PLAIN, _names, _now
from totum.prover.core.substitution import _Formal, _replaced
from totum.prover.core.unknowns import Unknown, _all_names_in, _is_ordinary_name, _parts_of
from totum.prover.motion import Shown
from totum.prover.motions.follows import (
    Follow,
    _arguments,
    _ended_facts,
    _given_here,
    _itself,
    _put,
    _same,
    _used,
    _value_claims,
    _why_not_used,
)
from totum.prover.proofs import Ended, Proof


@dataclass(frozen=True, eq=False)
class OverStep:
    """What `over_window` was given and gives, for the writer: see `certificates/extremes.py`."""

    definition: Follow
    place: int
    at: tuple[Unknown, ...]
    cited: Shown
    given: tuple[Proof, ...]
    begins: tuple[Proof, ...]
    which: int
    window: Proof
    values: tuple[tuple[Claim, Proof], ...]
    rates: tuple[tuple[Claim, Proof], ...]
    facts: tuple[Claim, ...]
    """sigma (m - c) >= 0 and sigma (f at the start - m) >= 0."""
    starts: tuple[Unknown, ...]
    """The start of each unknown at `at`, which the checker works out whole."""


@dataclass(frozen=True, eq=False)
class InsideStep:
    """What `in_window` was given and gives, for the writer. `after` comes first: it gives the
    number its value."""

    definition: Follow
    place: int
    at: tuple[Unknown, ...]
    cited: Shown
    given: tuple[Proof, ...]
    begins: tuple[Proof, ...]
    which: int
    late: Proof
    facts: tuple[Claim, ...]
    after: tuple[Claim, ...]
    starts: tuple[Unknown, ...]


def _place(definition: object, name: object, word: str) -> tuple[Follow, int]:
    if not isinstance(definition, Follow):
        raise ChemError(f"`{word}` takes a motion that defines numbers, made with `follow`")
    found = [k for k, (one, _, _) in enumerate(definition.extremes) if one == name]
    if not found:
        raise ChemError(
            f"the motion {definition.name} has no least or greatest named {name!r}: name it in "
            "least= or greatest= of follow"
        )
    return definition, found[0]


def _cited(theorem: object, rule: str, word: str) -> tuple[Usable, Shown]:
    if not isinstance(theorem, Usable):
        raise ChemError(f"`{word}` takes a theorem")
    found = [one for one in theorem.shown if isinstance(one, Shown) and one.rule == rule]
    if not found:
        raise ChemError(f"`{word}` cites a {rule}, and theorem '{theorem.name}' shows none")
    return theorem, found[0]


def _ask_about(d: Follow, shown: Shown, word: str, window: bool) -> None:
    """The prover's side of `follow_steps._cited`: the motion as written, with at most the window
    in `throughout` for `over_window`."""
    rates = shown.rates or {}
    base = {one.number for one in d.base()}
    if set(rates) not in (base, set(d.rates)):
        raise ChemError(
            f"what `{word}` cites is about another motion: it has other unknowns that move"
        )
    for number in rates:
        if not _same(rates[number], d.rates[number]):
            raise ChemError(
                f"what `{word}` cites is about another motion, as written: the rate of "
                f"{_names[number].text} is another"
            )
    if window and shown.throughout:
        [*rest, claim] = shown.throughout
        if rest or claim.kind != ">=" or not _same(claim.of, -d.until):
            raise ChemError(
                f"what `{word}` cites takes for true at every moment nothing but the window, "
                f"exactly as the motion ends: {-d.until} >= 0"
            )
    elif shown.throughout:
        raise ChemError(f"what `{word}` cites takes something for true at every moment")
    if shown.everywhere or shown.limits or shown.at_once:
        raise ChemError(f"what `{word}` cites takes something for true at every moment")
    if window and (shown.events or shown.so_when):
        raise ChemError(
            "`over_window` cites a lasts about the motion, with no events, no `when`, and no "
            "derivatives in its start"
        )
    if not window and shown.events:
        # In the second checker's words (`extremes._INSIDE_NO_EVENTS`), with the word of a program.
        raise ChemError(
            "`in_window` cites a lasts_for of a motion without events, as the motion of a "
            "definition has none"
        )
    args = {one.number for one in d.arguments}
    # As the checker asks (`follow_steps._cited`): its fixed numbers are the arguments that are
    # in it. One that it speaks of and does not hold fixed may be any number at each moment.
    said = [*rates.values(), *(one.of for one in _claims_of(shown))]
    there = {
        one.number
        for formula in said
        for one in _all_names_in(formula.top, *(key.base for key in formula.below))
    }
    if not shown.fixed <= args or not (there & args) <= shown.fixed:
        raise ChemError(
            f"what `{word}` cites holds other numbers fixed than the arguments of the motion"
        )


def _claims_of(shown: Shown) -> list[Claim]:
    """What a cited `lasts` or `lasts_for` says, as the checker reads its unknowns: what it is
    given, its claims at every moment, at its start, throughout and at its end, and the time of
    a `lasts_for` as a claim of it."""
    found = [*shown.given, *shown.always, *shown.start, *shown.throughout, *shown.goal]
    if shown.stretch is not None:
        found.append(Claim(shown.stretch.until, ">="))
    return found


def _other_side(d: Follow, f: Unknown, claims: Sequence[Claim], sign: int, word: str) -> int:
    """The first claim P with which f + sign P is made of the arguments alone, as the checker asks
    of the claim that the step names.

    It is asked of c as written, its top and what it is divided by, as the checker reads c
    (`extremes._other_side`, `_unknowns`): not of a root that c was made of and that cancelled,
    such as |g1 - g2| in f = (g1 + g2 - |g1 - g2|) / 2 when P is f >= 0. f has a value at every
    moment of the motion (`follows._check_extremes`), and P at every moment that the cited
    theorem speaks of, so c, which is f + sign P, is the number that c as written is there."""
    args = {one.number for one in d.arguments}
    for k, claim in enumerate(claims):
        if claim.kind not in (">=", ">", "=="):
            continue
        c = f + claim.of * sign
        if not c.below and all(
            not _is_ordinary_name(one) or one.number in args for one in _all_names_in(c.top)
        ):
            return k
    raise ChemError(
        f"what `{word}` cites says no number of the arguments alone on one side of {f}: say "
        f"{f} - c >= 0 (or c - {f} >= 0) with c made of the arguments"
    )


def _rate_claims(d: Follow, at: dict[int, Unknown]) -> list[Claim]:
    """What has to be so at the start for the rates to have a value and a derivative there: each
    root and log of what is above zero, and one over something of what is not zero, in the rates of
    the motion itself, with the start put in. The second checker asks for one fact of each atom of
    its own list (`extremes._rates_needed`); the writer picks those from these."""
    found: list[Claim] = []
    for one in d.base():
        formula = d.rates[one.number]
        for key in formula.below:
            found.append(Claim(Unknown(key.base, {}, _PLAIN), "!="))
        for name in _all_names_in(*_parts_of(formula)):
            if name.square is not None:
                twice = tuple(2 * n for n in name.dimension)
                found.append(Claim(Unknown(name.square, {}, twice), ">"))
            elif name.log is not None and name.arg is not None:
                found.append(Claim(name.arg, ">"))
            elif name.inverse is not None:
                found.append(Claim(Unknown(name.inverse, {}, _PLAIN), "!="))
    return [Claim(_replaced(claim.of, at, True), claim.kind) for claim in found]


def _time(d: Follow) -> Unknown:
    return _itself(d.clock) - d.until


def _number_of(m: Unknown) -> int:
    [(monomial, _)] = m.top.items()
    return monomial[0][0]


class OverWindow(Help):
    """`over_window(definition, "m", at=[...], by=thm)`: the number has a value, and two facts."""

    def __init__(self, definition: Follow, place: int, at: Sequence[object], by: object):
        """Keep what it cites; it is checked where `show` uses it."""
        self.definition, self.place, self.at, self.by = definition, place, at, by

    def facts(self, caller: CodeType) -> list[Claim]:
        """sigma (m - c) >= 0 and sigma (f at the start - m) >= 0, as `show` takes them."""
        d, k = self.definition, self.place
        at = _arguments(d, self.at)
        theorem, shown = _cited(self.by, "lasts", "over_window")
        _ask_about(d, shown, "over_window", True)
        args = {one.number: value for one, value in zip(d.arguments, at, strict=True)}
        starts = {x: _replaced(value, args, True) for x, value in d.start.items()}
        use_theorem(theorem.name, theorem.evidence, caller, assumed=False)
        given = _given_here(shown, args, "over_window")
        begins = tuple(
            _need(_put(claim, {**args, **starts}), "it holds at the start of what is cited")
            for claim in shown.start
        )
        _, least, f = d.extremes[k]
        sigma = 1 if least else -1
        which = _other_side(d, f, shown.always, -sigma, "over_window")
        c = _replaced(f - shown.always[which].of * sigma, args, True)
        window = _need(
            Claim(_replaced(_time(d), args, True), ">="),
            "the window is empty where the time is below 0",
        )
        values = tuple(
            (claim, _need(claim, "the start, or the time, has a value at these arguments"))
            for claim in _value_claims(d, args)
        )
        rates = tuple(
            (claim, _need(claim, "the rates have a value at the start"))
            for claim in _rate_claims(d, {**args, **starts})
        )
        m = d._extreme_entry(k, at)
        at_start = _replaced(f, {**args, **starts}, True)
        facts = (Claim((m - c) * sigma, ">="), Claim((at_start - m) * sigma, ">="))
        step = OverStep(
            d,
            k,
            at,
            shown,
            given,
            begins,
            which,
            window,
            values,
            rates,
            facts,
            tuple(starts.values()),
        )
        found = _ended_facts(step, facts, frozenset({_number_of(m)}), _Formal())
        self.unused = _why_not_used(found)
        return _used(found)


class InWindow(Help):
    """`in_window(definition, "m", at=[...], by=thm)`: one more fact, at a moment of the window."""

    def __init__(self, definition: Follow, place: int, at: Sequence[object], by: object):
        """Keep what it cites; it is checked where `show` uses it."""
        self.definition, self.place, self.at, self.by = definition, place, at, by

    def facts(self, caller: CodeType) -> list[Claim]:
        """sigma (c - m) >= 0, or > 0, as `show` takes it."""
        d, k = self.definition, self.place
        at = _arguments(d, self.at)
        m = d._extreme_entry(k, at)
        number = _number_of(m)
        before = [
            claim
            for claim in _now.given
            if isinstance(claim.shown_by, Ended) and number in claim.shown_by.valued
        ]
        if not before:
            raise ChemError(
                f"{d.name}.{d.extremes[k][0]} at these arguments has no value yet: put "
                "over_window(...) before in_window(...) in `using`"
            )
        theorem, shown = _cited(self.by, "lasts_for", "in_window")
        _ask_about(d, shown, "in_window", False)
        assert shown.stretch is not None
        if shown.stretch.clock != d.clock.number:
            raise ChemError("the clock of what `in_window` cites is the clock")
        args = {one.number: value for one, value in zip(d.arguments, at, strict=True)}
        starts = {x: _replaced(value, args, True) for x, value in d.start.items()}
        use_theorem(theorem.name, theorem.evidence, caller, assumed=False)
        given = _given_here(shown, args, "in_window")
        begins = tuple(
            _need(_put(claim, {**args, **starts}), "it holds at the start of what is cited")
            for claim in shown.start[1:]
        )
        _, least, f = d.extremes[k]
        sigma = 1 if least else -1
        which = _other_side(d, f, shown.goal, sigma, "in_window")
        claim = shown.goal[which]
        c = _replaced(f + claim.of * sigma, args, True)
        deadline = _replaced(shown.stretch.until, args, True)
        late = _need(
            Claim(_replaced(_time(d), args, True) - deadline, ">="),
            "the moment that what is cited shows is in the window: its time is not past the time "
            "of the motion",
        )
        kind = ">" if claim.kind == ">" else ">="
        facts = (Claim((c - m) * sigma, kind),)
        step = InsideStep(
            d, k, at, shown, given, begins, which, late, facts, (before[0],), tuple(starts.values())
        )
        found = _ended_facts(step, facts, frozenset(), _Formal())
        self.unused = _why_not_used(found)
        return _used(found)


def over_window(definition: object, name: object, *, at: Sequence[object], by: object) -> Help:
    """In `using` of `show`: the least or greatest `name` of a motion at `at` has a value.

    `by` is a theorem `lasts(definition.motion, ...)` with nothing or exactly the window,
    `throughout=[t1 - s >= 0]` for `at_time=t1` and the clock s, taken for true, and with a claim
    f - c >= 0 (for a least of f, or c - f >= 0 for a greatest) where c is made of the arguments.
    What it is given, and its start at the definition's start, have to follow here, with `at` put
    in, and so do that the time is not below 0, and that the start, the time and the rates have a
    value there. Then the number m has a value, m - c >= 0, and f at the start less m is not below
    0 (for a greatest, the other way round).
    """
    d, place = _place(definition, name, "over_window")
    return OverWindow(d, place, at, by)


def in_window(definition: object, name: object, *, at: Sequence[object], by: object) -> Help:
    """In `using` of `show`, after `over_window`: the number on its other side, at one moment.

    `by` is a theorem `lasts_for(h, definition.motion, clock=s, ...)` whose `at_end` says
    c - f >= 0 (for a least, or f - c >= 0 for a greatest), or with > or ==, where c is made of the
    arguments. What it is given and its start have to follow here, and h is not past the time.
    Then c - m >= 0 for a least, and m - c >= 0 for a greatest, or > 0 if the claim is strict.
    """
    d, place = _place(definition, name, "in_window")
    return InWindow(d, place, at, by)

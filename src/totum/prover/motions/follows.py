"""Numbers that a motion defines: `follow`, and the steps `ends` and `at_end` (ADR 119).

`follow("flight", rates, of=[u1, h1], start=[...], clock=s, until=-y >= 0)` is a motion that
defines numbers: `flight.end(s)(u, h)` is the clock at the first moment at which `-y >= 0`, on the
motion from the start at the arguments (u, h), and `flight.end(y, by=u1)(u, h)` its derivative in
the argument u1, with that moment moving too. Such a number has a value only where the motion gets
there, crossing the level. `ends(flight, at=[u, h], first=..., goes=...)` in `using` of `show`
gives the numbers at (u, h) a value from two theorems about the motion, and the facts that the
first says there. `certificates/follows.py` checks all of it again.
"""

import threading
from collections.abc import Iterator, Sequence
from contextlib import contextmanager
from dataclasses import dataclass
from fractions import Fraction
from types import CodeType

from totum.certificates.names import _LONGEST_NAME, _TOO_LONG
from totum.checking.evidence import use_theorem
from totum.errors import ChemError
from totum.prover.core.arithmetic import _multiply
from totum.prover.core.claims import Claim
from totum.prover.core.domains import _is_defined
from totum.prover.core.given import _listed
from totum.prover.core.placement import Help, Usable, _need
from totum.prover.core.state import _PLAIN, _Name, _names, _now
from totum.prover.core.substitution import _replaced
from totum.prover.core.unknowns import (
    Unknown,
    _all_names_in,
    _alone,
    _formula,
    _is_ordinary_name,
    _key,
    _named,
    _one_over,
    _parts_of,
)
from totum.prover.motion import Shown
from totum.prover.motions.system import Motion, _rates, motion
from totum.prover.motions.tangents import _ask_no_more_than_the_motion, _smooth
from totum.prover.polynomials import constant
from totum.prover.proofs import Ended, Proof

_NAME_OF = "give the motion a plain name of letters, digits and _, as follow('flight', ...)"


@dataclass(frozen=True)
class _Applied:
    """What a name of a number that a motion defines is: whose, at which arguments, which one."""

    definition: Follow
    unknown: int
    arguments: tuple[Unknown, ...]
    by: int | None


def _number_of(one: object, what: str) -> _Name:
    name = _alone(one) if isinstance(one, Unknown) else None
    if name is None or not _is_ordinary_name(name):
        raise ChemError(f"{what} is one plain unknown, not {one!r}")
    return name


def _one(value: Unknown) -> Unknown:
    return Unknown({((_number_of(value, "it").number, 1),): Fraction(1)}, {}, value.dimension)


def _same(a: Unknown, b: Unknown) -> bool:
    """Whether two formulas are the same as written: the same names, in the same polynomial."""
    return dict(a.top) == dict(b.top) and dict(a.below) == dict(b.below)


class Follow:
    """A motion that defines numbers: what its unknowns are at the moment at which it ends.

    Made by `follow`. `end(x)` is the number of an unknown, and `end(x, by=a)` its derivative in
    one argument. `motion` has the rates of the motion itself, `moving` those with the derivatives
    in the arguments, and `starts()` the claims of where it starts, to write the theorems that
    `ends` and `at_end` cite.
    """

    def __init__(
        self,
        name: str,
        rates: dict[int, Unknown],
        arguments: tuple[_Name, ...],
        start: dict[int, Unknown],
        clock: _Name,
        until: Unknown,
        timed: bool,
        tangents: tuple[tuple[int, int, int], ...],
        where: tuple[Claim, ...] = (),
    ) -> None:
        """Keep a definition that `follow` has checked."""
        self.name, self.rates, self.arguments, self.start = name, rates, arguments, start
        self.clock, self.until, self.timed, self.tangents = clock, until, timed, tangents
        self.where = where
        """What its start and time were built under, to differentiate them in an argument."""
        self.unknowns = tuple(_names[number] for number in rates)
        self._entries: dict[tuple[object, ...], _Name] = {}
        self._lock = threading.Lock()

    def base(self) -> tuple[_Name, ...]:
        """The unknowns of the motion itself: all but the derivatives in the arguments."""
        tangents = {w for _, _, w in self.tangents}
        return tuple(one for one in self.unknowns if one.number not in tangents)

    @property
    def motion(self) -> Motion:
        """The rates of the motion itself."""
        return motion([(_itself(one), self.rates[one.number]) for one in self.base()])

    @property
    def moving(self) -> Motion:
        """The rates of the motion with its derivatives in the arguments."""
        return motion([(_itself(one), self.rates[one.number]) for one in self.unknowns])

    def starts(self, *, tangents: bool = False) -> list[Claim]:
        """Where each unknown starts, as claims: of the motion, or of it with its derivatives.

        Each is the unknown less its start as the definition writes it, as the second checker
        reads the start of what `ends` cites word for word: one over what the start is over is one
        atom, and is not multiplied out with the unknown, as z - 1/(1 + k2^2) == 0 would be.
        """
        ones = self.unknowns if tangents else self.base()
        return [_itself(one) == _as_written(self.start[one.number]) for one in ones]

    def end(self, unknown: object, by: object = None) -> Number:
        """The number of one unknown at the end, or with `by` its derivative in an argument."""
        name = _number_of(unknown, "the number of a motion is of one of its unknowns, and it")
        if name.number not in self.rates:
            raise ChemError(f"{name.text} is not an unknown of the motion {self.name}")
        place = list(self.rates).index(name.number)
        if by is None:
            return Number(self, place, None)
        axis = _number_of(by, "a derivative is in one argument of the motion, and it")
        if axis not in self.arguments:
            raise ChemError(f"{axis.text} is not an argument of the motion {self.name}")
        index = self.arguments.index(axis)
        if name not in self.base():
            raise ChemError("only a number of the motion itself has a derivative, so far")
        if not any(i == index for _, i, _ in self.tangents):
            raise ChemError(
                f"a derivative in {axis.text} needs the derivatives of the motion in it: give them "
                f"in `along`, as along=[({axis.text}, [(x, dx), ...])]"
            )
        return Number(self, place, index)

    def _entry(self, unknown: int, by: int | None, arguments: tuple[Unknown, ...]) -> Unknown:
        """The name of one number at these arguments, the same each time."""
        key = (unknown, by, *((_key(one.top), frozenset(one.below.items())) for one in arguments))
        x = self.unknowns[unknown]
        with self._lock:
            name = self._entries.get(key)
            if name is None:
                dimension = x.dimension
                label = f"{self.name}.{x.text}({', '.join(map(str, arguments))})"
                if by is not None:
                    axis = self.arguments[by]
                    dimension = tuple(
                        a - b for a, b in zip(x.dimension, axis.dimension, strict=True)
                    )
                    label += f" [jet {axis.text}=1]"
                name = _named(label, dimension)
                name.follow = _Applied(self, unknown, arguments, by)
                self._entries[key] = name
        needs = frozenset({name.number}).union(*(one.needs for one in arguments))
        return Unknown({((name.number, 1),): Fraction(1)}, {}, name.dimension, needs=needs)

    def entries(self, arguments: tuple[Unknown, ...]) -> list[_Name]:
        """The names of numbers of this motion at these arguments, made so far."""
        key = tuple((_key(one.top), frozenset(one.below.items())) for one in arguments)
        return [name for k, name in self._entries.items() if k[2:] == key]


class Number:
    """One number that a motion defines, as a function of its arguments: `flight.end(s)`."""

    def __init__(self, definition: Follow, unknown: int, by: int | None) -> None:
        """Keep which number of which definition it is."""
        self.definition, self.unknown, self.by = definition, unknown, by

    def __call__(self, *arguments: object) -> Unknown:
        """The number at these formulas, one for each argument of the motion, in their order."""
        own = self.definition.arguments
        if len(arguments) != len(own):
            raise ChemError(f"{self.definition.name} takes {len(own)} arguments")
        values = []
        for argument, axis in zip(arguments, own, strict=True):
            value = _formula(argument)
            if value is None or (value.dimension != axis.dimension and value.top):
                raise ChemError(f"give {axis.text} an exact formula with its unit")
            values.append(value)
        return self.definition._entry(self.unknown, self.by, tuple(values))


def _itself(name: _Name) -> Unknown:
    return Unknown({((name.number, 1),): Fraction(1)}, {}, name.dimension)


def _as_written(value: Unknown) -> Unknown:
    """A start as the definition writes it: what it is over above zero, as `1 + k2^2`, with a name
    for one over it, the atom that the writer gives it, times what is over it. What is only not
    zero has no such name, which says it is above zero, so it is left as it is."""
    if not value.below or not all(key.signed for key in value.below):
        return value
    top = value.top
    for key, power in value.below.items():
        top = _multiply(top, {((_one_over(key.base, None), power),): Fraction(1)})
    return Unknown(top, {}, value.dimension, needs=value.needs)


@contextmanager
def _built_where(where: Sequence[object], arguments: Sequence[_Name]) -> Iterator[None]:
    """While a start or a time is built: `where` is taken for true, so that a root or one over
    something of the arguments can be made. Nothing is assumed of a theorem by it (ADR 126)."""
    claims = [one for one in _listed(where, "where", "claims")]
    own = {one.number for one in arguments}
    for claim in claims:
        if not isinstance(claim, Claim) or any(
            _is_ordinary_name(one) and one.number not in own
            for one in _all_names_in(*_parts_of(claim.of))
        ):
            raise ChemError("`where` holds claims about the arguments of the motion alone")
    before = _now.given[:]
    _now.given.extend(claims)  # type: ignore[arg-type]
    try:
        yield
    finally:
        _now.given[:] = before


def _own(name: _Name) -> bool:
    """Whether a name is of a kind that a definition is made of, as the second checker takes it
    (`follows._OWN`): an unknown, pi, a wave, a root, one over something, e, a log, atan or erf.
    Gamma has poles, and no number that a motion defines is in another definition."""
    return (
        _smooth(name)
        and name.follow is None
        and (name.analytic is None or name.analytic in ("atan", "erf_integral"))
    )


def _of_the_arguments(value: Unknown, arguments: Sequence[_Name]) -> bool:
    """Whether a start or a time is made of the arguments alone, by the kinds that the second
    checker takes there (`_OWN`): roots, one over, waves, e, logs, atan and erf (ADR 126)."""
    own = {one.number for one in arguments}
    for one in _all_names_in(*_parts_of(value)):
        if not _own(one):
            return False
        if _is_ordinary_name(one) and one.number not in own:
            return False
    return True


def _value_claims(d: Follow, at: dict[int, Unknown]) -> list[Claim]:
    """What has to be so at the arguments for the start and the time to have a value (ADR 126).

    Each root of what is above zero, each log of what is above zero, and each one over something
    of what is not zero, in the start of each unknown and in the time, and in their derivatives in
    each argument with derivatives. With derivatives, also that each root is above zero, for the
    one over it that its derivative has. The second checker asks for one fact of each atom of its
    own list (`_values_needed`); the writer picks those from these.

    They are read from the formulas as written, as the checker reads its list, and the arguments
    are put in each after: at k1 = 4, sqrt(k1) is 2, but its fact 4 > 0 is still asked. Two that
    print alike are two facts when they are of other unknowns of the same name.
    """
    formulas = list(d.start.values())
    if d.timed:
        formulas.append(_itself(d.clock) - d.until)
    for i in {i for _, i, _ in d.tangents}:
        axis = d.arguments[i].number
        moved = {axis: Unknown(constant(1), {}, _PLAIN)}
        with _built_where(d.where, d.arguments):
            for one in d.base():
                formulas.append(d.start[one.number].change(moved))
            if d.timed:
                formulas.append((_itself(d.clock) - d.until).change(moved))
    found: list[Claim] = []
    for formula in formulas:
        for key in formula.below:
            found.append(Claim(Unknown(key.base, {}, _PLAIN), "!="))
        for one in _all_names_in(*_parts_of(formula)):
            if one.square is not None:
                twice = tuple(2 * n for n in one.dimension)
                found.append(Claim(Unknown(one.square, {}, twice), ">"))
                if d.tangents:
                    found.append(Claim(_itself(one), ">"))
            elif one.log is not None and one.arg is not None:
                found.append(Claim(one.arg, ">"))
            elif one.inverse is not None:
                found.append(Claim(Unknown(one.inverse, {}, _PLAIN), "!="))
    unique: dict[tuple[object, ...], Claim] = {}
    for claim in found:
        here = Claim(_replaced(claim.of, at, True), claim.kind)
        unique.setdefault((here.kind, _key(here.of.top), frozenset(here.of.below.items())), here)
    return list(unique.values())


def follow(
    name: str,
    rates: object,
    *,
    of: Sequence[object],
    start: Sequence[object],
    clock: object,
    until: object = None,
    at_time: object = None,
    along: Sequence[object] = (),
    where: Sequence[object] = (),
) -> Follow:
    """A motion that defines numbers: what its unknowns are at the moment that it ends.

        y, v, s, u1, h1 = (unknown(n) for n in ("y", "v", "s", "u1", "h1"))
        flight = follow("flight", [(y, v), (v, -1), (s, 1)], of=[u1, h1],
                        start=[(y, h1), (v, u1), (s, 0)], clock=s, until=-y >= 0)
        T = flight.end(s)(u, h)

    `of` are its arguments, and `start` says where each unknown starts, as a sum of products of
    them. `clock` has the rate 1, starts at 0, and is in no other rate. It ends at the first moment
    at which `until` is so, a claim `g >= 0`, or with `at_time=tau` when the clock is tau. A
    number has a value only where g is below 0 at the start, the motion gets to that moment, and
    g rises there. `along=[(a, [(x, dx), ...])]` adds, for an argument a, how each unknown x but
    the clock changes with a; then `end(x, by=a)` is a derivative. The unknowns and arguments are
    the motion's own: a claim speaks of its numbers at other formulas.

    The start and the time may have roots, one over something, waves, e, logs, atan and erf of the
    arguments (ADR 126), such as the speed `sqrt(2 * e1)` at the bottom of a swing of energy e1.
    Such a formula is built where it has a value: give `start` (or `at_time`) as a function of no
    arguments, and `where` the claims about the arguments under which it is built, as in
    `start=lambda: [(v, sqrt(2 * e1)), ...], where=[e1 > 0]`. Nothing rests on `where`: each
    `ends` shows, at its own arguments, that each root and log there is of what is above zero,
    and each one over something of what is not zero, and a number has a value only there.
    """
    if not isinstance(name, str) or not name.isascii() or not name.isidentifier():
        raise ChemError(_NAME_OF)
    if len(name) > _LONGEST_NAME:
        raise ChemError(_TOO_LONG)
    base = _rates(rates if isinstance(rates, Motion) else motion(rates))
    arguments = tuple(
        _number_of(one, "an argument of a motion that defines numbers")
        for one in _listed(of, "of", "unknowns")
    )
    tick = _number_of(clock, "the clock")
    own = [*base, *(one.number for one in arguments)]
    if len(set(own)) != len(own):
        raise ChemError("a motion that defines numbers names an unknown twice")
    for one in (*(_names[n] for n in base), *arguments):
        if one.above is not None or one.below is not None or one.between is not None:
            raise ChemError(
                f"{one.text} has a bound: an unknown or an argument of a motion that defines "
                "numbers has none, so say it in what is given"
            )
    if tick.number not in base:
        raise ChemError("the clock is one of the unknowns that move")
    rate = base[tick.number]
    if rate.below or dict(rate.top) != dict(constant(1)):
        raise ChemError(f"{tick.text} is the clock, so give it the rate 1")
    built = _built_where(where, arguments)
    if callable(start):
        with built:
            start = start()
    if callable(at_time):
        with _built_where(where, arguments):
            at_time = at_time()
    begins: dict[int, Unknown] = {}
    for pair in _listed(start, "start", "pairs"):
        if not (isinstance(pair, tuple) and len(pair) == 2):
            raise ChemError("say where each unknown starts as pairs, as start=[(x, a), ...]")
        x = _number_of(pair[0], "what starts")
        value = _formula(pair[1])
        if x.number not in base or x.number in begins or value is None:
            raise ChemError("say where each unknown that moves starts, once")
        if not _of_the_arguments(value, arguments):
            raise ChemError(
                f"the start of {x.text} is made of sums, products, roots, one over, waves, e, "
                "logs, atan and erf of the arguments"
            )
        begins[x.number] = value
    if begins.keys() != base.keys():
        raise ChemError("say where each unknown that moves starts")
    if begins[tick.number].top:
        raise ChemError("the clock starts at 0")
    if (until is None) == (at_time is None):
        raise ChemError("say where it ends: until=g >= 0, or at_time=tau")
    if until is not None:
        if not isinstance(until, Claim) or until.kind != ">=":
            raise ChemError("it ends at the first moment at which a claim g >= 0 is so")
        level, timed = until.of, False
    else:
        tau = _formula(at_time)
        if tau is None or not _of_the_arguments(tau, arguments):
            raise ChemError(
                "at_time is made of sums, products, roots, one over, waves, e, logs, atan and erf "
                "of the arguments"
            )
        level, timed = _itself(tick) - tau, True
    allowed = set(own)
    for formula in (*base.values(), level):
        for one in _all_names_in(*_parts_of(formula)):
            if not _own(one):
                raise ChemError(
                    "a motion that defines numbers has rates made of sums, products, roots, one "
                    "over, waves, e, logs, atan and erf"
                )
            if _is_ordinary_name(one) and one.number not in allowed:
                raise ChemError(
                    f"{one.text} is not of the motion: its rates and where it ends are made of "
                    "its unknowns and arguments alone"
                )
    for number, formula in base.items():
        if number != tick.number and tick.number in {
            one.number for one in _all_names_in(*_parts_of(formula))
        }:
            raise ChemError(f"{tick.text} is the clock, so it is in no other rate")
    if timed and tick.number not in {one.number for one in _all_names_in(level.top)}:
        raise ChemError("at_time is made of the arguments")
    rates_of = dict(base)
    tangents: list[tuple[int, int, int]] = []
    for pair in _listed(along, "along", "pairs"):
        if not (isinstance(pair, tuple) and len(pair) == 2):
            raise ChemError("give along as pairs of an argument and its derivatives")
        axis = _number_of(pair[0], "a derivative is in one argument of the motion, and it")
        if axis not in arguments:
            raise ChemError(f"{axis.text} is not an argument of the motion")
        index = arguments.index(axis)
        chain: dict[int, Unknown] = {}
        named: list[tuple[_Name, _Name]] = []
        for twin in _listed(pair[1], "along", "pairs"):
            if not (isinstance(twin, tuple) and len(twin) == 2):
                raise ChemError("pair each unknown with its derivative, as (x, dx)")
            x, w = (_number_of(part, "a derivative pairs") for part in twin)
            if x.number not in base or x is tick or w.number in rates_of or w.number in own:
                raise ChemError(
                    f"pair each unknown but the clock with a new unknown, not {x.text} and {w.text}"
                )
            named.append((x, w))
            chain[x.number] = _itself(w)
        if {x.number for x, _ in named} != set(base) - {tick.number}:
            raise ChemError(f"give a derivative in {axis.text} of each unknown but the clock")
        chain[axis.number] = Unknown(constant(1), {}, _PLAIN)
        for x, w in named:
            rates_of[w.number] = base[x.number].change(chain)
            with _built_where(where, arguments):
                begins[w.number] = begins[x.number].change({axis.number: chain[axis.number]})
            tangents.append((x.number, index, w.number))
    _ask_no_more_than_the_motion(list(base.values()), [rates_of[w] for _, _, w in tangents])
    claims = tuple(one for one in _listed(where, "where", "claims") if isinstance(one, Claim))
    return Follow(name, rates_of, arguments, begins, tick, level, timed, tuple(tangents), claims)


# --- The steps. ---


def _shown(theorem: object, rule: str, word: str) -> tuple[Usable, Shown]:
    if not isinstance(theorem, Usable):
        raise ChemError(f"`{word}` takes a theorem")
    found = [
        one
        for one in theorem.shown
        if isinstance(one, Shown)
        and one.rule == rule
        and (rule != "joined" or one.first is not None)
    ]
    if not found:
        kind = "a joined with first=g >= 0" if rule == "joined" else "a lasts_for"
        raise ChemError(f"`{word}` cites {kind}, and theorem '{theorem.name}' shows none")
    return theorem, found[0]


def _ask_about(definition: Follow, shown: Shown, word: str) -> None:
    """The prover's side of `_cited` in `certificates/follows.py`: the motion as written."""
    rates = shown.rates or {}
    base = {one.number for one in definition.base()}
    if set(rates) not in (base, set(definition.rates)):
        raise ChemError(
            f"what `{word}` cites is about another motion: it has other unknowns that move"
        )
    for number in rates:
        if not _same(rates[number], definition.rates[number]):
            raise ChemError(
                f"what `{word}` cites is about another motion, as written: the rate of "
                f"{_names[number].text} is another"
            )
    if shown.throughout or shown.everywhere or shown.limits or shown.at_once:
        raise ChemError(f"what `{word}` cites takes something for true at every moment")
    args = {one.number for one in definition.arguments}
    if not shown.fixed <= args:
        raise ChemError(
            f"what `{word}` cites holds other numbers fixed than the arguments of the motion"
        )


def _ask_first(definition: Follow, shown: Shown, crossing: bool) -> None:
    assert shown.first is not None
    if shown.first[0].kind != ">=" or not _same(shown.first[0].of, definition.until):
        raise ChemError("what `ends` cites is about the first moment of another formula")
    moving = set(shown.rates or {})
    # As the checker reads them: each start as the definition writes it.
    starts = [
        _itself(one) - _as_written(definition.start[one.number])
        for one in definition.unknowns
        if one.number in moving
    ]
    if len(shown.start) != len(starts) or not all(
        claim.kind == "==" and any(_same(claim.of, one) or _same(-claim.of, one) for one in starts)
        for claim in shown.start
    ):
        raise ChemError("what `ends` cites starts somewhere else than the motion")
    # With `at_time`, the formula rises at the rate 1 wherever the time has a value, as the
    # second checker takes it (`follows._clock_part`), so no claim says so.
    if crossing and not definition.timed:
        rate = definition.until.change(
            {one.number: definition.rates[one.number] for one in definition.base()}
        )
        constant = not rate.below and set(rate.top) == {()} and rate.top[()] > 0
        if not constant and not any(
            claim.kind == ">" and _same(claim.of, rate) for claim in shown.goal
        ):
            raise ChemError(
                "the first moment has to be a crossing: say in `once` that the rate of the "
                f"formula is above zero then, as {rate} > 0"
            )


@dataclass(frozen=True, eq=False)
class EndsStep:
    """What `ends` was given and gives, for the writer: see `certificates/follows.py`."""

    definition: Follow
    at: tuple[Unknown, ...]
    first: Shown
    first_given: tuple[Proof, ...]
    goes: Shown
    goes_given: tuple[Proof, ...]
    begins: tuple[Proof, ...]
    below: Proof
    facts: tuple[Claim, ...]
    """The clock above 0, not past the time of `goes`, and the claims of `first`."""
    values: tuple[tuple[Claim, Proof], ...] = ()
    """What makes the start and the time have a value at `at`, for `values` (ADR 126)."""
    starts: tuple[Unknown, ...] = ()
    """The start of each unknown at `at`, which the checker works out whole, so that each of its
    atoms is one of the statement, also where no fact has it."""


@dataclass(frozen=True, eq=False)
class AtEndStep:
    """What `at_end` was given and gives, for the writer."""

    definition: Follow
    at: tuple[Unknown, ...]
    first: Shown
    first_given: tuple[Proof, ...]
    facts: tuple[Claim, ...]


@dataclass(frozen=True, eq=False)
class JetStep:
    """The derivative of a number in an argument, for the writer. `after` comes first."""

    name: _Name
    after: tuple[Claim, ...]
    facts: tuple[Claim, ...]


def _arguments(definition: Follow, at: Sequence[object]) -> tuple[Unknown, ...]:
    values = tuple(_formula(one) for one in _listed(at, "at", "formulas"))
    if len(values) != len(definition.arguments):
        raise ChemError(f"{definition.name} takes {len(definition.arguments)} arguments in `at`")
    found = []
    for value, axis in zip(values, definition.arguments, strict=True):
        if value is None or (value.dimension != axis.dimension and value.top):
            raise ChemError(f"give {axis.text} an exact formula with its unit in `at`")
        if not _is_defined(value):
            raise ChemError(f"'{value}' may have no value here")
        found.append(value)
    return tuple(found)


def _put(claim: Claim, by: dict[int, Unknown]) -> Claim:
    return Claim(_replaced(claim.of, by, True), claim.kind)


def _given_here(shown: Shown, put: dict[int, Unknown], word: str) -> tuple[Proof, ...]:
    return tuple(
        _need(_put(claim, put), f"what `{word}` cites was given it") for claim in shown.given
    )


def _valued(name: _Name) -> bool:
    return any(
        isinstance(claim.shown_by, Ended) and name.number in claim.shown_by.valued
        for claim in _now.given
    )


class Ends(Help):
    """`ends(definition, at=[...], first=..., goes=...)`: the numbers at `at` have a value."""

    def __init__(self, definition: Follow, at: Sequence[object], first: object, goes: object):
        """Keep what it cites; it is checked where `show` uses it."""
        self.definition, self.at, self.first, self.goes = definition, at, first, goes

    def facts(self, caller: CodeType) -> list[Claim]:
        """The facts at the end, and of each derivative there, as `show` takes them."""
        d = self.definition
        at = _arguments(d, self.at)
        first_theorem, first = _shown(self.first, "joined", "ends")
        goes_theorem, goes = _shown(self.goes, "lasts_for", "goes")
        _ask_about(d, first, "ends")
        _ask_first(d, first, True)
        _ask_about(d, goes, "goes")
        assert goes.stretch is not None
        if goes.stretch.clock != d.clock.number:
            raise ChemError("the clock of what `goes` cites is the clock")
        if not any(claim.kind == ">=" and _same(claim.of, d.until) for claim in goes.goal):
            raise ChemError(
                "what `goes` cites says that the formula at which the motion ends is not below "
                f"zero when the clock is its time: give it {d.until} >= 0 in `at_end`"
            )
        args = {one.number: value for one, value in zip(d.arguments, at, strict=True)}
        starts = {x: _replaced(value, args, True) for x, value in d.start.items()}
        use_theorem(first_theorem.name, first_theorem.evidence, caller, assumed=False)
        use_theorem(goes_theorem.name, goes_theorem.evidence, caller, assumed=False)
        first_given = _given_here(first, args, "ends")
        goes_given = _given_here(goes, args, "goes")
        begins = tuple(
            _need(_put(claim, {**args, **starts}), "it holds at the start of what `goes` cites")
            for claim in goes.start[1:]
        )
        values = tuple(
            (claim, _need(claim, "the start, or the time, has a value at these arguments"))
            for claim in _value_claims(d, args)
        )
        level = _replaced(d.until, {**args, **starts}, True)
        below = _need(Claim(-level, ">"), "the formula at which it ends is below 0 at the start")
        end = {one.number: d._entry(k, None, at) for k, one in enumerate(d.unknowns)}
        clock = end[d.clock.number]
        deadline = _replaced(goes.stretch.until, args, True)
        facts = (
            Claim(clock, ">"),
            Claim(deadline - clock, ">="),
            *(_put(claim, {**args, **end}) for claim in first.goal),
        )
        step = EndsStep(
            d,
            at,
            first,
            first_given,
            goes,
            goes_given,
            begins,
            below,
            facts,
            values,
            tuple(starts.values()),
        )
        valued = frozenset(_alone(value).number for value in end.values())  # type: ignore[union-attr]
        shown = [claim.once_shown(Ended(step, n, valued)) for n, claim in enumerate(facts)]
        return shown + _jets(d, at, {**args, **end}, shown[0])


def _jets(d: Follow, at: tuple[Unknown, ...], end: dict[int, Unknown], ended: Claim) -> list[Claim]:
    """The fact of each derivative at `at` that is named so far: the clock's first."""
    found: list[Claim] = []
    for i in {name.follow.by for name in d.entries(at) if name.follow is not None}:
        if i is not None:
            _moment(d, at, i)  # The derivative of the moment comes first, and the others use it.
    names = [
        name for name in d.entries(at) if name.follow is not None and name.follow.by is not None
    ]
    clock = list(d.rates).index(d.clock.number)
    names.sort(key=lambda name: name.follow.unknown != clock)  # type: ignore[union-attr]
    moments: dict[int, Claim] = {}
    base = d.base()
    for name in names:
        applied = name.follow
        assert applied is not None and applied.by is not None
        i = applied.by
        tangents = {x: w for x, j, w in d.tangents if j == i}
        along: dict[int, Unknown] = {x: _itself(_names[w]) for x, w in tangents.items()}
        along[d.arguments[i].number] = Unknown(constant(1), {}, _PLAIN)
        jet = _itself(name)
        x = d.unknowns[applied.unknown]
        if x is d.clock:
            crossing = d.until.change({one.number: d.rates[one.number] for one in base})
            with _built_where(d.where, d.arguments):
                moves = d.until.change(along)
            fact = jet * _replaced(crossing, end, True) + _replaced(moves, end, True)
            after: tuple[Claim, ...] = (ended,)
        else:
            moment = _moment(d, at, i)
            fact = jet - end[tangents[x.number]] - _replaced(d.rates[x.number], end, True) * moment
            after = (ended, moments[i])
        claim = Claim(fact, "==")
        step = JetStep(name, after, (claim,))
        shown = claim.once_shown(Ended(step, 0, frozenset({name.number})))
        if x is d.clock:
            moments[i] = shown
        found.append(shown)
    return found


def _moment(d: Follow, at: tuple[Unknown, ...], i: int) -> Unknown:
    return d._entry(list(d.rates).index(d.clock.number), i, at)


class AtEnd(Help):
    """`at_end(definition, at=[...], first=...)`: what more is so at the end, once it is there."""

    def __init__(self, definition: Follow, at: Sequence[object], first: object):
        """Keep what it cites; it is checked where `show` uses it."""
        self.definition, self.at, self.first = definition, at, first

    def facts(self, caller: CodeType) -> list[Claim]:
        """The claims of `first` at the end, with the numbers put in."""
        d = self.definition
        at = _arguments(d, self.at)
        moment = _alone(_moment_value(d, at))
        assert moment is not None
        if not _valued(moment):
            raise ChemError(
                f"the numbers of {d.name} at these arguments have no value yet: put ends(...) "
                "before at_end(...) in `using`"
            )
        theorem, first = _shown(self.first, "joined", "at_end")
        _ask_about(d, first, "at_end")
        _ask_first(d, first, False)
        args = {one.number: value for one, value in zip(d.arguments, at, strict=True)}
        use_theorem(theorem.name, theorem.evidence, caller, assumed=False)
        given = _given_here(first, args, "at_end")
        end = {one.number: d._entry(k, None, at) for k, one in enumerate(d.unknowns)}
        facts = tuple(_put(claim, {**args, **end}) for claim in first.goal)
        step = AtEndStep(d, at, first, given, facts)
        return [claim.once_shown(Ended(step, n, frozenset())) for n, claim in enumerate(facts)]


def _moment_value(d: Follow, at: tuple[Unknown, ...]) -> Unknown:
    return d._entry(list(d.rates).index(d.clock.number), None, at)


@contextmanager
def meeting(meets: Sequence[object], caller: CodeType | None) -> Iterator[None]:
    """While a motion word asks for a start: what the theorems of `meets` show (ADR 126).

    Each is a theorem that shows a claim about numbers, with no given: its claims are at exact
    arguments, so they say that an example's start meets a claim with a number that a motion
    defines, which no case can work out. `_case_for_example` compares them with each such claim
    with the example's numbers put in, as written. Inside a theorem (`caller`), it is used by it;
    the example of `@theorem` is checked once the theorem has run, and so is a stated theorem's,
    which rests on nothing for it.
    """
    found: list[Claim] = []
    for theorem in _listed(meets, "meets", "theorems"):
        if not isinstance(theorem, Usable):
            raise ChemError("`meets` takes theorems that show claims about numbers, by name")
        shown = [one for one in theorem.shown if isinstance(one, Shown) and one.rule == "numbers"]
        if not shown or any(one.given for one in shown):
            raise ChemError(
                f"theorem '{theorem.name}' in `meets` shows no claim about numbers with nothing "
                "given, at the example's numbers"
            )
        if caller is not None:
            use_theorem(theorem.name, theorem.evidence, caller, assumed=False)
        found += [claim for one in shown for claim in one.always]
    before = _now.meets
    _now.meets = [*before, *found]
    try:
        yield
    finally:
        _now.meets = before


def ends(definition: object, *, at: Sequence[object], first: object, goes: object) -> Ends:
    """In `using` of `show`: the numbers of a motion at `at` have a value, with what is so then.

    `first` is a theorem `joined(..., start=definition.starts(), first=g >= 0)` about the motion,
    with no `throughout`, that says what is so at the moment, one claim of which is that the rate
    of g is above 0. `goes` is a theorem `lasts_for(h, definition.motion, clock=...)` that says
    `g >= 0` when the clock is h. What each is given has to follow here, with `at` put in for the
    arguments, and so does where `goes` starts and that g is below 0 at the start. Then each
    number at `at` has a value, the clock is above 0 and at most h there, and each claim of
    `first` is so of the numbers. Each derivative at `at` named so far is given too.
    """
    if not isinstance(definition, Follow):
        raise ChemError("`ends` takes a motion that defines numbers, made with `follow`")
    return Ends(definition, at, first, goes)


def at_end(definition: object, *, at: Sequence[object], first: object) -> AtEnd:
    """In `using` of `show`, after `ends`: what another `joined` with `first` says at the end.

    It may be about the motion with its derivatives, from `definition.starts(tangents=True)`.
    """
    if not isinstance(definition, Follow):
        raise ChemError("`at_end` takes a motion that defines numbers, made with `follow`")
    return AtEnd(definition, at, first)

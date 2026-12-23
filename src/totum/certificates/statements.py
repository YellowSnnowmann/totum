"""What a statement is once it is read: its atoms, claims, endings, and the statements it rests on.

These are the dataclasses `Statement`, `Ending`, `Says`, and `Emergence`, and `_Cited`, which
notes each earlier statement that a proof reads, so that a theorem knows what it rests on. They
carry data and check nothing themselves.

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

from collections.abc import Iterable, Sequence
from dataclasses import dataclass, field
from fractions import Fraction
from itertools import chain
from typing import Any

from .atoms import Atom
from .core import Claim, Polynomial, _ask


@dataclass
class Says:
    """One thing that an ending says of the motion from its start on. See `Ending`."""

    each: set[int]
    """The unknowns that may be any numbers in it: it is said for each of them."""
    goal: list[Claim]
    """True together at the start or at a later moment, unless the motion ends first."""
    always: list[Claim]
    """True from that moment on, or from the start on if there is no `goal`."""


@dataclass
class Ending:
    """One of the answers that a method may give in "tells", and what it then says.

    It says that there are numbers, one for each unknown in `some`, with which all of `says` is
    true of the motion. The same numbers do for all of it, and they are there before any number in
    `each` is chosen. They may be others for another start.
    """

    name: str
    some: set[int]
    says: list[Says]


@dataclass
class Statement:
    """What was shown: whatever the unknowns are, if what is needed is so, then so is the rest.

    See `Shown` in `prover_motion.py` for what each part means. Here it is read again by itself:

    - "numbers", "cases": if all of `given` is true, so is all of `always`.
    - "lasts", "happens", "hits", "settles", "settles_at", "joined": for each motion obeying
      `rates`, where the unknowns in `fixed` never change and `given` and `throughout` hold at each
      moment. If `start` is true at a moment, there is a later one, or the same, at which all of
      `goal` is true, or the motion ends first. From that moment on, `always` is true. Without a
      `goal`, it is the first moment.
      For "lasts", the motion may also jump at any of its `events`, at a moment at which the `when`
      of that event is true. From there it goes on from what the event makes of the state. With
      `must`, its one event has to happen instead: at the first moment after the start, and after
      each event, at which `must` is not below zero, and at no other moment. `must` is below zero
      at the start. Nothing is said from a moment at which events pile up. With `so_when`, the
      claims of `always` after `start` are said only at the moments at which all of it is true.
      For "settles" and "joined", an unknown in `limits` is not any number. It is the one at which
      its formula settles in this motion: the greatest floor of what never rises from some moment
      on, or the least ceiling of what never falls. That there is such a number rests on no claim
      that is about it, or about one that comes after it in `limits`.
      "settles_at" proves existence for all forward time and two-sided convergence to the
      checked point. Its `goal` is reached on the maximal solution and `always` holds thereafter.
    - "each_n": if there are numbers that meet `each` for each n, with `grows` as large as you like
      and the unknowns in `varies` other for each n, then all of `always` is true. `given` and
      `always` are about no unknown in `varies`. Each claim in `large` is `grows * a + b >= 0`,
      with `a` above 0 by `given`, so it is true for large `grows`.
    - "reaches": the same as "happens", for motions that start in a box and are followed there. And
      the motion does not end first: the moment of `goal` comes. `sure` says that, and "joined" and
      "comes_back" have it too where all that they wait for has it, and a "joined" also follows or
      adds up each unknown that moves in it (`_carried`).
    - "encloses": `start` says exactly where each unknown begins, and `rates` are polynomials. Then
      the motion exists and is the only one from the start, for the whole `time`. At every moment
      from 0 to `time`, all of `always` is true, and at the moment `time`, all of `goal` is. Each
      claim is `>` or `>=`.
    - "emerges": `rates` has a clock, which begins at 0, where the other rates are singular.
      There is one motion that is regular there: each other unknown is its series in the clock
      plus a power of the clock times a number in a box. It goes on until the clock is `until`,
      and at that moment all of `goal` is true. `start` is the place that the series has at the
      clock 0.
    - "handover": two statements in `links`, in order, each about a motion with rates of its own.
      Every motion that obeys the rates of the first from `start` reaches the goal of the first,
      and then obeys the rates of the second from there, as one that begins at that state, and
      reaches `goal`. It has no rates of its own. Each claim of the second's `start` and `given`
      follows from one fact at the moment of the hand-over: a claim of the first's `goal`, or one
      of its `given` or `start` that is about nothing that moves in the first. `sure` is true if
      both are. It does not say that the hand-over is the first moment at which that goal is met.
    - "repeats": `always` is true after any number of steps, if `given` is true, and `throughout`
      is true at each step.
    - "tells": there is one method, made of exact sums, products, divisions, and comparisons. Put in
      any fractions for the unknowns in `fixed` of which `given` is true. Then it stops, and gives
      one of `endings`. What that ending says is true of each motion that obeys `rates` and begins
      as `start` says, which is one state. The method is the same for all those fractions. It is
      in the file, and not in the words. `_check_tells` argues why its proof is enough.
    - "comes_back": all of it is made of plain unknowns, so `rates` are polynomials. Each unknown
      that changes is a clock or comes back. A clock changes at the rate 1 and is in no other rate;
      `start` says that it is 0, and `goal` that it is above 0. One that comes back begins at a
      formula of what is fixed, by a claim with `==` in `start`, and `goal` has that claim too.
      The rest is as for "joined": for each motion that obeys `rates` and begins as `start` says,
      there is a later moment at which all of `goal` is true, or the motion ends first. A turn is
      the time from the start to that moment. If there is such a moment, then from it on, for as
      long as the motion goes on, each unknown that comes back is what it was one turn before. And
      then nothing ends it: one motion from that start goes on for ever, and any other from there
      is a part of it.

    `bounds` has the unknowns that also have to be above their bound.
    """

    rule: str
    atoms: list[Atom]
    given: list[Claim]
    always: list[Claim]
    start: list[Claim]
    throughout: list[Claim]
    goal: list[Claim]
    rates: dict[int, Polynomial]
    fixed: set[int]
    witness: dict[int, Fraction] = field(default_factory=dict)
    """An exact assignment that meets every given claim."""
    bounds: set[int] = field(default_factory=set)
    at_once: bool = False
    """For "joined": that `goal` is true at the first moment, and not only at some later one."""
    steps: dict[int, tuple[Polynomial, Polynomial]] = field(default_factory=dict)
    """For "repeats": what each unknown starts at, and what a step makes it."""
    initial: list[Claim] = field(default_factory=list)
    """For "repeats": the claims proved at the initial state."""
    fresh: set[int] = field(default_factory=set)
    """For "repeats": the unknowns that are other numbers at each step."""
    events: list[tuple[dict[int, Polynomial], list[Claim]]] = field(default_factory=list)
    """For "lasts": what each event makes of the unknowns, and what is true just before it."""
    must: Polynomial | None = None
    """For "lasts": the level of its one event that has to happen (`first` in the file), which is
    below zero at the start. The event happens at the first moment at which the level is not below
    zero, after the start and after each event, and at no other moment. It is not named `first`, as
    that is the comparison of a "joined" with `first` (ADR 109)."""
    so_when: list[Claim] = field(default_factory=list)
    """For "lasts": the claims of `always` after `start` are said only where all of these are."""
    limits: dict[int, Polynomial] = field(default_factory=dict)
    """For "settles" and "joined": what settles at each of these unknowns."""
    each: list[Claim] = field(default_factory=list)
    """For "each_n": what is true for each n."""
    large: list[Claim] = field(default_factory=list)
    """For "each_n": what is true from some n on."""
    varies: set[int] = field(default_factory=set)
    """For "each_n": the unknowns that are other numbers for each n."""
    grows: int | None = None
    """For "each_n": the unknown among them that is as large as you like."""
    root_at: int = -1
    """For "root": the unknown that stands for the root."""
    time: Fraction | None = None
    """For "encloses": how long the motion is followed, from the start."""
    endings: list[Ending] = field(default_factory=list)
    """For "tells": the answers that the method may give."""
    open: str = ""
    """What is still to be shown, for a statement that is stated and not shown. It has no proof,
    and is not checked. What a proof reads of it rests on it: see `check`."""
    weight: Polynomial | None = None
    """For "no_closed_orbit": the formula that the two rates are weighed by."""
    sure: bool = False
    """That the moment of `goal` comes, as the motion does not end before it. "reaches" shows
    that, for the unknowns that it follows. "joined" passes it on from what it waits for, but only
    if it has no `throughout`, as a claim at every moment may stop being true first and the
    motion ends there, and only if each link that it waits for carries each unknown that moves in
    the join (`_carried`): one that no link follows may have no value before the goal, as `w` in
    `w' = w^2` has none at `y = 1` beside a clock that gets to 5. "comes_back" takes `sure` from
    the statement that it builds on, and has no `throughout` that ends it. What is given is about
    nothing that moves, in each of the three. Without `sure`, they say only that the motion gets
    there, or ends first."""
    section: tuple[int, Fraction, Fraction, Fraction] | None = None
    """Axis, level and interval of a checked existential periodic return."""
    point_witness: dict[int, Fraction] = field(default_factory=dict)
    """An exact assignment used by a point witness for `there_is` or `refutes`."""
    witness_terms: dict[int, Polynomial] = field(default_factory=dict)
    """Terms substituted simultaneously for bound unknowns."""
    refuted: int | None = None
    """The earlier statement whose one claim a refutation makes false."""
    given_words: list[str] = field(default_factory=list)
    """The checked givens when a premise uses partial derivatives."""
    partial_words: list[str] = field(default_factory=list)
    """The checked residual, including any partial derivatives marked in the statement."""
    explicit_words: list[str] = field(default_factory=list)
    """The checked statement of a rule whose input is separate from scalar claims."""
    matrix_rank: tuple[list[list[Polynomial]], int] | None = None
    """The verified matrix and rank for a scalar statement with matrix products."""
    indexed: tuple[int, list[int], list[tuple[str, int, Polynomial]]] | None = None
    """The position, family values and verified folds of an indexed induction."""
    emergence: Emergence | None = None
    """For "emerges": the clock, the series, and the boxes of what is left over."""
    handed: list[str] = field(default_factory=list)
    """For "handover": the rates of each stage, in words, as the stage says them."""


@dataclass
class Emergence:
    """For "emerges": what is said of the one motion that is regular at a singular point.

    Each unknown z that moves, but the clock, is `series[z]` plus the clock to the power `order`
    times a number in `box`, as far as the clock goes, up to `until`. `remainders` names, for some
    of them, the unknown that stands for what is left of z over its series at the end.
    """

    clock: int
    until: Fraction
    series: dict[int, Polynomial]
    orders: dict[int, int]
    boxes: dict[int, tuple[Fraction, Fraction]]
    remainders: dict[int, int]


def _pi_twice(tables: Iterable[Sequence[Atom]]) -> bool:
    """Whether an unknown is named pi in a file that has the angle pi. The two print the same."""
    atoms = list(chain.from_iterable(tables))
    named = any(atom.kind in ("unknown", "whole") and atom.name == "pi" for atom in atoms)
    return named and any(atom.kind == "pi" for atom in atoms)


class _Cited(Sequence["Statement"]):
    """The statements before one, which notes each that its proof reads.

    A proof imports a premise by indexing this sequence. A refutation reads the statement it is
    disproving by `statement`, which does not take that claim as a premise.
    """

    def __init__(self, statements: Sequence[Statement]) -> None:
        """Begin with nothing read."""
        self.statements = statements
        self.read: set[int] = set()

    def __len__(self) -> int:
        return len(self.statements)

    def __getitem__(self, number: Any) -> Any:
        _ask(type(number) is int, "a statement is named by its number")
        found = self.statement(number)
        self.read.add(number % len(self.statements))
        return found

    def statement(self, number: int) -> Statement:
        """Read a statement to identify its terms without assuming that they hold."""
        return self.statements[number]

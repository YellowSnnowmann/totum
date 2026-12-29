"""The words that state and check a claim: `theorem`, `Theorem`, `sorry`, `stated`, and `let`.
`same_for_all` and `claimed_everywhere` are in `choices.py`.

`_speaks_of_unknowns` reads a theorem's code to refuse one that talks of unknowns but shows
nothing. `_PROVING` lists the words that prove something about unknowns.
"""

import dis
import sys
from collections.abc import Callable, Iterable
from dataclasses import dataclass
from dataclasses import field as dataclass_field
from inspect import CO_ASYNC_GENERATOR, CO_COROUTINE, CO_GENERATOR
from types import CodeType, FunctionType
from typing import overload

from totum.certificates.names import _LONGEST_NAME, _TOO_LONG
from totum.checking.evidence import (
    Evidence,
    begin_stating,
    body_of,
    declarations_here,
    end_stating,
    gather,
    leave_out,
    shown_here,
    stating,
    use_theorem,
)
from totum.errors import ChemError, TheoremError
from totum.motions.flows import _check_motion_example
from totum.prover import (
    Claim,
    Field,
    Unknown,
    Usable,
    _as_claims,
    _case_for_example,
    _instance_counterexample,
    _mentions,
    _unknown_evidence,
)
from totum.prover.branches import _Made, every_path, reached_by
from totum.prover.core.given import _listed, _no_example_can_meet
from totum.prover.core.unknowns import (
    _let,
)
from totum.prover.motion import Shown
from totum.prover.motions.follows import meeting
from totum.prover.proofs import Proof
from totum.prover.second_run import with_pi_bounds_if_needed


@dataclass(frozen=True)
class Theorem(Usable):
    """A statement that was checked and holds, but for the steps that its evidence says are missing.

    Call it inside another claim to build on it. That claim then rests on all that this one does.
    Nothing then checks that the two speak of the same things. `show(..., using=[theorem])` and
    `joined` do check that.
    """

    name: str
    statement: str
    evidence: Evidence
    shown: tuple[object, ...] = dataclass_field(default=(), compare=False, repr=False)
    """The checked statements made by `show` and the rules for motions."""
    instance_checked: bool = dataclass_field(default=False, compare=False, repr=False)
    """That an exact example checked a goal; this does not stand in for a proof."""

    def __call__(self) -> bool:
        """Use this theorem as a step of another claim."""
        use_theorem(self.name, self.evidence, sys._getframe(1).f_code)
        return True


def let(name: str, formula: object) -> Unknown:
    """Name a formula, so that the printed words of a theorem that says it are short (ADR 124).

    `r = let("r", sqrt(x**2 + y**2))` is the formula itself: every proof, and the checker, read
    it as written out. Only the words use the name. A theorem whose claims, rates or start were
    built with it prints a line `r stands for sqrt(x**2 + y**2)` first, and then `r` wherever that
    root is, and a name of a sum or a product wherever a formula is that sum or product times
    something. A name of one atom, such as a root that a law writes, also names that atom in a
    statement made after it in the theorem's code. A name stands for its formula wherever it is
    printed: a statement about a motion says, above its names, that each stands for its formula at
    each moment. The name is the program's, so a statement without one prints as before.

    A name is one word of ASCII letters, digits and _, that begins with a letter. It is no word of
    the name of an unknown or a field of the statement, no word that the printed lines are made of,
    such as `n` or `so`, and no `d` before the parameter of an integral. It stands for more than a
    number or one unknown. It may not stand for a formula of what a part of the words binds, such as
    the parameter of an integral, a number that an ending says there is, the position of a sum over
    indices, or a number of `same_for_all`: a reader could take the name for a number fixed before.
    A name of the unknowns and arguments of one motion of `follow` alone, made where its rates,
    start or time are built, prints inside that motion's lines, after the line that binds them; one
    of the motion and of what is outside it, or of the argument of `along`, is refused (ADR 136).
    Where a statement is built with two names of one formula, the first is kept. The checker
    refuses each of these with a message, and a rule whose words are made while it is checked
    (`partials`, `handover`, and the rules that write their own words) takes no name.
    """
    return _let(name, formula)


def sorry(why: str = "") -> bool:
    """Stand in for a step of a proof that nobody has found yet, and say what it has to show.

    It counts as true, so that the rest of a proof can be written and checked before it is
    complete. The claim, and each one that uses it, then says that it rests on `sorry`. Write it in
    the claim itself, and not in a helper:

        @theorem
        def no_orbit_lasts():
            return falls_inwards() and sorry("it also has to lose energy")
    """
    caller = sys._getframe(1)
    leave_out(why, caller.f_code, caller.f_lineno)
    return True


# A claim is stated in a plain function: one that stops part way could leave it stated after it.
_STOPS = CO_GENERATOR | CO_COROUTINE | CO_ASYNC_GENERATOR


class stated:  # A word of the language, written in lower case as the others are.
    """Say a claim for every case without showing it, so that other claims can be shown from it.

    `show`, `tells`, and `whether` inside the block state what they say, and look for no proof.
    A stated `whether` poses a question with no side yet; nothing can be built on it. The claim is
    a gap, as with `sorry(why)`, and each claim that builds on it rests on it. Written down with
    `--proofs`, it is a statement that is open: the second checker shows the rest from it, and says
    which open statements each theorem rests on. So a plan can be checked to give its goal from its
    pieces, before any piece is shown:

        @theorem
        def for_a_fast_one():
            with stated("a fast one goes past every mark"):
                with given(w > 0):
                    return tells(slide, [x == a], [gets_away])

    A method that is stated has no `method`: it says only that there is one.
    """

    def __init__(self, why: str) -> None:
        """Remember what is still to be shown."""
        self.why = why

    def __enter__(self) -> None:
        """Begin: what the claim says from here is stated, and it rests on that."""
        caller = sys._getframe(1)
        if caller.f_code.co_flags & _STOPS:
            raise ChemError("`stated` cannot be used in a generator or a coroutine")
        if stating():
            raise ChemError("a claim is stated once: write one `stated` around what it says")
        leave_out(self.why, caller.f_code, caller.f_lineno)
        begin_stating(self.why)

    def __exit__(self, *_: object) -> None:
        """End: what is said after it is shown again."""
        end_stating()


@overload
def theorem(
    claim: Callable[[], bool],
    *,
    example: Iterable[object] = (),
    example_time: object = None,
    meets: Iterable[object] = (),
) -> Theorem: ...


@overload
def theorem(
    claim: None = None,
    *,
    example: Iterable[object] = (),
    example_time: object = None,
    meets: Iterable[object] = (),
) -> Callable[[Callable[[], bool]], Theorem]: ...


def theorem(
    claim: Callable[[], bool] | None = None,
    *,
    example: Iterable[object] = (),
    example_time: object = None,
    meets: Iterable[object] = (),
) -> Theorem | Callable[[Callable[[], bool]], Theorem]:
    """Check a claim, raising `TheoremError` unless it returns `True`.

    Use it as a decorator. A claim about unknowns may name an exact instance to check too. That
    catches a false goal, but does not show it for every possible value:

        @theorem
        def water_is_neutral():
            return charge(H * 2 + O) == 0

        @theorem(example=[x == 2])
        def two_is_above_one():
            with stated("x is above 1"):
                return show(x > 1)

    For `happens` or `settles`, `example_time` gives the duration of a verified run from
    the exact start. `happens` checks its goal at the end. `settles` checks the direction
    of change and the floor or ceiling over the run.

    A claim with a number that a motion defines cannot be worked out at an example (ADR 126):
    `meets` holds shown theorems about numbers that say it there, with the example's numbers put
    in, as for `lasts`. A stated claim needs no example where no `meets` can serve: of a number
    of a definition that holds a field or another definition's number, or beside a derivative of
    a field (ADR 152).

    An example may name a field's value or jet that the claim speaks of, as
    `partial(V(a), a) == 0` (ADR 152).
    """
    examples = _as_claims(example, "example", partials=True)
    # Listed once: what gives them one at a time would be gone after the first statement.
    meeting_theorems = _listed(meets, "meets", "theorems")
    if example_time is not None and not examples:
        raise ChemError("`example_time` needs an exact start in `example`")

    def check(function: Callable[[], bool]) -> Theorem:
        name, body = getattr(function, "__name__", repr(function)), body_of(function)
        if len(name) > _LONGEST_NAME:
            raise ChemError(_TOO_LONG)
        if body is None:
            raise ChemError(
                f"a theorem is a plain function, so take the other decorator away from '{name}'"
            )
        return with_pi_bounds_if_needed(
            lambda made: check_once(function, name, body, made), body, reached_by(function)
        )

    def check_once(function: Callable[[], bool], name: str, body: CodeType, made: _Made) -> Theorem:
        def wrong(result: object) -> str | None:
            if not isinstance(result, bool):
                return f"theorem '{name}' must return True or False, not {result!r}"
            return None if result else f"theorem '{name}' is false"

        with gather(f"theorem '{name}'", body) as evidence:
            every_path(
                f"theorem '{name}'", body, evidence, function, wrong, reached_by(function), made
            )
            shown = shown_here()
            declarations = declarations_here()
        evidence.unknowns = _unknown_evidence(
            function, shown, declarations, frozenset(evidence.fixed_unknowns)
        )
        checked = False
        ran_motion = False
        # Numbers the same for all are checked at an example as what is said of them: the
        # example gives the numbers values too. With several claims, each is (ADR 140).
        insides = [
            inside
            for said in shown
            for inside in (
                [part.inner for part in said.under_one_choice]
                if isinstance(said, Shown) and said.under_one_choice
                else [said.inner if isinstance(said, Shown) and said.inner else said]
            )
        ]
        # Each statement inside, by what it is inside of, is stated, or shown: under premises an
        # example of a stated one is not asked to meet a goal that no case works out (ADR 153).
        stated_ones = {
            id(inside)
            for said in shown
            if isinstance(said, Shown) and said.open
            for inside in (
                [part.inner for part in said.under_one_choice]
                if said.under_one_choice
                else [said.inner if said.inner else said]
            )
        }
        if examples:
            for statement in insides:
                if isinstance(statement, Shown) and statement.rule in {"happens", "settles"}:
                    premises = (*statement.given, *statement.example_start, *statement.throughout)
                    case = _case_for_example(examples, premises)
                    if case is None:
                        continue
                    if example_time is None:
                        raise ChemError(
                            f"theorem '{name}' needs `example_time` for a {statement.rule} example"
                        )
                    try:
                        _check_motion_example(statement, case, example_time)
                    except ChemError as error:
                        raise ChemError(f"theorem '{name}' motion example: {error}") from error
                    ran_motion = checked = True
                    continue
                if (
                    isinstance(statement, Shown)
                    and statement.rule == "whether"
                    and (statement.side != "yes" or statement.asked is not None)
                ):
                    # A question answered no, or still open, says nothing of each case: only that
                    # one case fails, or nothing yet. So an example has no goal to check there.
                    # Nor has a question about a motion, which no exact instance follows in time.
                    continue
                givens = getattr(statement, "given", ())
                goals = (*getattr(statement, "always", ()), *getattr(statement, "goal", ()))
                motion = getattr(statement, "rates", None) is not None
                if motion:
                    if getattr(statement, "rule", "") not in {"encloses", "reaches"} or not getattr(
                        statement, "path", None
                    ):
                        raise ChemError(
                            f"theorem '{name}' has a motion goal that no exact-instance "
                            "checker can follow through time"
                        )
                    # These rules already checked a bounded path and its goal independently.
                    # Require the example to meet the exact start (`encloses`) or the starting
                    # box (`reaches`) of that verified path.
                    givens = (*givens, *getattr(statement, "start", ()))
                    goals = ()
                elif not goals:
                    continue
                if isinstance(statement, Shown) and statement.witness_terms:
                    givens = tuple(
                        one
                        for one in statement.given
                        if not _mentions(one.of, statement.witness_terms)
                    )
                    goals = tuple(one.claim for one in statement.proofs if isinstance(one, Proof))
                elif isinstance(statement, Shown) and statement.rule == "refutes":
                    goals = tuple(goal.opposite() for goal in statement.always)
                with meeting(meeting_theorems, None):
                    # Under premises at every point, a jet is worked out from the examples of
                    # its fields (ADR 150), and one that an example names is held to them (ADR 152).
                    everywhere = getattr(statement, "everywhere", ())
                    matches, failure = _instance_counterexample(
                        examples, givens, goals, everywhere, stated=id(statement) in stated_ones
                    )
                if not matches:
                    continue
                checked = True
                if failure is not None:
                    raise TheoremError(f"theorem '{name}' fails at its example: {failure}")
            if not checked:
                raise ChemError(
                    f"theorem example {examples!r} does not meet any path's givens in '{name}'"
                )
        if example_time is not None and not ran_motion:
            raise ChemError("`example_time` is for an example of `happens` or `settles`")
        if not shown and _speaks_of_unknowns(function):
            raise ChemError(
                f"theorem '{name}' speaks of unknowns, or of a word that proves, "
                "but shows nothing: no "
                "claim about unknowns was shown on any way through it. Show one, as in "
                "`return show(x != y)`, or say it with numbers"
            )
        if examples and not checked and _speaks_of_unknowns(function):
            raise ChemError(f"theorem '{name}' gives an example but shows no goal to check there")
        # A method that tells how a motion ends is about every start at once, and so is how each
        # motion goes for the rest of its life (`goes`). No exact-instance checker follows one
        # through time, so a theorem that shows nothing else cannot be given a checked instance:
        # it stays a gap, which the plan lists, as `stated` says.
        # A question that is stated has no side yet, so no example can check it either. Nor can
        # one check a stated claim about numbers that speaks of a number that a motion defines
        # where no theorem of `meets` can serve: of a definition that holds a field or another
        # definition's number, whose `ends` the second checker refuses (ADR 145, 146), or beside a
        # derivative of a field, which the prover puts no numbers into; nor of a derivative of
        # order 2 or more of any such number, also in a bound, which no step gives a value (ADR
        # 153). So it needs none, unless it takes premises at every point; an example that is
        # given is checked all the same (ADR 152).
        only_methods = bool(shown) and all(
            isinstance(one, Shown)
            and (
                all(
                    (inside.inner or inside).rule in ("tells", "goes")
                    or (
                        bool(one.open)
                        and (inside.inner or inside).rule == "numbers"
                        and not (inside.inner or inside).everywhere
                        and _no_example_can_meet((inside.inner or inside).always)
                    )
                    for inside in (one.under_one_choice or (one,))
                )
                or (one.rule == "whether" and (one.open or one.asked is not None))
            )
            for one in shown
        )
        if evidence.sorry and _speaks_of_unknowns(function) and not checked and not only_methods:
            raise ChemError(
                f"unproved theorem '{name}' speaks of unknowns but has no checked instance; "
                "give one with `@theorem(example=[x == 2, ...])`"
            )
        return Theorem(name, (function.__doc__ or "").strip(), evidence, shown, checked)

    return check if claim is None else check(claim)


_PROVING = (
    "show",
    "same_for_all",
    "partial",
    "first_order",
    "measured_unknown",
    "there_is",
    "refutes",
    "whether",
    "lasts",
    "lasts_for",
    "happens",
    "hits",
    "returns",
    "settles",
    "settles_at",
    "reaches",
    "encloses",
    "emerges",
    "eventually",
    "joined",
    "repeats",
    "comes_back",
    "handed_over",
    "periodic_orbit",
    "hopf_at",
    "tells",
    "goes",
    "gronwall",
    "lift_angle",
    "no_closed_orbit",
    "for_each_n",
    "increases",
    "root_between",
    "mean_value",
    "taylor_bound",
    "optimum",
    "infeasible",
    "show_gene_reaction",
    "geometric_sum",
    "counted_geometric_sum",
    "power_series_tail",
    "indexed",
    "sum_prefix",
    "product_prefix",
)
"""The words that prove something about unknowns. A theorem that names one has meant to."""
_LOADS = frozenset({"LOAD_GLOBAL", "LOAD_NAME", "LOAD_DEREF", "LOAD_FROM_DICT_OR_GLOBALS"})


def _speaks_of_unknowns(claim: Callable[[], bool]) -> bool:
    """Whether a theorem speaks of unknowns: whether its code, or code that it calls, reads a name
    that holds an unknown or a claim about them, or one of the words that prove.

    This reads the code, and does not run it. So `x is not y` speaks of `x` and `y`, though it
    makes no claim, and `all(show(q > 5) for q in [])` speaks of `show`, though it never calls it.
    A function of the program that the theorem calls is read too, as far as three calls down. Its
    own local names are not looked up, so a local function called `joined` is not the word.
    """
    import totum

    words = {id(getattr(totum, word)) for word in _PROVING}

    def holds(value: object, depth: int = 0) -> bool:
        if isinstance(value, Unknown | Claim | Field) or id(value) in words:
            return True
        if depth < 2 and isinstance(value, list | tuple | set | frozenset):
            return any(holds(one, depth + 1) for one in value)
        if depth < 2 and isinstance(value, dict):
            return any(holds(one, depth + 1) for one in value.values())
        return False

    seen: set[int] = set()

    def reads(function: FunctionType, depth: int) -> bool:
        if id(function.__code__) in seen:
            return False
        seen.add(id(function.__code__))
        cells: dict[str, object] = {}
        for text, cell in zip(
            function.__code__.co_freevars, function.__closure__ or (), strict=True
        ):
            try:
                cells[text] = cell.cell_contents
            except ValueError:  # Not yet set.
                continue
        names = function.__globals__
        builtins = names.get("__builtins__", {})
        codes, read = [function.__code__], set[tuple[bool, str]]()
        while codes:
            code = codes.pop()
            for one in dis.get_instructions(code):
                if one.opname in _LOADS:
                    read.add((one.opname == "LOAD_DEREF", one.argval))
            codes += [one for one in code.co_consts if isinstance(one, CodeType)]
        for inner, text in read:
            # A name read from an enclosing function is the function's own if it was given in a
            # closure, and else a local of the function itself, of which nothing is known here.
            if inner:
                value = cells.get(text)
            elif text in names:
                value = names[text]
            else:
                value = builtins.get(text) if isinstance(builtins, dict) else None
            if holds(value):
                return True
            if (
                isinstance(value, FunctionType)
                and not value.__module__.startswith("totum")
                and depth < 3
                and reads(value, depth + 1)
            ):
                return True
        return False

    return isinstance(claim, FunctionType) and reads(claim, 0)

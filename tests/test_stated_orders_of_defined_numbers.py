"""Stated bounds and jets of order 2 or more of numbers a motion defines, by the prover (ADR 153).

`quarter` follows a mass on a spring of stiffness k1, let go at rest from a1, until it first
passes the middle: `quarter.end(s)(a, b)` is the time of a quarter swing, pi / (2 sqrt(b)).
`fall` follows a ball dropped from h1 until it reaches the ground, and `turns` gathers the angle
of a wheel that spins at w for as long as a ball dropped from h falls: a definition that holds
another's numbers. `push` follows a spring pushed by an extra force G, a field: a definition that
holds a field. Each is of order 3, so the second checker takes a bound of its numbers through
order 3 and a jet of them through order 3 (ADR 149, 151).

No step gives a derivative of order 2 or more a value, so no theorem of `meets` can show one at
an example, and a stated claim of one needs no checked instance, as ADR 152 says of a number
that no `meets` can serve. The prover used to take every bound apart into its partials to look
for such numbers, and its chain rule stops at order 1; it now reads the template, as the second
checker does. Each file it writes is read by the second checker, in memory and by
`python -m totum.certificates`, and each change of it that would say more than is so is refused,
with the checker's words.
"""

import copy
import json
import subprocess
import sys
from pathlib import Path
from typing import Any

import pytest
from test_jets_of_defined_numbers import (
    Data,
    named,
    problem,
    ran,
    resting_words,
    statement_of,
    written,
)
from test_least_over_a_window import BALL, BALL_OF_ORDER_TWO

from totum import certificates
from totum.certificates import bounded_partials
from totum.prover.core.bounds import _partials_no_step_gives
from totum.prover.core.given import _beyond_meets

pytestmark = pytest.mark.xdist_group("stated_orders_of_defined_numbers")

QUARTER = """
x, u, k, s = unknown("x"), unknown("u"), unknown("k"), unknown("s")
a1, k1 = unknown("a1"), unknown("k1")
dx, du, dk, ex, eu, ek = (unknown(n) for n in ("dx", "du", "dk", "ex", "eu", "ek"))
quarter = follow(
    "quarter", [(x, u), (u, -k * x), (k, 0), (s, 1)], of=[a1, k1],
    start=[(x, a1), (u, 0), (k, k1), (s, 0)], clock=s, until=-x >= 0, order={order},
    along=[(k1, [(x, dx), (u, du), (k, dk)]){a_along}],
)
a, b, C = unknown("a"), unknown("b"), unknown("C")
"""

A_ALONG = ", (a1, [(x, ex), (u, eu), (k, ek)])"

TURNS = """
y, v, t, h1 = unknown("y"), unknown("v"), unknown("t"), unknown("h1")
dy, dv = unknown("dy"), unknown("dv")
fall = follow(
    "fall", [(y, v), (v, -1), (t, 1)], of=[h1], start=[(y, h1), (v, 0), (t, 0)], clock=t,
    until=-y >= 0, order=3, along=[(h1, [(y, dy), (v, dv)])],
)
h, w, th, c, h2, w2 = (unknown(n) for n in ("h", "w", "th", "c", "h2", "w2"))
eh, ew, eth = unknown("eh"), unknown("ew"), unknown("eth")
turns = follow(
    "turns", [(h, 0), (w, 0), (th, w * fall.end(t)(h)), (c, 1)], of=[h2, w2],
    start=[(h, h2), (w, w2), (th, 0), (c, 0)], clock=c, at_time=1, order=3,
    along=[(h2, [(h, eh), (w, ew), (th, eth)])],
)
a, b, C = unknown("a"), unknown("b"), unknown("C")
"""

PUSH = """
x, u, c, x1, qq = unknown("x"), unknown("u"), unknown("c"), unknown("x1"), unknown("qq")
dx, du = unknown("dx"), unknown("du")
G = field("G", "1", of=[qq], order=6)
push = follow(
    "push", [(x, u), (u, -x + G(x)), (c, 1)], of=[x1], start=[(x, x1), (u, 0), (c, 0)], clock=c,
    at_time=1, order=3, along=[(x1, [(x, dx), (u, du)])],
)
a, b, C = unknown("a"), unknown("b"), unknown("C")
"""

LEMMA = """

@theorem
def a_lemma():
    with given(C > 0):
        return show(C**2 > 0)
"""

STATED = """

@theorem{example}
def bounded():
    with given(b > 0):
        with stated("{words}"):
            return show(partials_at_most({number}, of=[{of}], orders=(0, {most}), bound=C))
"""


def quarter(order: int = 3, *, a_along: bool = False) -> str:
    return QUARTER.format(order=order, a_along=A_ALONG if a_along else "")


def stated_bound(
    program: str, number: str, most: int, *, of: str = "b", example: str = "", words: str = ""
) -> str:
    said = words or "it and its slopes are at most C"
    return (
        program
        + STATED.format(example=example, words=said, number=number, of=of, most=most)
        + LEMMA
    )


KINDS = {
    "plain": (quarter(), "quarter.end(s)(a, b)", "b", "quarter.s(a, b)", "b"),
    "nested": (TURNS, "turns.end(th)(b, a)", "b", "turns.th(b, a)", "b"),
    "field": (PUSH, "push.end(x)(b)", "b", "push.x(b)", "b"),
}


def bounded_line(number: str, of: str, most: int) -> str:
    return (
        f"so: {number} and each of its partial derivatives in {of} through order {most} has a "
        "value, not above C and not below -C"
    )


@pytest.mark.parametrize("most", [2, 3])
@pytest.mark.parametrize("kind", list(KINDS))
def test_a_stated_bound_of_order_two_or_three_is_written(kind: str, most: int) -> None:
    """Of a plain number, a nested one and a field-holding one, the prover writes the stated bound
    with no example, and the second checker reads it as open, with its words."""
    program, number, of, said, axis = KINDS[kind]
    data = written(stated_bound(program, number, most, of=of))
    assert resting_words(data, "bounded")[-1] == bounded_line(said, axis, most)


def test_the_written_file_is_read_by_the_command_of_the_second_checker(tmp_path: Path) -> None:
    """End to end: the prover's file of the spring's quarter swing, checked by
    `python -m totum.certificates` on its own."""
    data = written(stated_bound(quarter(), "quarter.end(s)(a, b)", 2))
    path = tmp_path / "quarter.json"
    path.write_text(json.dumps(data))
    run = subprocess.run(
        [sys.executable, "-m", "totum.certificates", str(path)],
        capture_output=True,
        text=True,
        check=False,
    )
    assert run.returncode == 0, run.stdout + run.stderr
    assert "ok (" in run.stdout
    assert "  " + bounded_line("quarter.s(a, b)", "b", 2) in run.stdout.splitlines()


def test_a_stated_jet_of_order_two_of_a_plain_number_needs_no_instance() -> None:
    """How the quarter swing bends with the stiffness: no theorem of `meets` can show it at an
    example, so none is asked; the second checker reads the jet's line and the claim."""
    program = (
        quarter()
        + """

@theorem
def it_bends():
    with given(b > 0):
        with stated("the quarter swing bends with the stiffness"):
            return show(C**2 - quarter.end(s, by=[k1, k1])(a, b) ** 2 >= 0)
"""
        + LEMMA
    )
    lines = resting_words(written(program), "it_bends")
    assert any(
        line.startswith("[jet k1=2] after a number of quarter is its derivative") for line in lines
    )
    assert lines[-1] == "so: C**2 - quarter.s(a, b) [jet k1=2]**2 >= 0"


def test_an_example_of_such_a_bound_is_refused_as_meets_shows_none() -> None:
    """An example that is given is checked all the same (ADR 152), and no theorem of `meets` can
    show a partial of order 2 of the quarter swing there."""
    program = stated_bound(
        quarter(), "quarter.end(s)(a, b)", 2, example="(example=[a == 1, b == 1, C == 1])"
    )
    assert problem(program) == (
        "theorem 'bounded' fails at its example: the example a = 1, b = 1, C = 1, as no theorem "
        "of `meets` shows it there"
    )


PREMISE = """
qq, eps = unknown("qq"), unknown("eps")
G = field("G", "1", of=[qq], order=2)


@theorem{example}
def bounded():
    with given(b > 0, eps > 0):
        with everywhere([G(qq) ** 2 <= eps**2], at=[qq], example=[(G, 0)]):
            with stated("the quarter swing and its slopes are at most C"):
                return show(
                    partials_at_most(quarter.end(s)(a, b) + G(b), of=[b], orders=(0, 2), bound=C)
                )
"""


def test_under_a_premise_the_instance_is_still_asked() -> None:
    """ADR 150 keeps the instance under a premise at every point: with no example there is none."""
    assert problem(quarter() + PREMISE.format(example="") + LEMMA) == (
        "unproved theorem 'bounded' speaks of unknowns but has no checked instance; give one with "
        "`@theorem(example=[x == 2, ...])`"
    )


def test_under_a_premise_an_example_meets_what_is_given_and_the_bound_is_not_worked_out() -> None:
    """Part 2 of ADR 153: the example meets what is given, exactly, and the bound of order 2 of the
    quarter swing, which no theorem of `meets` can show there, is not worked out."""
    program = quarter() + PREMISE.format(example="(example=[a == 1, b == 1, C == 1, eps == 1])")
    lines = resting_words(written(program + LEMMA), "bounded")
    assert "at every point qq: eps**2 - G(qq)**2 >= 0" in lines
    assert lines[-1].startswith("so: quarter.s(a, b) + G(b) and each of its partial derivatives")


def test_a_bound_of_order_one_of_a_plain_number_still_asks_its_instance() -> None:
    """Of order 1 a theorem of `meets` can be shown, with `ends` and `jet`: so it is asked."""
    assert problem(stated_bound(quarter(), "quarter.end(s)(a, b)", 1)) == (
        "unproved theorem 'bounded' speaks of unknowns but has no checked instance; give one with "
        "`@theorem(example=[x == 2, ...])`"
    )


@pytest.mark.parametrize(
    ("program", "number", "most"),
    [
        (BALL, 'low.bound("m")(u, t)', 2),
        (BALL_OF_ORDER_TWO, 'low.bound("m")(u, t)', 2),
        (BALL_OF_ORDER_TWO, 'low.bound("m")(u, t) + low.end(z)(u, t)', 2),
        (BALL, 'low.bound("m")(u, t)', 0),
        (BALL, 'low.end(z)(u, 2) + low.bound("m")(1, t)', 0),
    ],
    ids=["order-one", "order-two", "beside-a-number", "of-order-zero", "with-no-slot-of-of"],
)
def test_a_bound_of_a_least_over_a_window_is_refused_up_front(
    program: str, number: str, most: int
) -> None:
    """A template that holds a least is refused in the words of the checker (ADR 148), at every
    order, 0 too, and whether or not the least moves with an unknown of `of`, as
    `bounded_partials._ask_template` asks it of every atom: a least is not counted among the
    numbers no step gives a value, nor is a template that holds one beside such a number."""
    program += f"""
C = unknown("C")


@theorem
def its_least_has_small_slopes():
    with stated("the least has small slopes"):
        return show(partials_at_most({number}, of=[u], orders=(0, {most}), bound=C))
"""
    assert problem(program) == bounded_partials._NO_EXTREME


# --- The prover asks a template what the checker asks, in its words (ADR 153, 2(d)). ---

WHOLE = quarter() + 'n = unknown("n", whole=True)\n'
ITS_SLOTS = bounded_partials._ITS_SLOTS
NOT_ITS_KIND = bounded_partials._NOT_ITS_KIND


@pytest.mark.parametrize(
    ("program", "number", "most", "words"),
    [
        (quarter(2), "quarter.end(s)(a, b)", 3, bounded_partials._base_past(3, "quarter")),
        (quarter(1), "quarter.end(s)(a, b)", 2, bounded_partials._ONE_ORDER),
        (quarter(1), "quarter.end(s, by=k1)(a, b)", 0, bounded_partials._ONE_ORDER),
        (quarter(), "quarter.end(s, by=k1)(a, b)", 1, bounded_partials._ITSELF),
        (quarter(), "quarter.end(dx)(a, b)", 2, bounded_partials._OF_THE_MOTION),
        (WHOLE, "quarter.end(s)(a, b) + n * b", 2, ITS_SLOTS),
        (quarter(), "quarter.end(s)(a, b) + sin(whole_turn(1) * b)", 2, NOT_ITS_KIND),
        (quarter(), "quarter.end(s)(a, b) + least(b, a)", 2, NOT_ITS_KIND),
        (TURNS + 'n = unknown("n", whole=True)\n', "turns.end(th)(b, a) + n * b", 1, ITS_SLOTS),
    ],
    ids=[
        *("past-the-order", "of-order-one", "a-derivative-of-order-one", "a-derivative"),
        *("tangent", "a-whole-number", "a-whole-turn", "a-least", "a-whole-number-of-order-one"),
    ],
)
def test_the_prover_refuses_what_the_checker_refuses(
    program: str, number: str, most: int, words: str
) -> None:
    assert problem(stated_bound(program, number, most)) == words


def test_a_tangents_number_of_a_plain_definition_is_written_at_order_one() -> None:
    """quarter.dx is how the place changes with the stiffness at the same moment after the start;
    its slope in b is a derivative of a tangent's number, which no step gives a value."""
    data = written(stated_bound(quarter(), "quarter.end(dx)(a, b)", 1))
    assert resting_words(data, "bounded")[-1] == bounded_line("quarter.dx(a, b)", "b", 1)


# --- What the second checker says of the prover's file changed by hand. ---


def quarter_file(most: int = 2) -> tuple[Data, Data, Data]:
    """The prover's file of the stated bound of the quarter swing, its statement, and its bound."""
    data = written(stated_bound(quarter(), "quarter.end(s)(a, b)", most))
    statement = statement_of(data, "bounded")
    [bound] = [one["partials"] for one in statement["atoms"] if "partials" in one]
    return data, statement, bound


def refusal(data: Data) -> str:
    problems = certificates.check(data).problems
    assert problems, "it was accepted"
    return problems[0].split(": ", 1)[1]


def number_atom(statement: Data) -> Data:
    [found] = [one for one in statement["atoms"] if "follow" in one]
    assert isinstance(found, dict)
    return found


def test_the_checker_refuses_the_file_past_the_order() -> None:
    data, _, bound = quarter_file()
    bound["orders"] = [0, 3]
    assert resting_words(data, "bounded")[-1].startswith("so: quarter.s(a, b) and each")
    bound["orders"] = [0, 4]
    assert refusal(data) == bounded_partials._base_past(4, "quarter")


def test_the_checker_refuses_the_file_of_a_motion_of_order_one() -> None:
    data, statement, _ = quarter_file()
    del statement["follows"][0]["order"]
    assert refusal(data) == bounded_partials._ONE_ORDER


def test_the_checker_refuses_the_file_of_a_derivative() -> None:
    data, statement, _ = quarter_file()
    number_atom(statement)["follow"][3] = 1
    assert refusal(data) == bounded_partials._ITSELF


def test_the_checker_refuses_the_file_of_a_tangents_number_of_order_two() -> None:
    data, statement, _ = quarter_file()
    number_atom(statement)["follow"][1] = statement["follows"][0]["unknowns"].index(
        named(statement, "dx")
    )
    assert refusal(data) == bounded_partials._OF_THE_MOTION


def test_the_checker_refuses_a_proof_of_the_stated_bound() -> None:
    """The open claim, closed by `all_partials`: with no atom of a partial, it is refused. With the
    number and its first derivative written at the slots and at the members, and both bounds of
    each taken for true in the proof, the partial of order 2 needs the change of the first
    derivative, which has no step (ADR 149)."""
    data, _, _ = quarter_file()
    forged = copy.deepcopy(data)
    told = statement_of(forged, "bounded")
    told.pop("open")
    atoms = told["atoms"]
    bound = next(n for n, one in enumerate(atoms) if "partials" in one)
    c = named(told, "C")
    told["proofs"] = [[["all_partials", bound, [["1", [[c, 1]]]]]]]
    assert (
        refusal(forged) == "a partial derivative of a bound needs an atom at its members: write it"
    )
    number = number_atom(told)["follow"]
    members = [[["1", [[named(told, "a"), 1]]]], [["1", [[named(told, "b"), 1]]]]]
    atoms += [
        {"follow": [number[0], number[1], number[2], 1]},
        {"follow": [number[0], number[1], members, None]},
        {"follow": [number[0], number[1], members, 1]},
    ]
    taken = [
        ["given", ">=", [["1", [[c, 1]]], [sign, [[n, 1]]]], True]
        for n in (len(atoms) - 2, len(atoms) - 1)
        for sign in ("-1", "1")
    ]
    told["proofs"] = [[*taken, ["all_partials", bound, [["1", [[c, 1]]]]]]]
    assert refusal(forged) == (
        "the change of a derivative of a number that a motion defines is a derivative of one order "
        "more, which no step gives a value yet, so far"
    )


# --- In memory: which claims no theorem of `meets` can serve. ---


def claims_of(program: str, *formulas: str) -> list[Any]:
    names: dict[str, Any] = {}
    exec("from totum import *\n" + program, names)
    return [eval(one, names) for one in formulas]


def test_which_bounds_hold_a_partial_that_no_step_gives() -> None:
    """Per atom of the template as written: through a root of a slot too; not an argument with no
    slot of `of`; a tangent's number from order 1, a number itself from order 2."""
    program = quarter()
    found = claims_of(
        program,
        "partials_at_most(quarter.end(s)(a, sqrt(b**2 + 1)), of=[b], orders=(0, 2), bound=C)",
        "partials_at_most(quarter.end(s)(a, 2) * b, of=[b], orders=(0, 3), bound=C)",
        "partials_at_most(quarter.end(s)(a, b), of=[b], orders=(0, 1), bound=C)",
        "partials_at_most(quarter.end(dx)(a, b), of=[b], orders=(0, 1), bound=C)",
        "partials_at_most(quarter.end(dx)(a, b), of=[b], orders=(0, 0), bound=C)",
        "partials_at_most(quarter.end(s)(a, b), of=[a], orders=(1, 2), bound=C)",
        "C**2 - quarter.end(s, by=[k1, a1])(a, b) ** 2 >= 0",
        "C**2 - quarter.end(s, by=k1)(a, b) ** 2 >= 0",
    )
    assert [_beyond_meets(one) for one in found] == [
        True,
        False,
        False,
        True,
        False,
        True,
        True,
        False,
    ]
    assert [_partials_no_step_gives(one) for one in found[:6]] == [
        True,
        False,
        False,
        True,
        False,
        True,
    ]


def test_a_plain_order_two_jet_states_only_as_written() -> None:
    """A jet that cancels as written is not among the names, so the claim asks its instance."""
    result = ran(
        quarter()
        + """

@theorem
def it_cancels():
    with given(b > 0):
        with stated("nothing bends"):
            bend = quarter.end(s, by=[k1, k1])(a, b)
            return show(C**2 + bend - bend >= 0)
"""
        + LEMMA
    )
    assert [one.message for one in result.problems] == [
        "unproved theorem 'it_cancels' speaks of unknowns but has no checked instance; give one "
        "with `@theorem(example=[x == 2, ...])`"
    ]


# --- A definition's own unknowns and arguments are in no other part of the statement. ---

ELSEWHERE = (
    "an unknown or an argument of a motion that defines numbers is in another part of the statement"
)

OWN_NAMES = """

@theorem
def own_names():
    with given({given}):
        with stated("it is at most C"):
            return show({claim})
"""


@pytest.mark.parametrize(
    ("program", "given", "claim"),
    [
        (
            quarter(),
            "k1 > 0",
            "partials_at_most(quarter.end(s)(a, k1), of=[k1], orders=(0, 2), bound=C)",
        ),
        (
            quarter(),
            "b > 0",
            "partials_at_most(quarter.end(s)(a1, b), of=[b], orders=(0, 2), bound=C)",
        ),
        (PUSH, "x1 > 0", "partials_at_most(push.end(x)(x1), of=[x1], orders=(0, 3), bound=C)"),
        (TURNS, "b > 0, h1 > 0", "C - turns.end(th, by=[h2, h2])(b, a) >= 0"),
        (
            TURNS,
            "b > 0",
            "partials_at_most(turns.end(th)(b, a) + h1, of=[b], orders=(0, 2), bound=C)",
        ),
    ],
    ids=["plain-given", "plain-member", "field", "inner-given", "inner-in-a-bound"],
)
def test_the_prover_refuses_a_definitions_own_name_elsewhere(
    program: str, given: str, claim: str
) -> None:
    """As the second checker asks of every statement (`follows._check_definitions`, rule 5):
    also of a number inside a bound, and of the unknowns of a definition that another's rates hold,
    in the checker's words, before any file is written."""
    assert problem(program + OWN_NAMES.format(given=given, claim=claim) + LEMMA) == ELSEWHERE


@pytest.mark.parametrize(
    "claim",
    [
        "partials_at_most(G(b), of=[b], orders=(0, 2), bound=C)",
        "partials_at_most(quarter.end(s)(a, b) + G(b), of=[b], orders=(0, 2), bound=C)",
    ],
    ids=["alone", "beside-a-number-no-step-gives"],
)
def test_the_prover_asks_a_fields_order_of_a_bound_up_front(claim: str) -> None:
    """A field of order 1 bounded through order 2, in the checker's words
    (`bounded_partials._ask_template`): also where the bound is not taken apart, as it holds a
    number whose partials no step gives (ADR 153)."""
    program = (
        quarter()
        + 'q = unknown("q")\nG = field("G", "1", of=[q], order=1)\n'
        + OWN_NAMES.format(given="b > 0", claim=claim).replace("def own_names", "def fielded")
        + LEMMA
    )
    assert problem(program) == (
        "a bound on partial derivatives of order 2 of field G needs it of order 2: declare it so"
    )


# --- Part 2 of ADR 153: under premises at every point, the example meets what is given, and only
# the goals that no theorem of `meets` can serve are not worked out there. ---

PUSHED = """
eps = unknown("eps")
SMALL = everywhere(
    [partials_at_most(G(qq), of=[qq], orders=(0, 5), bound=eps)], at=[qq], example=[(G, 0)]
)


@theorem{example}
def pushed():
    with given({given}):
        with SMALL:
            with stated("the pushed spring and its slopes in the start are at most C"):
                return show({claim})
"""

PUSHED_BOUND = "partials_at_most(push.end(x)(b), of=[b], orders=(0, 3), bound=C)"
AN_EXAMPLE = "(example=[b == 1, C == 1, eps == 1])"


def pushed(
    example: str = AN_EXAMPLE, given: str = "b > 0, eps > 0", claim: str = PUSHED_BOUND
) -> str:
    return PUSH + PUSHED.format(example=example, given=given, claim=claim) + LEMMA


def test_a_bound_of_a_field_holding_number_under_a_premise_states() -> None:
    """A spring pushed by a small force G: its place after a second, and its slopes in the start
    through order 3, under the premise that G and its slopes through order 5 are at most eps."""
    lines = resting_words(written(pushed()), "pushed")
    assert "field G of (qq) through order 6, defined at every point" in lines
    assert (
        "at every point qq: G(qq) and each of its partial derivatives in qq through order 5 has a "
        "value, not above eps and not below -eps"
    ) in lines
    assert lines[-1] == (
        "so: push.x(b) and each of its partial derivatives in b through order 3 has a value, not "
        "above C and not below -C"
    )


@pytest.mark.parametrize(
    ("example", "given", "claim", "words"),
    [
        (
            "",
            "b > 0, eps > 0",
            PUSHED_BOUND,
            "unproved theorem 'pushed' speaks of unknowns but has no checked instance; give one "
            "with `@theorem(example=[x == 2, ...])`",
        ),
        (
            "(example=[b == -1, C == 1, eps == 1])",
            "b > 0, eps > 0",
            PUSHED_BOUND,
            "theorem example [1 + b == 0, - 1 + C == 0, - 1 + eps == 0] does not meet any path's "
            "givens in 'pushed'",
        ),
        (
            AN_EXAMPLE,
            "b > 0, b < 0, eps > 0",
            PUSHED_BOUND,
            "no case was found in which 'b > 0' and '- b > 0' and 'eps > 0'. If there is one, name "
            "it with example=[x == 2, ...], with a number for each unknown",
        ),
        (
            "(example=[b == 1, C == 1, eps == 1, G(b) == 1])",
            "b > 0, eps > 0",
            PUSHED_BOUND,
            "the example names G(b), which no given mentions",
        ),
        (
            AN_EXAMPLE,
            "b > 0, eps > 0",
            "eps**2 - G(b)**2 >= 2",
            "theorem 'pushed' fails at its example: the example b = 1, C = 1, eps = 1",
        ),
    ],
    ids=["no-example", "a-false-example", "no-case", "a-named-field", "a-goal-worked-out"],
)
def test_under_a_premise_what_can_be_checked_is_checked(
    example: str, given: str, claim: str, words: str
) -> None:
    """The instance is still asked; an example that meets no given is refused; a block with no
    exact case is refused by `given`; an example names no field value that nothing speaks of;
    and a goal that a case works out is worked out, from the example field."""
    assert problem(pushed(example, given, claim)) == words


def test_under_a_premise_order_one_of_a_plain_number_still_needs_meets() -> None:
    """A theorem of `meets` can be shown of it, so it is asked, as before."""
    program = quarter() + PREMISE.replace("orders=(0, 2)", "orders=(0, 1)").replace(
        "quarter.end(s)(a, b) + G(b)", "quarter.end(s)(a, b)"
    ).format(example="(example=[a == 1, b == 1, C == 1, eps == 1])")
    assert problem(program + LEMMA) == (
        "theorem 'bounded' fails at its example: the example a = 1, b = 1, C = 1, eps = 1, as no "
        "theorem of `meets` shows it there"
    )


def test_the_checker_refuses_the_file_changed_by_hand() -> None:
    """The open statement with its premise, as the prover writes it: closed with no step, or with
    the claim taken for true, it is refused; with no proof that the example meets the premise, or
    with another example, the premise is not met, as the checker asks each again on the open path
    (`driver._checked`)."""
    data = written(pushed())

    def changed(change: Any) -> str:
        forged = copy.deepcopy(data)
        change(statement_of(forged, "pushed"))
        return refusal(forged)

    def closed(st: Data) -> None:
        st.pop("open")
        st["proofs"] = [[]]

    def taken(st: Data) -> None:
        st.pop("open")
        st["proofs"] = [[["given", ">=", st["always"][0][1], True]]]

    assert changed(closed) == "a proof has no steps"
    assert changed(taken) == "a proof assumes what it may not"
    no_proofs = changed(lambda st: st.update(examples_shown=[]))
    assert no_proofs == "each premise needs proofs that the example meets it"
    assert changed(lambda st: st.update(examples=[["G", [["2", []]]]])) == (
        "a proof shows something else"
    )


def test_a_field_not_at_a_slot_of_the_bound_is_not_asked_its_order() -> None:
    """G(2) does not move with b, so a bound through order 2 asks nothing of G's order, as the
    checker asks it only of what a slot of `of` reaches: the claim then asks its instance."""
    program = (
        quarter()
        + 'q = unknown("q")\nG = field("G", "1", of=[q], order=1)\n'
        + OWN_NAMES.format(
            given="b > 0", claim="partials_at_most(G(2) * b, of=[b], orders=(0, 2), bound=C)"
        ).replace("def own_names", "def fielded")
        + LEMMA
    )
    assert problem(program) == (
        "unproved theorem 'fielded' speaks of unknowns but has no checked instance; give one with "
        "`@theorem(example=[x == 2, ...])`"
    )


# --- A field in the arguments of a number that a motion defines, inside a bound. ---

STIFFNESS = 'q = unknown("q")\nK = field("K", "1", of=[q], order={order})\n'


def stiffened(order: int, most: int = 2) -> str:
    """The quarter swing of a spring whose stiffness 1 + K(b)**2 is set by a field K of the place
    b, bounded with its slopes in b through order `most`."""
    return stated_bound(
        quarter() + STIFFNESS.format(order=order), "quarter.end(s)(a, 1 + K(b) ** 2)", most
    )


def test_a_field_in_the_arguments_of_a_defined_number_is_bounded() -> None:
    """The template holds K(b_slot) inside the number's arguments: the checker takes it, and asks
    K's order of it as of any jet that a slot reaches (`bounded_partials._ask_template`)."""
    data = written(stiffened(4))
    assert resting_words(data, "bounded")[-1] == bounded_line("quarter.s(a, K(b)**2 + 1)", "b", 2)


def test_a_field_in_the_arguments_of_a_defined_number_is_asked_its_order() -> None:
    """K of order 1 bounded through order 2: refused by the prover in the checker's words, and by
    the second checker in the prover's file of order 4 changed to declare K of order 1."""
    words = (
        "a bound on partial derivatives of order 2 of field K needs it of order 2: declare it so"
    )
    assert problem(stiffened(1)) == words
    data = written(stiffened(4))
    statement = statement_of(data, "bounded")
    [jet] = [one for one in statement["atoms"] if "jet" in one]
    jet["jet"]["order"] = 1
    assert refusal(data) == words


def test_under_a_premise_a_shown_claims_example_is_asked_as_before() -> None:
    """Part 2 is of stated claims alone: a shown `show` under a premise, with a goal that no case
    works out at its example, is asked it there as before (review N1)."""
    from test_defined_numbers_in_claims import TOP

    program = (
        TOP
        + """
qq, eps, vv = unknown("qq"), unknown("eps"), unknown("vv")
G = field("G", "1", of=[qq], order=2)


@theorem(example=[eps == 1, vv == 2])
def the_top_under_a_push():
    with given(eps > 0):
        with everywhere([G(qq)**2 <= eps**2], at=[qq], example=[(G, 0)]):
            return show(
                1 - top.end(y)(0, 1) + partial(G(vv), vv)**2 >= 0,
                using=[ends(top, at=[0, 1], first=where_it_turns, goes=it_turns_in_time)],
            )
"""
    )
    assert problem(program) == "cannot substitute into a partial derivative in this proof"

"""The least of several formulas over a window of a motion, as leasts of groups (ADR 154).

Three balls roll on a table: the least squared gap among them over a window is the less of the
least of min(g1, g2) and the least of g3, each named with `least=` (ADR 148), and the claim takes
the less of the two with `abs`. A ball is thrown up beside a shelf: the least of the lower of the
two. Each is proved by the prover and checked again by the second checker, with the words that it
prints. The second checker is not changed: each step that the prover now writes is one that it
already reads, and each way to make it take a false claim with them is a written file changed here,
refused with its own message.
"""

import copy
import json
from collections.abc import Callable, Iterator
from fractions import Fraction
from functools import cache
from textwrap import dedent
from typing import Any

import pytest

from totum import certificates, follow, unknown
from totum.checking.checker import Result, check
from totum.errors import ChemError
from totum.prover.core.arithmetic import _multiply
from totum.prover.core.search import _as_a_square, _shown
from totum.prover.core.substitution import _replaced
from totum.prover.polynomials import add
from totum.prover.proofs import Sum
from totum.prover.witness.book import Book

pytestmark = pytest.mark.xdist_group("least_of_several")

Data = dict[str, Any]


def ran(program: str) -> Result:
    return check("from totum import *\n" + dedent(program), "several.totum.py")


@cache
def _written(program: str) -> str:
    result = ran(program)
    assert result.ok, result.problems
    book = Book()
    assert all([book.add(one) for one in result.theorems])
    return json.dumps(book.data())


def written(program: str) -> Data:
    """The proofs of a program, as another program would read them from a file: proved once."""
    found: Data = json.loads(_written(program))
    return found


def said(data: Data) -> dict[str, list[str]]:
    checked = certificates.check(data)
    assert not checked.problems, checked.problems
    return {name: lines for name, [lines] in checked.theorems}


def number_of(data: Data, name: str) -> int:
    [theorem] = [one for one in data["theorems"] if one["name"] == name]
    [number] = theorem["shows"]
    found: int = number
    return found


def forged(data: Data, name: str, change: Callable[[Data], None]) -> str:
    """What the second checker says of a theorem, in a copy of the file in which the statement of
    the theorem `name` was changed."""
    data = copy.deepcopy(data)
    change(data["statements"][number_of(data, name)])
    problems = certificates.check(data).problems
    found = [one for one in problems if one.startswith(f"{name}: ")]
    assert found, problems
    return found[0].removeprefix(f"{name}: ")


def walked(proof: object) -> Iterator[list[Any]]:
    """Every step in a written proof, at any depth."""
    if isinstance(proof, list):
        if proof and isinstance(proof[0], str):
            yield proof
        for part in proof:
            yield from walked(part)


BALLS = """
# Three balls roll on a table with no force on them. q and Z are where balls 2 and 3 are from
# ball 1; they move at the fixed speeds u and w. g1, g2 and g3 are the squared distances 1-2, 1-3
# and 2-3.
q1, q2, Z1, Z2, s = (unknown(n) for n in ("q1", "q2", "Z1", "Z2", "s"))
a1, a2, b1, b2, u1, u2, w1, w2, T = (
    unknown(n) for n in ("a1", "a2", "b1", "b2", "u1", "u2", "w1", "w2", "T")
)
g1, g2, g3 = q1**2 + q2**2, Z1**2 + Z2**2, (Z1 - q1) ** 2 + (Z2 - q2) ** 2
near = (g1 + g2 - abs(g1 - g2)) / 2
roll = follow(
    "roll",
    [(q1, u1), (q2, u2), (Z1, w1), (Z2, w2), (s, 1)],
    of=[a1, a2, b1, b2, u1, u2, w1, w2, T],
    start=[(q1, a1), (q2, a2), (Z1, b1), (Z2, b2), (s, 0)],
    clock=s,
    at_time=T,
    least={"near": near, "far": g3},
)
# The balls stay on these lines, which hold the arguments of the motion as its fixed numbers.
on_lines = [s >= 0]
for x, x0, v in ((q1, a1, u1), (q2, a2, u2), (Z1, b1, w1), (Z2, b2, w2)):
    on_lines += [x - x0 - v * s >= 0, x0 + v * s - x >= 0]
at_rest = [x == 0 for x in (q1, q2, Z1, Z2, s, a1, a2, b1, b2, u1, u2, w1, w2, T)]


@theorem
def ball_1_is_never_nearer_to_2_or_3_than_0():
    with given(T >= 0):
        return lasts(
            roll.motion,
            throughout=[T - s >= 0],
            always=[],
            never_falls=on_lines,
            example=at_rest,
            so=[near >= 0],
        )


@theorem
def balls_2_and_3_are_never_nearer_than_0():
    with given(T >= 0):
        return lasts(
            roll.motion,
            throughout=[T - s >= 0],
            always=[],
            never_falls=on_lines,
            example=at_rest,
            so=[g3 >= 0],
        )


A = [unknown(n) for n in ("x1", "x2", "y1", "y2", "v1", "v2", "k1", "k2", "t")]
t = A[-1]


def gap(at):
    \"\"\"The least squared gap of the three over the window: the less of the two leasts.\"\"\"
    n, f = roll.bound("near")(*at), roll.bound("far")(*at)
    return (n + f - abs(n - f)) / 2


values = [
    over_window(roll, "near", at=A, by=ball_1_is_never_nearer_to_2_or_3_than_0),
    over_window(roll, "far", at=A, by=balls_2_and_3_are_never_nearer_than_0),
]


@theorem
def the_least_gap_of_three_balls_is_not_below_0():
    with given(t >= 0):
        return show(gap(A) >= 0, using=values)


@theorem
def the_least_gap_is_not_above_the_least_gap_to_ball_1():
    with given(t >= 0):
        return show(roll.bound("near")(*A) - gap(A) >= 0, using=values)
"""


SHELF = """
# A ball is thrown up at the speed u2 (g = 1) beside a shelf at the height h2. lower is the lower of
# the two.
z, w, c, u2, h2, t2 = (unknown(n) for n in ("z", "w", "c", "u2", "h2", "t2"))
lower = (z + h2 - abs(z - h2)) / 2
shelf = follow(
    "shelf",
    [(z, w), (w, -1), (c, 1)],
    of=[u2, h2, t2],
    start=[(z, 0), (w, u2), (c, 0)],
    clock=c,
    at_time=t2,
    least={"low": lower, "ball": z},
)
kept = [c >= 0, w - u2 + c >= 0, u2 - c - w >= 0, z - u2 * c + c**2 / 2 >= 0]
kept += [u2 * c - c**2 / 2 - z >= 0]


@theorem
def neither_is_below_half_the_time_squared():
    with given(u2 >= 0, h2 >= 0, t2 >= 0):
        return lasts(
            shelf.motion,
            throughout=[t2 - c >= 0],
            always=[],
            never_falls=kept,
            so=[lower + t2**2 / 2 >= 0, z + t2**2 / 2 >= 0],
        )


@theorem
def where_the_ball_is_at_the_end():
    with given(u2 >= 0, h2 >= 0, t2 > 0):
        return lasts_for(
            t2,
            shelf.motion,
            clock=c,
            box=[(z, -(t2**2) - 1, u2 * t2 + 1), (w, u2 - t2 - 1, u2 + 1)],
            always=[],
            never_falls=kept,
            at_end=[u2 * t2 - t2**2 / 2 - z >= 0],
        )


p, h, t = unknown("p"), unknown("h"), unknown("t")


def lowest(name, at):
    return over_window(shelf, name, at=at, by=neither_is_below_half_the_time_squared)


@theorem
def the_lower_is_not_below_half_the_time_squared():
    with given(p >= 0, h >= 0, t >= 0):
        return show(shelf.bound("low")(p, h, t) + t**2 / 2 >= 0, using=[lowest("low", [p, h, t])])


@theorem
def the_lower_is_not_above_the_ground():
    \"\"\"It is not above where it starts: the ball starts on the ground, and the shelf is not
    below it.\"\"\"
    with given(p >= 0, h >= 0, t >= 0):
        return show(-shelf.bound("low")(p, h, t) >= 0, using=[lowest("low", [p, h, t])])


def less(a, b):
    return (a + b - abs(a - b)) / 2


@theorem
def at_the_example():
    at = [0, 1, 2]
    return show(
        shelf.bound("low")(*at) - less(shelf.bound("ball")(*at), 1) >= 0,
        using=[
            lowest("low", at),
            lowest("ball", at),
            in_window(shelf, "ball", at=at, by=where_the_ball_is_at_the_end),
        ],
    )


@theorem(example=[p == 0, h == 1, t == 2], meets=[at_the_example])
def the_lower_is_lowest_where_the_ball_is_lowest_or_at_the_shelf():
    with stated("the least of the lower of the ball and the shelf is the less of their least"):
        with given(p >= 0, h >= 0, t > 0):
            return show(shelf.bound("low")(p, h, t) - less(shelf.bound("ball")(p, h, t), h) >= 0)
"""


ROLL = (
    "motion roll of (a1, a2, b1, b2, u1, u2, w1, w2, T): q1 changes at the rate u1, q2 changes "
    "at the rate u2, Z1 changes at the rate w1, Z2 changes at the rate w2, s changes at the rate 1 "
    "(its clock); at first: q1 - a1 == 0 and q2 - a2 == 0 and Z1 - b1 == 0 and Z2 - b2 == 0 "
    "and s == 0; it ends at the moment s is T"
)


def test_the_least_gap_of_three_balls_is_shown_and_checked_again() -> None:
    """In the plane: min(g1, g2) holds the root of (g1 - g2)^2, a square of ten terms, which the
    search shows to be not below 0 as one square (`search._as_a_square`)."""
    words = said(written(BALLS))
    lines = words["the_least_gap_of_three_balls_is_not_below_0"]
    assert lines[0] == ROLL
    assert lines[2].startswith(
        "roll.near of (a1, a2, b1, b2, u1, u2, w1, w2, T) is the greatest number that "
        "(1/2) * q1**2 + (1/2) * q2**2 + (1/2) * Z1**2 + (1/2) * Z2**2 - (1/2) * sqrt(2 * q1**2 * "
        "q2**2 - 2 * q1**2 * Z1**2"
    )
    assert lines[3].startswith(
        "roll.far of (a1, a2, b1, b2, u1, u2, w1, w2, T) is the greatest number that -2 * q1 * Z1 "
        "+ q1**2 - 2 * q2 * Z2 + q2**2 + Z1**2 + Z2**2 is not below at any moment"
    )
    assert lines[4:] == [
        "given: t >= 0",
        "so: (1/2) * roll.near(x1, x2, y1, y2, v1, v2, k1, k2, t) + (1/2) * roll.far(x1, x2, y1, "
        "y2, v1, v2, k1, k2, t) - (1/2) * sqrt(-2 * roll.near(x1, x2, y1, y2, v1, v2, k1, k2, t) "
        "* roll.far(x1, x2, y1, y2, v1, v2, k1, k2, t) + roll.near(x1, x2, y1, y2, v1, v2, k1, "
        "k2, t)**2 + roll.far(x1, x2, y1, y2, v1, v2, k1, k2, t)**2) >= 0",
    ]
    assert words["the_least_gap_is_not_above_the_least_gap_to_ball_1"][-1].startswith(
        "so: (1/2) * roll.near(x1, x2, y1, y2, v1, v2, k1, k2, t) - (1/2) * roll.far("
    )


def test_a_ball_beside_a_shelf_is_shown_and_checked_again() -> None:
    """The least of the lower of a ball and a shelf: not below -t^2/2, nor above the ground."""
    words = said(written(SHELF))
    low = words["the_lower_is_not_below_half_the_time_squared"]
    assert low[2] == (
        "shelf.low of (u2, h2, t2) is the greatest number that (1/2) * z + (1/2) * h2 - (1/2) * "
        "sqrt(-2 * z * h2 + z**2 + h2**2) is not below at any moment from the start to that "
        "moment, while the motion goes on; it has a value only where t2 is not below 0, and "
        "(1/2) * z + (1/2) * h2 - (1/2) * sqrt(-2 * z * h2 + z**2 + h2**2) is not below some "
        "number at all those moments"
    )
    assert low[4:] == [
        "given: p >= 0 and h >= 0 and t >= 0",
        "so: (1/2) * t**2 + shelf.low(p, h, t) >= 0",
    ]
    assert words["the_lower_is_not_above_the_ground"][-1] == "so: -shelf.low(p, h, t) >= 0"


def test_a_claim_with_the_less_of_two_leasts_states_with_its_example() -> None:
    """|ball - h| of a number that a motion defines: the example is met by a theorem of `meets`,
    and the claim rests on what is open, as a stated claim does."""
    checked = certificates.check(written(SHELF))
    assert not checked.problems, checked.problems
    [lines] = [
        lines
        for name, [lines], _ in checked.resting
        if name == "the_lower_is_lowest_where_the_ball_is_lowest_or_at_the_shelf"
    ]
    assert lines[4:] == [
        "given: p >= 0 and h >= 0 and t > 0",
        "so: -(1/2) * h + shelf.low(p, h, t) - (1/2) * shelf.ball(p, h, t) + (1/2) * sqrt(-2 * h "
        "* shelf.ball(p, h, t) + h**2 + shelf.ball(p, h, t)**2) >= 0",
    ]


def test_the_example_check_asks_a_value_of_a_square_without_squares(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Without `squares`, putting the example in asks (B - 1)^2 >= 0 by a proof, and B, the ball's
    least at the example, has no value in that check: so the stated claim is refused. This is what
    `_met_by_theorems` needs `squares` for."""

    def asked(*args: Any, **words: Any) -> Any:
        return _replaced(*args, **{**words, "squares": False})

    monkeypatch.setattr("totum.prover.core.given._replaced", asked)
    result = ran(SHELF)
    assert [one.message for one in result.problems] == [
        "'1 - 2 shelf.ball(0, 1, 2) + shelf.ball(0, 1, 2)^2 >= 0' speaks of shelf.ball(0, 1, 2), "
        "a number that a motion defines, which has a value only where the motion gets to its "
        "end: show that with `ends` in `using` of `show`"
    ]


ROOT_AT_THE_EXAMPLE = (
    SHELF
    + """

@theorem
def a_root_at_the_example():
    return show(
        sqrt((shelf.bound("ball")(0, 1, 2) - 1) ** 2 + 1) > 0,
        using=[lowest("ball", [0, 1, 2])],
    )


@theorem(example=[p == 0, h == 1, t == 2], meets=[at_the_example, a_root_at_the_example])
def a_root_of_what_is_no_square():
    with stated("a root of one more than a square is above 0"):
        with given(p >= 0, h >= 0, t > 0):
            return show(sqrt((shelf.bound("ball")(p, h, t) - 1) ** 2 + 1) > 0)
"""
)


def test_the_example_check_still_asks_a_root_of_what_is_no_square() -> None:
    """`squares` takes only a root of what is written as a square: the root of (b - 1)^2 + 1, with
    b the ball's least, is written b^2 - 2 b + 2, no square, and is asked a value as before, which b
    has not in the check. (It is not below 0 either, but `squares` does not look for why.)"""
    result = ran(ROOT_AT_THE_EXAMPLE)
    assert [one.message for one in result.problems] == [
        "'2 - 2 shelf.ball(0, 1, 2) + shelf.ball(0, 1, 2)^2 >= 0' speaks of shelf.ball(0, 1, 2), "
        "a number that a motion defines, which has a value only where the motion gets to its "
        "end: show that with `ends` in `using` of `show`"
    ]


PI_INSIDE = (
    SHELF.split("\ndef less")[0]
    + """

@theorem
def pi_at_the_example():
    return show(
        shelf.bound("ball")(0, 1, 2) + abs(pi_angle - 4) + 3 > 0,
        using=[lowest("ball", [0, 1, 2])],
    )


@theorem(example=[p == 1])
def a_claim_that_states_another_inside():
    @theorem(example=[p == 0, h == 1, t == 2], meets=[pi_at_the_example])
    def the_ball_and_pi():
        with stated("the ball's least, and the exact pi"):
            with given(p >= 0, h >= 0, t > 0):
                return show(shelf.bound("ball")(p, h, t) + abs(pi_angle * h - 4) + 3 > 0)

    return show(p**2 >= 0)
"""
)


def _evidence_of(program: str, name: str) -> str:
    result = ran(program)
    assert result.ok, result.problems
    [found] = [str(one.evidence) for one in result.theorems if one.name == name]
    return found


def test_the_example_check_notes_what_the_asked_way_notes(monkeypatch: pytest.MonkeyPatch) -> None:
    """The root of (pi h - 4)^2 at the example has a value, so it is asked as without `squares`,
    and the claim that the example is checked in rests on the trig circle, as the exact pi is in
    it. A claim made inside another passes what it notes on to that one."""
    with_squares = _evidence_of(PI_INSIDE, "a_claim_that_states_another_inside")

    def asked(*args: Any, **words: Any) -> Any:
        return _replaced(*args, **{**words, "squares": False})

    monkeypatch.setattr("totum.prover.core.given._replaced", asked)
    assert with_squares == _evidence_of(PI_INSIDE, "a_claim_that_states_another_inside")
    assert with_squares.startswith(
        "theorem 'a_claim_that_states_another_inside': rests on the trig circle, sorry and "
        "assumptions"
    )


def inside_another(at_the_example: str, claim: str) -> str:
    """A program whose theorem states one inside it, with the claim `claim` at (p, h, t) and its
    example (0, 1, 2) met by a theorem that shows `at_the_example`."""
    return SHELF.split("\ndef less")[0] + dedent(
        f"""

        @theorem
        def at_the_example():
            return show({at_the_example}, using=[lowest("ball", [0, 1, 2])])


        @theorem(example=[p == 1])
        def a_claim_that_states_another_inside():
            @theorem(example=[p == 0, h == 1, t == 2], meets=[at_the_example])
            def stated_inside():
                with stated("a claim of the ball's least"):
                    with given(p >= 0, h >= 0, t > 0):
                        return show({claim})

            return show(p**2 >= 0)
        """
    )


def test_where_nothing_is_asked_what_the_asking_notes_first_is_noted() -> None:
    """The root of (pi h - b)^2, with b the ball's least: at the example b has no value, so the
    root is made with nothing asked, and the exact pi in it is noted as the asking would note it
    before it stops."""
    program = inside_another(
        'abs(pi_angle - shelf.bound("ball")(0, 1, 2)) + 1 > 0',
        'abs(pi_angle * h - shelf.bound("ball")(p, h, t)) + 1 > 0',
    )
    assert _evidence_of(program, "a_claim_that_states_another_inside").startswith(
        "theorem 'a_claim_that_states_another_inside': rests on the trig circle, sorry and "
        "assumptions"
    )


def test_a_root_of_what_is_not_below_zero_as_built_is_not_asked_either_way(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """(pi h b)^2 is put in as a product of squares, which `square_root` takes with nothing asked
    and nothing noted: so it is taken so with `squares` too."""
    program = inside_another(
        'abs(pi_angle * shelf.bound("ball")(0, 1, 2)) + 1 > 0',
        'abs(pi_angle * h * shelf.bound("ball")(p, h, t)) + 1 > 0',
    )
    with_squares = _evidence_of(program, "a_claim_that_states_another_inside")

    def asked(*args: Any, **words: Any) -> Any:
        return _replaced(*args, **{**words, "squares": False})

    monkeypatch.setattr("totum.prover.core.given._replaced", asked)
    assert with_squares == _evidence_of(program, "a_claim_that_states_another_inside")
    assert with_squares.startswith(
        "theorem 'a_claim_that_states_another_inside': rests on sorry and assumptions"
    )


def test_the_search_shows_a_square_of_many_terms_as_one_square() -> None:
    q1, q2, z1, z2 = (unknown(n) for n in ("q1", "q2", "z1", "z2"))
    g1, g2 = q1**2 + q2**2, z1**2 + z2**2
    found = _shown(((g1 - g2) ** 2).top, False)
    assert isinstance(found, Sum)
    [(number, facts, [root])] = found.parts
    assert number == 1
    assert not facts
    assert dict(root) == dict((g1 - g2).top)


def test_the_search_takes_no_square_for_above_zero() -> None:
    """q * q may be 0, so a square is no proof that it is above 0."""
    q1, q2, z1, z2 = (unknown(n) for n in ("q1", "q2", "z1", "z2"))
    g1, g2 = q1**2 + q2**2, z1**2 + z2**2
    assert _shown(((g1 - g2) ** 2).top, True) is None


def test_a_square_is_read_as_written() -> None:
    """Only what is written as q * q is one square: q^2 (1 + q^2) is not below 0, and no square."""
    q1, q2, z1, z2 = (unknown(n) for n in ("q1", "q2", "z1", "z2"))
    q = (q1**2 + q2**2 - z1**2 - z2**2).top
    found = _as_a_square(_multiply(q, q))
    assert found is not None
    assert dict(found.parts[0][2][0]) == dict(q)
    assert _as_a_square(_multiply(_multiply(q, q), add(_multiply(q, q), {(): Fraction(1)}))) is None


def test_a_least_of_three_in_one_formula_is_still_refused() -> None:
    """min(min(z, w), c) holds a root of what holds a root: the prover writes the inner root's
    square out, so the outer one is of no square as written (ADR 154, not done)."""
    z, w, c, u2, t2 = (unknown(n) for n in ("z", "w", "c", "u2", "t2"))
    two = (z + w - abs(z - w)) / 2
    with pytest.raises(ChemError) as error:
        follow(
            "low",
            [(z, w), (w, -1), (c, 1)],
            of=[u2, t2],
            start=[(z, 0), (w, u2), (c, 0)],
            clock=c,
            at_time=t2,
            least={"m": (two + c - abs(two - c)) / 2},
        )
    assert str(error.value) == (
        "the formula of a least or greatest of a motion is made of sums, products, roots, one "
        "over, waves, e, logs, atan and erf, each in the rates of the motion itself or with a "
        "value whatever is true"
    )


def test_a_square_changed_in_the_written_sum_is_refused() -> None:
    """The one square that the search now writes for (g1 - g2)^2 >= 0 is checked as any sum: with
    a term of its root changed, it does not add up."""

    def change(st: Data) -> None:
        [step] = [
            one
            for one in walked(st["proofs"])
            if one[0] == "sum" and any(part[2] for part in one[3])
        ][:1]
        [[_, _, [root]]] = step[3]
        root[0][0] = "2" if root[0][0] != "2" else "3"

    assert forged(written(BALLS), "ball_1_is_never_nearer_to_2_or_3_than_0", change) == (
        "the parts do not add up to the goal"
    )


def test_over_citing_another_claim_is_refused() -> None:
    """`which` names the claim f >= 0, with which f - f is 0; another claim, s >= 0, leaves the
    motion's unknowns in f - s."""

    def change(st: Data) -> None:
        [over, _] = [one for one in walked(st["proofs"]) if one[0] == "over"]
        assert over[8] == 9
        over[8] = 0

    assert forged(written(BALLS), "the_least_gap_of_three_balls_is_not_below_0", change) == (
        "what a step cites says no number of the arguments alone on one side of the formula of "
        "the least or greatest: the claim less the formula, or plus it, is made of the arguments"
    )


def test_a_formula_of_the_least_changed_is_refused() -> None:
    """With the root left out of the least's formula, f - P holds it, and the motion's unknowns."""

    def change(st: Data) -> None:
        roots = {n for n, atom in enumerate(st["atoms"]) if "root" in atom}
        formula = st["follows"][0]["extremes"][0][2]
        formula[:] = [term for term in formula if not any(a in roots for a, _ in term[1])]

    message = forged(written(BALLS), "the_least_gap_of_three_balls_is_not_below_0", change)
    assert message == (
        "what a step cites says no number of the arguments alone on one side of the formula of "
        "the least or greatest: the claim less the formula, or plus it, is made of the arguments"
    )

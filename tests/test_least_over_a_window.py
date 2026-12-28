"""The least or greatest of a formula over a window of a motion, as a number (ADR 148).

A ball is thrown up at the speed u: `low.bound("m")(u, t)` is the lowest it gets in its first t
seconds. A spring with friction loses energy: its greatest energy over a window is the one it
starts with. w' = w^2 runs off to infinity at 1/w1, so its window may end before the time; its
least is still w1. Each is proved with `over_window` and `in_window`, and checked again by the
second checker, with the words that it prints. Each way to make the checker take a false claim
that the design and its review found is a refusal here, of a file that was written and then
changed, with the second checker's own message, and of the prover.
"""

import copy
import json
import re
from collections.abc import Callable
from functools import cache
from pathlib import Path
from textwrap import dedent
from typing import Any

import pytest
from conftest import add_normalized_construction

from totum import certificates
from totum.certificates import bounded_partials, follows
from totum.certificates.atoms import Atom, Follow
from totum.certificates.bounded_partials import _same_follow
from totum.certificates.core import Refused
from totum.certificates.formulas import _ask_held_still, _change
from totum.certificates.polynomials import _atom, _number
from totum.certificates.shapes import _Keys
from totum.certificates.work import recording
from totum.checking.checker import Result, check
from totum.errors import ChemError
from totum.prover.witness.book import Book
from totum.prover.witness.table import NotWritten

pytestmark = pytest.mark.xdist_group("least_over_a_window")

Data = dict[str, Any]


def ran(program: str) -> Result:
    return check("from totum import *\n" + dedent(program), "window.totum.py")


def problem(program: str) -> str:
    result = ran(program)
    assert result.problems, "it was accepted"
    return result.problems[0].message


def written_now(program: str) -> Data:
    result = ran(program)
    assert result.ok, result.problems
    book = Book()
    assert all([book.add(one) for one in result.theorems])
    found: Data = json.loads(json.dumps(book.data()))
    return found


@cache
def _written(program: str) -> str:
    return json.dumps(written_now(program))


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


def forged(data: Data, name: str, change: Callable[[Data, Data], None]) -> str:
    """What the second checker says of the statement of a theorem, in a copy of the file in which
    a statement was changed."""
    data = copy.deepcopy(data)
    change(data["statements"][number_of(data, name)], data)
    problems = certificates.check(data).problems
    found = [one for one in problems if one.startswith(f"{name}: ")]
    assert found, problems
    return found[0].removeprefix(f"{name}: ")


def not_written(program: str) -> str:
    """What the second checker says of a theorem that the prover proved, as it writes it."""
    result = ran(program)
    assert result.ok, result.problems
    book = Book()
    for one in result.theorems:
        try:
            book.add(one)
        except NotWritten as error:
            return str(error)
    raise AssertionError("it was written")


def names_in(data: Data, theorem: str, names: list[str]) -> list[int | None]:
    """The atoms of a statement with these names, for `names` of a step that cites it."""
    atoms = statement(data, theorem)["atoms"]
    found = {one.get("name"): n for n, one in enumerate(atoms) if "name" in one}
    return [found.get(name) for name in names]


def statement(data: Data, name: str) -> Data:
    found: Data = data["statements"][number_of(data, name)]
    return found


def steps(st: Data, word: str) -> list[list[Any]]:
    return [one for one in st["proofs"][0] if one[0] == word]


BALL = """
z, w, c, u2, t2, u, t = (unknown(n) for n in ("z", "w", "c", "u2", "t2", "u", "t"))
low = follow(
    "low",
    [(z, w), (w, -1), (c, 1)],
    of=[u2, t2],
    start=[(z, 0), (w, u2), (c, 0)],
    clock=c,
    at_time=t2,
    least={"m": z},
)
kept = [c >= 0, w - u2 + c >= 0, u2 - c - w >= 0, z - u2 * c + c**2 / 2 >= 0]
kept += [u2 * c - c**2 / 2 - z >= 0]


@theorem
def it_stays_above_where_it_ends():
    \"\"\"Thrown up no faster than half the time, it is never below where it is at the end.\"\"\"
    with given(u2 >= 0, t2 - 2 * u2 >= 0):
        return lasts(
            low.motion,
            throughout=[t2 - c >= 0],
            always=[],
            never_falls=kept,
            so=[z - u2 * t2 + t2**2 / 2 >= 0],
        )


@theorem
def where_it_is_at_the_end():
    with given(u2 >= 0, t2 > 0):
        return lasts_for(
            t2,
            low.motion,
            clock=c,
            box=[(z, -(t2**2) - 1, u2 * t2 + 1), (w, u2 - t2 - 1, u2 + 1)],
            always=[],
            never_falls=kept,
            at_end=[u2 * t2 - t2**2 / 2 - z >= 0],
        )


@theorem
def it_stays_above_in_half_the_time():
    with given(u2 >= 0, t2 - 2 * u2 >= 0):
        return lasts(
            low.motion,
            throughout=[t2 - 2 * c >= 0],
            always=[],
            never_falls=kept,
            so=[z - u2 * t2 + t2**2 / 2 >= 0],
        )


@theorem
def it_stays_above_before_the_end():
    with given(u2 >= 0, t2 - 2 * u2 >= 0):
        return lasts(
            low.motion,
            throughout=[t2 - c > 0],
            always=[],
            never_falls=kept,
            so=[z - u2 * t2 + t2**2 / 2 >= 0],
        )


@theorem
def it_stays_above_where_it_ends_and_after_the_start():
    with given(u2 >= 0, t2 - 2 * u2 >= 0):
        return lasts(
            low.motion,
            throughout=[t2 - c >= 0, c + 1 >= 0],
            always=[],
            never_falls=kept,
            so=[z - u2 * t2 + t2**2 / 2 >= 0],
        )


@theorem
def where_it_is_at_the_end_and_after_the_start():
    with given(u2 >= 0, t2 > 0):
        return lasts_for(
            t2,
            low.motion,
            clock=c,
            box=[(z, -(t2**2) - 1, u2 * t2 + 1), (w, u2 - t2 - 1, u2 + 1)],
            always=[],
            never_falls=kept,
            at_end=[u2 * t2 - t2**2 / 2 - z >= 0, c != 0],
        )


@theorem
def it_falls_faster():
    return lasts([(z, w), (w, -2), (c, 1)], always=[], never_falls=[c >= 0])


m = low.bound("m")(u, t)
whole = over_window(low, "m", at=[u, t], by=it_stays_above_where_it_ends)


@theorem
def its_lowest_point():
    with given(u >= 0, t - 2 * u >= 0, t > 0):
        return show(
            m - u * t + t**2 / 2 == 0,
            using=[whole, in_window(low, "m", at=[u, t], by=where_it_is_at_the_end)],
        )


@theorem
def it_is_not_below_where_it_ends():
    with given(u >= 0, t - 2 * u >= 0, t > 0):
        return show(
            u * t - t**2 / 2 - m >= 0,
            using=[whole, in_window(low, "m", at=[u, t], by=where_it_is_at_the_end)],
        )


@theorem
def it_is_not_above_its_start():
    with given(u >= 0, t - 2 * u >= 0):
        return show(-m >= 0, using=[whole])


@theorem
def its_lowest_point_from_the_ground():
    \"\"\"Used at other numbers: the claim there gives the number its value here.\"\"\"
    with given(u >= 0):
        return show(
            low.bound("m")(u, 2 * u + 2) + 2 * u + 2 >= 0,
            using=[its_lowest_point.where([(t, 2 * u + 2)])],
        )
"""


SPRING = """
x, v, c, k1, g1, a1, b1, t1 = (unknown(n) for n in ("x", "v", "c", "k1", "g1", "a1", "b1", "t1"))
k, g, a, b, t = (unknown(n) for n in ("k", "g", "a", "b", "t"))
life = follow(
    "life",
    [(x, v), (v, -k1 * x - g1 * v), (c, 1)],
    of=[k1, g1, a1, b1, t1],
    start=[(x, a1), (v, b1), (c, 0)],
    clock=c,
    at_time=t1,
    greatest={"top": k1 * x**2 + v**2},
)


@theorem
def it_loses_energy():
    with given(g1 >= 0):
        return lasts(
            life.motion, always=[], never_falls=[k1 * a1**2 + b1**2 - k1 * x**2 - v**2 >= 0]
        )


@theorem
def its_greatest_energy():
    with given(g >= 0, t >= 0):
        return show(
            life.bound("top")(k, g, a, b, t) - k * a**2 - b**2 == 0,
            using=[over_window(life, "top", at=[k, g, a, b, t], by=it_loses_energy)],
        )
"""


GROW = """
w, s, w1, h1, a, h = (unknown(n) for n in ("w", "s", "w1", "h1", "a", "h"))
grow = follow(
    "grow", [(w, w**2), (s, 1)], of=[w1, h1], start=[(w, w1), (s, 0)], clock=s, at_time=h1,
    least={"low": w},
)


@theorem
def it_never_falls():
    return lasts(grow.motion, always=[], never_falls=[w - w1 >= 0])


@theorem
def its_least():
    \"\"\"Also where it runs off to infinity before the time: then the window ends there.\"\"\"
    with given(h >= 0):
        return show(
            grow.bound("low")(a, h) - a == 0,
            using=[over_window(grow, "low", at=[a, h], by=it_never_falls)],
        )
"""


CALM = """
y, r, y1, r1, a, t = (unknown(n) for n in ("y", "r", "y1", "r1", "a", "t"))
calm = follow(
    "calm",
    lambda: [(y, -y / (1 + y**2)), (r, 1)],
    of=[y1, r1],
    start=[(y, y1), (r, 0)],
    clock=r,
    at_time=r1,
    greatest={"top": y**2},
    where=[1 + y**2 > 0],
)


@theorem
def it_calms():
    with given(1 + y**2 > 0):
        return lasts(calm.motion, always=[], never_falls=[y1**2 - y**2 >= 0])


@theorem
def its_greatest_square():
    with given(t >= 0):
        return show(
            calm.bound("top")(a, t) - a**2 == 0,
            using=[over_window(calm, "top", at=[a, t], by=it_calms)],
        )
"""


# --- What is shown, and the words. ---


def test_the_lowest_point_of_a_ball_is_proved_and_checked_again() -> None:
    lines = said(written(BALL))["its_lowest_point"]
    assert lines == [
        "motion low of (u2, t2): z changes at the rate w, w changes at the rate -1, c changes at "
        "the rate 1 (its clock); at first: z == 0 and w - u2 == 0 and c == 0; it ends at the "
        "moment c is t2",
        "low.z, low.w, low.c of (u2, t2) are z, w, c at that moment; each has a value only where "
        "t2 is above 0, and the motion goes on until that moment",
        "low.m of (u2, t2) is the greatest number that z is not below at any moment from the "
        "start to that moment, while the motion goes on; it has a value only where t2 is not "
        "below 0, and z is not below some number at all those moments",
        "given: u >= 0 and -2 * u + t >= 0 and t > 0",
        "so: -u * t + (1/2) * t**2 + low.m(u, t) == 0",
    ]


def test_the_file_writes_the_number_and_the_steps_in_their_own_parts() -> None:
    st = statement(written(BALL), "its_lowest_point")
    [definition] = st["follows"]
    assert definition["extremes"] == [["m", "least", [["1", [[2, 1]]]]]]
    [atom] = [one for one in st["atoms"] if "follow" in one and len(one["follow"]) == 5]
    assert atom["follow"][1] is None and atom["follow"][3] is None and atom["follow"][4] == 0
    [over] = steps(st, "over")
    [inside] = steps(st, "inside")
    assert len(over) == 12 and len(inside) == 10


def test_the_greatest_energy_of_a_spring_with_friction_is_its_first() -> None:
    lines = said(written(SPRING))["its_greatest_energy"]
    assert lines[2] == (
        "life.top of (k1, g1, a1, b1, t1) is the least number that x**2 * k1 + v**2 is not "
        "above at any moment from the start to that moment, while the motion goes on; it has a "
        "value only where t1 is not below 0, and x**2 * k1 + v**2 is not above some number at "
        "all those moments"
    )


def test_a_window_that_ends_where_the_motion_runs_off_still_has_its_least() -> None:
    assert said(written(GROW))["its_least"][-1] == "so: -a + grow.low(a, h) == 0"


def test_rates_that_divide_need_a_value_at_the_start() -> None:
    data = written(CALM)
    st = statement(data, "its_greatest_square")
    [over] = steps(st, "over")
    assert len(over[11]) == 1
    assert said(data)["its_greatest_square"][2].endswith(
        "it has a value only where each root and log in the rates is of what is above 0 at the "
        "start, each one over something there of what is not 0, r1 is not below 0, and y**2 is "
        "not above some number at all those moments"
    )


def test_a_claim_shown_of_the_number_is_used_at_other_numbers() -> None:
    assert said(written(BALL))["its_lowest_point_from_the_ground"][-1] == (
        "so: 2 * u + low.m(u, 2 * u + 2) + 2 >= 0"
    )


def test_the_prover_gets_no_strict_bound_from_a_strict_claim() -> None:
    """B7 in the prover: `over_window` gives `>=` whatever the claim is, so a strict bound is not
    shown, here where it happens to be true (m = a e^-t). The second checker's side is
    `test_a_strict_claim_over_a_window_that_runs_off_gives_no_strict_fact`."""
    program = """
    x, s, x1, t1, a, t = (unknown(n) for n in ("x", "s", "x1", "t1", "a", "t"))
    fall = follow("fall", [(x, -x), (s, 1)], of=[x1, t1], start=[(x, x1), (s, 0)], clock=s,
                  at_time=t1, least={"m": x})


    @theorem
    def it_stays_above_zero():
        return lasts(fall.motion, always=[x > 0])


    @theorem
    def its_least_is_above_zero():
        with given(a > 0, t >= 0):
            return show(fall.bound("m")(a, t) > 0,
                        using=[over_window(fall, "m", at=[a, t], by=it_stays_above_zero)])
    """
    assert problem(program).startswith("'fall.m(a, t) > 0' does not hold in every case")
    assert ran(program.replace("(a, t) > 0", "(a, t) >= 0")).ok


# --- The second checker refuses each forged file. ---


def test_an_empty_window_is_refused() -> None:
    """B1: the time below 0 would make the window empty, and any bound would follow."""

    def change(st: Data, _: Data) -> None:
        [over] = steps(st, "over")
        over[9] = over[6][0]

    assert forged(written(BALL), "its_lowest_point", change) == "a claim that is needed is missing"


def test_rates_with_no_value_at_the_start_are_refused() -> None:
    """B2: with no motion from the start, the lasts would speak of nothing."""

    def drop(st: Data, _: Data) -> None:
        steps(st, "over")[0][11] = []

    def other(st: Data, _: Data) -> None:
        [over] = steps(st, "over")
        over[11] = [over[9]]

    data = written(CALM)
    assert forged(data, "its_greatest_square", drop) == (
        "`rates` has one fact for each root, one over something and log of the rates of the "
        "motion, at its start, in their order"
    )
    assert forged(data, "its_greatest_square", other) == (
        "the rates may have no value at the start: show that each root and log there is of what "
        "is above zero, and each one over something of what is not zero, at the start"
    )


def cite(other: str) -> Callable[[Data, Data], None]:
    """A change of `over` of `its_lowest_point`, to cite another theorem of BALL."""

    def change(st: Data, data: Data) -> None:
        [over] = steps(st, "over")
        over[4] = number_of(data, other)
        over[5] = names_in(data, other, ["z", "w", "c", "u2", "t2"])

    return change


def test_the_window_as_written_is_cited_as_it_is() -> None:
    """The change of `cite` alone, to the same theorem, is taken."""
    data = copy.deepcopy(written(BALL))
    cite("it_stays_above_where_it_ends")(statement(data, "its_lowest_point"), data)
    assert not certificates.check(data).problems


def test_a_window_cut_short_is_refused() -> None:
    """B4 and B20: what holds at every moment is exactly the window, with >=."""
    message = (
        "what `over` cites takes for true at every moment nothing but the window, exactly as the "
        "motion ends: the time less the clock, not below 0"
    )
    data = written(BALL)
    assert forged(data, "its_lowest_point", cite("it_stays_above_in_half_the_time")) == message
    assert forged(data, "its_lowest_point", cite("it_stays_above_before_the_end")) == message
    assert forged(
        data, "its_lowest_point", cite("it_stays_above_where_it_ends_and_after_the_start")
    ) == (message)


def test_another_motion_is_refused() -> None:
    """B5: what `over` cites has the rates of the definition, as written."""
    assert forged(written(BALL), "its_lowest_point", cite("it_falls_faster")) == (
        "what `over` cites is about another motion, as written: the rate of w is another"
    )


def test_a_claim_with_a_moving_other_side_is_refused() -> None:
    """B6 and B22: c = f - sigma P is made of the arguments alone."""

    def change(st: Data, _: Data) -> None:
        steps(st, "over")[0][8] = 0

    assert forged(written(BALL), "its_lowest_point", change) == (
        "what a step cites says no number of the arguments alone on one side of the formula of "
        "the least or greatest: the claim less the formula, or plus it, is made of the arguments"
    )


def test_a_moment_past_the_window_is_refused() -> None:
    """B8: the moment that `inside` reads is not past the time."""

    def change(st: Data, _: Data) -> None:
        [inside] = steps(st, "inside")
        inside[9] = inside[6][0]

    assert forged(written(BALL), "its_lowest_point", change) == "a claim that is needed is missing"


def test_a_jet_of_the_number_is_refused() -> None:
    """B10: no step gives it a derivative."""

    def change(st: Data, _: Data) -> None:
        [n] = [k for k, one in enumerate(st["atoms"]) if len(one.get("follow", [])) == 5]
        st["proofs"][0].insert(0, ["jet", n])

    assert forged(written(BALL), "its_lowest_point", change) == (
        "a jet step is of a derivative in an argument"
    )


def test_a_least_read_as_a_greatest_is_refused() -> None:
    """B11: with the kind changed, the other side holds a moving unknown."""

    def change(st: Data, _: Data) -> None:
        st["follows"][0]["extremes"][0][1] = "greatest"

    assert forged(written(BALL), "its_lowest_point", change).startswith(
        "what a step cites says no number of the arguments alone"
    )


def test_use_reads_the_number_only_as_the_same_one_as_written() -> None:
    """B11, B25, B36, B48: `use` matches by name, kind and formula, and not by place."""
    data = written(BALL)

    def kind(st: Data, _: Data) -> None:
        st["follows"][0]["extremes"][0][1] = "greatest"

    def formula(st: Data, _: Data) -> None:
        st["follows"][0]["extremes"][0][2] = [["1", [[3, 1]]]]

    message = (
        "a number that a motion defines may stand only for the same number of the same motion, "
        "as written"
    )
    assert forged(data, "its_lowest_point_from_the_ground", kind) == message
    assert forged(data, "its_lowest_point_from_the_ground", formula) == message

    def reordered(st: Data, _: Data) -> None:
        extremes = st["follows"][0]["extremes"]
        extremes.insert(0, ["n", "greatest", copy.deepcopy(extremes[0][2])])
        for one in st["atoms"]:
            if len(one.get("follow", [])) == 5:
                one["follow"][4] = 1

    copied = copy.deepcopy(data)
    reordered(statement(copied, "its_lowest_point_from_the_ground"), copied)
    assert not certificates.check(copied).problems


def test_inside_before_a_value_is_refused() -> None:
    """B14: `inside` needs the number to have its value first."""

    def change(st: Data, _: Data) -> None:
        proof = st["proofs"][0]
        over = next(n for n, one in enumerate(proof) if one[0] == "over")
        inside = next(n for n, one in enumerate(proof) if one[0] == "inside")
        proof[over], proof[inside] = proof[inside], proof[over]

    assert forged(written(BALL), "its_lowest_point", change) == (
        "low.m at these arguments has no value: show it with `over` first"
    )


def test_a_cited_lasts_with_when_is_refused() -> None:
    """B15: what follows only at some moments does not hold over the whole window."""
    when = """
@theorem
def it_stays_above_when_rising():
    with given(u2 >= 0, t2 - 2 * u2 >= 0):
        return lasts(
            low.motion,
            throughout=[t2 - c >= 0],
            always=[],
            never_falls=kept,
            so=[z - u2 * t2 + t2**2 / 2 >= 0],
            when=[w >= 0],
        )


"""
    program = BALL.replace('m = low.bound("m")(u, t)', when + 'm = low.bound("m")(u, t)')
    data = written(program)
    assert forged(data, "its_lowest_point", cite("it_stays_above_when_rising")) == (
        "`over` cites a lasts about the motion, with no events, no `when`, and no derivatives in "
        "its start"
    )


def test_a_least_beside_another_end_is_refused() -> None:
    """B16: a window ends at the time of `at_time`, so far."""

    def change(st: Data, _: Data) -> None:
        del st["follows"][0]["timed"]

    assert forged(written(BALL), "its_lowest_point", change) == follows._EXTREME_TIMED


def test_a_least_named_as_an_unknown_or_twice_is_refused() -> None:
    """B16 and n5: its name reads one way."""

    def unknown(st: Data, _: Data) -> None:
        st["follows"][0]["extremes"][0][0] = "z"

    def twice(st: Data, _: Data) -> None:
        extremes = st["follows"][0]["extremes"]
        extremes.append(copy.deepcopy(extremes[0]))

    data = written(BALL)
    assert forged(data, "its_lowest_point", unknown) == follows._EXTREME_NAME
    assert forged(data, "its_lowest_point", twice) == follows._EXTREME_NAME


def test_a_formula_not_of_the_motion_is_refused() -> None:
    """B24: f is made of the motion's own unknowns and arguments."""

    def change(st: Data, _: Data) -> None:
        u = next(k for k, one in enumerate(st["atoms"]) if one.get("name") == "u")
        st["follows"][0]["extremes"][0][2] = [["1", [[u, 1]]]]

    assert forged(written(BALL), "its_lowest_point", change) == follows._EXTREME_OF


def test_a_five_part_atom_with_an_unknown_or_a_derivative_is_refused() -> None:
    """B13 and B21: a least has no unknown at the end and no `by`. A fifth part after an unknown is
    refused in a number's words, which say that only a least has one (review N1)."""

    def unknown(st: Data, _: Data) -> None:
        for one in st["atoms"]:
            if len(one.get("follow", [])) == 5:
                one["follow"][1] = 0

    def by(st: Data, _: Data) -> None:
        for one in st["atoms"]:
            if len(one.get("follow", [])) == 5:
                one["follow"][3] = 0

    message = (
        "a least or greatest over a window names its motion, null, its arguments, null, and its "
        "place among the motion's least and greatest numbers: it has no unknown at the end and "
        "no derivative"
    )
    data = written(BALL)
    assert forged(data, "its_lowest_point", unknown) == (
        "a number that a motion defines names its motion, its unknown, its arguments, and the "
        "argument of its derivative, a list of counts, or null: a fifth part is only the place of "
        "a least or greatest over a window, which has no unknown"
    )
    assert forged(data, "its_lowest_point", by) == message


def test_a_place_that_is_no_least_is_refused() -> None:
    def change(st: Data, _: Data) -> None:
        for one in st["atoms"]:
            if len(one.get("follow", [])) == 5:
                one["follow"][4] = 3

    assert forged(written(BALL), "its_lowest_point", change) == (
        "a least or greatest of a motion names none of its own, or not one argument for each of "
        "the motion's"
    )


def test_a_definition_whose_rates_hold_a_least_is_refused() -> None:
    """The W6-K2 note's first hole: ADR 145's held check read the unknown, which a least lacks.
    The inner motion is written with no least, and one is put in by hand, with the number in the
    outer's rate made a least of it. And a least of the outer, whose rates hold another's number,
    is refused too."""
    program = """
y, v, s, y1, v1 = (unknown(n) for n in ("y", "v", "s", "y1", "v1"))
rise = follow(
    "rise", [(y, v), (v, -1), (s, 1)], of=[y1, v1], start=[(y, 0), (v, v1), (s, 0)], clock=s,
    at_time=y1,
)
p, q, d, e, p1, q1, a, b = (unknown(n) for n in ("p", "q", "d", "e", "p1", "q1", "a", "b"))
drift = follow(
    "drift",
    [(p, 0), (q, 0), (d, rise.end(y)(p, q)), (e, 1)],
    of=[p1, q1],
    start=[(p, p1), (q, q1), (d, 0), (e, 0)],
    clock=e,
    at_time=1,
)


@theorem
def it_drifts():
    with stated("the drift gathers the height"):
        return goes(
            [(a, 0), (b, 0)],
            [b > 0],
            [ending("it is the height", says(always=[drift.end(d)(a, b) >= 0]))],
            example=[a == 1, b == 1],
        )
"""

    def change(st: Data, _: Data) -> None:
        inner = st["follows"][0]
        inner["extremes"] = [["m", "least", [["1", [[inner["unknowns"][0], 1]]]]]]
        own = set(st["follows"][1]["unknowns"])
        for one in st["atoms"]:
            follow = one.get("follow")
            if follow is not None and follow[0] == 0 and follow[2][0][0][1][0][0] in own:
                one["follow"] = [0, None, follow[2], None, 0]

    assert forged(written(program), "it_drifts", change) == follows._EXTREME_IN_RATES

    def outer(st: Data, _: Data) -> None:
        drift = st["follows"][1]
        drift["extremes"] = [["m", "least", [["1", [[drift["unknowns"][2], 1]]]]]]

    assert forged(written(program), "it_drifts", outer) == follows._EXTREME_PLAIN


def test_a_bound_on_partials_of_a_least_is_refused() -> None:
    """The W6-K2 note's second hole: ADR 147's template took a defined number at b <= 1."""
    data = copy.deepcopy(written(BALL))
    st = statement(data, "its_lowest_point")
    atoms = st["atoms"]
    number = next(n for n, one in enumerate(atoms) if len(one.get("follow", [])) == 5)
    u, t = (next(n for n, one in enumerate(atoms) if one.get("name") == name) for name in "ut")
    at_slots = copy.deepcopy(atoms[number])
    first = len(atoms)
    at_slots["follow"][2] = [[["1", [[first, 1]]]], [["1", [[first + 1, 1]]]]]
    atoms += [{"name": "us"}, {"name": "ts"}, at_slots]
    atoms.append(
        {
            "partials": {
                "slots": [first, first + 1],
                "of": [0],
                "orders": [0, 1],
                "formulas": [[["1", [[first + 2, 1]]]]],
                "at": [[["1", [[u, 1]]]], [["1", [[t, 1]]]]],
            }
        }
    )
    st["always"] = [[">=", [["1", [[u, 1]]], ["-1", [[first + 3, 1]]]]]]
    st.pop("construction", None)
    problems = certificates.check(add_normalized_construction(data)).problems
    assert "its_lowest_point: " + bounded_partials._NO_EXTREME in problems
    assert bounded_partials._NO_EXTREME == (
        "a bound on partial derivatives is of no least or greatest over a window: it need not be "
        "differentiable, nor continuous"
    )


def test_a_least_and_a_greatest_of_one_motion_are_two_numbers() -> None:
    """The W6-K2 note's third hole: `_same_follow` compares which one it is."""
    key = ("definition",)
    least = Atom(
        "follow", "low.m", follow=Follow(0, None, key=key, extreme=0, extreme_key=("m", True))
    )
    greatest = Atom(
        "follow", "low.m", follow=Follow(0, None, key=key, extreme=1, extreme_key=("m", False))
    )
    assert not _same_follow(least, greatest)
    assert _same_follow(least, least)


def test_a_least_in_what_a_motion_says_is_refused() -> None:
    """A least is only in what `show` claims: no motion rule reads a number with no rate (B1)."""
    program = (
        BALL
        + """

p, q = unknown("p"), unknown("q")


@theorem
def it_moves():
    return lasts([(p, 1), (q, low.bound("m")(p, p))], always=[], never_falls=[p >= 0])
"""
    )
    assert not_written(program).endswith(follows._EXTREME_ONLY)


def test_a_least_whose_arguments_move_has_no_rate() -> None:
    """B12, B31 and B37: `_change` refuses a moving least, and `_ask_held_still` asks it of each
    strict claim of what lasts, which nothing else differentiates."""
    p, one = _atom(0), _number(1)
    atoms = [
        Atom("unknown", "p"),
        Atom("follow", "low.m", members=(p,), follow=Follow(0, None, extreme=0)),
    ]
    number = _atom(1)
    with pytest.raises(Refused, match="has no rate as its arguments move"):
        _change(atoms, number, {0: one}, set())
    with pytest.raises(Refused, match="has no rate as its arguments move"):
        _ask_held_still(atoms, {0: one}, number)
    assert _change(atoms, number, {}, set()) == {}
    _ask_held_still(atoms, {}, number)


def test_a_definition_without_least_spends_nothing_more(monkeypatch: pytest.MonkeyPatch) -> None:
    """ADR 129: a file with no least or greatest never enters the new checks, and its work is
    what it was before them: 285,444 units for the ball of ADR 119, as the checker of 341aef0e2
    counts them too (the end-to-end compare holds the counts of 167 programs to the base)."""
    from test_numbers_a_motion_defines import BALL as FLIGHT

    data = written(FLIGHT)
    with recording() as spent:
        assert not certificates.check(data).problems
    assert sum(one.units for one in spent) == 285_444

    def never(*_: object) -> None:
        raise AssertionError("entered")

    monkeypatch.setattr(follows, "_check_extremes", never)
    assert not certificates.check(data).problems


# --- The prover refuses as the checker does. ---


def test_the_prover_refuses_a_least_without_a_time() -> None:
    assert problem(BALL.replace("at_time=t2", "until=c - t2 >= 0")) == follows._EXTREME_TIMED


def test_the_prover_refuses_a_formula_not_of_the_motion() -> None:
    assert problem(BALL.replace('least={"m": z}', 'least={"m": z + u}')) == follows._EXTREME_OF


def test_the_prover_refuses_a_formula_that_may_have_no_value() -> None:
    assert problem(BALL.replace('least={"m": z}', 'least={"m": sqrt(z**2 + 1)}')) == (
        follows._EXTREME_KINDS
    )


def test_the_prover_refuses_a_lasts_with_more_than_the_window() -> None:
    assert problem(
        BALL.replace("throughout=[t2 - c >= 0]", "throughout=[t2 - c >= 0, c >= 0]")
    ) == (
        "what `over_window` cites takes for true at every moment nothing but the window, exactly "
        "as the motion ends: - c + t2 >= 0"
    )


def test_the_prover_refuses_in_window_before_over_window() -> None:
    program = BALL.replace(
        'using=[whole, in_window(low, "m", at=[u, t], by=where_it_is_at_the_end)]',
        'using=[in_window(low, "m", at=[u, t], by=where_it_is_at_the_end), whole]',
    )
    assert problem(program) == (
        "low.m at these arguments has no value yet: put over_window(...) before in_window(...) in "
        "`using`"
    )


def test_the_prover_refuses_a_name_that_is_no_least() -> None:
    assert problem(BALL.replace('low.bound("m")(u, t)', 'low.bound("n")(u, t)')) == (
        "the motion low has no least or greatest named 'n': name it in least= or greatest= of "
        "follow"
    )


def test_the_prover_refuses_a_rate_of_a_moving_least() -> None:
    """The prover's chain rule refuses in the second checker's words (MA3)."""
    from totum import follow, unknown
    from totum.prover.core.unknowns import _alone

    z, w, c, u2, t2, p = (unknown(n) for n in ("z", "w", "c", "u2", "t2", "p"))
    low = follow(
        "low",
        [(z, w), (w, -1), (c, 1)],
        of=[u2, t2],
        start=[(z, 0), (w, u2), (c, 0)],
        clock=c,
        at_time=t2,
        least={"m": z},
    )
    moving = _alone(p)
    assert moving is not None
    m = low.bound("m")(p, p)
    with pytest.raises(ChemError, match="has no rate as its arguments move"):
        m.change({moving.number: p - p + 1})
    assert not m.change({}).top


CONTINUOUS = (
    BALL
    + """

eps, delta, p, q = (unknown(n) for n in ("eps", "delta", "p", "q"))


def lowest(a, b):
    return [
        over_window(low, "m", at=[a, b], by=it_stays_above_where_it_ends),
        in_window(low, "m", at=[a, b], by=where_it_is_at_the_end),
    ]


@theorem
def at_the_example():
    return show(
        (low.bound("m")(1, 2) - low.bound("m")(0, 2)) ** 2 - 9 < 0,
        using=[*lowest(1, 2), *lowest(0, 2)],
    )


@theorem(example=[eps == 3, u == 0, t == 2, p == 1, delta == 2], meets=[at_the_example])
def the_lowest_point_moves_little_with_the_throw():
    with stated("the lowest point is continuous in the speed of the throw"):
        with given(eps > 0, t > 0, delta > 0, (p - u) ** 2 - delta**2 < 0):
            return same_for_all(
                [delta],
                of=[eps, u, t],
                show=lambda: show((low.bound("m")(p, t) - low.bound("m")(u, t)) ** 2 - eps**2 < 0),
            )
"""
)


def test_continuity_in_the_start_states_with_a_least() -> None:
    """The shape of a claim that a least over a window is continuous in the start: stated, as
    `same_for_all` around `show` (ADR 110), with its example met by `over_window` and `in_window`
    at exact numbers."""
    checked = certificates.check(written(CONTINUOUS))
    assert not checked.problems, checked.problems
    [lines] = [
        lines
        for name, [lines], _ in checked.resting
        if name == "the_lowest_point_moves_little_with_the_throw"
    ]
    assert lines[2].startswith("low.m of (u2, t2) is the greatest number that z is not below")
    assert lines[3:] == [
        "given: eps > 0 and t > 0",
        "there is a number delta, made of eps, t, u alone, with which delta > 0, and all that "
        "follows is so",
        "given: delta**2 + 2 * u * p - u**2 - p**2 > 0",
        "so: eps**2 + 2 * low.m(u, t) * low.m(p, t) - low.m(u, t)**2 - low.m(p, t)**2 > 0",
    ]


def test_the_page_shows_what_the_checker_prints() -> None:
    page = Path(__file__).parents[1] / "docs/specs/every-case/least-over-a-window.md"
    text = page.read_text(encoding="utf-8")
    [program] = re.findall(r"^```python totum\n(.*?)^```", text, re.M | re.S)
    printed = re.findall(r"^```text\n(.*?)^```", text, re.M | re.S)[0]
    assert said(written(program))["its_lowest_point"] == printed.splitlines()


NOT_HELD = """
z, w, c, u2, t2, u, t = (unknown(n) for n in ("z", "w", "c", "u2", "t2", "u", "t"))
low = follow(
    "low",
    [(z, w), (w, -1), (c, 1)],
    of=[u2, t2],
    start=[(z, 0), (w, u2), (c, 0)],
    clock=c,
    at_time=t2,
    least={"m": z**2},
)


@theorem
def it_is_never_below_0():
    \"\"\"The window speaks of t2, but nothing holds it fixed: it is of any t2 at each moment.\"\"\"
    return lasts(
        low.motion, throughout=[t2 - c >= 0], always=[], never_falls=[c >= 0], so=[z**2 >= 0]
    )


@theorem
def its_least_is_not_below_0():
    with given(t >= 0):
        return show(
            low.bound("m")(u, t) >= 0,
            using=[over_window(low, "m", at=[u, t], by=it_is_never_below_0)],
        )
"""


NOT_HELD_IN_THE_RATES = """
z, c, u2, t2, u, t = (unknown(n) for n in ("z", "c", "u2", "t2", "u", "t"))
drift = follow(
    "drift", [(z, u2), (c, 1)], of=[u2, t2], start=[(z, 0), (c, 0)], clock=c, at_time=t2,
    least={"m": z**2},
)


@theorem
def it_is_never_below_0():
    \"\"\"The rate speaks of u2, but nothing holds it fixed.\"\"\"
    with given(t2 >= 0):
        return lasts(
            drift.motion, throughout=[t2 - c >= 0], always=[], never_falls=[c >= 0],
            so=[z**2 >= 0],
        )


@theorem
def its_least_is_not_below_0():
    with given(t >= 0):
        return show(
            drift.bound("m")(u, t) >= 0,
            using=[over_window(drift, "m", at=[u, t], by=it_is_never_below_0)],
        )
"""


@pytest.mark.parametrize("program", [NOT_HELD, NOT_HELD_IN_THE_RATES])
def test_a_cited_theorem_that_does_not_hold_an_argument_fixed_is_refused_by_the_prover(
    program: str,
) -> None:
    """The checker asks the fixed numbers of what `over` cites to be the arguments that are in it
    (`follow_steps._cited`); the prover asks the same, in its words, before it writes the file:
    of an argument in the window, and of one in the rates."""
    assert problem(program) == (
        "what `over_window` cites holds other numbers fixed than the arguments of the motion"
    )


def test_a_claim_with_no_side_is_refused() -> None:
    """B38: a claim with != at the moment says nothing on one side of the number."""

    def change(st: Data, data: Data) -> None:
        [inside] = steps(st, "inside")
        other = "where_it_is_at_the_end_and_after_the_start"
        inside[4] = number_of(data, other)
        inside[5] = names_in(data, other, ["z", "w", "c", "u2", "t2"])
        inside[8] = 1

    assert forged(written(BALL), "its_lowest_point", change) == (
        "`inside` takes a claim with >=, > or =="
    )


@pytest.mark.parametrize("word", ["over", "inside"])
def test_a_claim_that_is_not_there_is_refused(word: str) -> None:
    def change(st: Data, _: Data) -> None:
        steps(st, word)[0][8] = 99

    assert forged(written(BALL), "its_lowest_point", change) == "it says no such thing"


def test_names_that_swap_the_clock_with_another_unknown_are_refused() -> None:
    """The clock and the other unknowns are matched by their rates as written, before the clock
    of the lasts_for is compared: a clock has the rate 1 and is in no other rate, so the compare of
    the clock itself (and of its start at 0) is a guard behind `_cited`, as in `ends`."""

    def change(st: Data, data: Data) -> None:
        [inside] = steps(st, "inside")
        inside[5] = names_in(data, "where_it_is_at_the_end", ["z", "c", "w", "u2", "t2"])

    assert forged(written(BALL), "its_lowest_point", change).startswith(
        "what `inside` cites is about another motion, as written"
    )


def test_over_cites_a_lasts_and_inside_a_lasts_for() -> None:
    def over(st: Data, data: Data) -> None:
        [step] = steps(st, "over")
        step[4] = number_of(data, "where_it_is_at_the_end")

    def inside(st: Data, data: Data) -> None:
        [step] = steps(st, "inside")
        step[4] = number_of(data, "it_stays_above_where_it_ends")

    data = written(BALL)
    assert forged(data, "its_lowest_point", over) == (
        "`over` cites a lasts about the motion, with no events, no `when`, and no derivatives in "
        "its start"
    )
    assert forged(data, "its_lowest_point", inside).startswith("what `inside` cites takes")


@pytest.mark.parametrize(("word", "part"), [("over", 6), ("over", 7), ("inside", 6), ("inside", 7)])
def test_what_the_cited_statement_needs_is_shown(word: str, part: int) -> None:
    """What the cited statement is given at A, and its start at the definition's start, are each
    a fact here: else a `lasts` given t2 - 2 u2 >= 0 would speak of throws that do not meet it."""

    def change(st: Data, _: Data) -> None:
        [step] = steps(st, word)
        step[part][0] = step[13 - part][-1]

    assert forged(written(BALL), "its_lowest_point", change) == "a claim that is needed is missing"


def test_a_claim_with_greater_or_equal_at_the_moment_gives_no_strict_fact() -> None:
    """`inside` gives `>` only from a strict claim: the kind of its fact is the checker's."""

    def change(st: Data, _: Data) -> None:
        st["always"][0][0] = ">"
        for step in st["proofs"][0][-3:]:
            step[1] = ">"

    assert forged(written(BALL), "it_is_not_below_where_it_ends", change) == (
        "the parts may add up to zero, or to more than that"
    )


ROOTED = """
w, s, w1, h1, a, h = (unknown(n) for n in ("w", "s", "w1", "h1", "a", "h"))
grow = follow(
    "grow", [(w, w**2), (s, 1)], of=[w1, h1], start=[(w, w1), (s, 0)], clock=s, at_time=h1,
    least={"low": w},
)


@theorem
def it_never_falls_far():
    return lasts(
        grow.motion, always=[], never_falls=[w - w1 >= 0], so=[w - w1 + sqrt(1 + w1**2) >= 0]
    )


@theorem
def its_least_is_not_far_below():
    with given(h >= 0):
        return show(
            grow.bound("low")(a, h) - a + sqrt(1 + a**2) >= 0,
            using=[over_window(grow, "low", at=[a, h], by=it_never_falls_far)],
        )
"""


def test_the_other_side_has_a_value_before_the_step() -> None:
    """B18: c(A) of the root claim holds sqrt(1 + a^2), which nothing gave a value yet."""

    def change(st: Data, _: Data) -> None:
        steps(st, "over")[0][8] = 1
        w1 = next(n for n, one in enumerate(st["atoms"]) if one.get("name") == "w1")
        # The root of the definition's own argument, which the claim is made of here.
        st["atoms"].append({"root": [["1", []], ["1", [[w1, 2]]]]})

    assert forged(written(ROOTED), "its_least_is_not_far_below", change) == (
        "it uses what may have no value"
    )


# --- What the code review found (W5-Q1-code-review.md). ---


TICKS = """
x, k, z, c, h2, h = (unknown(n) for n in ("x", "k", "z", "c", "h2", "h"))
d = follow(
    "d", [(x, 1), (k, 0), (z, 0), (c, 1)], of=[h2],
    start=[(x, 0), (k, 0), (z, 0), (c, 0)], clock=c, at_time=h2, least={"m": z},
)
tick = event(
    [(x, 0), (k, k + 1), (z, z - 1)], first=x - 1 >= 0,
    example=[x == 1, k == 0, z == 0, c == 1, h2 == 3],
)


@theorem
def it_stays():
    return lasts(d.motion, always=[], never_falls=[z >= 0, -z >= 0])


@theorem
def it_ticks():
    \"\"\"With the event, z falls by one at x = 1: of the motion with jumps, which the definition's
    is not.\"\"\"
    with given(h2 - 3 >= 0):
        return lasts_for(
            h2, d.motion, clock=c,
            box=[(x, 0, 1), (k, 0, h2), (z, -h2, 0)],
            at_end=[1 - h2 - z >= 0],
            never_falls=[x >= 0, k >= 0, x + k - c >= 0, c - x - k >= 0, c >= 0]
            + [z + k >= 0, -z - k >= 0],
            events=[tick],
        )


@theorem
def false_claim():
    \"\"\"False: z stays 0 on the definition's motion, so d.m(h) is 0.\"\"\"
    with given(h - 3 >= 0):
        return show(
            d.bound("m")(h) + 2 <= 0,
            using=[
                over_window(d, "m", at=[h], by=it_stays),
                in_window(d, "m", at=[h], by=it_ticks),
            ],
        )
"""


LIFTED = """
x, k, z, c, h2, h = (unknown(n) for n in ("x", "k", "z", "c", "h2", "h"))
d = follow(
    "d", [(x, 1), (k, 0), (z, -1), (c, 1)], of=[h2],
    start=[(x, 0), (k, 0), (z, 0), (c, 0)], clock=c, at_time=h2, least={"m": z},
)
tick = event(
    [(x, 0), (k, k + 1), (z, z + 1)], first=x - 1 >= 0,
    example=[x == 1, k == 0, z == -1, c == 1, h2 == 3],
)


@theorem
def it_is_lifted():
    return lasts(
        d.motion, throughout=[h2 - c >= 0], always=[], never_falls=[z + x >= 0, -z - x >= 0],
        events=[tick], so=[x <= 1, z + 1 >= 0],
    )


@theorem
def false_claim():
    \"\"\"False: with no event z falls at the rate 1, so d.m(h) is -h.\"\"\"
    with given(h - 3 >= 0):
        return show(d.bound("m")(h) + 1 >= 0, using=[over_window(d, "m", at=[h], by=it_is_lifted)])
"""


def written_with_events(program: str, monkeypatch: pytest.MonkeyPatch) -> Data:
    """A file that the prover refuses, written with its refusal of events taken away, and of a
    cited theorem that does not hold each argument in it fixed: so that the second checker is shown
    to refuse it on its own."""
    import dataclasses

    from totum.prover.motions import extremes as prover

    asked = prover._ask_about

    def lax(d: Any, shown: Any, word: str, window: bool) -> None:
        held = shown.fixed | {one.number for one in d.arguments}
        asked(d, dataclasses.replace(shown, events=(), fixed=held), word, window)

    monkeypatch.setattr(prover, "_ask_about", lax)
    return written_now(program)


def test_inside_refuses_a_lasts_for_with_an_event(monkeypatch: pytest.MonkeyPatch) -> None:
    """B1 of the code review: the end of a lasts_for with an event is of the motion after its
    jumps, and the definition's motion has none."""
    data = written_with_events(TICKS, monkeypatch)
    problems = certificates.check(data).problems
    assert problems == [
        "false_claim: `inside` cites a lasts_for of a motion without events, as the motion of a "
        "definition has none"
    ]


def test_over_refuses_a_lasts_with_an_event(monkeypatch: pytest.MonkeyPatch) -> None:
    data = written_with_events(LIFTED, monkeypatch)
    # The lasts holds the argument fixed, as `over` asks of what it cites.
    lifted = statement(data, "it_is_lifted")
    lifted["fixed"] = [n for n, one in enumerate(lifted["atoms"]) if one.get("name") == "h2"]
    assert certificates.check(data).problems == [
        "false_claim: `over` cites a lasts about the motion, with no events, no `when`, and no "
        "derivatives in its start"
    ]


def test_the_prover_refuses_events_in_the_words_of_each_step() -> None:
    assert problem(TICKS) == (
        "`in_window` cites a lasts_for of a motion without events, as the motion of a definition "
        "has none"
    )
    assert problem(LIFTED) == (
        "`over_window` cites a lasts about the motion, with no events, no `when`, and no "
        "derivatives in its start"
    )


STRICT = """
w, s, w1, h1, a, h = (unknown(n) for n in ("w", "s", "w1", "h1", "a", "h"))
grow = follow(
    "grow", [(w, w**2), (s, 1)], of=[w1, h1], start=[(w, w1), (s, 0)], clock=s, at_time=h1,
    least={"low": exp(-w)},
)


@theorem
def it_stays_above_zero():
    return lasts(grow.motion, always=[exp(-w) > 0])


@theorem
def its_least_is_not_below_zero():
    with given(h >= 0):
        return show(
            grow.bound("low")(a, h) >= 0,
            using=[over_window(grow, "low", at=[a, h], by=it_stays_above_zero)],
        )
"""


def test_a_strict_claim_over_a_window_that_runs_off_gives_no_strict_fact() -> None:
    """B7, through the second checker, at a claim that is false: w runs off at 1/a, and e^-w goes
    to 0 there, so grow.low(1, 2) is 0. A file that says it is above 0 is refused."""

    def change(st: Data, _: Data) -> None:
        st["always"][0][0] = ">"
        for step in st["proofs"][0][-3:]:
            if step[0] == "sum":
                step[1] = ">"

    assert forged(written(STRICT), "its_least_is_not_below_zero", change) == (
        "the parts may add up to zero, or to more than that"
    )


TWO = (
    BALL.replace('least={"m": z},', 'least={"m": z},\n    greatest={"top": z},').replace(
        'm = low.bound("m")(u, t)', 'top = low.bound("top")(u, t)\nm = low.bound("m")(u, t)'
    )
    + """

@theorem
def it_stays_below_its_top():
    return lasts(low.motion, always=[], never_falls=kept, so=[u2**2 / 2 - z >= 0])


@theorem
def its_top_is_not_below_its_bottom():
    \"\"\"The greatest is written first, so that its atom comes before the least's.\"\"\"
    with given(u >= 0, t - 2 * u >= 0, t > 0):
        return show(
            top - m >= 0,
            using=[whole, over_window(low, "top", at=[u, t], by=it_stays_below_its_top)],
        )
"""
)


def test_each_step_finds_its_own_least_or_greatest() -> None:
    """`over` of the least gives its facts to the least's atom, not to the greatest's, which the
    file lists first (the code review's M11)."""
    data = written(TWO)
    st = statement(data, "its_top_is_not_below_its_bottom")
    places = [one["follow"][4] for one in st["atoms"] if len(one.get("follow", [])) == 5]
    assert places == [1, 0]
    assert (
        said(data)["its_top_is_not_below_its_bottom"][-1] == "so: low.top(u, t) - low.m(u, t) >= 0"
    )


def test_a_formula_of_a_least_is_not_one_of_a_greatest() -> None:
    """The code review's M15: `Placed` compares an atom that holds such a number by `_Keys`, so e
    to a least there stands only for e to the same least here, not for e to a greatest of the
    same definition, name and arguments. A bare atom is keyed by `_same_number` too."""
    key = ("definition",)
    atoms = [
        Atom("unknown", "u"),
        Atom(
            "follow",
            "low.m",
            members=(_atom(0),),
            follow=Follow(0, None, key=key, extreme=0, extreme_key=("m", True)),
        ),
        Atom(
            "follow",
            "low.m",
            members=(_atom(0),),
            follow=Follow(0, None, key=key, extreme=1, extreme_key=("m", False)),
        ),
        Atom("exp", of=_atom(1)),
        Atom("exp", of=_atom(2)),
    ]
    keys = _Keys(atoms)
    assert keys.formula(_atom(3)) != keys.formula(_atom(4))
    assert keys.formula(_atom(3)) == _Keys(atoms).formula(_atom(3))


STILL = """
z, s, z1, t1, a, t = (unknown(n) for n in ("z", "s", "z1", "t1", "a", "t"))
still = follow(
    "still", [(z, 0), (s, 1)], of=[z1, t1], start=[(z, z1), (s, 0)], clock=s, at_time=t1,
    least={"m": z},
)


@theorem
def it_stays():
    return lasts(
        still.motion, always=[], never_falls=[z - z1 >= 0, z1 - z >= 0], so=[z - z1 - 1 != 0]
    )


@theorem
def its_least():
    with given(t >= 0):
        return show(
            still.bound("m")(a, t) - a >= 0,
            using=[over_window(still, "m", at=[a, t], by=it_stays)],
        )
"""


def test_over_refuses_a_claim_with_no_side() -> None:
    """z - z1 - 1 != 0 holds at every moment of a motion that stays at z1, and says nothing of
    which side z is on: with it, `over` would give m >= a + 1, where m is a."""

    def change(st: Data, _: Data) -> None:
        steps(st, "over")[0][8] = 2

    assert forged(written(STILL), "its_least", change) == "`over` takes a claim with >=, > or =="


ROOT = """
x, s, x1, t1, a, t = (unknown(n) for n in ("x", "s", "x1", "t1", "a", "t"))
rooted = follow(
    "rooted", [(x, 0), (s, 1)], of=[x1, t1], start=lambda: [(x, sqrt(x1)), (s, 0)], clock=s,
    at_time=t1, least={"m": x}, where=[x1 > 0],
)


@theorem
def it_stays_at_its_root():
    with given(x1 > 0):
        return lasts(rooted.motion, always=[], never_falls=[x - sqrt(x1) >= 0])


@theorem
def its_least_is_its_root():
    with given(a > 0, t >= 0):
        return show(
            rooted.bound("m")(a, t) - sqrt(a) >= 0,
            using=[over_window(rooted, "m", at=[a, t], by=it_stays_at_its_root)],
        )
"""


def test_over_asks_that_the_start_has_a_value() -> None:
    """`values` of `over`, as of `ends` (ADR 126): the start sqrt(x1) needs x1 > 0 at A."""

    def change(st: Data, _: Data) -> None:
        [over] = steps(st, "over")
        over[10] = [over[9]]

    assert forged(written(ROOT), "its_least_is_its_root", change) == (
        "the start or the time may have no value at these arguments: show that each root and log "
        "there is of what is above zero, and each one over something of what is not zero"
    )


# --- With the other pieces of wave 6: derivatives of order K (ADR 149, 151) and premises at
# every point around a claim about numbers (ADR 150). ---

BALL_OF_ORDER_TWO = BALL.replace('least={"m": z},', 'least={"m": z},\n    order=2,')


def test_a_least_of_a_motion_of_order_two_has_no_derivative_said() -> None:
    """A motion of order 2 with a least: the order is said of its numbers at the end alone, and
    the least's line is the one of order 1, as no derivative of it is said or read."""
    assert BALL_OF_ORDER_TWO != BALL
    first = said(written(BALL))["its_lowest_point"]
    second = said(written(BALL_OF_ORDER_TWO))["its_lowest_point"]
    order = (
        "; low.z, low.w, low.c have derivatives in their arguments through order 2 wherever they "
        "have a value"
    )
    assert [line.removesuffix(order) for line in second] == first
    assert sum(line.endswith(order) for line in second) == 1
    assert any(line.startswith("low.m of (u2, t2) is the greatest number") for line in second)


@pytest.mark.parametrize(("order", "most"), [(2, 1), (2, 2), (3, 1), (3, 3)])
def test_a_bound_on_partials_of_a_least_is_refused_at_any_order(order: int, most: int) -> None:
    """A least of a motion of order K is in no template at any b <= K: `_NO_EXTREME` is asked
    before the order rules, whose test of a tangent reads an unknown that a least lacks."""
    data = copy.deepcopy(written(BALL))
    st = statement(data, "its_lowest_point")
    for one in st["follows"]:
        one["order"] = order
    atoms = st["atoms"]
    number = next(n for n, one in enumerate(atoms) if len(one.get("follow", [])) == 5)
    u, t = (next(n for n, one in enumerate(atoms) if one.get("name") == name) for name in "ut")
    at_slots = copy.deepcopy(atoms[number])
    first = len(atoms)
    at_slots["follow"][2] = [[["1", [[first, 1]]]], [["1", [[first + 1, 1]]]]]
    atoms += [{"name": "us"}, {"name": "ts"}, at_slots]
    atoms.append(
        {
            "partials": {
                "slots": [first, first + 1],
                "of": [0],
                "orders": [0, most],
                "formulas": [[["1", [[first + 2, 1]]]]],
                "at": [[["1", [[u, 1]]]], [["1", [[t, 1]]]]],
            }
        }
    )
    st["always"] = [[">=", [["1", [[u, 1]]], ["-1", [[first + 3, 1]]]]]]
    st.pop("construction", None)
    problems = certificates.check(add_normalized_construction(data)).problems
    mine = [one for one in problems if one.startswith("its_lowest_point: ")]
    assert mine == ["its_lowest_point: " + bounded_partials._NO_EXTREME]


def test_the_prover_refuses_a_bound_of_a_least_of_a_motion_of_order_two() -> None:
    program = (
        BALL_OF_ORDER_TWO
        + """
C = unknown("C")


@theorem
def its_least_has_small_slopes():
    with stated("the least has small slopes"):
        return show(partials_at_most(low.bound("m")(u, t), of=[u], orders=(0, 1), bound=C))
"""
    )
    assert problem(program) == (
        "low.m(u_slot, t_slot): a least or greatest over a window has no rate as its arguments "
        "move: it need not be differentiable, nor continuous"
    )


@pytest.mark.parametrize("order", [2, 3])
def test_a_motion_of_order_k_whose_rates_hold_a_least_is_refused(order: int) -> None:
    """A least of an inner motion of order K in the rates of an outer of order K: ADR 145's check
    of a held number asks `extreme is None` before the order rules of ADR 151 read it."""
    program = """
y, v, s, y1, v1 = (unknown(n) for n in ("y", "v", "s", "y1", "v1"))
rise = follow(
    "rise", [(y, v), (v, -1), (s, 1)], of=[y1, v1], start=[(y, 0), (v, v1), (s, 0)], clock=s,
    at_time=y1, order=ORDER,
)
p, q, d, e, p1, q1, a, b = (unknown(n) for n in ("p", "q", "d", "e", "p1", "q1", "a", "b"))
drift = follow(
    "drift",
    [(p, 0), (q, 0), (d, rise.end(y)(p, q)), (e, 1)],
    of=[p1, q1],
    start=[(p, p1), (q, q1), (d, 0), (e, 0)],
    clock=e,
    at_time=1,
    order=ORDER,
)


@theorem
def it_drifts():
    with stated("the drift gathers the height"):
        return goes(
            [(a, 0), (b, 0)],
            [b > 0],
            [ending("it is the height", says(always=[drift.end(d)(a, b) >= 0]))],
            example=[a == 1, b == 1],
        )
""".replace("ORDER", str(order))

    def change(st: Data, _: Data) -> None:
        inner = st["follows"][0]
        assert inner["order"] == order
        inner["extremes"] = [["m", "least", [["1", [[inner["unknowns"][0], 1]]]]]]
        own = set(st["follows"][1]["unknowns"])
        for one in st["atoms"]:
            follow = one.get("follow")
            if follow is not None and follow[0] == 0 and follow[2][0][0][1][0][0] in own:
                one["follow"] = [0, None, follow[2], None, 0]

    assert forged(written(program), "it_drifts", change) == follows._EXTREME_IN_RATES


LEAST_UNDER_A_PREMISE = """
q9, eps = unknown("q9"), unknown("eps")
G = field("G", "1", of=[q9], order=1)


@theorem
def its_least_is_below_a_small_push():
    with given(u >= 0, t - 2 * u >= 0, eps > 0):
        with everywhere([G(q9)**2 <= eps**2], at=[q9], example=[(G, 0)]):
            return show(eps**2 - G(u)**2 - m >= 0, using=[whole])
"""


def test_a_least_is_shown_under_a_premise_at_every_point() -> None:
    """The premise is about a field, which the window's motion holds none of (ADR 148): the
    least's facts come from `over`, the field's from the premise, and both checkers take it."""
    words = said(written(BALL + LEAST_UNDER_A_PREMISE))["its_least_is_below_a_small_push"]
    assert words[0] == "field G of (q9) through order 1, defined at every point"
    assert words[3].startswith("low.m of (u2, t2) is the greatest number that z is not below")
    assert words[4:] == [
        "at every point q9: eps**2 - G(q9)**2 >= 0",
        "given: u >= 0 and -2 * u + t >= 0 and eps > 0",
        "so: eps**2 - low.m(u, t) - G(u)**2 >= 0",
    ]


@pytest.mark.parametrize("name", ["u2", "t2", "z", "w", "c"])
def test_a_premise_names_no_number_of_a_window(name: str) -> None:
    """The window's moment is the clock of its motion, and its formula is made of the motion's
    unknowns and arguments: each is bound by the definition, so no premise names it as a number
    that never changes (ADR 150's (c)). A least binds no name of its own beside them."""
    data = copy.deepcopy(written(BALL + LEAST_UNDER_A_PREMISE))
    st = statement(data, "its_least_is_below_a_small_push")
    [number] = [n for n, one in enumerate(st["atoms"]) if one.get("name") == name]
    [premise] = st["everywhere"]
    premise["claims"][0][1].append(["1", [[number, 2]]])
    assert forged(data, "its_least_is_below_a_small_push", lambda *_: None) == (
        "a premise at every point is about what never changes"
    )
    program = LEAST_UNDER_A_PREMISE.replace("G(q9)**2 <= eps**2", f"G(q9)**2 <= {name}**2")
    program = program.replace("eps**2 - G(u)**2 - m >= 0", "-m >= 0")
    assert problem(BALL + program) == "a premise at every point is about what never changes"


POINT_OF_A_DEFINITION = (
    "a point of a premise is no unknown or argument of a motion that defines numbers: name it apart"
)


@pytest.mark.parametrize("name", ["u2", "t2", "z", "w", "c"])
def test_a_point_of_a_premise_is_no_number_of_a_window(name: str) -> None:
    """Review C1: at a point that is an unknown, an argument or the clock of the window's motion,
    the words would bind the name twice, "motion low of (u2, t2)" and "at every point u2", as at
    the variable of an integral (ADR 150). Both checkers refuse it in one text."""
    program = LEAST_UNDER_A_PREMISE.replace("G(q9)**2", f"G({name})**2")
    program = program.replace("at=[q9]", f"at=[{name}]").replace("eps**2 - G(u)**2 - m", "-m")
    assert problem(BALL + program) == POINT_OF_A_DEFINITION

    def change(st: Data, _: Data) -> None:
        [number] = [n for n, one in enumerate(st["atoms"]) if one.get("name") == name]
        st["everywhere"][0]["at"] = [number]

    data = written(BALL + LEAST_UNDER_A_PREMISE)
    assert forged(data, "its_least_is_below_a_small_push", change) == POINT_OF_A_DEFINITION

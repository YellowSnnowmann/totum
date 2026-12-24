"""Derivatives in the start: `tangent`, and what `joined` then says and the second checker asks.

ADR 116 made them; ADR 125 writes them as `in_start` and prints one line for their rates. The
higher orders and the moved numbers are tested in `test_higher_derivatives_in_the_start.py`.
"""

import copy
import json
import re
from pathlib import Path
from textwrap import dedent
from typing import Any

import pytest

from totum import certificates
from totum.checking.checker import check
from totum.prover.witness.book import Book


def written(program: str) -> dict[str, Any]:
    """The proofs of a program, as another program would read them from a file."""
    result = check("from totum import *\n" + dedent(program), "tangent.totum.py")
    assert result.ok, result.problems
    book = Book()
    assert all([book.add(one) for one in result.theorems])
    found: dict[str, Any] = json.loads(json.dumps(book.data()))
    return found


def said(data: dict[str, Any]) -> dict[str, list[str]]:
    checked = certificates.check(data)
    assert not checked.problems, checked.problems
    return {name: lines for name, [lines] in checked.theorems}


def why(data: dict[str, Any]) -> str:
    problems = certificates.check(data).problems
    assert problems, "it was accepted"
    return problems[0]


def refused(program: str) -> list[str]:
    result = check("from totum import *\n" + dedent(program), "tangent.totum.py")
    assert not result.ok
    return [problem.message for problem in result.problems]


def atom(statement: dict[str, Any], name: str) -> int:
    return next(n for n, one in enumerate(statement["atoms"]) if one.get("name") == name)


def rate(statement: dict[str, Any], number: int) -> list[Any]:
    return next(of for one, of in statement["rates"] if one == number)


SWING = """
q, w, u, z, t = unknown("q"), unknown("w"), unknown("u"), unknown("z"), unknown("t")
swing = tangent([(q, w), (w, -sin(q)), (t, 1)], along=[(q, u), (w, z)], direction=[1, 0])

@theorem
def grows_at_most():
    return lasts(swing, always=[], never_falls=[1 - (u**2 + z**2) * exp(-2 * t) >= 0])

@theorem
def sensitivity():
    return joined([grows_at_most], swing, always=[exp(2 * t) - u**2 - z**2 >= 0], start=[t == 0])
"""


SPRING = """
x, v, dx, dv = unknown("x"), unknown("v"), unknown("dx"), unknown("dv")
k = unknown("k", above=0)
spring = tangent([(x, v), (v, -k * x)], along=[(x, dx), (v, dv)], direction=[1, 0])

@theorem
def kept():
    return lasts(
        spring, always=[], never_falls=[k * dx**2 + dv**2 - k >= 0, k - k * dx**2 - dv**2 >= 0]
    )

@theorem
def it_swings_as_the_spring():
    return joined([kept], spring, always=[k * dx**2 + dv**2 - k == 0])
"""


@pytest.fixture(scope="module")
def swing() -> dict[str, Any]:
    return written(SWING)


@pytest.fixture(scope="module")
def spring() -> dict[str, Any]:
    return written(SPRING)


def last(data: dict[str, Any]) -> dict[str, Any]:
    statement: dict[str, Any] = data["statements"][-1]
    return statement


def along(statement: dict[str, Any]) -> list[Any]:
    """The pairs of the one direction of a statement: each tracked unknown and its formula."""
    found: list[Any] = statement["in_start"]["moves"][0]["along"]
    return found


def pairs(statement: dict[str, Any]) -> list[Any]:
    """The pairs of the one block of the first order: each tracked unknown and its derivative."""
    found: list[Any] = statement["in_start"]["blocks"][0][1]
    return found


RATES_LINE = (
    "change at the rates that make them the derivatives that the line after the start says (the "
    "checker works them out from the rates above)"
)


# --- What it says. ---


def test_the_tangent_of_a_spring_obeys_the_spring_and_is_said_to_be_a_derivative(
    spring: dict[str, Any],
) -> None:
    lines = said(spring)["it_swings_as_the_spring"]
    assert lines == [
        "x changes at the rate v",
        "v changes at the rate -x * k",
        f"dx, dv {RATES_LINE}",
        "k never changes",
        "given: k > 0",
        "at first: dx - 1 == 0 and dv == 0",
        "so, at each moment, these are derivatives at h = 0 of x, v at the same time after a start"
        " moved by h times (1, 0) from where it is, with all else as it was: dx, dv once in h",
        "so, from then on: -k + k * dx**2 + dv**2 == 0",
    ]


def test_a_pendulum_changes_with_its_start_at_most_as_e_to_the_time(
    swing: dict[str, Any],
) -> None:
    lines = said(swing)["sensitivity"]
    assert lines == [
        "q changes at the rate w",
        "w changes at the rate -sin(q)",
        "t changes at the rate 1",
        f"u, z {RATES_LINE}",
        "at first: u - 1 == 0 and z == 0 and t == 0",
        "so, at each moment, these are derivatives at h = 0 of q, w at the same time after a start"
        " moved by h times (1, 0) from where it is, with all else as it was: u, z once in h",
        "so, from then on: -u**2 - z**2 + exp(2 * t) >= 0",
    ]
    # The rates that are not printed are in the file, as the prover worked them out.
    statement = last(swing)
    assert len(rate(statement, atom(statement, "z"))) == 1


def test_only_joined_says_what_the_tangent_is(swing: dict[str, Any]) -> None:
    lines = said(swing)["grows_at_most"]
    assert not any("derivatives at h = 0" in line for line in lines)
    assert "in_start" not in swing["statements"][0]
    assert "z changes at the rate -u * cos(q)" in lines


def test_the_same_rates_written_out_say_the_same_but_not_that_they_are_derivatives(
    swing: dict[str, Any],
) -> None:
    """A motion written out by hand prints its rates: the derivatives' print one line instead,
    and the line after the start is added."""
    by_hand = SWING.replace(
        "swing = tangent([(q, w), (w, -sin(q)), (t, 1)], along=[(q, u), (w, z)], direction=[1, 0])",
        "swing = [(q, w), (w, -sin(q)), (t, 1), (u, change(w, [(q, u), (w, z)])),"
        " (z, change(-sin(q), [(q, u), (w, z)]))]",
    ).replace("start=[t == 0]", "start=[u == 1, z == 0, t == 0]")
    plain = said(written(by_hand))["sensitivity"]
    lines = said(swing)["sensitivity"]
    assert "in_start" not in last(written(by_hand))
    assert [line for line in plain if not line.startswith(("u changes", "z changes"))] == [
        line for line in lines if "derivatives" not in line
    ]


def test_a_decay_with_a_root_has_the_tangent_that_the_checker_works_out() -> None:
    data = written(
        """
        x, y, dx, dy = unknown("x"), unknown("y"), unknown("dx"), unknown("dy")
        pull = tangent(
            [(x, y), (y, -x / sqrt(x**2 + 1)**3)], along=[(x, dx), (y, dy)], direction=[0, 1]
        )

        @theorem
        def it_is_a_derivative():
            return joined([], pull, always=[dx**2 >= 0])
        """
    )
    lines = said(data)["it_is_a_derivative"]
    assert lines[2] == f"dx, dy {RATES_LINE}"
    assert lines[3] == "at first: dx == 0 and dy - 1 == 0"
    assert "by h times (0, 1)" in lines[4]
    statement = last(data)
    assert ["3", [[0, 2], [3, 5], [atom(statement, "dx"), 1]]] in rate(
        statement, atom(statement, "dy")
    )


def test_one_pair_is_said_alone() -> None:
    data = written(
        """
        x, dx = unknown("x"), unknown("dx")
        decay = tangent([(x, -x / (1 + x**2))], along=[(x, dx)], direction=[2])

        @theorem
        def it_is_a_derivative():
            return joined([], decay, always=[dx**2 >= 0])
        """
    )
    lines = said(data)["it_is_a_derivative"]
    assert lines[1] == (
        "dx changes at the rate that makes it the derivative that the line after the start says"
        " (the checker works it out from the rates above)"
    )
    assert lines[3] == (
        "so, at each moment, these are derivatives at h = 0 of x at the same time after a start"
        " moved by h times 2 from where it is, with all else as it was: dx once in h"
    )


def test_a_forced_spring_has_the_free_tangent_and_its_clock_starts_as_before() -> None:
    """The other wave of the clock is written, as the checker differentiates cos(t) along t."""
    data = written(
        """
        x, v, dx, dv, t = (unknown(n) for n in ["x", "v", "dx", "dv", "t"])
        forced = tangent(
            [(x, v), (v, -x + cos(t)), (t, 1)], along=[(x, dx), (v, dv)], direction=[1, 0]
        )

        @theorem
        def it_is_a_derivative():
            return joined([], forced, always=[dx**2 >= 0])
        """
    )
    statement = last(data)
    assert rate(statement, atom(statement, "dv")) == [["-1", [[atom(statement, "dx"), 1]]]]
    assert any(one.get("sin") is not None for one in statement["atoms"])


# --- What the second checker refuses. ---


def test_a_false_tangent_rate_is_refused(swing: dict[str, Any]) -> None:
    data = copy.deepcopy(swing)
    statement = last(data)
    z = atom(statement, "z")
    for coefficient in rate(statement, z):
        coefficient[0] = str(-int(coefficient[0]))
    assert why(data) == (
        "sensitivity: the rate of a derivative in the start is not the derivative of the rates "
        "along it"
    )


def test_a_tangent_that_starts_elsewhere_is_refused(swing: dict[str, Any]) -> None:
    data = copy.deepcopy(swing)
    along(last(data))[0][1] = [["2", []]]
    assert why(data) == "sensitivity: a derivative in the start does not start at its direction"


def test_a_direction_that_moves_is_refused(swing: dict[str, Any]) -> None:
    data = copy.deepcopy(swing)
    statement = last(data)
    along(statement)[1][1] = [["1", [[atom(statement, "t"), 1]]]]
    assert why(data) == "sensitivity: a direction is made of what never changes"


def test_a_motion_that_leans_on_its_tangent_is_refused(swing: dict[str, Any]) -> None:
    data = copy.deepcopy(swing)
    statement = last(data)
    rate(statement, atom(statement, "w")).append(["1", [[atom(statement, "u"), 1]]])
    assert why(data) == "sensitivity: the motion leans on a derivative in its start"


def test_an_unknown_that_is_not_fixed_is_refused(spring: dict[str, Any]) -> None:
    data = copy.deepcopy(spring)
    last(data)["fixed"] = []
    assert why(data) == (
        "it_swings_as_the_spring: an unknown in the rates has no rate and is not fixed, so there "
        "is no derivative in the start"
    )


def test_a_clock_that_changes_with_the_start_is_refused(swing: dict[str, Any]) -> None:
    data = copy.deepcopy(swing)
    statement = last(data)
    rate(statement, atom(statement, "t")).append(["1", [[atom(statement, "q"), 1]]])
    assert why(data) == (
        "sensitivity: an unknown that the start does not move changes with one that it does"
    )


def test_a_root_of_the_clock_whose_derivative_is_not_written_is_refused(
    swing: dict[str, Any],
) -> None:
    """x sqrt(t) has no derivative in t where t is 0, and nothing says that t is not 0 there."""
    data = copy.deepcopy(swing)
    statement = last(data)
    t = atom(statement, "t")
    statement["atoms"] += [{"root": [["1", [[t, 1]]]]}]
    root = len(statement["atoms"]) - 1
    statement["atoms"] += [{"inverse": [["1", [[root, 1]]]]}]
    rate(statement, atom(statement, "w")).append(["1", [[root, 1]]])
    assert why(data) == MOTION_ITSELF.replace("it:", "sensitivity:", 1)


def p(*terms: tuple[int, dict[int, int]]) -> list[Any]:
    """A polynomial as the file writes it, from (coefficient, {atom: power}) pairs."""
    return [[str(c), [[a, n] for a, n in sorted(m.items())]] for c, m in terms]


def by_hand(
    atoms: list[Any], rates: list[Any], fixed: list[int], tangent: list[Any], start: list[Any]
) -> dict[str, Any]:
    """`tangent` is in the form of ADR 116, `[[x, vx, d], ...]`, which is still read."""
    """A `joined` with no links that shows `0 >= 0`, written by hand, with each start as given."""
    construction: list[Any] = [["always", 0, [["number", "0"]]]]
    for n, (_, made) in enumerate(start):
        construction.append(["start", n, made])
    statement = {
        "rule": "joined",
        "atoms": atoms,
        "rates": rates,
        "fixed": fixed,
        "tangent": tangent,
        "at_once": False,
        "links": [],
        "proofs": [[["sum", ">=", [], []]]],
        "given": [],
        "always": [[">=", []]],
        "goal": [],
        "throughout": [],
        "start": [claim for claim, _ in start],
        "construction": construction,
        "witness": [],
    }
    return {
        "format": 2,
        "theorems": [{"name": "it", "file": "", "shows": [0]}],
        "statements": [statement],
    }


MOTION_ITSELF = (
    "it: the rates may have no derivative where the motion goes: what that needs is not in the "
    "rates of the motion itself"
)


def test_a_tangent_rate_with_an_integral_that_holds_a_missing_derivative_is_refused() -> None:
    """o' = sqrt(o) from 0 does not have one motion, and nothing keeps sqrt(o) from 0.

    One over sqrt(o) is inside an integral of the rate of v, times a factor that vanishes, so it
    would be found in the rates without the rates needing it to have a value.
    """
    x, v, o, r, ir, a, b, _, _, i = range(10)
    atoms = [
        {"name": "x"},
        {"name": "v"},
        {"name": "o"},
        {"root": p((1, {o: 1}))},
        {"inverse": p((1, {r: 1}))},
        {"name": "a"},
        {"name": "b"},
        {"root": p((1, {a: 1}))},
        {"root": p((1, {b: 1}))},
        {
            "integral": {
                "of": p((1, {ir: 1})),
                "antiderivative": p((2, {r: 1})),
                "by": o,
                "rates": [[o, p((1, {}))]],
                "at_from": [[o, p((1, {a: 1}))]],
                "at_to": [[o, p((1, {b: 1}))]],
            }
        },
    ]
    rates: list[Any] = [
        [x, p((1, {o: 1}))],
        [o, p((1, {r: 1}))],
        [v, p((1, {i: 1, r: 2}), (-1, {i: 1, o: 1}))],
    ]
    start = [
        (["==", p((1, {v: 1}), (-1, {}))], [["atom", v], ["number", "1"], ["neg", 1], ["+", 0, 2]]),
        (["==", p((1, {o: 1}))], [["atom", o]]),
    ]
    data = by_hand(atoms, rates, [a, b], [[x, v, p((1, {}))]], start)
    assert why(data) == (
        "it: a derivative in the start needs rates made of sums, products, roots, one over, "
        "waves, e, logs, atan, erf, Gamma of what never changes, and whole numbers"
    )
    # With a fixed unknown for the integral, its derivative is missing, and it is refused so.
    rates[2] = [v, p((1, {a: 1, r: 2}), (-1, {a: 1, o: 1}))]
    assert why(data) == MOTION_ITSELF


@pytest.mark.parametrize(
    ("at", "made"),
    [
        # From x = -1 the motion of x alone crosses 0 at t = ln 2 and goes on, but one over |x| in
        # the rate of dx would end the motion of both there, and the words would stop with it.
        (p((1, {0: 1}), (1, {})), [["atom", 0], ["number", "1"], ["+", 0, 1]]),
        # From x = 0 the flow of x' = 2 - |x| has no derivative in the start at all.
        (p((1, {0: 1})), [["atom", 0]]),
    ],
)
def test_a_tangent_that_could_end_before_the_motion_is_refused(
    at: list[Any], made: list[Any]
) -> None:
    """x' = 2 - sqrt(x^2), with dx' = -x dx / sqrt(x^2): one over the root is not in x's rate."""
    x, dx, r, ir = range(4)
    atoms = [{"name": "x"}, {"name": "dx"}, {"root": p((1, {x: 2}))}, {"inverse": p((1, {r: 1}))}]
    rates = [[x, p((2, {}), (-1, {r: 1}))], [dx, p((-1, {x: 1, ir: 1, dx: 1}))]]
    start = [
        (
            ["==", p((1, {dx: 1}), (-1, {}))],
            [["atom", dx], ["number", "1"], ["neg", 1], ["+", 0, 2]],
        ),
        (["==", at], made),
    ]
    assert why(by_hand(atoms, rates, [], [[x, dx, p((1, {}))]], start)) == MOTION_ITSELF


def test_a_tangent_rate_with_more_than_the_motion_has_is_refused() -> None:
    """x' = 2 - x, with one over sqrt(x^2) times 0 hidden in the rate of dx: refused too."""
    x, dx, r, ir = range(4)
    atoms = [{"name": "x"}, {"name": "dx"}, {"root": p((1, {x: 2}))}, {"inverse": p((1, {r: 1}))}]
    rates = [[x, p((2, {}), (-1, {x: 1}))], [dx, p((-1, {dx: 1}), (1, {ir: 1, r: 1}), (-1, {}))]]
    start = [
        (
            ["==", p((1, {dx: 1}), (-1, {}))],
            [["atom", dx], ["number", "1"], ["neg", 1], ["+", 0, 2]],
        ),
    ]
    assert why(by_hand(atoms, rates, [], [[x, dx, p((1, {}))]], start)) == (
        "it: the rate of a derivative in the start has what the rates of the motion itself do "
        "not have"
    )


def test_a_direction_made_of_a_limit_is_refused(spring: dict[str, Any]) -> None:
    data = copy.deepcopy(spring)
    statement = last(data)
    statement["atoms"].append({"name": "w"})
    w = len(statement["atoms"]) - 1
    statement["fixed"].append(w)
    statement["limits"] = [[w, [["1", [[atom(statement, "k"), 1]]]]]]
    along(statement)[0][1] = [["1", [[w, 1]]]]
    assert why(data) == "it_swings_as_the_spring: a direction is made of what never changes"


def test_a_pair_of_an_atom_that_is_no_unknown_is_refused(swing: dict[str, Any]) -> None:
    data = copy.deepcopy(swing)
    statement = last(data)
    wave = next(n for n, one in enumerate(statement["atoms"]) if "sin" in one)
    pairs(statement)[0][0] = wave
    assert why(data) == "sensitivity: a derivative in the start is of an unknown"


def test_a_pair_that_names_an_unknown_twice_is_refused(swing: dict[str, Any]) -> None:
    data = copy.deepcopy(swing)
    statement = last(data)
    pairs(statement)[1][1] = pairs(statement)[0][1]
    assert why(data) == "sensitivity: a derivative in the start names an unknown twice"


def test_a_tangent_of_what_has_no_rate_is_refused(spring: dict[str, Any]) -> None:
    data = copy.deepcopy(spring)
    statement = last(data)
    pairs(statement)[0][0] = atom(statement, "k")
    along(statement)[0][0] = atom(statement, "k")
    assert why(data) == (
        "it_swings_as_the_spring: a derivative in the start is of an unknown that moves"
    )


def test_a_tangent_on_what_lasts_is_refused(swing: dict[str, Any]) -> None:
    data = copy.deepcopy(swing)
    data["statements"][0]["in_start"] = last(data)["in_start"]
    assert why(data) == "grows_at_most: a statement has a field that its rule does not read"


@pytest.mark.parametrize(
    ("tangent", "message"),
    [
        ([], "a derivative in the start names its pairs"),
        ([[0, 1]], "a derivative in the start is an unknown, its derivative, and a direction"),
        ([[0, 99, []]], "a derivative in the start is of an unknown"),
    ],
)
def test_a_tangent_in_the_old_form_that_cannot_be_read_is_refused(
    swing: dict[str, Any], tangent: list[Any], message: str
) -> None:
    data = copy.deepcopy(swing)
    del last(data)["in_start"]
    last(data)["tangent"] = tangent
    assert why(data) == f"sensitivity: {message}"


def test_the_old_form_and_the_new_together_are_refused(swing: dict[str, Any]) -> None:
    data = copy.deepcopy(swing)
    statement = last(data)
    statement["tangent"] = [
        [x, w, d] for (x, w), (_, d) in zip(pairs(statement), along(statement), strict=True)
    ]
    assert why(data) == "sensitivity: derivatives in the start are written once, in `in_start`"


def test_a_file_in_the_old_form_is_read_as_one_direction_and_prints_the_new_words(
    swing: dict[str, Any],
) -> None:
    """ADR 116 wrote `tangent`, `[[x, vx, d], ...]`: it is one direction with the block (1)."""
    data = copy.deepcopy(swing)
    statement = last(data)
    statement["tangent"] = [
        [x, w, d] for (x, w), (_, d) in zip(pairs(statement), along(statement), strict=True)
    ]
    del statement["in_start"]
    assert said(data) == said(swing)
    z = atom(statement, "z")
    for coefficient in rate(statement, z):
        coefficient[0] = str(-int(coefficient[0]))
    assert why(data) == (
        "sensitivity: the rate of a derivative in the start is not the derivative of the rates "
        "along it"
    )


# --- What the prover takes and refuses. ---


def test_a_named_motion_is_taken_and_a_tangent_of_a_tangent_only_as_a_whole() -> None:
    data = written(
        """
        x, dx = unknown("x"), unknown("dx")
        decay = motion([(x, -x)])

        @theorem
        def of_a_named_motion():
            return joined([], tangent(decay, along=[(x, dx)], direction=[1]), always=[dx**2 >= 0])
        """
    )
    assert said(data)["of_a_named_motion"][:3] == [
        "x changes at the rate -x",
        "dx changes at the rate that makes it the derivative that the line after the start says"
        " (the checker works it out from the rates above)",
        "at first: dx - 1 == 0",
    ]
    # ADR 116 took the outer pairs alone, as first derivatives of the bigger state; a tangent of a
    # tangent now moves the start again, and pairs all of it (ADR 125).
    assert refused(
        """
        x, dx, ddx = unknown("x"), unknown("dx"), unknown("ddx")
        inner = tangent([(x, sin(x))], along=[(x, dx)], direction=[1])
        outer = tangent(inner, along=[(dx, ddx)], direction=[1])
        """
    ) == [
        "a motion with derivatives in its start is moved again only as a whole: pair each "
        "tracked unknown and each derivative of it"
    ]


def test_a_root_whose_one_over_is_in_the_motion_is_taken() -> None:
    """sqrt(1 + x^2) alone is refused; written as (1 + x^2) / sqrt(1 + x^2) it has what it needs."""
    program = """
        x, dx = unknown("x"), unknown("dx")
        grows = tangent([(x, RATE)], along=[(x, dx)], direction=[1])

        @theorem
        def it():
            return joined([], grows, always=[dx**2 >= 0])
        """
    assert refused(program.replace("RATE", "sqrt(1 + x**2)")) == [
        "the derivative of the rates divides by something, or has a root, a log or Gamma, that "
        "the motion's own rates do not have, so the motion of the derivatives could end before "
        "the motion does; write it into the motion's rates, as (1 + x**2) / sqrt(1 + x**2) for "
        "sqrt(1 + x**2)"
    ]
    lines = said(written(program.replace("RATE", "(1 + x**2) / sqrt(1 + x**2)")))["it"]
    assert lines[2] == "at first: dx - 1 == 0"


PAIR_EACH = (
    "pair each unknown with its derivatives in the start, as (x, dx), or (x, dx, ddx) for two "
    "orders"
)


@pytest.mark.parametrize(
    ("words", "message"),
    [
        (
            "tangent([], along=[(x, dx)], direction=[1])",
            "a derivative in the start is of a motion: give its rates",
        ),
        (
            "tangent([(x, v), (v, -x)], along=[], direction=[])",
            "say which unknowns have a derivative in the start, as along=[(x, dx)]",
        ),
        (
            "tangent([(x, v), (v, -x)], along=[x, v], direction=[1, 0])",
            PAIR_EACH,
        ),
        (
            "tangent([(x, v), (v, -x)], along=[(x, 1), (v, dv)], direction=[1, 0])",
            PAIR_EACH,
        ),
        (
            "tangent([(x, v), (v, -x)], along=[(x, 2 * dx), (v, dv)], direction=[1, 0])",
            "a derivative in the start pairs single unknowns, not x and 2 dx",
        ),
        (
            "tangent([(x, v), (v, -x)], along=[(x, dx), (v, dv)], direction=['a', 0])",
            "a direction is a number or a formula, not 'a'",
        ),
        (
            "tangent([(x, v), (v, -x)], along=[(x, dx), (v, dv)], direction=[x, 0])",
            "a direction is made of what never changes, and x changes",
        ),
        (
            "tangent([(x, v), (v, -x)], along=[(k, dx)], direction=[1])",
            "k has no rate in the motion, so it has no derivative in the start",
        ),
        (
            "tangent([(x, v), (v, -x)], along=[(x, v)], direction=[1])",
            "v has a rate in the motion; name a new unknown for the derivative",
        ),
        (
            "tangent([(x, v), (v, -x)], along=[(x, dx), (v, dx)], direction=[1, 0])",
            "a derivative in the start names an unknown twice",
        ),
        (
            "tangent([(x, v), (v, -x)], along=[(x, dx)], direction=[1, 0])",
            "give one number of the direction for each pair of `along`",
        ),
        (
            "tangent([(x, v * sqrt(t**2 + 1)), (v, -x), (t, 1)], along=[(x, dx), (v, dv)],"
            " direction=[1, 0])",
            "an unknown that the start does not move is inside a root, a log, atan or Gamma, so "
            "its derivative may need what the rates do not have; give it a derivative too",
        ),
        (
            "tangent([(x, least(x, 1))], along=[(x, dx)], direction=[1])",
            "a derivative in the start needs rates made of sums, products, roots, one over, "
            "waves, e, logs, atan, erf, Gamma of what never changes, and whole numbers",
        ),
        (
            "tangent([(x, v), (v, -x), (t, x)], along=[(x, dx), (v, dv)], direction=[1, 0])",
            "an unknown that the start does not move changes with one that it does; give it a "
            "derivative in the start too",
        ),
        (
            "tangent([(x, dx), (v, -x)], along=[(x, dx)], direction=[1])",
            "the motion's rates may not have a derivative in the start in them",
        ),
    ],
)
def test_the_prover_refuses_what_has_no_derivative_in_the_start(words: str, message: str) -> None:
    problems = refused(
        f"""
        x, v, dx, dv, t, k = (unknown(n) for n in ["x", "v", "dx", "dv", "t", "k"])

        @theorem
        def it():
            return joined([], {words}, always=[dx**2 >= 0])
        """
    )
    assert problems == [message]


@pytest.mark.parametrize(
    ("units", "direction", "message"),
    [
        (
            'unknown("dx"), unknown("dv")',
            "[1, 0]",
            "each derivative in the start has the unit of its unknown over one unit, the same for "
            "each pair",
        ),
        (
            'unknown("dx"), unknown("dv", "s^-1")',
            "[a, 0]",
            "the direction for dx has another unit than dx",
        ),
    ],
)
def test_the_prover_refuses_a_tangent_of_another_unit(
    units: str, direction: str, message: str
) -> None:
    """x in m and v in m/s: dx and dv are in m and m/s over the unit of the move, here m."""
    problems = refused(
        f"""
        x, v = unknown("x", "m"), unknown("v", "m/s")
        dx, dv = {units}
        k, a = unknown("k", "s^-2"), unknown("a", "m")
        spring = tangent([(x, v), (v, -k * x)], along=[(x, dx), (v, dv)], direction={direction})

        @theorem
        def it():
            return joined([], spring, always=[dx**2 >= 0])
        """
    )
    assert problems == [message]


def test_the_prover_takes_a_tangent_along_a_move_with_a_unit() -> None:
    """x in m and v in m/s, moved by h metres along (1, 0): dx has no unit, and dv is in s^-1."""
    data = written(
        """
        x, v = unknown("x", "m"), unknown("v", "m/s")
        dx, dv = unknown("dx"), unknown("dv", "s^-1")
        k = unknown("k", "s^-2", above=0)
        spring = tangent([(x, v), (v, -k * x)], along=[(x, dx), (v, dv)], direction=[1, 0])

        @theorem
        def kept():
            return lasts(
                spring,
                always=[],
                never_falls=[k * dx**2 + dv**2 - k >= 0, k - k * dx**2 - dv**2 >= 0],
            )

        @theorem
        def it_swings_as_the_spring():
            return joined([kept], spring, always=[k * dx**2 + dv**2 - k == 0])
        """
    )
    lines = said(data)["it_swings_as_the_spring"]
    assert lines[-1] == "so, from then on: -k + k * dx**2 + dv**2 == 0"


def test_the_page_on_joining_shows_what_the_checker_prints() -> None:
    page = (Path(__file__).parent.parent / "docs/specs/every-case/joining.md").read_text(
        encoding="utf-8"
    )
    part = page.split("## Derivatives in the start\n", 1)[1].split("\n## ", 1)[0]
    [program] = re.findall(r"^```python totum\n(.*?)^```", part, re.M | re.S)
    [shown] = re.findall(r"^```text\n(.*?)^```", part, re.M | re.S)
    lines = said(written(program))["a_spring_is_as_far_from_its_start_as_it_was"]
    assert shown.splitlines() == [lines[2], *lines[-2:]]


# --- In how a motion goes, and in a method (`goes`, `tells`) ---------------------------------

AROUND = (
    SPRING.replace("@theorem\ndef it_swings_as_the_spring", "@theorem\ndef _unused")
    + """
a = unknown("a")
size = ending("its derivative keeps its size", says(always=[k * dx**2 + dv**2 - k <= 0]))

@theorem
def how_it_goes():
    return goes(spring, [x == a, v == 0], [size], by=answers(size, [kept]))

@theorem
def a_method_to_find():
    with stated("a method that tells it"):
        return tells(spring, [x == a, v == 0], [size])
"""
)

TANGENT_LINE = (
    "so, at each moment, these are derivatives at h = 0 of x, v at the same time after a start "
    "moved by h times (1, 0) from where it is, with all else as it was: dx, dv once in h"
)


def test_goes_and_tells_say_what_the_tangents_are() -> None:
    """The start of each tangent is at its direction, and the words say what they are, after
    the start, as `joined` does."""
    data = written(AROUND)
    checked = certificates.check(data)
    assert not checked.problems, checked.problems
    shown = {name: lines for name, [lines] in checked.theorems}
    resting = {name: lines for name, [lines], _ in checked.resting}
    assert shown["how_it_goes"][4:7] == [
        "given: k > 0",
        "at first: dx - 1 == 0 and dv == 0 and x - a == 0 and v == 0",
        TANGENT_LINE,
    ]
    assert resting["a_method_to_find"][3:7] == [
        "k, a are exact numbers, fractions such as 3/7, and never change",
        "given: k > 0",
        "at first: dx - 1 == 0 and dv == 0 and x - a == 0 and v == 0",
        TANGENT_LINE,
    ]


@pytest.mark.parametrize("rule", ["goes", "tells"])
def test_the_checker_asks_the_tangents_of_goes_and_tells_when_it_reads_them(rule: str) -> None:
    """What makes a tangent the derivative is asked when the statement is read, as it rests on
    the rates and the start alone, whether it is shown or stated."""
    data = written(AROUND)
    [statement] = [one for one in data["statements"] if one["rule"] == rule]
    along(statement)[0][1] = [["2", []]]
    assert why(data).endswith("a derivative in the start does not start at its direction")
    data = written(AROUND)
    [statement] = [one for one in data["statements"] if one["rule"] == rule]
    dv = atom(statement, "dv")
    statement["rates"] = [
        [n, [["1", [[atom(statement, "dx"), 1]]]] if n == dv else one]
        for n, one in statement["rates"]
    ]
    assert why(data).endswith(
        "the rate of a derivative in the start is not the derivative of the rates along it"
    )


# --- Whole numbers (ADR 108) ---------------------------------------------------------------------

WHOLE_DIRECTION = """
x, v, dx, dv = unknown("x"), unknown("v"), unknown("dx"), unknown("dv")
n = unknown("n", whole=True)
spring = tangent([(x, v), (v, -x)], along=[(x, dx), (v, dv)], direction=[n, 0])

@theorem
def kept():
    with given(n > 0):
        return lasts(spring, always=[], never_falls=[dx**2 + dv**2 - n**2 >= 0])

@theorem
def it():
    with given(n > 0):
        return joined([kept], spring, always=[dx**2 + dv**2 - n**2 >= 0])
"""


def test_a_direction_may_be_made_of_a_whole_number_that_is_fixed() -> None:
    data = written(WHOLE_DIRECTION)
    lines = said(data)["it"]
    assert lines[0] == "n is a whole number"
    assert "n never changes" in lines
    assert "at first: dx - n == 0 and dv == 0" in lines
    statement = data["statements"][-1]
    n = next(i for i, one in enumerate(statement["atoms"]) if one.get("whole") == "n")
    statement["fixed"] = [one for one in statement["fixed"] if one != n]
    assert why(data) == "it: a whole number of a motion is fixed: it never changes"


def test_a_tangent_takes_a_whole_number_in_its_rates() -> None:
    """A whole number of a motion is fixed (ADR 108), and `_change` passes over it (ADR 125)."""
    program = (
        WHOLE_DIRECTION.replace("(v, -x)", "(v, -(n**2) * x)")
        .replace(
            "never_falls=[dx**2 + dv**2 - n**2 >= 0]",
            "never_falls=[n**2 * dx**2 + dv**2 - n**4 >= 0]",
        )
        .replace("always=[dx**2 + dv**2 - n**2 >= 0]", "always=[n**2 * dx**2 + dv**2 - n**4 >= 0]")
    )
    data = written(program)
    lines = said(data)["it"]
    assert "v changes at the rate -x * n**2" in lines
    statement = last(data)
    dx = atom(statement, "dx")
    n = next(i for i, one in enumerate(statement["atoms"]) if one.get("whole") == "n")
    assert rate(statement, atom(statement, "dv")) == [["-1", [[n, 2], [dx, 1]]]]
    statement["fixed"] = [one for one in statement["fixed"] if one != n]
    assert why(data) == "it: a whole number of a motion is fixed: it never changes"

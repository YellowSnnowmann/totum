"""Derivatives of any order in the start, and in numbers that are moved (ADR 125).

What `joined`, `tells` and `goes` say of a `tangent` with more than one order, more than one move,
or a moved number, and what the second checker refuses in a file that was changed by hand.
"""

import copy
import json
import time
from fractions import Fraction
from pathlib import Path
from textwrap import dedent
from typing import Any

import pytest

from totum import certificates
from totum.certificates import tangents
from totum.checking.checker import check, check_file
from totum.language import theorems
from totum.prover.witness.book import Book


def written(program: str) -> dict[str, Any]:
    """The proofs of a program, as another program would read them from a file."""
    result = check("from totum import *\n" + dedent(program), "higher.totum.py")
    assert result.ok, result.problems
    book = Book()
    assert all([book.add(one) for one in result.theorems])
    found: dict[str, Any] = json.loads(json.dumps(book.data()))
    return found


def said(data: dict[str, Any]) -> dict[str, list[str]]:
    checked = certificates.check(data)
    assert not checked.problems, checked.problems
    shown = {name: lines for name, [lines] in checked.theorems}
    return shown | {name: lines for name, [lines], _ in checked.resting}


def why(data: dict[str, Any]) -> str:
    problems = certificates.check(data).problems
    assert problems, "it was accepted"
    return problems[0]


def refused(program: str) -> list[str]:
    result = check("from totum import *\n" + dedent(program), "higher.totum.py")
    assert not result.ok
    return [problem.message for problem in result.problems]


def last(data: dict[str, Any]) -> dict[str, Any]:
    statement: dict[str, Any] = data["statements"][-1]
    return statement


def atom(statement: dict[str, Any], name: str) -> int:
    return next(n for n, one in enumerate(statement["atoms"]) if one.get("name") == name)


def rate(statement: dict[str, Any], number: int) -> list[Any]:
    return next(of for one, of in statement["rates"] if one == number)


def p(*terms: tuple[int | str, dict[int, int]]) -> list[Any]:
    """A polynomial as the file writes it, from (coefficient, {atom: power}) pairs."""
    return [[str(c), [[a, n] for a, n in sorted(m.items())]] for c, m in terms]


def start_claim(statement: dict[str, Any], claim: list[Any]) -> None:
    """Add a claim at first, with its construction, as a file would."""
    statement["start"].append(claim)
    statement["construction"].append(
        ["start", len(statement["start"]) - 1, [["normalized", claim[1]]]]
    )


def set_start(statement: dict[str, Any], n: int, claim: list[Any]) -> None:
    """Put another claim at first in place n, with its construction."""
    statement["start"][n] = claim
    statement["construction"] = [
        one for one in statement["construction"] if one[:2] != ["start", n]
    ] + [["start", n, [["normalized", claim[1]]]]]


def start_of(statement: dict[str, Any], name: str) -> int:
    """The place of the claim at first that names this unknown."""
    number = atom(statement, name)
    return next(
        n
        for n, (_, of) in enumerate(statement["start"])
        if any(a == number for _, m in of for a, _ in m)
    )


TOO_LARGE = (
    "derivatives in the start too large to check: the checker would work out more than 500,000 "
    "products of terms"
)
TIED = (
    "when a number is moved, what is taken for true of it names nothing else, as that would tie "
    "it to what is held"
)

RATES = (
    "change at the rates that make them the derivatives that the line after the start says (the "
    "checker works them out from the rates above)"
)


CURVE = """
q, w, t = unknown("q"), unknown("w"), unknown("t")
u1, z1, u2, z2 = unknown("u1"), unknown("z1"), unknown("u2"), unknown("z2")
swing = tangent([(q, w), (w, -sin(q)), (t, 1)], along=[(q, u1, u2), (w, z1, z2)], direction=[1, 0])

@theorem
def the_curve_of_the_angle_in_its_start():
    return joined([], swing, always=[u2**2 + z2**2 >= 0], start=[t == 0])
"""

LENGTH = """
q, w, a, b, t = unknown("q"), unknown("w"), unknown("a"), unknown("b"), unknown("t")
L, g, q0 = unknown("L", above=0), unknown("g", above=0), unknown("q0")
swing = tangent([(q, w), (w, -(g / L) * sin(q)), (t, 1)], along=[(q, a), (w, b)], moving=L)

@theorem
def in_its_length():
    return joined([], swing, always=[a**2 + b**2 >= 0], start=[q == q0, w == 0, t == 0])
"""

MIXED = """
q, w, a, b, c, e, f, g = (unknown(n) for n in ["q", "w", "a", "b", "c", "e", "f", "g"])
inner = tangent([(q, w), (w, -sin(q))], along=[(q, a), (w, b)], direction=[1, 0])
mixed = tangent(inner, along=[(q, c), (w, e), (a, f), (b, g)], direction=[0, 1, 0, 0])

@theorem
def mixed_second():
    return joined([], mixed, always=[f**2 + g**2 >= 0])
"""

PROJECTILE = """
x, y, vx, vy, t = (unknown(n) for n in ["x", "y", "vx", "vy", "t"])
x1, y1, vx1, vy1 = (unknown(n) for n in ["x1", "y1", "vx1", "vy1"])
x2, y2, vx2, vy2 = (unknown(n) for n in ["x2", "y2", "vx2", "vy2"])
u, g, th = unknown("u", above=0), unknown("g", above=0), unknown("th")
fly = tangent(
    [(x, vx), (y, vy), (vx, 0), (vy, -g), (t, 1)],
    along=[(x, x1, x2), (y, y1, y2), (vx, vx1, vx2), (vy, vy1, vy2)],
    moving=th,
)
at_first = [x == 0, y == 0, vx == u * cos(th), vy == u * sin(th), t == 0]
one_start = [
    th == 0, u == 1, g == 1, x == 0, y == 0, vx == 1, vy == 0, t == 0,
    x1 == 0, y1 == 0, vx1 == 0, vy1 == 1, x2 == 0, y2 == 0, vx2 == -1, vy2 == 0,
]

@theorem
def its_speed_up_falls_off_as_the_angle():
    return lasts(fly, always=[], never_falls=[vy2 + u * sin(th) >= 0, -vy2 - u * sin(th) >= 0])

@theorem
def it_climbs_less_as_it_is_aimed_off():
    return joined(
        [its_speed_up_falls_off_as_the_angle],
        fly,
        always=[vy2 + u * sin(th) == 0],
        start=at_first,
        example=one_start,
    )
"""


@pytest.fixture(scope="module")
def curve() -> dict[str, Any]:
    return written(CURVE)


@pytest.fixture(scope="module")
def length() -> dict[str, Any]:
    return written(LENGTH)


@pytest.fixture(scope="module")
def mixed() -> dict[str, Any]:
    return written(MIXED)


@pytest.fixture(scope="module")
def projectile() -> dict[str, Any]:
    return written(PROJECTILE)


# --- What it says. -------------------------------------------------------------------------------


def test_the_second_derivative_of_a_pendulum_in_its_start_angle_is_said_in_one_line(
    curve: dict[str, Any],
) -> None:
    assert said(curve)["the_curve_of_the_angle_in_its_start"] == [
        "q changes at the rate w",
        "w changes at the rate -sin(q)",
        "t changes at the rate 1",
        f"u1, z1, u2, z2 {RATES}",
        "at first: u1 - 1 == 0 and z1 == 0 and u2 == 0 and z2 == 0 and t == 0",
        "so, at each moment, these are derivatives at h = 0 of q, w at the same time after a start"
        " moved by h times (1, 0) from where it is, with all else as it was: u1, z1 once in h;"
        " u2, z2 twice in h",
        "so, from then on: u2**2 + z2**2 >= 0",
    ]
    statement = last(curve)
    assert statement["in_start"]["blocks"] == [
        [
            [1],
            [
                [atom(statement, "q"), atom(statement, "u1")],
                [atom(statement, "w"), atom(statement, "z1")],
            ],
        ],
        [
            [2],
            [
                [atom(statement, "q"), atom(statement, "u2")],
                [atom(statement, "w"), atom(statement, "z2")],
            ],
        ],
    ]


def test_the_rates_of_the_second_derivatives_are_in_the_file_and_in_the_evidence() -> None:
    """z2' = -cos(q) u2 + sin(q) u1^2: the words do not print it, so the file and `--evidence`
    keep it, to be read."""
    result = check("from totum import *\n" + dedent(CURVE), "higher.totum.py")
    assert result.ok
    [evidence] = [one for one in result.evidence if "the_curve" in one.claim]
    assert "derivative in the start: z2 changes at the rate u1^2 sin(q) - u2 cos(q)" in str(
        evidence
    ).splitlines()[-1:] + [line.strip() for line in str(evidence).splitlines()]
    data = written(CURVE)
    statement = last(data)
    assert len(rate(statement, atom(statement, "z2"))) == 2


def test_a_pendulum_in_its_length_prints_the_start_that_is_moved(length: dict[str, Any]) -> None:
    assert said(length)["in_its_length"] == [
        "q changes at the rate w",
        "w changes at the rate -g * sin(q) * (1 / (L))",
        "t changes at the rate 1",
        f"a, b {RATES}",
        "g, L, q0 never change",
        "given: g > 0 and L > 0",
        "at first: a == 0 and b == 0 and q - q0 == 0 and w == 0 and t == 0",
        "so, at each moment, these are derivatives at h = 0 of q, w at the same time after a start"
        " q = q0, w = 0 with L moved by h, in the rates and in that start, with all else as it"
        " was: a, b once in h",
        "so, from then on: a**2 + b**2 >= 0",
    ]


def test_two_directions_give_the_mixed_derivative(mixed: dict[str, Any]) -> None:
    lines = said(mixed)["mixed_second"]
    assert (
        lines[3]
        == "at first: c == 0 and e - 1 == 0 and a - 1 == 0 and b == 0 and f == 0 and g == 0"
    )
    assert lines[4] == (
        "so, at each moment, these are derivatives at h1 = h2 = 0 of q, w at the same time after a"
        " start moved by h1 times (1, 0) and by h2 times (0, 1) from where it is, with all else as"
        " it was: a, b once in h1; c, e once in h2; f, g once in h1 and once in h2"
    )


def test_a_direction_and_a_moved_number_print_both() -> None:
    data = written(
        """
        L = unknown("L", above=0)
        q, w, a, b, c, e, f, g = (unknown(n) for n in ["q", "w", "a", "b", "c", "e", "f", "g"])
        inner = tangent([(q, w), (w, -sin(q) / L)], along=[(q, a), (w, b)], direction=[1, 0])
        both = tangent(inner, along=[(q, c), (w, e), (a, f), (b, g)], moving=L)

        @theorem
        def in_its_start_and_in_its_length():
            return joined([], both, always=[f**2 >= 0], start=[q == 1, w == 0])
        """
    )
    assert said(data)["in_its_start_and_in_its_length"][-2] == (
        "so, at each moment, these are derivatives at h1 = h2 = 0 of q, w at the same time after a"
        " start q = 1, w = 0 with L moved by h2, in the rates and in that start, and then moved by"
        " h1 times (1, 0), with all else as it was: a, b once in h1; c, e once in h2; f, g once in"
        " h1 and once in h2"
    )


def test_a_projectile_aimed_off_climbs_less_in_its_angle(projectile: dict[str, Any]) -> None:
    """vy = u sin(th): its second derivative in the angle is -u sin(th), and stays so."""
    lines = said(projectile)["it_climbs_less_as_it_is_aimed_off"]
    assert lines[-3:] == [
        "at first: x1 == 0 and y1 == 0 and vx1 + u * sin(th) == 0 and vy1 - u * cos(th) == 0 and"
        " x2 == 0 and y2 == 0 and vx2 + u * cos(th) == 0 and vy2 + u * sin(th) == 0 and x == 0 and"
        " y == 0 and vx - u * cos(th) == 0 and vy - u * sin(th) == 0 and t == 0",
        "so, at each moment, these are derivatives at h = 0 of x, y, vx, vy at the same time after"
        " a start x = 0, y = 0, vx = u * cos(th), vy = u * sin(th) with th moved by h, in the"
        " rates and in that start, with all else as it was: x1, y1, vx1, vy1 once in h; x2, y2,"
        " vx2, vy2 twice in h",
        "so, from then on: vy2 + u * sin(th) == 0",
    ]


def test_a_spring_has_no_curve_in_its_start() -> None:
    """x' = v, v' = -k x is linear, so its second derivative in the start obeys it from 0."""
    data = written(
        """
        x, v, x1, v1, x2, v2 = (unknown(n) for n in ["x", "v", "x1", "v1", "x2", "v2"])
        k = unknown("k", above=0)
        spring = tangent([(x, v), (v, -k * x)], along=[(x, x1, x2), (v, v1, v2)], direction=[1, 0])

        @theorem
        def kept():
            return lasts(spring, always=[], never_falls=[-k * x2**2 - v2**2 >= 0])

        @theorem
        def it_is_straight_in_its_start():
            return joined([kept], spring, always=[-k * x2**2 - v2**2 >= 0])
        """
    )
    lines = said(data)["it_is_straight_in_its_start"]
    assert lines[-1] == "so, from then on: -k * x2**2 - v2**2 >= 0"
    statement = last(data)
    assert rate(statement, atom(statement, "v2")) == [
        ["-1", [[atom(statement, "k"), 1], [atom(statement, "x2"), 1]]]
    ]


def test_three_directions_and_a_table_without_the_highest_block_are_taken() -> None:
    """A rotation x' = y z, y' = -x z, z' = 0 along three directions gives every mixed block. A
    table closed downwards without (1, 1, 1), as the order-2 part of a Hessian, is taken too."""
    names = ["x", "y", "z", *(f"{n}{k}" for k in range(1, 8) for n in "abc")]
    data = written(
        f"""
        {", ".join(names)} = (unknown(n) for n in {names!r})
        one = tangent([(x, y * z), (y, -x * z), (z, 0)], along=[(x, a1), (y, b1), (z, c1)],
                      direction=[1, 0, 0])
        two = tangent(one, along=[(x, a2), (y, b2), (z, c2), (a1, a3), (b1, b3), (c1, c3)],
                      direction=[0, 1, 0, 0, 0, 0])
        three = tangent(
            two,
            along=[(x, a4), (y, b4), (z, c4), (a1, a5), (b1, b5), (c1, c5), (a2, a6), (b2, b6),
                   (c2, c6), (a3, a7), (b3, b7), (c3, c7)],
            direction=[0, 0, 1] + [0] * 9,
        )

        @theorem
        def it_turns():
            return joined([], three, always=[a6**2 >= 0])
        """
    )
    statement = last(data)
    assert [index for index, _ in statement["in_start"]["blocks"]] == [
        [1, 0, 0],
        [0, 1, 0],
        [1, 1, 0],
        [0, 0, 1],
        [1, 0, 1],
        [0, 1, 1],
        [1, 1, 1],
    ]
    assert "a7, b7, c7 once in h1 and once in h2 and once in h3" in said(data)["it_turns"][-2]
    without = copy.deepcopy(data)
    statement = last(without)
    top = [atom(statement, n) for n in ("a7", "b7", "c7")]
    statement["in_start"]["blocks"] = statement["in_start"]["blocks"][:-1]
    statement["rates"] = [one for one in statement["rates"] if one[0] not in top]
    statement["start"] = [
        claim
        for claim in statement["start"]
        if not any(a in top for _, m in claim[1] for a, _ in m)
    ]
    statement["construction"] = [
        *(one for one in statement["construction"] if one[0] != "start"),
        *(["start", n, [["normalized", claim[1]]]] for n, claim in enumerate(statement["start"])),
    ]
    assert "a6, b6, c6 once in h2 and once in h3" in said(without)["it_turns"][-2]


def test_a_block_rate_with_a_higher_block_times_what_vanishes_is_taken(
    curve: dict[str, Any],
) -> None:
    """u2 (sin^2 + cos^2 - 1) is 0 wherever it has a value, so the rate of z1 is still the
    derivative there, though it names a block above its own: it only shrinks where the motion
    can be, and the words are the same."""
    data = copy.deepcopy(curve)
    statement = last(data)
    sine = next(n for n, one in enumerate(statement["atoms"]) if "sin" in one)
    cosine = next(n for n, one in enumerate(statement["atoms"]) if "cos" in one)
    u2 = atom(statement, "u2")
    rate(statement, atom(statement, "z1")).extend(
        p((1, {sine: 2, u2: 1}), (1, {cosine: 2, u2: 1}), (-1, {u2: 1}))
    )
    assert said(data) == said(curve)


def test_one_text_for_derivative_rates_that_differ_by_what_vanishes() -> None:
    """The words print no derivative rate: two files whose rates mean one thing print one text."""
    plain = written(CURVE)
    other = copy.deepcopy(plain)
    statement = last(other)
    z2 = atom(statement, "z2")
    sine = next(n for n, one in enumerate(statement["atoms"]) if "sin" in one)
    cosine = next(n for n, one in enumerate(statement["atoms"]) if "cos" in one)
    # sin^2 + cos^2 - 1 is 0, times u2.
    u2 = atom(statement, "u2")
    rate(statement, z2).extend(p((1, {sine: 2, u2: 1}), (1, {cosine: 2, u2: 1}), (-1, {u2: 1})))
    assert said(other) == said(plain)


def test_an_open_goal_is_checked_and_says_the_derivatives() -> None:
    data = written(
        """
        q, w, t = unknown("q"), unknown("w"), unknown("t")
        u1, z1, u2, z2 = unknown("u1"), unknown("z1"), unknown("u2"), unknown("z2")
        swing = tangent([(q, w), (w, -sin(q)), (t, 1)], along=[(q, u1, u2), (w, z1, z2)],
                        direction=[1, 0])
        bounded = ending("it stays near", says(always=[u2**2 <= 100]))

        @theorem
        def a_goal():
            with stated("how far the curve goes"):
                return goes(swing, [q == 0, w == 0, t == 0], [bounded])
        """
    )
    lines = said(data)["a_goal"]
    assert any(line.endswith("u1, z1 once in h; u2, z2 twice in h") for line in lines)
    statement = last(data)
    for coefficient in rate(statement, atom(statement, "z2")):
        coefficient[0] = str(-int(coefficient[0]))
    assert why(data) == (
        "a_goal: the rate of a derivative in the start is not the derivative of the rates along it"
    )


def test_numbers_the_same_for_all_around_a_derivative_in_the_start() -> None:
    data = written(
        """
        x, v, dx, dv = unknown("x"), unknown("v"), unknown("dx"), unknown("dv")
        k, C = unknown("k", above=0), unknown("C")
        spring = tangent([(x, v), (v, -k * x)], along=[(x, dx), (v, dv)], direction=[1, 0])

        @theorem
        def kept():
            return lasts(spring, always=[], never_falls=[k + 1 - k * dx**2 - dv**2 >= 0])

        @theorem
        def one_bound():
            return same_for_all(
                [(C, k + 1)],
                of=[k],
                show=lambda: joined([kept], spring, always=[C - k * dx**2 - dv**2 >= 0]),
            )
        """
    )
    lines = said(data)["one_bound"]
    assert "there is a number C, made of k alone, with which all that follows is so" in lines
    assert any(line.endswith("dx, dv once in h") for line in lines)


# --- What the second checker refuses, in files changed by hand. -----------------------------------


def test_a_second_derivative_with_a_sign_flipped_is_refused(curve: dict[str, Any]) -> None:
    data = copy.deepcopy(curve)
    statement = last(data)
    for coefficient in rate(statement, atom(statement, "z2")):
        coefficient[0] = str(-int(coefficient[0]))
    assert why(data) == (
        "the_curve_of_the_angle_in_its_start: the rate of a derivative in the start is not the "
        "derivative of the rates along it"
    )


def test_a_second_derivative_that_does_not_start_at_zero_is_refused(curve: dict[str, Any]) -> None:
    data = copy.deepcopy(curve)
    statement = last(data)
    u2 = atom(statement, "u2")
    set_start(statement, start_of(statement, "u2"), ["==", p((1, {u2: 1}), (-1, {}))])
    assert why(data) == (
        "the_curve_of_the_angle_in_its_start: a derivative in the start along a direction and "
        "another move, or twice along a direction, does not start at 0"
    )


def test_a_mixed_derivative_that_does_not_start_at_zero_is_refused(mixed: dict[str, Any]) -> None:
    data = copy.deepcopy(mixed)
    statement = last(data)
    f = atom(statement, "f")
    set_start(statement, start_of(statement, "f"), ["==", p((1, {f: 1}), (-1, {}))])
    assert why(data).endswith("does not start at 0")


@pytest.mark.parametrize(
    ("blocks", "message"),
    [
        # Only the second order: the first is not there.
        (lambda b: [b[1]], "each move of a derivative in the start has a block of the first order"),
        (lambda b: [b[0], [[13], b[1][1]]], "a derivative in the start is of order 12 at most"),
        (
            lambda b: [b[0], [[3], b[1][1]]],
            "a block of derivatives in the start needs each block one below it in a move",
        ),
        (
            lambda b: [b[0], [[1], b[1][1]]],
            "two blocks of derivatives in the start have one multi-index",
        ),
        (
            lambda b: [b[0], [[0], b[1][1]]],
            "the multi-index of a block has a whole number for each move, none below 0, and not "
            "all 0",
        ),
    ],
)
def test_a_table_of_blocks_that_is_not_closed_downwards_is_refused(
    curve: dict[str, Any], blocks: Any, message: str
) -> None:
    data = copy.deepcopy(curve)
    statement = last(data)
    statement["in_start"]["blocks"] = blocks(statement["in_start"]["blocks"])
    assert why(data) == f"the_curve_of_the_angle_in_its_start: {message}"


def test_a_mixed_block_without_the_blocks_below_it_is_refused(mixed: dict[str, Any]) -> None:
    data = copy.deepcopy(mixed)
    statement = last(data)
    statement["in_start"]["blocks"][2][0] = [2, 1]
    assert why(data) == (
        "mixed_second: a block of derivatives in the start needs each block one below it in a move"
    )


def test_a_move_that_no_block_uses_is_refused(length: dict[str, Any]) -> None:
    data = copy.deepcopy(length)
    statement = last(data)
    statement["in_start"]["moves"].append({"unknown": atom(statement, "g")})
    for block in statement["in_start"]["blocks"]:
        block[0].append(0)
    assert why(data) == (
        "in_its_length: each move of a derivative in the start has a block of the first order"
    )


def moved_to(statement: dict[str, Any], number: int) -> None:
    statement["in_start"]["moves"][0] = {"unknown": number}


def test_a_moved_whole_number_limit_or_unknown_that_moves_is_refused(
    length: dict[str, Any],
) -> None:
    data = copy.deepcopy(length)
    statement = last(data)
    moved_to(statement, atom(statement, "t"))
    assert why(data) == (
        "in_its_length: a moved number is one that never changes in the motion: it is fixed"
    )
    data = copy.deepcopy(length)
    statement = last(data)
    statement["atoms"].append({"whole": "n"})
    moved_to(statement, len(statement["atoms"]) - 1)
    assert why(data) == "in_its_length: a moved number is a plain unknown"
    data = copy.deepcopy(length)
    statement = last(data)
    statement["atoms"].append({"name": "W"})
    limit = len(statement["atoms"]) - 1
    statement["fixed"].append(limit)
    statement["limits"] = [[limit, p((1, {atom(statement, "g"): 1}))]]
    moved_to(statement, limit)
    assert why(data) == "in_its_length: a moved number is not where something settles"


def test_a_moved_number_in_the_rate_of_what_the_start_does_not_move_is_refused(
    length: dict[str, Any],
) -> None:
    data = copy.deepcopy(length)
    statement = last(data)
    t = atom(statement, "t")
    statement["rates"] = [
        [n, p((1, {atom(statement, "L"): 1})) if n == t else of] for n, of in statement["rates"]
    ]
    assert why(data) == (
        "in_its_length: an unknown that the start does not move changes with a moved number"
    )


def test_a_moved_number_in_the_start_of_what_the_start_does_not_move_is_refused(
    length: dict[str, Any],
) -> None:
    data = copy.deepcopy(length)
    statement = last(data)
    t, big = atom(statement, "t"), atom(statement, "L")
    set_start(statement, start_of(statement, "t"), ["==", p((1, {t: 1}), (-1, {big: 1}))])
    assert why(data) == (
        "in_its_length: a claim at first that holds a moved number is the start of a tracked "
        "unknown or of a derivative"
    )


def test_a_second_claim_at_first_about_a_tracked_unknown_is_refused(length: dict[str, Any]) -> None:
    """q - q0 == 0 and 2 q - 4 q0 + 2 == 0 both hold where q0 is 1, but name two starts as q0
    moves: the words print one, so the file may hold no other."""
    data = copy.deepcopy(length)
    statement = last(data)
    q, q0 = atom(statement, "q"), atom(statement, "q0")
    start_claim(statement, ["==", p((2, {q: 1}), (-4, {q0: 1}), (2, {}))])
    assert why(data) == (
        "in_its_length: when a number is moved, the start of each tracked unknown is one claim "
        "x - S == 0 at first, and no other claim at first names it"
    )


def test_a_derivative_in_a_moved_number_that_starts_elsewhere_is_refused(
    projectile: dict[str, Any],
) -> None:
    data = copy.deepcopy(projectile)
    statement = last(data)
    n = start_of(statement, "vx2")
    claim = statement["start"][n]
    # vx2 + u cos(th) == 0 becomes vx2 - u cos(th) == 0.
    flipped = [
        [c if any(a == atom(statement, "vx2") for a, _ in m) else str(-int(c)), m]
        for c, m in claim[1]
    ]
    set_start(statement, n, ["==", flipped])
    assert why(data) == (
        "it_climbs_less_as_it_is_aimed_off: a derivative in a moved number does not start at that "
        "derivative of the start"
    )


def test_a_direction_that_holds_a_moved_number_is_refused() -> None:
    data = written(
        """
        L = unknown("L", above=0)
        q, w, a, b, c, e, f, g = (unknown(n) for n in ["q", "w", "a", "b", "c", "e", "f", "g"])
        inner = tangent([(q, w), (w, -sin(q) / L)], along=[(q, a), (w, b)], direction=[1, 0])
        both = tangent(inner, along=[(q, c), (w, e), (a, f), (b, g)], moving=L)

        @theorem
        def it():
            return joined([], both, always=[f**2 >= 0], start=[q == 1, w == 0])
        """
    )
    statement = last(data)
    statement["in_start"]["moves"][0]["along"][0][1] = p((1, {atom(statement, "L"): 1}))
    assert why(data) == "it: a direction holds no moved number: move the number on its own"
    assert refused(
        """
        L = unknown("L", above=0)
        q, w, a, b, c, e, f, g = (unknown(n) for n in ["q", "w", "a", "b", "c", "e", "f", "g"])
        inner = tangent([(q, w), (w, -sin(q) / L)], along=[(q, a), (w, b)], direction=[L, 0])
        both = tangent(inner, along=[(q, c), (w, e), (a, f), (b, g)], moving=L)
        """
    ) == ["a direction holds no moved number, and L does: move it on its own"]


def test_gamma_of_a_moved_number_is_refused(length: dict[str, Any]) -> None:
    """Gamma' is the last derivative of Gamma that the checker knows. The rates have to hold it
    for the first derivative in L to have what it needs, and then its own derivative, which the
    levels of the check ask for, is not known: Gamma of what moves is refused at any order."""
    data = copy.deepcopy(length)
    statement = last(data)
    big, w, b = atom(statement, "L"), atom(statement, "w"), atom(statement, "b")
    sine = next(n for n, one in enumerate(statement["atoms"]) if "sin" in one)
    statement["atoms"] += [{"gamma": p((1, {big: 1}))}, {"gamma_prime": p((1, {big: 1}))}]
    gamma, slope = len(statement["atoms"]) - 2, len(statement["atoms"]) - 1
    statement["rates"] = [
        [n, p((-1, {gamma: 1, sine: 1}), (-1, {slope: 1, sine: 1})) if n == w else of]
        for n, of in statement["rates"]
    ]
    del b
    assert why(data) == "in_its_length: higher derivatives of gamma are not supported"


def test_a_root_whose_one_over_is_only_in_a_derivative_rate_is_refused() -> None:
    """x' = sqrt(1 + x^2), with one over the root only in the rate of dx: refused."""
    x, dx, square, r, ir = range(5)
    atoms = [
        {"name": "x"},
        {"name": "dx"},
        {"name": "s"},
        {"root": p((1, {}), (1, {x: 2}))},
        {"inverse": p((1, {r: 1}))},
    ]
    del square
    statement = {
        "rule": "joined",
        "atoms": atoms,
        "rates": [[x, p((1, {r: 1}))], [dx, p((1, {x: 1, ir: 1, dx: 1}))]],
        "fixed": [],
        "in_start": {
            "moves": [{"along": [[x, p((1, {}))]]}],
            "blocks": [[[1], [[x, dx]]]],
        },
        "at_once": False,
        "links": [],
        "proofs": [[["sum", ">=", [], []]]],
        "given": [],
        "always": [[">=", []]],
        "goal": [],
        "throughout": [],
        "start": [["==", p((1, {dx: 1}), (-1, {}))]],
        "construction": [
            ["always", 0, [["number", "0"]]],
            ["start", 0, [["normalized", p((1, {dx: 1}), (-1, {}))]]],
        ],
        "witness": [],
    }
    data = {
        "format": 2,
        "theorems": [{"name": "it", "file": "", "shows": [0]}],
        "statements": [statement],
    }
    assert why(data) == (
        "it: the rates may have no derivative where the motion goes: what that needs is not in the "
        "rates of the motion itself"
    )


def test_a_root_of_a_moved_number_whose_one_over_is_not_in_the_rates_is_refused(
    length: dict[str, Any],
) -> None:
    """w' = -sqrt(L) sin(q): its derivative in L needs one over sqrt(L), which only the rates of
    the derivatives would have."""
    data = copy.deepcopy(length)
    statement = last(data)
    big, q = atom(statement, "L"), atom(statement, "q")
    sine = next(n for n, one in enumerate(statement["atoms"]) if "sin" in one)
    statement["atoms"] += [{"root": p((1, {big: 1}))}]
    root = len(statement["atoms"]) - 1
    statement["atoms"] += [{"inverse": p((1, {root: 1}))}]
    over = len(statement["atoms"]) - 1
    w, b, a = atom(statement, "w"), atom(statement, "b"), atom(statement, "a")
    cosine = next(n for n, one in enumerate(statement["atoms"]) if "cos" in one)
    statement["rates"] = [
        [
            n,
            p((-1, {root: 1, sine: 1}))
            if n == w
            else p(("-1/2", {over: 1, sine: 1}), (-1, {root: 1, cosine: 1, a: 1}))
            if n == b
            else of,
        ]
        for n, of in statement["rates"]
    ]
    del q
    assert why(data) == (
        "in_its_length: the rates may have no derivative where the motion goes: what that needs "
        "is not in the rates of the motion itself"
    )


def test_a_start_with_a_root_of_a_moved_number_needs_one_over_it_at_first() -> None:
    """q starts at sqrt(L): its derivative in L is one over twice the root, which has to be in
    the claims at first, so that the root is not 0 there. A start of the derivative written as
    sqrt(L) / (2 L) is that number, but holds no one over the root."""
    data = written(
        """
        q, w, a, b = unknown("q"), unknown("w"), unknown("a"), unknown("b")
        L = unknown("L", above=0)
        swing = tangent([(q, w), (w, -sin(q) / L)], along=[(q, a), (w, b)], moving=L)

        @theorem
        def it():
            return joined([], swing, always=[a**2 >= 0], start=[q == sqrt(L), w == 0])
        """
    )
    statement = last(data)
    big, a = atom(statement, "L"), atom(statement, "a")
    root = next(
        n for n, one in enumerate(statement["atoms"]) if one.get("root") == p((1, {big: 1}))
    )
    over_l = next(
        n for n, one in enumerate(statement["atoms"]) if one.get("inverse") == p((1, {big: 1}))
    )
    set_start(
        statement, start_of(statement, "a"), ["==", p((1, {a: 1}), ("-1/2", {root: 1, over_l: 1}))]
    )
    assert why(data) == (
        "it: the start may have no derivative in a moved number: what that needs is not in the "
        "claims at first"
    )


def test_derivatives_in_the_start_on_lasts_are_refused(projectile: dict[str, Any]) -> None:
    data = copy.deepcopy(projectile)
    data["statements"][0]["in_start"] = last(data)["in_start"]
    assert why(data) == (
        "its_speed_up_falls_off_as_the_angle: a statement has a field that its rule does not read"
    )


def test_what_the_checker_works_out_over_the_term_cap_is_refused(
    curve: dict[str, Any], monkeypatch: pytest.MonkeyPatch
) -> None:
    """The cap is 500,000 products of terms, which order 2 of three masses in the plane is under
    and order 3 is over (ADR 125). Here it is lowered, so that a small motion meets it."""
    monkeypatch.setattr(tangents, "_MOST_WORK", 30)
    assert why(curve) == f"the_curve_of_the_angle_in_its_start: {TOO_LARGE}"


MOVED_IN_A_LIST = """
x, v, a, b = unknown("x"), unknown("v"), unknown("a"), unknown("b")
k, C, x0 = unknown("k", above=0), unknown("C"), unknown("x0")
spring = tangent([(x, v), (v, -k * x)], along=[(x, a), (v, b)], moving=k)

@theorem
def one_bound():
    return same_for_all(
        [(C, FORMULA)], of=[k],
        show=lambda: joined([], spring, always=[C * (a**2 + b**2) >= 0], start=[x == x0, v == 0]),
    )
"""


def test_a_number_the_same_for_all_made_of_a_moved_number_is_refused(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """C = k + 1 ties C to k in what is given, as the formula is taken for true; C = 2, with k
    in its list, says that C is made of k. Both are refused, by the prover and the checker."""
    assert refused(MOVED_IN_A_LIST.replace("FORMULA", "k + 1")) == [TIED]
    lone = MOVED_IN_A_LIST.replace("FORMULA", "2")
    assert refused(lone) == [
        "a moved number is not in the list of a number or a field the same for all"
    ]
    # Written as a prover that did not ask would write it, the second checker refuses it too.
    monkeypatch.setattr(theorems, "_ask_said", lambda *_: None)
    assert why(written(lone)) == (
        "one_bound: a moved number is not in the list of a number or a field the same for all"
    )


def test_a_number_the_same_for_all_may_not_be_the_moved_number() -> None:
    """Built as a file would be if the number C were moved: refused where the numbers are read."""
    data = written(
        """
        x, v, a, b = unknown("x"), unknown("v"), unknown("a"), unknown("b")
        k, C, x0 = unknown("k", above=0), unknown("C"), unknown("x0")
        spring = tangent([(x, v), (v, -k * x)], along=[(x, a), (v, b)], direction=[1, 0])

        @theorem
        def one_bound():
            return same_for_all(
                [(C, 2)], of=[k],
                show=lambda: joined(
                    [], spring, always=[C * (a**2 + b**2) >= 0], start=[x == x0, v == 0]
                ),
            )
        """
    )
    statement = last(data)
    inner = statement["inner"]
    c = atom(statement, "C")
    inner["in_start"]["moves"].append({"unknown": c})
    for block in inner["in_start"]["blocks"]:
        block[0].append(0)
    # The table now has a move that no block uses; give it one, as the rates of C are 0.
    xa, va = atom(statement, "x"), atom(statement, "v")
    statement["atoms"] += [{"name": "a2"}, {"name": "b2"}]
    a2, b2 = len(statement["atoms"]) - 2, len(statement["atoms"]) - 1
    inner["in_start"]["blocks"].append([[0, 1], [[xa, a2], [va, b2]]])
    inner["rates"] += [[a2, p((1, {b2: 1}))], [b2, p((-1, {atom(statement, "k"): 1, a2: 1}))]]
    del xa
    inner["fixed"] = sorted({*inner["fixed"], atom(statement, "x0")})
    for claim in (["==", p((1, {a2: 1}))], ["==", p((1, {b2: 1}))]):
        inner["start"].append(claim)
        inner["construction"].append(["start", len(inner["start"]) - 1, [["normalized", claim[1]]]])
    assert why(data) == "one_bound: a number the same for all is not a moved number"


OLD_TANGENT_OF_A_TANGENT = {
    "atoms": [
        {"name": "x"},
        {"name": "dx"},
        {"name": "ddx"},
        {"sin": [["1", [[0, 1]]]]},
        {"cos": [["1", [[0, 1]]]]},
    ],
    "rates": [
        [0, [["1", [[3, 1]]]]],
        [1, [["1", [[1, 1], [4, 1]]]]],
        [2, [["1", [[2, 1], [4, 1]]]]],
    ],
}


def test_an_old_tangent_of_a_tangent_reads_as_one_block_of_the_bigger_motion() -> None:
    """ADR 116 wrote a tangent of a tangent with the outer pairs alone, `[[dx, ddx, 1]]`: dx is
    then an unknown of the motion, and ddx its derivative in its own start."""
    statement = {
        "rule": "joined",
        **copy.deepcopy(OLD_TANGENT_OF_A_TANGENT),
        "fixed": [],
        "tangent": [[1, 2, [["1", []]]]],
        "at_once": False,
        "links": [],
        "proofs": [[["sum", ">=", [], []]]],
        "given": [],
        "always": [[">=", []]],
        "goal": [],
        "throughout": [],
        "start": [["==", p((1, {2: 1}), (-1, {}))]],
        "construction": [
            ["always", 0, [["number", "0"]]],
            ["start", 0, [["normalized", p((1, {2: 1}), (-1, {}))]]],
        ],
        "witness": [],
    }
    data = {
        "format": 2,
        "theorems": [{"name": "it", "file": "", "shows": [0]}],
        "statements": [statement],
    }
    assert said(data)["it"] == [
        "x changes at the rate sin(x)",
        "dx changes at the rate dx * cos(x)",
        "ddx changes at the rate that makes it the derivative that the line after the start says"
        " (the checker works it out from the rates above)",
        "at first: ddx - 1 == 0",
        "so, at each moment, these are derivatives at h = 0 of dx at the same time after a start"
        " moved by h times 1 from where it is, with all else as it was: ddx once in h",
        "so, from then on: 0 >= 0",
    ]


def test_a_link_with_derivatives_passes_on_its_claims_and_not_its_meaning() -> None:
    """A joined about the same rates, written out, takes the claims of one with derivatives in
    its start as a link, and says nothing of what they mean."""
    data = written(
        CURVE
        + """
plain = motion(list(swing.rates))

@theorem
def the_same_claim_of_the_rates_alone():
    return joined(
        [the_curve_of_the_angle_in_its_start],
        plain,
        always=[u2**2 + z2**2 >= 0],
        start=[t == 0, u1 == 1, z1 == 0, u2 == 0, z2 == 0],
    )
"""
    )
    lines = said(data)["the_same_claim_of_the_rates_alone"]
    assert any(line.startswith("z2 changes at the rate ") for line in lines)
    assert not any("derivatives at h = 0" in line for line in lines)
    assert "in_start" not in last(data)


# --- A moved number in what is taken for true (B-1 of the code review). ---------------------------

DRIFT = """
x, a, t = unknown("x"), unknown("a"), unknown("t")
c, L, x0 = unknown("c"), unknown("L"), unknown("x0")
fly = tangent([(x, c), (t, 1)], along=[(x, a)], moving=L)

@theorem
def kept():
    return lasts(fly, always=[], never_falls=[a >= 0, -a >= 0])

@theorem
def no_change_in_L():
    return joined([kept], fly, always=[a == 0], start=[x == x0, t == 0]EXTRA)
"""


def test_the_prover_refuses_a_moved_number_tied_to_what_is_held() -> None:
    """At every moment x = L + c t says, at the start, that x starts at L: a second start that
    moves with L, while the words print the start x = x0. In the start, c == L ties a held number
    to the moved one. Both are refused by the prover, with the second checker's words."""
    assert refused(DRIFT.replace("EXTRA", ", throughout=[x - L - c * t == 0]")) == [TIED]
    assert refused(DRIFT.replace("start=[", "start=[c == L, ").replace("EXTRA", "")) == [
        "a claim at first that holds a moved number is the start of a tracked unknown or of a "
        "derivative"
    ]


def taken_for_true(statement: dict[str, Any], word: str, claim: list[Any]) -> None:
    """Add a claim to `given` or `throughout`, with its construction, and a witness for `given`."""
    statement[word].append(claim)
    statement["construction"].append([word, len(statement[word]) - 1, [["normalized", claim[1]]]])


def test_a_moved_number_tied_to_a_tracked_unknown_at_every_moment_is_refused() -> None:
    data = written(DRIFT.replace("EXTRA", ""))
    statement = last(data)
    x, big, c, t = (atom(statement, n) for n in ("x", "L", "c", "t"))
    taken_for_true(
        statement, "throughout", ["==", p((1, {x: 1}), (-1, {big: 1}), (-1, {c: 1, t: 1}))]
    )
    assert why(data) == f"no_change_in_L: {TIED}"


def test_a_moved_number_tied_to_a_held_start_or_rate_by_what_is_given_is_refused() -> None:
    """`given: x0 - L == 0` names a second start that moves with L; `given: c - L == 0` reads as
    moving the c of the rates with L, which the derivative holds."""
    for name in ("x0", "c"):
        data = written(DRIFT.replace("EXTRA", ""))
        statement = last(data)
        held, big = atom(statement, name), atom(statement, "L")
        taken_for_true(statement, "given", ["==", p((1, {held: 1}), (-1, {big: 1}))])
        statement["witness"] = [[held, "1"], [big, "1"]]
        assert why(data) == f"no_change_in_L: {TIED}"


def test_a_direction_tied_to_a_moved_number_by_what_is_given_is_refused() -> None:
    """The direction (c, 0) with c == L given would read as a direction that moves with L."""
    data = written(
        """
        L, c = unknown("L", above=0), unknown("c")
        q, w, a, b, e, f, g, k = (unknown(n) for n in ["q", "w", "a", "b", "e", "f", "g", "k"])
        inner = tangent([(q, w), (w, -sin(q) / L)], along=[(q, a), (w, b)], direction=[c, 0])
        both = tangent(inner, along=[(q, e), (w, f), (a, g), (b, k)], moving=L)

        @theorem
        def it():
            return joined([], both, always=[g**2 >= 0], start=[q == 1, w == 0])
        """
    )
    statement = last(data)
    c, big = atom(statement, "c"), atom(statement, "L")
    taken_for_true(statement, "given", ["==", p((1, {c: 1}), (-1, {big: 1}))])
    statement["witness"] = [[c, "1"], [big, "1"]]
    assert why(data) == f"it: {TIED}"


def test_what_is_given_of_the_moved_number_alone_is_taken() -> None:
    """L > 0, and L == 1/2, say only which number is moved: they tie it to nothing held."""
    data = written(
        LENGTH.replace("return joined(", "with given(L == exact('1/2')):\n        return joined(")
    )
    assert "given: L - 1/2 == 0 and g > 0 and L > 0" in said(data)["in_its_length"]


# --- The checker's time is bounded (M-1), and the prover asks what the checker asks (M-2). --------

TWO = """
x, y, u, v = unknown("x"), unknown("y"), unknown("u"), unknown("v")
r = sqrt(1 + x**2 + y**2)
fly = tangent([(x, r), (y, 1 / r)], along=[(x, u), (y, v)], direction=[1, 0])

@theorem
def big():
    return joined([], fly, always=[u**2 + v**2 >= 0])
"""


def terms(found: list[tuple[int, dict[int, int]]]) -> list[Any]:
    return [[str(c), sorted([[a, n] for a, n in m.items() if n])] for c, m in found]


def test_a_rate_with_a_high_power_of_a_root_is_refused_quickly() -> None:
    """A file of under 2 KB whose written rate holds r^160 with r the root of 21 terms: `_vanishes`
    would expand p^80, for over a minute. The work it may do is counted, and it stops."""
    data = written(TWO)
    statement = last(data)
    x, y, u = atom(statement, "x"), atom(statement, "y"), atom(statement, "u")
    root = next(n for n, one in enumerate(statement["atoms"]) if "root" in one)
    of: list[tuple[int, dict[int, int]]] = [(1, {})] + [
        (1, {x: 2 * i, y: 2 * j}) for i in range(6) for j in range(6 - i) if i + j
    ]
    statement["atoms"][root] = {"root": terms(of)}
    statement["rates"] = [
        [n, rate + terms([(1, {root: 160})])] if n == u else [n, rate]
        for n, rate in statement["rates"]
    ]
    assert len(json.dumps(data)) < 2000
    began = time.perf_counter()
    assert why(data) == f"big: {TOO_LARGE}"
    assert time.perf_counter() - began < 5


def test_a_rate_whose_one_derivative_is_a_large_product_is_refused_quickly() -> None:
    """x' = r times 1,891 terms, with r the root of 861 terms: one derivative multiplies them."""
    data = written(TWO)
    statement = last(data)
    x, y = atom(statement, "x"), atom(statement, "y")
    root = next(n for n, one in enumerate(statement["atoms"]) if "root" in one)
    of: list[tuple[int, dict[int, int]]] = [(1, {})] + [
        (1, {x: 2 * i, y: 2 * j}) for i in range(41) for j in range(41 - i) if i + j
    ]
    statement["atoms"][root] = {"root": terms(of)}
    rate = [(1, {x: i, y: j, root: 1}) for i in range(61) for j in range(61 - i)]
    statement["rates"] = [[n, terms(rate)] if n == x else [n, of_] for n, of_ in statement["rates"]]
    began = time.perf_counter()
    assert why(data) == f"big: {TOO_LARGE}"
    assert time.perf_counter() - began < 5


def test_the_prover_refuses_what_the_checker_would_work_out_too_much_for(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setattr(tangents, "_MOST_WORK", 30)
    assert refused(CURVE) == [TOO_LARGE]


# --- Readers, and the letter of the moves. ---------------------------------------------------


def test_a_link_put_in_with_where_passes_on_its_claims() -> None:
    data = written(
        LENGTH
        + """
@theorem
def from_one():
    return joined(
        [in_its_length.where([(q0, 1)])], swing, always=[a**2 + b**2 >= 0],
        start=[q == 1, w == 0, t == 0],
    )
"""
    )
    lines = said(data)["from_one"]
    assert lines[-2].startswith("so, at each moment, these are derivatives at h = 0 of q, w at")
    assert "a start q = 1, w = 0 with L moved by h" in lines[-2]


SAME_AROUND = """
x, v, a, b = unknown("x"), unknown("v"), unknown("a"), unknown("b")
k, C, x0 = unknown("k", above=0), unknown("C"), unknown("x0")
spring = tangent([(x, v), (v, -k * x)], along=[(x, a), (v, b)], direction=DIRECTION)
way = ending("it moves", says(always=[C * (a**2 + b**2) >= 0]))

@theorem
def it():
    with stated("how it moves"):
        return same_for_all([C], of=[k], show=lambda: WORD(spring, [x == x0, v == 0], [way]))
"""


@pytest.mark.parametrize("word", ["goes", "tells"])
@pytest.mark.parametrize("direction", ["[1, 0]", "[C, 0]"])
def test_numbers_the_same_for_all_around_goes_and_tells_with_derivatives(
    word: str, direction: str
) -> None:
    """A direction may hold a number the same for all: it is one number, as the words say."""
    data = written(SAME_AROUND.replace("WORD", word).replace("DIRECTION", direction))
    lines = said(data)["it"]
    assert "there is a number C, made of k alone, with which all that follows is so" in lines
    moved = "(1, 0)" if direction == "[1, 0]" else "(C, 0)"
    assert any(f"moved by h times {moved} from where it is" in line for line in lines)


def test_the_letter_of_the_moves_names_no_motion_that_defines_numbers() -> None:
    """A motion that defines numbers named h prints `h.x`: the moves are then hh."""
    from totum.certificates.statements import Definition, Statement
    from totum.certificates.words import _unused_letter

    plain = Statement("joined", [], [], [], [], [], [], {}, set())
    assert _unused_letter(plain) == "h"
    named = Statement(
        "joined",
        [],
        [],
        [],
        [],
        [],
        [],
        {},
        set(),
        follows=[Definition("h", (), (), (), (), 0, {})],
    )
    assert _unused_letter(named) == "hh"


def test_a_statement_with_derivatives_used_from_another_program_is_checked_again(
    tmp_path: Path,
) -> None:
    """`use` brings the statement in the proof file, where the checker reads it again: a rate of
    a derivative changed there is refused, as in the program that wrote it."""
    (tmp_path / "swinging.totum.py").write_text(
        '"""A pendulum, in its length."""\nfrom totum import *\n' + dedent(LENGTH), encoding="utf-8"
    )
    caller = tmp_path / "caller.totum.py"
    caller.write_text(
        dedent(
            '''
            """It uses the pendulum."""
            from totum import *

            swinging = use("swinging")
            q, w, a, b, t = swinging.q, swinging.w, swinging.a, swinging.b, swinging.t


            @theorem
            def again():
                """Again."""
                return joined(
                    [swinging.in_its_length], swinging.swing, always=[a**2 + b**2 >= 0],
                    start=[q == swinging.q0, w == 0, t == 0],
                )
            '''
        ),
        encoding="utf-8",
    )
    result = check_file(caller)
    assert result.ok, result.problems
    book = Book()
    assert all([book.add(one) for one in result.theorems])
    data: dict[str, Any] = json.loads(json.dumps(book.data()))
    assert said(data)["again"][-2].endswith("with all else as it was: a, b once in h")
    used = data["statements"][0]
    for coefficient in rate(used, atom(used, "b")):
        coefficient[0] = str(-Fraction(coefficient[0]))
    assert why(data) == (
        "a step: the rate of a derivative in the start is not the derivative of the rates along it"
    )


def test_a_hand_over_takes_no_statement_with_derivatives_in_the_start() -> None:
    assert refused(
        LENGTH
        + """
@theorem
def handed():
    return handed_over(in_its_length, in_its_length)
"""
    ) == [
        "theorem 'in_its_length' shows joined, and `handed_over` takes `reaches` or `emerges` there"
    ]


def test_a_motion_that_comes_back_takes_the_claims_of_a_joined_and_not_its_meaning() -> None:
    """`comes_back` reads the rates, the start and the claims of the joined that it builds on, and
    has no field for derivatives in the start: its words print every rate, and say nothing of
    what the derivatives are."""
    data = written(
        """
        x, dx, t = unknown("x"), unknown("dx"), unknown("t")
        rates = tangent([(x, x**2), (t, 1)], along=[(x, dx)], direction=[1])

        @theorem
        def there_is_time_left():
            return lasts(
                rates, always=[x > 0, x * (2 - t) - 1 > 0], never_falls=[], so=[2 - t >= 0]
            )

        @theorem
        def it_gets_to_one_at_five():
            return happens(
                (x - 1)**2 + (dx - 1)**2 + (t - 5)**2 <= 0, rates, counts_down=2 - t, by=1,
                throughout=[2 - t >= 0],
            )

        @theorem
        def it_is_back():
            return joined(
                [there_is_time_left, it_gets_to_one_at_five], rates,
                once=[x == 1, dx == 1, t > 0], start=[x == 1, t == 0],
            )

        @theorem
        def it_goes_round():
            return comes_back(it_is_back, rates, clock=t)
        """
    )
    lines = said(data)
    assert any(line.endswith("dx once in h") for line in lines["it_is_back"])
    assert "dx changes at the rate 2 * x * dx" in lines["it_goes_round"]
    assert not any("derivatives at h = 0" in line for line in lines["it_goes_round"])
    assert "in_start" not in last(data)


ONE_OVER = """
x, dx = unknown("x"), unknown("dx")
a = unknown("a", above=0)
decay = tangent([(x, -x)], along=[(x, dx)], direction=[1 / a])

@theorem
def it():
    return joined([], decay, always=[dx**2 >= 0])
"""


def test_a_direction_with_a_denominator_starts_as_the_prover_writes_it() -> None:
    """The prover writes dx == 1 / a over its denominator, as dx a (1 / a) - (1 / a) == 0. ADR 116
    asked `dx - 1 / a == 0` only, so the second checker refused what the prover took. The start is
    still the direction itself: one that is equal to it only by `_vanishes` is refused."""
    data = written(ONE_OVER)
    lines = said(data)["it"]
    assert "at first: dx * a * (1 / (a)) - (1 / (a)) == 0" in lines
    assert "after a start moved by h times (1 / (a)) from where it is" in lines[-2]
    statement = last(data)
    dx, a = atom(statement, "dx"), atom(statement, "a")
    over = next(n for n, one in enumerate(statement["atoms"]) if "inverse" in one)
    n = start_of(statement, "dx")
    for value in ([(2, {over: 1})], [(1, {a: 1, over: 2})]):
        tampered = copy.deepcopy(data)
        set_start(
            last(tampered), n, ["==", p((1, {dx: 1, a: 1, over: 1}), *((-c, m) for c, m in value))]
        )
        assert why(tampered) == "it: a derivative in the start does not start at its direction"

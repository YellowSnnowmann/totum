"""The step `pi_between`: rational bounds of the exact angle pi in a proof (ADR 135).

A file names no number: the checker works both bounds out itself, from Machin's formula. So a proof
rests on that enclosure, and it is held here against digits of pi and against a pi that the
arithmetic-geometric mean gives, with no arctangent in either. The prover offers the bounds only
in a second search, so what was shown without them is shown as before.
"""

import json
from collections.abc import Callable
from decimal import Decimal, localcontext
from fractions import Fraction
from textwrap import dedent
from typing import Any

import pytest

from totum import certificates
from totum.certificates.intervals import _atan_bounds, _pi_bounds, _witness_pi
from totum.checking.checker import Result, check
from totum.prover.witness.book import Book

Data = dict[str, Any]

FIFTY_DIGITS = "3.14159265358979323846264338327950288419716939937510"
"""The first fifty decimals of pi, from any table of it. The next digits are 58."""


def ran(program: str) -> Result:
    return check("from totum import *\n" + dedent(program), "turn.totum.py")


def written(program: str) -> Data:
    """The proofs of a program, as another program would read them from a file."""
    result = ran(program)
    assert result.ok, result.problems
    book = Book()
    assert all([book.add(one) for one in result.theorems])
    found: Data = json.loads(json.dumps(book.data()))
    return found


def shown(claim: str) -> str:
    return f"@theorem\ndef it():\n    return show({claim})\n"


# --- The enclosure. ---


def by_the_mean_of_two_means(digits: int) -> Decimal:
    """Pi by the arithmetic-geometric mean (Gauss and Legendre), with no arctangent."""
    with localcontext() as context:
        context.prec = digits + 10
        a, b = Decimal(1), 1 / Decimal(2).sqrt()
        t, p = Decimal(1) / 4, Decimal(1)
        for _ in range(12):
            a, b, before = (a + b) / 2, (a * b).sqrt(), a
            t -= p * (before - a) ** 2
            p *= 2
        return (a + b) ** 2 / (4 * t)


def test_the_bounds_hold_pi_between_them_by_digits_that_no_arctangent_gave() -> None:
    known = Fraction(FIFTY_DIGITS)
    step = Fraction(1, 10**50)
    low, high = _witness_pi()
    lower, upper = _pi_bounds()
    # Pi is between these digits and the same with one more in the last place.
    assert lower <= low < known < known + step < high <= upper
    other = Fraction(by_the_mean_of_two_means(100))
    assert abs(other - known) < step
    assert low + Fraction(1, 10**90) < other < high - Fraction(1, 10**90)


def test_the_bounds_are_close_and_their_numbers_are_short() -> None:
    lower, upper = _pi_bounds()
    assert 0 < upper - lower < Fraction(1, 2**113)
    assert all(2**128 % one.denominator == 0 for one in (lower, upper))
    assert _pi_bounds() is _pi_bounds()


@pytest.mark.parametrize("terms", [1, 2, 3, 23, 24, 25, 26])
def test_an_arctangent_is_between_its_ends_for_an_even_and_an_odd_number_of_terms(
    terms: int,
) -> None:
    """A lower end that took the last term to be negative would be above pi with 25 terms."""
    fifth, small = _atan_bounds(5, terms), _atan_bounds(239, terms)
    assert fifth[0] < fifth[1] and small[0] < small[1]
    assert 16 * fifth[0] - 4 * small[1] < Fraction(FIFTY_DIGITS) < 16 * fifth[1] - 4 * small[0]
    closest = _atan_bounds(5, 40)
    assert fifth[0] < closest[0] < closest[1] < fifth[1]


# --- What the prover shows with them. ---


@pytest.mark.parametrize(
    "claim",
    [
        "4 - pi_angle > 0",
        "pi_angle - 3 > 0",
        "22 - 7 * pi_angle > 0",
        "106 * pi_angle - 333 > 0",
        "pi_angle**2 < 10",
        "pi_angle != 3, using=[pi_angle - 3 > 0]",
    ],
)
def test_a_bound_of_pi_is_shown_and_checked(claim: str) -> None:
    data = written(shown(claim))
    assert not certificates.check(data).problems
    assert '"pi_between"' in json.dumps(data)


@pytest.mark.parametrize("claim", ["7 * pi_angle - 22 > 0", "3 - pi_angle >= 0", "pi_angle == 3"])
def test_a_false_bound_of_pi_is_refused(claim: str) -> None:
    assert not ran(shown(claim)).ok


def test_a_length_past_seven_is_past_a_whole_turn() -> None:
    data = written("""
        x = unknown("x")

        @theorem
        def it():
            with given(x >= 7):
                return show(x**2 - 2 * pi_angle * x > 0, using=[x - 2 * pi_angle > 0])
        """)
    [[words]] = [lines for _, lines in certificates.check(data).theorems]
    assert words == ["given: x - 7 >= 0", "so: -2 * x * pi + x**2 > 0"]


def test_each_side_is_written_once_in_a_proof() -> None:
    [statement] = written(shown("pi_angle**2 < 10"))["statements"]
    steps = [step for step in statement["proofs"][0] if step[0] == "pi_between"]
    assert sorted(side for _, _, side in steps) == ["lower", "upper"]


def test_what_is_shown_without_the_bounds_does_not_use_them() -> None:
    program = 'x = unknown("x")\n\n\n@theorem\ndef it():\n    with given(x >= 0):\n'
    for claim in ("pi_angle + x > 0", "(x + pi_angle) ** 2 >= pi_angle**2"):
        data = written(program + f"        return show({claim})\n")
        assert "pi_between" not in json.dumps(data)


def test_a_question_that_may_pick_a_formula_does_not_use_the_bounds() -> None:
    """How a formula is written may rest on the answer, so an old question is answered as before."""
    result = ran("""
        @theorem
        def it():
            assert not (4 - pi_angle > 0).holds()
            return show(4 - pi_angle > 0)
        """)
    assert result.ok, result.problems


# --- One whole turn inside a definition. ---


SWING = """
x, v, J, s, x1, v1, a, b = (unknown(n) for n in ("x", "v", "J", "s", "x1", "v1", "a", "b"))
E = x1**2 + v1**2
swing = follow(
    "swing",
    [(x, v), (v, -x), (J, v**2 / 2), (s, 1)],
    of=[x1, v1],
    start=[(x, x1), (v, v1), (J, 0), (s, 0)],
    clock=s,
    at_time=2 * pi_angle,
)
kept = [
    x**2 + v**2 - E >= 0,
    E - x**2 - v**2 >= 0,
    4 * J - x * v + x1 * v1 - E * s >= 0,
    x * v - x1 * v1 + E * s - 4 * J >= 0,
]


@theorem
def it_keeps_its_energy():
    return lasts(swing.motion, always=[], never_falls=kept)


@theorem
def after_one_period():
    return joined(
        [it_keeps_its_energy],
        swing.motion,
        once=[4 * J - x * v + x1 * v1 - E * s == 0, s - 2 * pi_angle == 0],
        start=swing.starts(),
        first=s - 2 * pi_angle >= 0,
    )


@theorem
def it_goes_on_past_one_period():
    return lasts_for(
        7,
        swing.motion,
        clock=s,
        box=[(x, -E - 1, E + 1), (v, -E - 1, E + 1), (J, -E, 2 * E)],
        always=[],
        never_falls=[s >= 0, *kept],
        at_end=[s - 2 * pi_angle >= 0],
        using=[(x - v) ** 2 >= 0, (x + v) ** 2 >= 0, (x1 - v1) ** 2 >= 0, (x1 + v1) ** 2 >= 0],
    )


@theorem
def the_kinetic_energy_added_up_over_one_period():
    A = (a, b)
    return show(
        4 * swing.end(J)(*A) - swing.end(x)(*A) * swing.end(v)(*A) + a * b
        - 2 * pi_angle * (a**2 + b**2) == 0,
        using=[ends(swing, at=[a, b], first=after_one_period, goes=it_goes_on_past_one_period)],
    )
"""


def test_a_motion_that_ends_after_a_turn_of_two_pi_has_its_numbers() -> None:
    data = written(SWING)
    checked = certificates.check(data)
    assert not checked.problems
    words = dict(checked.theorems)["the_kinetic_energy_added_up_over_one_period"][0]
    assert "it ends at the moment s is 2 * pi" in words[0]
    assert '"pi_between"' in json.dumps(data)


# --- Forged files. ---


def turned(change: Callable[[Data], None]) -> list[str]:
    """What is wrong with the proof of `x - 2 pi > 0` from `x >= 7` once it is changed."""
    data = written(
        'x = unknown("x")\n\n\n@theorem\ndef it():\n    with given(x >= 7):\n'
        "        return show(x - 2 * pi_angle > 0)\n"
    )
    assert not certificates.check(data).problems
    change(data["statements"][0])
    return certificates.check(data).problems


def steps_of(statement: Data) -> list[Any]:
    return [step for step in statement["proofs"][0] if step[0] == "pi_between"]


def test_the_step_is_refused_on_an_atom_that_is_not_pi() -> None:
    def change(statement: Data) -> None:
        for step in steps_of(statement):
            step[1] = next(n for n, one in enumerate(statement["atoms"]) if "name" in one)

    assert turned(change) == ["it: this step is only for an atom of the kind pi"]


@pytest.mark.parametrize("side", ["above", "", None, 0, True, ["lower"], "355/113"])
def test_the_step_is_refused_with_a_side_that_is_neither(side: Any) -> None:
    def change(statement: Data) -> None:
        steps_of(statement)[0][2] = side

    assert turned(change) == ["it: a bound on pi is lower or upper"]


def test_the_step_takes_no_number() -> None:
    def change(statement: Data) -> None:
        steps_of(statement)[0].append("3")

    assert turned(change)


def test_a_second_angle_is_refused() -> None:
    assert turned(lambda statement: statement["atoms"].append({"pi": []})) == [
        "it: there are two angles pi"
    ]


def test_an_angle_with_a_formula_is_refused() -> None:
    def change(statement: Data) -> None:
        next(one for one in statement["atoms"] if "pi" in one)["pi"] = [["1", []]]

    assert turned(change) == ["it: the angle pi is not a formula"]


def test_an_unknown_named_pi_beside_the_angle_is_refused() -> None:
    def change(statement: Data) -> None:
        next(one for one in statement["atoms"] if "name" in one)["name"] = "pi"

    assert turned(change) == ["an unknown is named pi, and so is the angle"]


def test_a_lower_bound_does_not_stand_for_an_upper_one() -> None:
    def change(statement: Data) -> None:
        for step in steps_of(statement):
            step[2] = {"lower": "upper", "upper": "lower"}[step[2]]

    [problem] = turned(change)
    assert "do not add up" in problem

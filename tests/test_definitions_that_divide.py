"""Motions that define numbers, with rates that divide: how they are built, and what is checked."""

import json
from collections.abc import Callable
from textwrap import dedent
from typing import Any

import pytest
from conftest import add_normalized_construction

from totum import certificates
from totum.certificates.stretches import _NO_VALUE as NO_VALUE
from totum.checking.checker import Result, check
from totum.prover.witness import definitions
from totum.prover.witness.book import Book

Data = Any


def ran(program: str) -> Result:
    return check("from totum import *\n" + dedent(program), "divides.totum.py")


def said(program: str) -> list[str]:
    """What is wrong with a program, without the lines."""
    return [one.message for one in ran(program).problems]


def written(program: str) -> Data:
    """The proofs of a program, as another program would read them from a file."""
    result = ran(program)
    assert result.ok, result.problems
    book = Book()
    assert all([book.add(one) for one in result.theorems])
    found: Data = json.loads(json.dumps(book.data()))
    return found


def problems(data: Data) -> list[str]:
    return certificates.check(add_normalized_construction(data)).problems


def statement(data: Data, rule: str) -> Data:
    """The first statement by a rule."""
    return next(one for one in data["statements"] if one["rule"] == rule)


NO_DERIVATIVE = (
    "the rates, or the formula at which it ends, may have no derivative where the motion goes: "
    "what that needs is not in the rates of the motion itself"
)
NOT_ABOUT_IT = "`where` holds claims about the unknowns and arguments of the motion alone"
PLAIN_NAME = "a motion that defines numbers has a plain name of letters, digits and _"


# --- What `follow` takes, and refuses in the second checker's words. ---


def defined(rate: str, until: str = "x - 9", where: str = "", name: str = "m") -> str:
    """A motion x' = rate from k, which ends when `until` is not below 0, and a claim that names
    one of its numbers, so that the definition is written in the file."""
    return f"""
        x, s, k, a, y = (unknown(n) for n in ("x", "s", "k", "a", "y"))
        m = follow("{name}", lambda: [(x, {rate}), (s, 1)], of=[k], start=[(x, k), (s, 0)],
                   clock=s, until=lambda: {until} >= 0, where=[{where}])
        """


REFUSED = [
    ("sqrt(1 + x**2)", "x - 9", "", NO_DERIVATIVE),
    ("abs(x)", "x - 9", "", NO_DERIVATIVE),
    ("abs(x)", "x - 9", "x > 0", NO_DERIVATIVE),
    ("sqrt(x)", "x - 9", "x > 0", NO_DERIVATIVE),
    ("atan(x)", "x - 9", "", NO_DERIVATIVE),
    ("log(1 + x**2)", "x - 9", "", NO_DERIVATIVE),
    ("sin(1 / x)", "x - 9", "x > 0", NO_DERIVATIVE),
    ("sin(1 / x) + 1 / x", "x - 9", "x > 0", NO_DERIVATIVE),
    ("x", "sqrt(1 + x**2) - 2", "", NO_DERIVATIVE),
    ("x", "atan(x) - 1", "", NO_DERIVATIVE),
    ("x", "1 / x - 2", "x > 0", NO_DERIVATIVE),
]


@pytest.mark.parametrize(("rate", "until", "where", "words"), REFUSED)
def test_a_rate_that_may_have_no_derivative_is_refused_by_both_in_the_same_words(
    rate: str, until: str, where: str, words: str, monkeypatch: pytest.MonkeyPatch
) -> None:
    program = dedent(defined(rate, until, where))
    [problem] = said(program)
    assert problem.endswith(words)
    # The file that the prover would have written, checked by the second checker alone.
    monkeypatch.setattr(definitions, "_ask_definition", lambda made: None)
    assert refused_definition(program) == words


def refused_definition(program: str) -> str:
    """What the second checker says of the one definition of a program that ends with it, in a
    file that has a number of it."""
    from totum.prover.witness.table import _Table

    names: dict[str, Any] = {}
    exec("from totum import *\n" + program, names)
    made = names["m"]
    x, arguments = names["x"], names.get("at") or [names["a"]]
    table = _Table()
    number = table.formula(made.end(x)(*arguments))
    claim = ["==", [[str(n), [list(pair) for pair in m]] for m, n in number.items()]]
    data = {
        "format": 2,
        "theorems": [{"name": "t", "file": "", "shows": [0]}],
        "statements": [
            {
                "rule": "numbers",
                "proofs": [[["given", *claim, True]]],
                "given": [],
                "always": [claim],
                "start": [],
                "throughout": [],
                "goal": [],
                "witness": [],
                "atoms": table.data(),
                "follows": table.follows(),
            }
        ],
    }
    [problem] = problems(data)
    return problem.removeprefix("t: ")


@pytest.mark.parametrize(
    ("rate", "where", "printed"),
    [
        ("1 / x", "x > 0", "(1) / (x)"),
        ("1 / x", "x != 0", "(x) / (x)^2"),
        ("exp(1 / x)", "x > 0", "exp(1/(x))"),
        ("(1 + x**2) / sqrt(1 + x**2)", "", "(1 + x^2) / (sqrt(1 + x^2))"),
        ("max(x, -x)", "x > 0", "x"),
    ],
)
def test_a_rate_that_divides_is_taken_where_it_has_a_value(
    rate: str, where: str, printed: str, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Under a `where` that is wrong, `max(x, -x)` is x: the rate is what is written then."""
    program = dedent(defined(rate, where=where))
    assert said(program) == []
    names: dict[str, Any] = {}
    exec("from totum import *\n" + program, names)
    assert str(names["m"].rises()) == f"{printed} > 0"
    # The definition is not what is wrong with a file that takes a claim with its number for true.
    assert refused_definition(program) != NO_DERIVATIVE


KEPLER = """
names = ("x", "y", "u", "w", "J", "s", "x1", "y1", "u1", "w1", "K")
x, y, u, w, J, s, x1, y1, u1, w1, K = (unknown(n) for n in names)
at = [unknown(f"a{n}") for n in range(5)]


def rates():
    r = sqrt(x**2 + y**2)
    return [(x, u), (y, w), (u, -x / r**3), (w, -y / r**3), (J, K / r), (s, 1)]


m = follow(
    "kepler",
    rates,
    of=[x1, y1, u1, w1, K],
    start=[(x, x1), (y, y1), (u, u1), (w, w1), (J, 0), (s, 0)],
    clock=s,
    at_time=lambda: 2 * pi_angle * sqrt(1 / (2 / sqrt(x1**2 + y1**2) - u1**2 - w1**2)) ** 3,
    where=[
        x**2 + y**2 > 0,
        x1**2 + y1**2 > 0,
        2 - sqrt(x1**2 + y1**2) * (u1**2 + w1**2) > 0,
    ],
)
"""
"""One period about a centre that pulls as 1 / r^2, with K / r added up along it."""


def test_the_motion_of_a_planet_for_one_period_is_a_definition() -> None:
    """Both take the definition. The file is refused for what it says of one of its numbers."""
    assert said(KEPLER) == []
    assert refused_definition(KEPLER) == refused_definition(dedent(defined("1 / x", where="x > 0")))


@pytest.mark.parametrize("name", ["pi", "sin", "sqrt", "floor"])
def test_a_motion_may_not_have_the_name_of_a_function(
    name: str, monkeypatch: pytest.MonkeyPatch
) -> None:
    program = dedent(defined("1", name=name))
    assert said(program) == [PLAIN_NAME]
    monkeypatch.setattr(definitions, "_ask_definition", lambda made: None)
    assert refused_definition(program) == PLAIN_NAME


@pytest.mark.parametrize("where", ["x > 0, y > 0", "x"])
def test_where_speaks_of_the_motion_alone(where: str) -> None:
    [problem] = said(defined("1 / x", where=where))
    assert NOT_ABOUT_IT in problem


def test_nothing_that_where_says_is_given_after() -> None:
    program = defined("1 / x", where="x > 0, k > 0")
    after = """
        @theorem
        def it():
            return show(k > 0)
        """
    [problem] = said(dedent(program) + dedent(after))
    assert "does not hold in every case" in problem


def test_a_motion_that_ends_at_a_time_has_no_crossing_to_show() -> None:
    program = """
        x, s, k = unknown("x"), unknown("s"), unknown("k")
        m = follow("m", [(x, 1), (s, 1)], of=[k], start=[(x, k), (s, 0)], clock=s, at_time=k)
        m.rises()
        """
    [problem] = said(program)
    assert "a clock always rises" in problem


# --- Numbers of such a motion. ---

RISE = """
x, dx, s, x1, a = (unknown(n) for n in ("x", "dx", "s", "x1", "a"))
rise = follow("rise", lambda: [(x, 1 / x), (s, 1)], of=[x1], start=[(x, x1), (s, 0)],
              clock=s, until=x - 2 * x1 >= 0, along=[(x1, [(x, dx)])], where=[x > 0])
kept = [x - x1 >= 0, x**2 - 2 * s - x1**2 >= 0, x1**2 + 2 * s - x**2 >= 0]

@theorem
def it_grows():
    with given(x1 > 0):
        return lasts(rise.motion, always=[x > 0], never_falls=kept)

@theorem
def at_the_top():
    with given(x1 > 0):
        return joined([it_grows], rise.motion, start=rise.starts(), first=x - 2 * x1 >= 0,
                      once=[x > 0, rise.rises(), x - 2 * x1 == 0, 2 * s - 3 * x1**2 == 0])

@theorem
def it_gets_there():
    with given(x1 > 0):
        return lasts_for(3 * x1**2 / 2, rise.motion, clock=s, box=[(x, x1, 1 + 4 * x1**2)],
                         always=[x > 0], never_falls=kept, at_end=[x - 2 * x1 >= 0])

@theorem
def it_moves_with_the_start():
    with given(x1 > 0):
        return lasts(rise.moving, always=[x > 0], never_falls=[x * dx - x1 >= 0, x1 - x * dx >= 0])

@theorem
def at_the_top_with_the_start():
    with given(x1 > 0):
        return joined([it_moves_with_the_start], rise.moving, start=rise.starts(tangents=True),
                      first=x - 2 * x1 >= 0, once=[x > 0, dx - x1 * rise.rises().of == 0])

there = ends(rise, at=[a], first=at_the_top, goes=it_gets_there)
along = at_end(rise, at=[a], first=at_the_top_with_the_start)

@theorem
def half():
    with given(a > 0):
        return show(2 * rise.end(dx)(a) - 1 == 0, using=[there, along])

@theorem
def the_time_grows():
    with given(a > 0):
        return show(rise.end(s, by=x1)(a) - 3 * a == 0, 
                    using=[there, along, 2 * rise.end(dx)(a) - 1 == 0])
"""
"""x' = 1 / x from x1, until x is 2 x1, with its derivative in x1: x^2 - 2 s keeps its value."""


TURN = """
x, v, th, s, x1, v1, p, w = (unknown(n) for n in ("x", "v", "th", "s", "x1", "v1", "p", "w"))
angle = follow("angle", lambda: [(x, v), (v, -x), (th, -1 - x**2 / (x**2 + v**2)), (s, 1)],
    of=[x1, v1], start=[(x, x1), (v, v1), (th, 0), (s, 0)], clock=s, until=-th - 2 * pi_angle >= 0,
    where=[x**2 + v**2 > 0])
size, first = x**2 + v**2, x1**2 + v1**2
kept = [size - first >= 0, first - size >= 0, -th - s >= 0, th + 2 * s >= 0]

@theorem
def it_keeps_its_size():
    with given(first > 0):
        return lasts(angle.motion, always=[], never_falls=kept, using=[size > 0])

@theorem
def after_a_turn():
    with given(first > 0):
        return joined([it_keeps_its_size], angle.motion, start=angle.starts(),
                      first=-th - 2 * pi_angle >= 0,
                      once=[size > 0, angle.rises(), 2 * pi_angle - s >= 0])

@theorem
def it_turns_in_time():
    with given(first > 0):
        return lasts_for(7, angle.motion, clock=s,
            box=[(x, -1 - first, 1 + first), (v, -1 - first, 1 + first), (th, -14, 0)],
            always=[], never_falls=kept, using=[size > 0], at_end=[-th - 2 * pi_angle >= 0])

@theorem
def one_turn_takes_at_most_two_pi():
    with given(p**2 + w**2 > 0):
        return show(2 * pi_angle - angle.end(s)(p, w) >= 0,
            using=[ends(angle, at=[p, w], first=after_a_turn, goes=it_turns_in_time)])
"""
"""An angle that turns at the rate -1 - x^2 / (x^2 + v^2) about a centre, for one turn of 2 pi. The
box holds the centre, and what lasts keeps the state away from it."""


@pytest.mark.parametrize("program", [RISE, TURN], ids=["rise", "turn"])
def test_a_number_of_a_motion_whose_rates_divide_is_shown_and_checked(program: str) -> None:
    assert certificates.check(written(program)).problems == []


def test_a_divisor_whose_sign_nothing_says_at_the_end_is_refused() -> None:
    """`rise` is built where x > 0, and what `ends` cites says of x only that 1 / x > 0."""
    [problem, *_] = said(
        RISE.replace("once=[x > 0, rise.rises(), x - 2 * x1 == 0, ", "once=[rise.rises(), ")
    )
    assert "as what is above zero, and nothing says that it is so at the end" in problem


def test_what_a_cited_theorem_is_given_is_shown_at_the_arguments_where_it_divides() -> None:
    """Only what was so at the end is put in with nothing asked. What `goes` is given is not."""
    given = RISE.replace(
        "def it_gets_there():\n    with given(x1 > 0):",
        "def it_gets_there():\n    with given(x1 > 0), given(1 / x1 <= 5):",
    )
    assert given != RISE
    assert any("what `goes` cites was given it" in one for one in said(given)), said(given)
    assert said(given.replace("with given(a > 0)", "with given(a > 1)")) == []


def test_a_crossing_that_is_not_said_is_refused() -> None:
    [problem, *_] = said(RISE.replace("rise.rises(), ", ""))
    assert "the first moment has to be a crossing" in problem


# --- A `lasts_for` whose box holds a place where a rate has no value. ---


@pytest.fixture(scope="module")
def turned() -> str:
    return json.dumps(written(TURN))


def changed(turned: str, change: Callable[[Data], None]) -> list[str]:
    data = json.loads(turned)
    change(statement(data, "lasts_for"))
    return problems(data)


def test_smooth_takes_a_polynomial_that_lasts_and_not_another(turned: str) -> None:
    """The floor `x^2 + v^2 - x1^2 - v1^2 >= 0` is taken, and not as `>`, nor what does not last."""

    def also(kind: str, of: Data) -> Callable[[Data], None]:
        return lambda told: told["smooth"].append(["given", kind, of, False])

    floor = statement(json.loads(turned), "lasts_for")["start"][1][1]
    assert changed(turned, also(">=", floor)) == []
    for kind, of in ((">", floor), ("==", floor), (">=", [["1", [[0, 1]]]])):
        [problem, *_] = changed(turned, also(kind, of))
        assert problem.endswith("a proof assumes what it may not")


def test_smooth_without_a_proof_says_where_the_rate_may_have_no_value(turned: str) -> None:
    def empty(told: Data) -> None:
        told["smooth"] = []

    assert any(one.endswith(NO_VALUE) for one in changed(turned, empty))


HALF = """
x, s = unknown("x"), unknown("s")


@theorem
def it():
    with given(x > 0):
        rates = [(x, -1 / (2 * x)), (s, 1)]
        return lasts_for({time}, rates, clock=s, box=[(x, 0, 1)], always=[x > 0],
                         never_falls=[{floor}], using=[x != 0], at_end=[x >= 0])
"""
"""x' = -1 / (2 x): from x = 1, x^2 = 1 - s, and the motion ends at s = 1."""


def test_a_motion_that_ends_before_the_time_does_not_last_for_it() -> None:
    """It is shown to last for half of the time that it has. The same proofs do not show that it
    lasts for all of it, or for longer."""
    kept = "x**2 + s - 1 >= 0, 1 - s - x**2 >= 0, 1 - x >= 0"
    data = written(HALF.format(time="exact('1/2')", floor=kept))
    assert problems(data) == []
    for time in ("1", "2"):
        longer = json.loads(json.dumps(data))
        statement(longer, "lasts_for")["until"] = [[time, []]]
        assert problems(longer) != []


def test_a_strict_claim_that_lasts_is_read_as_not_below_zero() -> None:
    """`x > 0` lasts up to the end of the motion at x = 0, so it does not keep x from 0."""
    [problem] = said(HALF.format(time=2, floor="1 - x >= 0"))
    assert NO_VALUE in problem


def test_a_claim_that_divides_is_not_taken_for_the_closed_set() -> None:
    """`1 / x - 1 >= 0` holds for 0 < x <= 1, which is not closed, and would give 1 / x a value."""
    [problem] = said(HALF.format(time=2, floor="1 / x - 1 >= 0"))
    assert NO_VALUE in problem

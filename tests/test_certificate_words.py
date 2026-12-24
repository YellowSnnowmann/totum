"""The second checker prints only what it checked, and refuses what it does not read."""

import copy
import json
import re
from fractions import Fraction
from pathlib import Path
from textwrap import dedent
from typing import Any

import pytest
from conftest import add_normalized_construction

from totum import certificates
from totum.certificates import Atom, Polynomial, Statement
from totum.certificates.statement_reader import _read_statement
from totum.checking.checker import check
from totum.prover.witness.book import Book

PRINTED = 'x, t = unknown("x"), unknown("t")\n'


def written(program: str) -> dict[str, Any]:
    """The proofs of a program, as another program would read them from a file."""
    result = check("from totum import *\n" + dedent(program), "words.totum.py")
    assert result.ok, result.problems
    book = Book()
    assert all([book.add(one) for one in result.theorems])
    found: dict[str, Any] = json.loads(json.dumps(book.data()))
    return found


def said(data: dict[str, Any]) -> dict[str, list[str]]:
    """What the checker prints for each theorem, which shows one statement."""
    checked = certificates.check(data)
    assert not checked.problems, checked.problems
    return {name: lines for name, [lines] in checked.theorems}


def why(data: dict[str, Any]) -> str:
    problems = certificates.check(data).problems
    assert problems, "it was accepted"
    return problems[0]


def square() -> dict[str, Any]:
    """A file that shows that x^2 is not below zero, written by hand."""
    statement = {
        "rule": "numbers",
        "atoms": [{"name": "x"}],
        "given": [],
        "always": [[">=", [["1", [[0, 2]]]]]],
        "proofs": [[["sum", ">=", [["1", [[0, 2]]]], [["1", [], [[["1", [[0, 1]]]]]]]]]],
    }
    return add_normalized_construction(
        {"format": 2, "statements": [statement], "theorems": [{"name": "it", "shows": [0]}]}
    )


# --- 8. The name of a theorem is one plain name. ---


@pytest.mark.parametrize(
    "name",
    [
        "every_number_is_above_one\n  so: x - 1 > 0\n\na_square",
        "a\tb",
        "a b",
        "a: b",
        "",
        "a" + chr(0x200F) + "b",  # A right-to-left mark.
        "a" + chr(0x200D) + "b",  # A joiner, which Python takes in a name, and which is not seen.
        chr(0xFF41),  # A wide a, which Python reads as a plain one.
        "1a",
        7,
        None,
    ],
)
def test_refuses_a_theorem_name_that_is_not_one_plain_name(name: object) -> None:
    data = square()
    data["theorems"][0]["name"] = name
    assert why(data) == "the name of a theorem is not one plain name, as Python writes it"


@pytest.mark.parametrize(
    # The longest name is the most characters that a name may have (ADR 127).
    "name",
    ["it", "a_square_is_not_below_zero", chr(0x3C8) + "_stays", "x" * 1000],
)
def test_takes_the_name_of_any_python_function(name: str) -> None:
    data = square()
    data["theorems"][0]["name"] = name
    assert [one for one, _ in certificates.check(data).theorems] == [name]


def test_prints_no_name_that_is_refused_in_an_error() -> None:
    data = square()
    data["theorems"][0]["name"] = "it\nso: 1 == 0"
    data["statements"][0]["always"] = [[">", [["1", [[0, 2]]]]]]
    assert all("\n" not in problem for problem in certificates.check(data).problems)


def test_refuses_what_a_theorem_has_that_is_not_read() -> None:
    data = square()
    data["theorems"][0]["says"] = "every number is above one"
    assert why(data) == "a theorem has a field that is not read"
    data = square()
    data["theorems"][0]["file"] = ["a", "b"]
    assert why(data) == "the file of a theorem is not a text"
    data = square()
    data["comment"] = "all of it is proved"
    assert why(data) == "the file has a field that is not read"


def test_does_not_print_a_kind_or_a_rule_from_the_file() -> None:
    data = square()
    data["statements"][0]["rule"] = "numbers\nso: 1 == 0"
    assert why(data) == "it: there is no rule 'numbers\\nso: 1 == 0'"
    data = square()
    data["statements"][0]["atoms"].append({"sin\u200f": []})
    assert why(data) == "it: nothing is known of atoms of the kind 'sin\\u200f'"
    data = square()
    data["statements"][0]["proofs"][0][0][0] = "so:\n1 == 0"
    assert why(data) == "it: unknown: 'so:\\n1 == 0'"


# --- 15. A statement says something. ---


def test_refuses_a_statement_that_says_nothing() -> None:
    data = {
        "format": 2,
        "theorems": [{"name": "riemann_hypothesis", "shows": [0]}],
        "statements": [{"rule": "numbers", "atoms": [], "always": [], "proofs": []}],
    }
    add_normalized_construction(data)
    assert why(data) == "riemann_hypothesis: it says nothing"


def test_refuses_a_theorem_that_shows_no_statement() -> None:
    data = square()
    data["theorems"][0]["shows"] = []
    assert why(data) == "it shows nothing"


JOINED_NOTHING = (
    PRINTED
    + """
@theorem
def stays():
    return lasts([(x, 1), (t, 1)], always=[], never_falls=[x >= 0])

@theorem
def joined_and_said_nothing():
    return joined([stays], [(x, 1), (t, 1)], always=[x >= 0], start=[x >= 0])
"""
)


def test_refuses_a_join_that_says_nothing() -> None:
    data = written(JOINED_NOTHING)
    statement = data["statements"][-1]
    statement["always"], statement["proofs"] = [], []
    assert why(data) == "joined_and_said_nothing: it says nothing"


# --- 10. "At some later moment" says that the motion may end first. ---

HITS = (
    PRINTED
    + """
rates = [(x, x**2), (t, 1)]

@theorem
def gets_to_100():
    return hits(t - 100, rates, rising_by=1)

@theorem
def the_clock_gets_to_100():
    return joined([gets_to_100], rates, once=[t == 100], start=[x == 1, t == 0])
"""
)


def test_a_first_hit_says_that_the_motion_may_end_first() -> None:
    """x' = x^2 from 1 ends at t = 1, so the clock never gets to 100: the words have to allow it."""
    lines = said(written(HITS))
    assert lines["gets_to_100"][-1] == (
        "so, at the start or later, unless the motion ends first: t - 100 == 0"
    )
    assert lines["the_clock_gets_to_100"][-1] == (
        "so, at the start or later, unless the motion ends first: t - 100 == 0"
    )


def test_what_happens_says_that_the_motion_may_end_first() -> None:
    lines = said(
        written(
            PRINTED
            + """
@theorem
def it():
    return happens(x >= 1, [(x, 1)], counts_down=1 - x, by=1)
"""
        )
    )
    assert lines["it"][-1] == "so, at the start or later, unless the motion ends first: x - 1 >= 0"


REACHES = (
    PRINTED
    + """
@theorem
def it():
    return reaches([(x, 1), (t, 1)], start=[x == 0, t == 0], goal=[x >= 1], within=2)
"""
)


def test_a_reach_shows_that_the_motion_gets_there() -> None:
    assert said(written(REACHES))["it"][-1] == "so, at the start or later: x - 1 >= 0"


def test_a_join_that_waits_for_a_reach_gets_there_too() -> None:
    program = (
        REACHES
        + """
@theorem
def joined_on():
    return joined([it], [(x, 1), (t, 1)], once=[x >= 1], start=[x == 0, t == 0])
"""
    )
    assert said(written(program))["joined_on"][-1] == "so, at the start or later: x - 1 >= 0"


def test_a_join_that_waits_for_a_reach_and_for_a_first_hit_may_end_first() -> None:
    program = (
        REACHES.replace("goal=[x >= 1]", "goal=[x >= 1, t < 3]")
        + """
@theorem
def hit():
    return hits(t - 3, [(x, 1), (t, 1)], rising_by=1)

@theorem
def joined_on():
    return joined([it, hit], [(x, 1), (t, 1)], once=[t == 3], start=[x == 0, t == 0])
"""
    )
    assert said(written(program))["joined_on"][-1] == (
        "so, at the start or later, unless the motion ends first: t - 3 == 0"
    )


FLOOR = """
h, v = unknown("h"), unknown("v")
FALL = [(h, v), (v, -10)]

@theorem
def it_gets_to_the_ground():
    return reaches(FALL, start=[h == 1, v == 0], goal=h == -5, within=3)

@theorem
def joined_with_a_floor():
    return joined(
        [it_gets_to_the_ground], FALL, start=[h == 1, v == 0], once=[h == -5], throughout=[h >= 0]
    )
"""


def test_a_join_that_takes_more_for_true_at_every_moment_may_end_first() -> None:
    """The motion ends where `h >= 0` stops being true, before the ground at -5 that it reaches."""
    lines = said(written(FLOOR))
    assert lines["it_gets_to_the_ground"][-1] == "so, at the start or later: h + 5 == 0"
    assert lines["joined_with_a_floor"][-2:] == [
        "at first: h - 1 == 0 and v == 0",
        "so, at the start or later, unless the motion ends first: h + 5 == 0",
    ]


def test_a_reach_with_something_given_of_what_moves_is_refused() -> None:
    data = written(REACHES)
    data["statements"][-1]["given"] = [[">=", [["1", [[0, 1]]], ["1", []]]]]
    data["statements"][-1]["witness"] = [[0, "0"]]
    assert why(data) == "it: it moves"


# --- 9. What goes round goes on for ever only if it gets back. ---

ROUND = (
    PRINTED
    + """
# x' = x^2 from x = 1 is x = 1 / (1 - t). It rises, ends at t = 1, and never comes back.
rates = [(x, x**2), (t, 1)]

@theorem
def there_is_time_left():
    return lasts(rates, always=[x > 0, x * (2 - t) - 1 > 0], never_falls=[], so=[2 - t >= 0])

@theorem
def it_gets_to_one_at_five():
    return happens(
        (x - 1)**2 + (t - 5)**2 <= 0, rates, counts_down=2 - t, by=1, throughout=[2 - t >= 0]
    )

@theorem
def it_is_back():
    return joined(
        [there_is_time_left, it_gets_to_one_at_five],
        rates,
        once=[x == 1, t > 0],
        start=[x == 1, t == 0],
    )

@theorem
def it_goes_round():
    return comes_back(it_is_back, rates, clock=t)
"""
)


def test_a_motion_that_may_end_first_goes_round_only_if_it_gets_back() -> None:
    assert said(written(ROUND))["it_goes_round"][-3:] == [
        "so, at some later moment, unless the motion ends first: "
        "2 * x - x**2 + 10 * t - t**2 - 26 >= 0 and x - 1 == 0 and t > 0",
        "if it gets there, then from that moment on: x is what it was one turn before, where a "
        "turn is as long as it took to that moment by the clock t",
        "and if it gets there, nothing ends it: one motion from that start goes on for ever",
    ]


def test_the_page_on_going_round_shows_those_words() -> None:
    page = (Path(__file__).parent.parent / "docs/specs/rounds.md").read_text(encoding="utf-8")
    [_, shown] = re.findall(r"^```text\n(.*?)^```", page, re.M | re.S)
    assert said(written(ROUND))["it_goes_round"][-3:] == shown.splitlines()


# --- 11. Integrals by parts that differ print differently. ---

BY_PARTS = """
t, e, edot, e0, e1, e2 = (unknown(n) for n in ("t", "e", "edot", "e0", "e1", "e2"))
A1, B1 = by_parts(
    e, 1, [(t, 1), (e, edot)], by=t, start=0, end=1, at_start=[(e, e0)], at_end=[(e, e1)]
)
A2, B2 = by_parts(
    e, 1, [(t, 1), (e, edot)], by=t, start=0, end=1, at_start=[(e, e0)], at_end=[(e, e2)]
)
K = integral(edot * t, [(t, 1)], by=t, start=0, end=1)

@theorem
def two_differ_by_one():
    with given(e1 == e2 + 1):
        return show((B1 + A1) - (B2 + A2) == 1)

@theorem
def one_is_not_the_other():
    with given(edot == 0, e1 == e0 + 1):
        return show(B1 + A1 - K == 1)
"""


def test_integrals_by_parts_print_their_ends_and_what_changes_along() -> None:
    lines = said(written(BY_PARTS))
    path = "as e goes from e0 to {} at the rate edot"
    (open1, whole1), (open2, whole2) = (
        (
            f"open_integral(0 dt from 0 to 1, {path.format(end)})",
            f"integral(edot dt from 0 to 1, {path.format(end)})",
        )
        for end in ("e1", "e2")
    )
    assert lines["two_differ_by_one"][-1] == (
        f"so: {open1} - {open2} + {whole1} - {whole2} - 1 == 0"
    )
    assert lines["one_is_not_the_other"][-1] == (
        f"so: {open1} - integral(edot dt from 0 to 1) + {whole1} - 1 == 0"
    )


SHARED = """
t, e, edot, z, p = (unknown(n) for n in ("t", "e", "edot", "z", "p"))
A, B = by_parts(t, e, [(t, 1), (e, edot)], by=t, start=0, end=1, at_start=[(e, 0)], at_end=[(e, z)])

@theorem
def it():
    return lasts([(p, B * p)], always=[p > 0])
"""


def test_says_nothing_never_changes_of_a_name_that_an_integral_binds() -> None:
    """What the integral binds, `e` and `edot`, is not a name that the motion leaves be."""
    lines = said(written(SHARED))["it"]
    assert lines[0] == (
        "p changes at the rate p * integral(e dt from 0 to 1, as e goes from 0 to z at the rate "
        "edot)"
    )
    assert "z never changes" in lines
    assert not any(line.startswith(("e never", "edot never")) for line in lines)


def test_still_says_that_a_name_that_is_also_free_never_changes() -> None:
    lines = said(written(SHARED.replace("(p, B * p)", "(p, B * p * edot)")))["it"]
    assert "edot, z never change" in lines


def test_says_that_a_name_with_a_bound_that_is_used_never_changes() -> None:
    """A margin of what settles is in no claim, only in the bound that is used of it."""
    x: Polynomial = {((0, 1),): Fraction(1)}
    statement = Statement(
        "lasts",
        [Atom("unknown", "x"), Atom("unknown", "e", above=Fraction(0))],
        given=[],
        always=[(">", x)],
        start=[(">", x)],
        throughout=[],
        goal=[],
        rates={0: x},
        fixed={1},
        bounds={1},
    )
    assert certificates.in_words(statement) == [
        "x changes at the rate x",
        "e never changes",
        "given: e > 0",
        "at first: x > 0",
        "so, from then on: x > 0",
    ]


# --- An unknown named pi is not the angle. ---


def test_refuses_an_unknown_named_pi_beside_the_angle() -> None:
    root = [["1", [[0, 1]]], ["-3", []]]
    atoms = [{"name": "pi"}, {"pi": []}, {"cos": [["1", [[1, 1]]]]}]
    data: dict[str, Any] = add_normalized_construction(
        {
            "format": 2,
            "statements": [
                {
                    "rule": "numbers",
                    "atoms": atoms,
                    "given": [["==", root]],
                    "witness": [[0, "3"]],
                    "always": [["==", root]],
                    "proofs": [[["given", "==", root, True]]],
                }
            ],
            "theorems": [{"name": "it", "shows": [0]}],
        }
    )
    assert why(data) == "an unknown is named pi, and so is the angle"
    data["statements"][0]["atoms"][0] = {"whole": "pi"}
    data["statements"][0]["given"], data["statements"][0]["always"] = [], [[">=", [["1", []]]]]
    data["statements"][0]["witness"] = []
    data["statements"][0]["proofs"] = [[["sum", ">=", [["1", []]], [["1", [], []]]]]]
    data["statements"][0]["construction"] = [["always", 0, [["number", "1"]]]]
    assert why(data) == "an unknown is named pi, and so is the angle"


def test_refuses_an_unknown_named_pi_beside_the_angle_in_another_statement() -> None:
    pi: dict[str, list[Any]] = {"pi": []}
    one = square()
    other = copy.deepcopy(one["statements"][0])
    other["atoms"] = [{"name": "y"}, pi]
    one["statements"][0]["atoms"] = [{"name": "pi"}]
    one["statements"].append(other)
    one["theorems"].append({"name": "two", "shows": [1]})
    assert why(one) == "an unknown is named pi, and so is the angle"


# --- Loose ends: what is not read, and numbers in another form. ---


@pytest.mark.parametrize("time", [1.0, True, 1, "0.5", "1/0", "-1"])
def test_a_reach_takes_its_times_only_as_the_writer_writes_them(time: object) -> None:
    data = written(REACHES)
    data["statements"][-1]["steps"][0]["time"] = time
    assert why(data) in ("it: a time is not an exact number", "it: a step takes no time")


TOPPED_UP = """
C, u = unknown("C"), unknown("u")
k, tau = unknown("k"), unknown("tau")
step, cap = unknown("step"), unknown("cap")
fix = [k * 36000 == 1, tau == 21600, step * 500 == 1, cap * 100 == 1]


@theorem
def tops_up_safely():
    with given(*fix):
        return lasts(
            [(C, -k * C), (u, 1)],
            always=[cap - C > 0],
            throughout=[C > 0],
            events=[
                event(
                    [(C, C + step), (u, u * 0)],
                    when=[u == tau, cap - C - step > 0],
                    example=[C == exact("0.001"), u == 21600] + fix,
                )
            ],
            example=[C == exact("0.002"), u == 0] + fix,
        )
"""
"""A level cleared at a steady rate and topped up again and again: a motion with an event."""


def test_a_statement_read_alone_keeps_its_events() -> None:
    """Reading a statement gives back its jumps, so its words still say that the motion jumps.

    They used to be read only by the rule that checks their proofs, so a statement read from a
    file and put back into words lost them. The words then said that the level stays under its
    ceiling through a motion that is never topped up, which is another claim, and a weaker one to
    assume: anyone reading it would be told the wrong thing.
    """
    raw = written(TOPPED_UP)["statements"][-1]
    assert "events" in raw, "the file writes the event"
    statement = _read_statement(raw)
    [(steps, when)] = statement.events
    assert len(steps) == 2 and len(when) == 2
    words = certificates.in_words(statement)
    [jump] = [line for line in words if line.startswith("at each event")]
    assert "C becomes C + step" in jump and "u becomes 0" in jump, jump
    assert "just before it" in jump, jump


BOUNCES = """
x, v = unknown("x"), unknown("v")
g, e = unknown("g", above=0), unknown("e", above=0)
c, u, T = unknown("c"), unknown("u"), unknown("T")

landing = event(
    [(v, -e * v), (c, 0), (u, -e * v)],
    first=x <= 0,
    example=[x == 0, v == -2, u == 2, c == 4, g == 1, e == 1, T == 1],
)


@theorem
def after_every_bounce():
    with given(e <= 1):
        return lasts(
            [(x, v), (v, -g), (c, 1), (u, 0)],
            always=[u > 0],
            never_falls=[
                v - u + g * c >= 0,
                v - u + g * c <= 0,
                v**2 + 2 * g * x - u**2 >= 0,
                v**2 + 2 * g * x - u**2 <= 0,
            ],
            events=[landing],
            so=[v >= u - g * T],
            when=[c <= T],
            example=[x == 3 / 2, v == 1, c == 1, u == 2, g == 1, e == 1, T == 1],
        )
"""
"""A bouncing ball: its one event has to happen, at the first moment it reaches the floor."""


def test_a_statement_read_alone_keeps_the_level_of_an_event_that_has_to_happen() -> None:
    """An event that has to happen is printed as one, and not as one that may be skipped.

    `must` used to be set only by the rule, while replaying a proof. A statement read from a file
    therefore printed the other branch, "at each event, if ... just before it", which says the
    bounce need never happen: a motion whose reset is optional is not the one the file holds, and
    reading its events without its level made that reading look complete while still saying it.
    """
    raw = written(BOUNCES)["statements"][-1]
    assert any("first" in one for one in raw["events"]), "the file writes an event that must happen"
    statement = _read_statement(raw)
    assert statement.must is not None
    words = certificates.in_words(statement)
    [happens] = [line for line in words if line.startswith("at the first moment after the start")]
    assert "an event happens, and at no other" in happens, happens
    assert not [line for line in words if line.startswith("at each event")], words


def test_a_motion_has_only_one_event_when_one_of_them_has_to_happen() -> None:
    """The shape rule the level is read under, asked of a statement that carries no proof."""
    raw = written(BOUNCES)["statements"][-1]
    raw["events"] = [*raw["events"], {"steps": [], "when": [], "proofs": []}]
    with pytest.raises(
        certificates.Refused, match="an event that has to happen is the only one of a motion"
    ):
        _read_statement(raw)


def test_checking_the_proof_of_an_event_does_not_count_it_twice() -> None:
    """The rule puts what it checked in the place of what was read, rather than adding to it.

    An event with `first` is held to a `when` that the checker makes, not the one the file wrote,
    so the rule still has the last word on what the statement carries.
    """
    data = written(TOPPED_UP)
    checked = certificates.check(data)
    assert not checked.problems, checked.problems
    [lines] = [lines for _, [lines] in checked.theorems]
    assert len([line for line in lines if line.startswith("at each event")]) == 1, lines


def test_refuses_an_event_that_moves_what_has_no_rate() -> None:
    """Only what moves jumps, asked of the statement now, so one with no proof is held to it."""
    data = written(TOPPED_UP)
    raw = data["statements"][-1]
    fixed = min(atom for atom in raw["fixed"])
    raw["events"][0]["steps"] = [[fixed, [["1", []]]]]
    with pytest.raises(certificates.Refused, match="only what has a rate jumps at an event"):
        _read_statement(raw)


def test_refuses_a_join_with_events_that_it_does_not_read() -> None:
    data = written(HITS)
    data["statements"][-1]["events"] = [{"steps": [], "when": [], "proofs": []}]
    assert why(data) == "the_clock_gets_to_100: a statement has a field that its rule does not read"


FIELDS = {
    "numbers": "on",
    "cases": "events",
    "each_n": "events",
    "lasts": "links",
    "happens": "clocked",
    "hits": "events",
    "settles": "links",
    "repeats": "rates",
    "joined": "events",
    "reaches": "proofs",
    "encloses": "proofs",
    "comes_back": "proofs",
    "tells": "proofs",
    "goes": "proofs",
}


@pytest.mark.parametrize("rule", sorted(FIELDS))
def test_every_rule_refuses_a_field_that_it_does_not_read(rule: str) -> None:
    data: dict[str, Any] = add_normalized_construction(
        {
            "format": 2,
            "statements": [{"rule": rule, "atoms": [], FIELDS[rule]: [], "unread": 1}],
            "theorems": [{"name": "it", "shows": [0]}],
        }
    )
    assert why(data) == "it: a statement has a field that its rule does not read"
    del data["statements"][0]["unread"]
    assert why(data) == "it: a statement has a field that its rule does not read"


def test_refuses_a_field_that_is_not_read_inside_a_join() -> None:
    data = written(HITS)
    data["statements"][-1]["links"][0]["events"] = []
    assert why(data) == "the_clock_gets_to_100: a link has a field that is not read"


@pytest.mark.parametrize(
    "atom",
    [
        {"name": "y", "says": "y is above 0"},
        {"pi": [], "name": "y"},
        {"whole": "z", "name": "y"},
        {"floor": [], "name": "y"},
        {"root": [], "least": []},
    ],
)
def test_refuses_an_atom_with_a_field_that_is_not_read(atom: dict[str, Any]) -> None:
    data = square()
    data["statements"][0]["atoms"].append(atom)
    assert why(data) == "it: an atom has a field that is not read"

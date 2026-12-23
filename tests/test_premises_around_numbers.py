"""Premises at every point around numbers the same for all, with no field chosen (ADR 122).

"There is a number C, made of k alone, such that for every push F with |F| <= eps at every point,
each motion stays in a band": the premise is in the statement inside `same_for_all`, taken for
true there, and checked with its example by `_check_same_for_all`, as the driver checks only the
statement around. With numbers alone, a premise that names a chosen number is refused, as it
would be printed among what the numbers do with no proof (as ADR 121 decided for fields). Each
way in which a file changed by hand could make the second checker print a false claim is refused
here, with its message.
"""

import copy
import json
import re
from itertools import pairwise
from pathlib import Path
from textwrap import dedent
from typing import Any

import pytest

from totum import certificates
from totum.checking.checker import check
from totum.prover.witness.book import Book


def written(program: str) -> dict[str, Any]:
    """The proofs of a program, as another program would read them from a file."""
    result = check("from totum import *\n" + dedent(program), "around.totum.py")
    assert result.ok, [problem.message for problem in result.problems]
    book = Book()
    assert all([book.add(one) for one in result.theorems])
    found: dict[str, Any] = json.loads(json.dumps(book.data()))
    return found


def said(data: dict[str, Any]) -> dict[str, list[str]]:
    """What the second checker prints for each theorem, shown or resting on what is stated."""
    checked = certificates.check(data)
    assert not checked.problems, checked.problems
    shown = [(name, lines) for name, [lines] in checked.theorems]
    resting = [(name, lines) for name, [lines], _ in checked.resting]
    return dict([*shown, *resting])


def why(data: dict[str, Any]) -> str:
    """Why the second checker refuses a file."""
    problems = certificates.check(data).problems
    assert problems, "it was accepted"
    return problems[0]


def refused(program: str) -> str:
    """Why the prover refuses a program."""
    result = check("from totum import *\n" + dedent(program), "around.totum.py")
    assert not result.ok, "it was accepted"
    return result.problems[0].message


def statement_of(data: dict[str, Any], name: str) -> dict[str, Any]:
    """The statement that a theorem shows."""
    [theorem] = [one for one in data["theorems"] if one["name"] == name]
    [number] = theorem["shows"]
    found: dict[str, Any] = data["statements"][number]
    return found


def atom(statement: dict[str, Any], name: str) -> int:
    """The number of an unknown in the atoms of a statement."""
    [found] = [n for n, one in enumerate(statement["atoms"]) if one.get("name") == name]
    return found


def jet_at(statement: dict[str, Any], argument: list[Any]) -> int:
    """A jet of the one field of a statement, with no derivative, at a polynomial: added to its
    atoms if it is not there, as a copy of one that is."""
    atoms = statement["atoms"]
    [first, *_] = [one for one in atoms if "jet" in one and one["jet"]["index"] == [0]]
    for number, one in enumerate(atoms):
        if "jet" in one and one["jet"]["index"] == [0]:
            [[_, found]] = one["jet"]["arguments"]
            if found == argument:
                return number
    added = copy.deepcopy(first)
    [[dimension, _]] = added["jet"]["arguments"]
    added["jet"]["arguments"] = [[dimension, argument]]
    atoms.append(added)
    return len(atoms) - 1


def alone(number: int, scale: str = "1", power: int = 1) -> list[Any]:
    """An atom as a polynomial in a file."""
    return [[scale, [[number, power]]]]


def term(scale: str, *powers: tuple[int, int]) -> list[Any]:
    """A term of a polynomial in a file, its atoms in order."""
    return [scale, [list(pair) for pair in sorted(powers)]]


SMALL = """
x, k, eps, C, y, a, q = (unknown(n) for n in ("x", "k", "eps", "C", "y", "a", "q"))
F = field("F", "1", of=[y], order=1)
W = field("W", "1", of=[q], order=1)
SMALL = everywhere([F(y)**2 <= eps**2], at=[y], example=[(F, 0)])
band = ending("it stays in a band", says(always=[4 * eps**2 + C * a**2 - C * x**2 > 0]))


# x' = -k x + F(x) with F^2 <= eps^2: p = 4 eps^2 - C x^2 with C = k^2 has
# p' + k p = k (k x - F)^2 + k (4 eps^2 - F^2) >= 3 k eps^2 > 0. C reads k alone, not F.
@theorem
def one_band_for_every_small_push():
    with given(k > 0, eps > 0, C > 0), SMALL:
        return same_for_all([(C, k**2)], of=[k], show=lambda: lasts(
            [(x, -k * x + F(x))], [4 * eps**2 - C * x**2 > 0]))


@theorem
def a_stated_band():
    with given(k > 0, eps > 0, C > 0), SMALL:
        with stated("one band for every small push, from every start"):
            return same_for_all([C], of=[k], show=lambda: tells(
                [(x, -k * x + F(x))], [x == a], [band]))


# The same, with a field W chosen too, whose witness k q makes the rate -k x + F(x) again.
@theorem
def with_a_chosen_field_too():
    with given(k > 0, eps > 0, C > 0), SMALL:
        return same_for_all([(C, k**2), (W, k * q)], of=[k], show=lambda: lasts(
            [(x, -2 * k * x + F(x) + W(x))], [4 * eps**2 - C * x**2 > 0]))


# An example may name a chosen number, as any fixed unknown: F = C meets F >= 0 by C > 0, which
# is claimed of C and shown from k > 0.
@theorem
def an_example_made_of_the_number():
    with given(k > 0, C > 0):
        with everywhere([F(y) >= 0], at=[y], example=[(F, C)]):
            return same_for_all([(C, k)], of=[k], show=lambda: lasts(
                [(x, -k * x + F(x))], [C * x > 0]))
"""

BAND_WORDS = [
    "k never changes",
    "given: k > 0",
    "there is a number C, made of k alone, with which C > 0, and all that follows is so",
    "field F of (y) through order 1, defined at every point",
    "at every point y: eps**2 - F(y)**2 >= 0",
    "x changes at the rate -x * k + F(x)",
    "eps never changes",
    "given: eps > 0",
    "at first: -x**2 * C + 4 * eps**2 > 0",
    "so, from then on: -x**2 * C + 4 * eps**2 > 0",
]


@pytest.fixture(scope="module")
def small() -> dict[str, Any]:
    """The pushed decay, shown and stated, with numbers alone and with a field chosen too."""
    return written(SMALL)


def inner_of(data: dict[str, Any], name: str) -> dict[str, Any]:
    """The statement inside `same_for_all` that a theorem shows."""
    found: dict[str, Any] = statement_of(data, name)["inner"]
    return found


# --- What it says (A1, A2, A8). ---


def test_one_band_for_every_small_push_is_said_line_by_line(small: dict[str, Any]) -> None:
    assert said(small)["one_band_for_every_small_push"] == BAND_WORDS
    statement = statement_of(small, "one_band_for_every_small_push")
    # The premise is in the statement inside, and the one around takes nothing at every point.
    assert not {"everywhere", "examples", "examples_shown"} & statement.keys()
    assert len(statement["inner"]["everywhere"]) == 1
    assert "field_choice" not in statement and "field_claimed" not in statement


def test_a_stated_band_prints_its_premise_after_the_number(small: dict[str, Any]) -> None:
    words = said(small)["a_stated_band"]
    assert words[2] == BAND_WORDS[2] and words[3:5] == BAND_WORDS[3:5]
    assert [name for name, _, _ in certificates.check(small).resting] == ["a_stated_band"]
    # What is taken for true is checked with its example on the open path too.
    forged = copy.deepcopy(small)
    [proof] = inner_of(forged, "a_stated_band")["examples_shown"][0]
    proof[-1][2] = alone(atom(statement_of(forged, "a_stated_band"), "eps"), "2", 2)
    assert why(forged) == "a_stated_band: the parts do not add up to the goal"


def test_a_field_chosen_too_prints_the_premise_after_both(small: dict[str, Any]) -> None:
    words = said(small)["with_a_chosen_field_too"]
    assert words[2] == (
        "there are a number C, made of k alone, and a field W of (q) through order 1, made of k "
        "alone besides (q), defined at every point, with which C > 0, and all that follows is so"
    )
    assert words[3:5] == BAND_WORDS[3:5]


def test_an_example_may_name_a_number_shown_from_what_is_claimed(small: dict[str, Any]) -> None:
    words = said(small)["an_example_made_of_the_number"]
    assert words[2:5] == [
        "there is a number C, made of k alone, with which C > 0, and all that follows is so",
        "field F of (y) through order 1, defined at every point",
        "at every point y: F(y) >= 0",
    ]


# --- A premise that no field meets, inside (A3). ---


def _unmet(statement: dict[str, Any]) -> list[Any]:
    """-1 - F(y)^2 >= 0, which no field meets."""
    return [">=", [["-1", []], ["-1", [[jet_at(statement, alone(atom(statement, "y"))), 2]]]]]


@pytest.mark.parametrize(
    ("name", "proofs", "message"),
    [
        ("one_band_for_every_small_push", "forged", "a proof shows something else"),
        (
            "one_band_for_every_small_push",
            "dropped",
            "each premise needs proofs that the example meets it",
        ),
        (
            "one_band_for_every_small_push",
            "too many",
            "each premise needs proofs that the example meets it",
        ),
        ("a_stated_band", "forged", "a proof shows something else"),
        ("a_stated_band", "dropped", "each premise needs proofs that the example meets it"),
        ("with_a_chosen_field_too", "forged", "a proof shows something else"),
    ],
)
def test_a_premise_inside_that_no_field_meets_is_refused(
    small: dict[str, Any], name: str, proofs: str, message: str
) -> None:
    """Before ADR 122 the driver checked only the statement around, and a premise inside was
    refused by the reader: now `_check_same_for_all` checks it, with numbers alone too."""
    forged = copy.deepcopy(small)
    inner = inner_of(forged, name)
    inner["everywhere"][0]["claims"] = [_unmet(statement_of(forged, name))]
    if proofs == "dropped":
        del inner["examples_shown"]
    elif proofs == "too many":
        inner["examples_shown"].append([])
    assert why(forged) == f"{name}: {message}"


# --- A premise that names a chosen number (A4, A5, A6). ---

ALONE = (
    "with numbers alone, a premise at every point names a number that is chosen: say what is "
    "claimed of the numbers in `given`, as a premise about a number and a field is not taken yet"
)


def _of_the_number(statement: dict[str, Any]) -> list[Any]:
    """C y^2 - k y + 1 >= 0: of the number and its list alone, at every y."""
    c, k, y = (atom(statement, name) for name in ("C", "k", "y"))
    return [">=", [term("1", (c, 1), (y, 2)), term("-1", (k, 1), (y, 1)), ["1", []]]]


def _of_the_number_and_the_field(statement: dict[str, Any]) -> list[Any]:
    """C eps^2 - F(y)^2 >= 0: a hypothesis about C, which is not taken."""
    c, eps, y = (atom(statement, name) for name in ("C", "eps", "y"))
    return [">=", [term("1", (c, 1), (eps, 2)), term("-1", (jet_at(statement, alone(y)), 2))]]


def _inside_an_argument(statement: dict[str, Any]) -> list[Any]:
    """eps^2 - F(C y)^2 >= 0: C only inside the argument of a jet."""
    c, eps, y = (atom(statement, name) for name in ("C", "eps", "y"))
    inside = jet_at(statement, [term("1", (c, 1), (y, 1))])
    return [">=", [["1", [[eps, 2]]], ["-1", [[inside, 2]]]]]


@pytest.mark.parametrize("name", ["one_band_for_every_small_push", "a_stated_band"])
@pytest.mark.parametrize(
    "premise", [_of_the_number, _of_the_number_and_the_field, _inside_an_argument]
)
def test_with_numbers_alone_a_premise_that_names_a_number_is_refused(
    small: dict[str, Any], name: str, premise: Any
) -> None:
    """With `examples_shown: [[]]` given on purpose, as for a premise that is claimed: it is
    refused by the split, not by an example proof that it lacks, on both paths."""
    forged = copy.deepcopy(small)
    statement = statement_of(forged, name)
    inner = statement["inner"]
    inner["everywhere"][0]["claims"] = [premise(statement)]
    inner["examples_shown"] = [[]]
    assert why(forged) == f"{name}: {ALONE}"


def test_with_a_field_chosen_a_premise_about_a_number_and_another_field_is_refused(
    small: dict[str, Any],
) -> None:
    """ADR 121 refuses it, and so does ADR 122: no hypothesis names a chosen number."""
    name = "with_a_chosen_field_too"
    forged = copy.deepcopy(small)
    statement = statement_of(forged, name)
    statement["inner"]["everywhere"][0]["claims"] = [_of_the_number_and_the_field(statement)]
    statement["inner"]["examples_shown"][0] = []
    assert why(forged) == (
        f"{name}: a premise at every point names what is chosen and what is not in its list: "
        "what is claimed of a field or a number names its list alone, and a premise about them "
        "and another thing is not taken yet"
    )


# The epsilon-delta form, through one more fixed number d: "for every eps > 0 there is delta, made
# of eps alone, such that for every d <= delta and every push with F^2 <= d, ...". The premise names
# d and no chosen number; `delta - d >= 0` is given of the rest, a hypothesis that names delta, as
# ADR 110 takes one. p = 4 d - x^2 has p' + p = (x - F)^2 + 4 d - F^2 >= 3 d >= 0 for x' = -x + F.
EPSILON_DELTA = """
x, eps, delta, d, y = (unknown(n) for n in ("x", "eps", "delta", "d", "y"))
F = field("F", "1", of=[y], order=1)
PUSH = everywhere([F(y)**2 <= d], at=[y], example=[(F, 0)])


@theorem
def epsilon_delta_through_one_more_number():
    with given(eps > 0, delta > 0, d >= 0, delta - d >= 0), PUSH:
        return same_for_all([(delta, eps**2 / 4)], of=[eps], show=lambda: lasts(
            [(x, -x + F(x))], [4 * d - x**2 > 0]))
"""


def test_the_epsilon_delta_form_is_said_through_one_more_fixed_number() -> None:
    assert said(written(EPSILON_DELTA))["epsilon_delta_through_one_more_number"] == [
        "eps never changes",
        "given: eps > 0",
        "there is a number delta, made of eps alone, with which delta > 0, and all that follows "
        "is so",
        "field F of (y) through order 1, defined at every point",
        "at every point y: d - F(y)**2 >= 0",
        "x changes at the rate -x + F(x)",
        "d never changes",
        "given: d >= 0 and delta - d >= 0",
        "at first: -x**2 + 4 * d > 0",
        "so, from then on: -x**2 + 4 * d > 0",
    ]
    # With delta in the premise itself, it is refused, as a hypothesis about a chosen number.
    direct = EPSILON_DELTA.replace(
        "PUSH = everywhere([F(y)**2 <= d], at=[y], example=[(F, 0)])",
        "PUSH = everywhere([F(y)**2 <= delta], at=[y], example=[(F, 0)])",
    )
    assert refused(direct).startswith(
        "a premise at every point names a number that `same_for_all` chooses, and no field is "
        "chosen"
    )


# --- What the proofs about the numbers may use (A7, A8). ---


def _at_point(statement: dict[str, Any]) -> list[Any]:
    """The premise at x, as a step."""
    return ["at_point", 0, 0, [alone(atom(statement, "x"))], []]


def test_a_claim_about_the_number_rests_on_no_premise_nor_the_rest_given(
    small: dict[str, Any],
) -> None:
    """Attack 2: what is claimed of C could otherwise rest on a property of F, or on what is
    given of what is not in the lists, and print as made of k alone."""
    name = "one_band_for_every_small_push"
    statement = statement_of(small, name)
    eps = atom(statement, "eps")
    for word, step in [
        ("claimed", _at_point(statement)),
        ("defined", _at_point(statement)),
        ("claimed", ["given", ">", alone(eps), False]),
    ]:
        forged = copy.deepcopy(small)
        # At the end: a step refers to those before it by place, and what a proof may take for
        # true is asked before what it shows.
        statement_of(forged, name)[word][0].append(step)
        expected = (
            "there is no such premise at every point"
            if step[0] == "at_point"
            else "a proof assumes what it may not"
        )
        assert why(forged) == f"{name}: {expected}", word


@pytest.mark.parametrize("name", ["one_band_for_every_small_push", "with_a_chosen_field_too"])
def test_an_example_proof_does_not_take_the_formula(small: dict[str, Any], name: str) -> None:
    forged = copy.deepcopy(small)
    statement = statement_of(forged, name)
    [[_, place], *_] = statement["choice"]
    kind, formula = statement["inner"]["given"][place]
    statement["inner"]["examples_shown"][0][0].append(["given", kind, formula, False])
    assert why(forged) == f"{name}: a proof assumes what it may not"


@pytest.mark.parametrize("name", ["one_band_for_every_small_push", "a_stated_band"])
def test_a_proof_of_a_value_takes_the_formula_neither_shown_nor_stated(
    small: dict[str, Any], name: str
) -> None:
    """The proof that a premise has a value takes what is given but the formulas too (ADR 122 and
    123), as the example proofs do. So a goal and its proof pass one check: C - k**2 == 0, the
    formula of the shown statement, is refused in the proof of each, and the stated one has no
    formula to take."""
    forged = copy.deepcopy(small)
    statement = statement_of(forged, name)
    inner = statement["inner"]
    c, k = atom(statement, "C"), atom(statement, "k")
    formula = [term("1", (c, 1)), term("-1", (k, 2))]
    assert ("choice" in statement) == (name == "one_band_for_every_small_push")
    inner["everywhere_defined"][0].append(["given", "==", formula, False])
    assert why(forged) == f"{name}: a proof assumes what it may not"


# --- Where premises may be (A9, A10, A11). ---


def test_the_statement_around_takes_nothing_at_every_point(small: dict[str, Any]) -> None:
    name = "one_band_for_every_small_push"
    forged = copy.deepcopy(small)
    statement = statement_of(forged, name)
    for word in ("everywhere", "examples", "examples_shown"):
        statement[word] = copy.deepcopy(statement["inner"][word])
    assert why(forged) == f"{name}: only a motion with a field takes what holds at every point"


def test_a_given_of_the_list_that_names_a_field_is_refused(small: dict[str, Any]) -> None:
    """k - F(0) > 0 would tie the list to F, and so the number made of it."""
    name = "one_band_for_every_small_push"
    forged = copy.deepcopy(small)
    statement = statement_of(forged, name)
    k = atom(statement, "k")
    at_zero = jet_at(statement, [])
    inner = statement["inner"]
    inner["given"].append([">", [term("1", (k, 1)), term("-1", (at_zero, 1))]])
    inner["construction"].append(
        ["given", len(inner["given"]) - 1, [["normalized", inner["given"][-1][1]]]]
    )
    assert why(forged) == (
        f"{name}: with a premise at every point, what is given is about no field: say it in a "
        "premise"
    )


@pytest.mark.parametrize("point", ["k", "C"])
def test_a_point_of_a_premise_is_not_a_number_or_in_a_list(
    small: dict[str, Any], point: str
) -> None:
    name = "one_band_for_every_small_push"
    forged = copy.deepcopy(small)
    statement = statement_of(forged, name)
    statement["inner"]["everywhere"][0]["at"] = [atom(statement, point)]
    assert why(forged) == f"{name}: a point of a premise is in no other part of the statement"


def test_the_prover_refuses_what_is_taken_for_true_of_a_number_and_a_field_alone() -> None:
    """C - F(0) > 0 throughout names a number and nothing that moves (A11)."""
    program = (
        SMALL
        + """

@theorem
def a_band_with_a_hidden_choice():
    with given(k > 0, eps > 0, C > 0), SMALL:
        return same_for_all([(C, k**2)], of=[k], show=lambda: lasts(
            [(x, -k * x + F(x))], [4 * eps**2 - C * x**2 > 0], throughout=[C - F(0) > 0]))
"""
    )
    assert refused(program) == (
        "'C - F(0) > 0' is taken for true at every moment, at first, or at an event, and names a "
        "number and nothing that moves: say it in a `given` around `same_for_all`, where it is "
        "claimed and shown"
    )


def test_the_checker_refuses_what_is_taken_for_true_of_a_number_and_a_field_alone(
    small: dict[str, Any],
) -> None:
    name = "one_band_for_every_small_push"
    forged = copy.deepcopy(small)
    statement = statement_of(forged, name)
    c, at_zero = atom(statement, "C"), jet_at(statement, [])
    inner = statement["inner"]
    inner["throughout"] = [[">", [term("1", (c, 1)), term("-1", (at_zero, 1))]]]
    inner["construction"].append(["throughout", 0, [["normalized", inner["throughout"][0][1]]]])
    assert why(forged) == (
        f"{name}: what is taken for true at every moment, at first, or at an event names a number "
        "and nothing that moves: say it in `given`, where it is claimed and shown"
    )


# --- What the statement inside reads (A12). ---

LINKS = """
x, w, a, R, B, c, y = (unknown(n) for n in ("x", "w", "a", "R", "B", "c", "y"))
F = field("F", "1", of=[y], order=1)
slide = [(x, w * (1 + F(x)**2))]
stays = ending("it stays behind a mark", says(always=[x <= R]), some=[R])
BOUNDED = everywhere([F(y)**2 <= 1], at=[y], example=[(F, 0)])
UNDER = everywhere([F(y)**2 <= c], at=[y], example=[(F, 0)])


@theorem
def it_stays_behind():
    with given(w <= 0), BOUNDED:
        return lasts(slide, always=[], never_falls=[x <= R])


@theorem
def for_a_slow_one():
    with given(w <= 0), BOUNDED:
        return tells(slide, [x == a], [stays], answers(stays, [it_stays_behind], some=[(R, a)]))


@theorem
def a_mark_past_every_slow_start():
    with given(w <= 0, B - a > 0), BOUNDED:
        return same_for_all([(B, a + 1)], of=[a], show=lambda: tells(
            slide, [x == a], [stays], goes_by(for_a_slow_one)))


@theorem
def it_stays_under():
    with given(c > 0), UNDER:
        return lasts([(x, -x + F(x))], [4 * c - x**2 > 0])


# The link is placed with c for c: 4 B - x^2 > 0 follows from 4 c - x^2 > 0, as B = 1 + c.
@theorem
def one_link():
    with given(c > 0, B > 0), UNDER:
        return same_for_all([(B, 1 + c)], of=[c], show=lambda: joined(
            [it_stays_under], [(x, -x + F(x))], start=[x == 0], always=[4 * B - x**2 > 0]))
"""


def test_a_method_inside_goes_by_one_with_the_same_premise() -> None:
    words = said(written(LINKS))
    assert words["a_mark_past_every_slow_start"][1:3] == [
        "there is a number B, made of a alone, with which -a + B > 0, and all that follows is so",
        "field F of (y) through order 1, defined at every point",
    ]
    assert words["one_link"][-1] == "so, from then on: -x**2 + 4 * B > 0"


def test_a_link_brings_in_no_premise_about_a_number() -> None:
    """The link's c put in as B would make its premise one about B, which is not one here; and
    no premise here may name B, for such a link to fit."""
    data = written(LINKS)
    statement = statement_of(data, "one_link")
    b, c, y = atom(statement, "B"), atom(statement, "c"), atom(statement, "y")
    placed = copy.deepcopy(data)
    [link] = statement_of(placed, "one_link")["inner"]["links"]
    [place] = [n for n, into in enumerate(link["into"]) if into == alone(c)]
    link["into"][place] = alone(b)
    assert why(placed) == "one_link: a premise at every point there is not one here"
    statement["inner"]["everywhere"][0]["claims"] = [
        [">=", [term("1", (b, 1)), term("-1", (jet_at(statement, alone(y)), 2))]]
    ]
    assert why(data) == f"one_link: {ALONE}"


# --- The prover (A13). ---


@pytest.mark.parametrize(
    "premise",
    ["F(y)**2 <= C * eps**2", "F(C * y)**2 <= eps**2", "C * y**2 + k >= 0"],
)
def test_the_prover_refuses_a_premise_around_that_names_a_number(premise: str) -> None:
    program = (
        SMALL
        + f"""

@theorem
def a_hypothesis_about_the_number():
    with given(k > 0, eps > 0, C > 0):
        with everywhere([{premise}], at=[y], example=[(F, 0)]):
            return same_for_all([(C, k**2)], of=[k], show=lambda: lasts(
                [(x, -k * x + F(x))], [4 * eps**2 - C * x**2 > 0]))
"""
    )
    assert refused(program) == (
        "a premise at every point names a number that `same_for_all` chooses, and no field is "
        "chosen: say what is claimed of the numbers in a `given` around it, as a premise about a "
        "number and a field is not taken yet"
    )


def test_the_prover_refuses_a_premise_about_a_number_opened_inside_show() -> None:
    program = (
        SMALL
        + """

@theorem
def opened_inside():
    def inside():
        with everywhere([C * a**2 + k >= 0], at=[a]):
            return lasts([(x, -k * x + F(x))], [4 * eps**2 - C * x**2 > 0])

    with given(k > 0, eps > 0, C > 0), SMALL:
        return same_for_all([(C, k**2)], of=[k], show=inside)
"""
    )
    assert refused(program).startswith(
        "a premise at every point names a number that `same_for_all` chooses"
    )


def test_the_prover_shows_an_example_without_the_formulas() -> None:
    """Inside `show` the formula C = k^2 is given, and the block's own check would take it: the
    example F = C meets F(y) - k^2 >= 0 only by it. `certificates/` refuses that, and so does the
    prover, before anything is written."""
    program = (
        SMALL
        + """

@theorem
def met_by_the_formula_alone():
    def inside():
        with everywhere([F(y) - k**2 >= 0], at=[y], example=[(F, C)]):
            return lasts([(x, -k * x + F(x))], [C * x > 0])

    with given(k > 0, C > 0):
        return same_for_all([(C, k**2)], of=[k], show=inside)
"""
    )
    assert refused(program) == (
        "the example does not meet '- k^2 + F(y) >= 0' at every point from what is given but the "
        "formulas of the numbers, or that cannot be shown: claim in `given` what it needs of them, "
        "or give fields with which it does"
    )


def test_the_prover_with_a_field_chosen_refuses_a_premise_about_a_number_around() -> None:
    program = (
        SMALL
        + """

@theorem
def a_hypothesis_beside_a_field():
    with given(k > 0, eps > 0, C > 0):
        with everywhere([F(y)**2 <= C * eps**2], at=[y], example=[(F, 0)]):
            return same_for_all([(C, k**2), (W, k * q)], of=[k], show=lambda: lasts(
                [(x, -2 * k * x + F(x) + W(x))], [4 * eps**2 - C * x**2 > 0]))
"""
    )
    assert refused(program) == (
        "a premise at every point around `same_for_all` names a field or a number that it "
        "chooses: say what is claimed of them with `claimed_everywhere` inside `show`"
    )


def test_the_programs_of_the_decision_print_what_it_shows() -> None:
    """Each program of ADR 122 prints, for its last theorem, the text that follows it."""
    page = (
        Path(__file__).parent.parent / "docs/adr/0122-premises-around-numbers-and-in-goes.md"
    ).read_text(encoding="utf-8")
    blocks = re.findall(r"^```(python totum|text)\n(.*?)^```", page, re.M | re.S)
    pairs = [
        (program, shown)
        for (kind, program), (after, shown) in pairwise(blocks)
        if kind == "python totum" and after == "text"
    ]
    assert len(pairs) == 3
    for program, shown in pairs:
        *_, name = re.findall(r"^def (\w+)\(", program, re.M)
        assert said(written(program))[name] == shown.splitlines(), name
    assert pairs[0][1].splitlines() == BAND_WORDS

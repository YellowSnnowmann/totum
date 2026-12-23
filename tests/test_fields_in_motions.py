"""Fields of unknown shape in the rates and claims of a motion (ADR 112)."""

import copy
import json
from textwrap import dedent
from typing import Any

import pytest

from totum import certificates
from totum.checking.checker import check
from totum.prover.witness.book import Book

# A body in a potential V of unknown shape: its rate has the slope of V, so V has order 2.
POTENTIAL = """
x, v, E = unknown("x"), unknown("v"), unknown("E")
q = unknown("q")
V = field("V", "1", of=[q], order=2)
FALL = [(x, v), (v, -partial(V(x), x))]
"""


def _written(source: str) -> dict[str, Any]:
    """The proof file of a program that is accepted, checked again by `certificates/`."""
    result = check(dedent(source), "fields.totum.py")
    assert result.ok, [problem.message for problem in result.problems]
    book = Book()
    assert all(book.add(theorem) for theorem in result.theorems)
    data: dict[str, Any] = json.loads(json.dumps(book.data()))
    replay = certificates.check(data)
    assert not replay.problems, replay.problems
    return data


def _words(data: dict[str, Any]) -> list[list[str]]:
    replay = certificates.check(data)
    assert not replay.problems, replay.problems
    return [lines for _, shown in replay.theorems for lines in shown]


def _refused(data: dict[str, Any]) -> str:
    [problem] = certificates.check(data).problems
    return problem


def _problem(source: str) -> str:
    result = check(dedent(source), "fields.totum.py")
    assert result.problems, "it was accepted"
    return result.problems[0].message


def _atom(statement: dict[str, Any], name: str, index: list[int] | None = None) -> int:
    """The number of an unknown, or of a jet of a field at an index, in a statement."""
    for number, atom in enumerate(statement["atoms"]):
        jet = atom.get("jet")
        if index is None and atom.get("name") == name:
            return number
        if index is not None and jet is not None and jet["name"] == name and jet["index"] == index:
            return number
    raise AssertionError(f"no atom {name} {index}")


def test_the_energy_in_any_potential_is_kept() -> None:
    data = _written(
        POTENTIAL
        + """
@theorem
def energy_is_kept():
    return lasts(FALL, [], never_falls=[E - v**2 / 2 - V(x) >= 0])
"""
    )
    assert _words(data) == [
        [
            "field V of (q) through order 2, defined at every point",
            "x changes at the rate v",
            "v changes at the rate -V(x) [jet q=1]",
            "E never changes",
            "at first: -(1/2) * v**2 + E - V(x) >= 0",
            "so, from then on: -(1/2) * v**2 + E - V(x) >= 0",
        ]
    ]


def test_an_action_is_kept_for_every_shape_of_the_energy_in_it() -> None:
    """With the energy K(P(q, p)), P changes at K'(P) (P_q P_p - P_p P_q), which is 0."""
    data = _written("""
        @theorem
        def the_action_is_kept():
            q, p, J = unknown("q"), unknown("p"), unknown("J")
            s, a, b = unknown("s"), unknown("a"), unknown("b")
            K = field("K", "1", of=[s], order=2)
            P = field("P", "1", of=[a, b], order=2)
            H = K(P(q, p))
            rates = [(q, partial(H, p)), (p, -partial(H, q))]
            return lasts(rates, [], never_falls=[J - P(q, p) >= 0, P(q, p) - J >= 0])
        """)
    [lines] = _words(data)
    assert lines[:4] == [
        "field P of (a, b) through order 2, defined at every point",
        "field K of (s) through order 2, defined at every point",
        "q changes at the rate P(q, p) [jet b=1] * K(P(q, p)) [jet s=1]",
        "p changes at the rate -K(P(q, p)) [jet s=1] * P(q, p) [jet a=1]",
    ]


DRIFT = """
x, c = unknown("x"), unknown("c")
y = unknown("y")
F = field("F", "1", of=[y], order=1)
PUSHED = [(x, c + F(x)**2)]
"""


@pytest.mark.parametrize(
    ("claim", "last"),
    [
        (
            "happens(x >= 0, PUSHED, counts_down=-x, by=c)",
            "so, at the start or later, unless the motion ends first: x >= 0",
        ),
        (
            "eventually(x >= 0, PUSHED, by=c)",
            "so, at the start or later, unless the motion ends first: x >= 0",
        ),
        (
            "hits(x, PUSHED, rising_by=c)",
            "so, at the start or later, unless the motion ends first: x == 0",
        ),
    ],
)
def test_a_motion_with_any_push_gets_there(claim: str, last: str) -> None:
    data = _written(
        DRIFT + f"\n@theorem\ndef gets_there():\n    with given(c > 0):\n        return {claim}\n"
    )
    [lines] = _words(data)
    assert lines[:2] == [
        "field F of (y) through order 1, defined at every point",
        "x changes at the rate c + F(x)**2",
    ]
    assert lines[-1] == last


def test_a_join_builds_on_a_motion_with_a_field() -> None:
    data = _written(
        POTENTIAL
        + """
@theorem
def energy():
    return lasts(FALL, [], never_falls=[E - v**2 / 2 - V(x) >= 0])

@theorem
def twice_the_energy():
    return joined([energy], FALL, always=[2 * E - v**2 - 2 * V(x) >= 0],
                  start=[E - v**2 / 2 - V(x) >= 0])
"""
    )
    assert _words(data)[-1][-1] == "so, from then on: -v**2 + 2 * E - 2 * V(x) >= 0"


TELLS = """
x, w, a = unknown("x"), unknown("w"), unknown("a")
N, R = unknown("N"), unknown("R")
y = unknown("y")
F = field("F", "1", of=[y], order=1)
slide = [(x, w * (1 + F(x)**2))]
gets_away = ending("it goes past every mark", says(once=[x > N], always=[x > N], for_each=[N]))
stays = ending("it stays behind a mark", says(always=[x <= R]), some=[R])


@theorem
def it_gets_past():
    with given(w > 0):
        return happens(x > N, slide, counts_down=N + 1 - x, by=w)


@theorem
def and_stays_past():
    with given(w > 0):
        return lasts(slide, always=[x > N])


@theorem
def it_stays_behind():
    with given(w <= 0):
        return lasts(slide, always=[], never_falls=[x <= R])


away = answers(gets_away, [it_gets_past, and_stays_past])
near = answers(stays, [it_stays_behind], some=[(R, a)])

@theorem
def it():
    return tells(slide, start=[x == a], endings=[gets_away, stays], method=asks(w > 0, away, near))
"""


def test_one_method_tells_how_a_slide_with_any_drag_ends() -> None:
    data = _written(TELLS)
    lines = _words(data)[-1]
    assert lines[:2] == [
        "field F of (y) through order 1, defined at every point",
        "x changes at the rate w + w * F(x)**2",
    ]


def test_a_kept_claim_about_a_field_goes_through_an_event_at_the_state_it_makes() -> None:
    data = _written(
        POTENTIAL
        + """
@theorem
def kicked():
    turn = event([(v, -v)])
    return lasts(FALL, [], never_falls=[E - v**2 / 2 - V(x) >= 0], events=[turn])
"""
    )
    assert "at each event: v becomes -v" in _words(data)[0]


def _shifted() -> dict[str, Any]:
    """An event moves the argument of a field in a claim that it keeps."""
    return _written(
        DRIFT
        + """
@theorem
def shifted():
    step = event([(x, x + 1)])
    return lasts([(x, 0)], [1 + F(x)**2 > 0], events=[step])
"""
    )


def test_refuses_an_event_proof_that_keeps_a_field_at_the_old_state() -> None:
    """At x := x + 1 the claim speaks of F(x + 1). Read at F(x) it would say: F(x) > 0 lasts."""
    data = _shifted()
    [statement] = data["statements"]
    here = _atom(statement, "F", [0])
    [later] = [
        n
        for n, atom in enumerate(statement["atoms"])
        if "jet" in atom and n != here and atom["jet"]["name"] == "F"
    ]
    forged = copy.deepcopy(data)
    [event] = forged["statements"][0]["events"]
    [proof] = event["proofs"]
    proof["into"][here] = [["1", [[here, 1]]]]
    proof["steps"] = json.loads(json.dumps(proof["steps"]).replace(f"[{later}, ", f"[{here}, "))
    assert _refused(forged) == "shifted: a field in a motion is put in at other arguments"


def test_refuses_an_event_proof_that_puts_a_number_for_a_field() -> None:
    data = _shifted()
    [statement] = data["statements"]
    here = _atom(statement, "F", [0])
    forged = copy.deepcopy(data)
    [proof] = forged["statements"][0]["events"][0]["proofs"]
    proof["into"][here] = [["2", []]]
    assert _refused(forged) == "shifted: a field in a motion may stand only for the same field"


def test_refuses_a_link_that_puts_another_formula_for_a_field() -> None:
    data = _written(
        POTENTIAL
        + """
@theorem
def energy():
    return lasts(FALL, [], never_falls=[E - v**2 / 2 - V(x) >= 0])

@theorem
def again():
    return joined([energy], FALL, always=[E - v**2 / 2 - V(x) >= 0],
                  start=[E - v**2 / 2 - V(x) >= 0])
"""
    )
    there = data["statements"][0]
    value = _atom(there, "V", [0])
    forged = copy.deepcopy(data)
    [link] = forged["statements"][1]["links"]
    link["into"][value] = [["1", [[_atom(forged["statements"][1], "x"), 2]]]]
    assert _refused(forged) == "again: a field in a motion may stand only for the same field"


def test_a_field_in_a_rate_needs_an_order_more_than_its_derivatives_there() -> None:
    message = _problem("""
        @theorem
        def too_rough():
            x, v, q = unknown("x"), unknown("v"), unknown("q")
            V = field("V", "1", of=[q], order=1)
            return lasts([(x, v), (v, -partial(V(x), x))], [], never_falls=[v**2 >= 0])
        """)
    assert message == (
        "field V is in a rate with derivatives of order 1, so it needs order 2 for the motion "
        "from a start to be one: declare it so"
    )
    data = _written(
        POTENTIAL
        + """
@theorem
def energy_is_kept():
    return lasts(FALL, [], never_falls=[E - v**2 / 2 - V(x) >= 0])
"""
    )
    forged = copy.deepcopy(data)
    for atom in forged["statements"][0]["atoms"]:
        if "jet" in atom:
            atom["jet"]["order"] = 1
    assert _refused(forged) == (
        "energy_is_kept: a field in a rate needs one order more than the derivatives of it there"
    )


def test_the_words_say_the_order_of_a_field() -> None:
    """Two statements that differ in a field's order read differently (ADR 104)."""
    lines = _words(
        _written(DRIFT + "\n@theorem\ndef it():\n    return lasts(PUSHED, [], [x**2 >= x**2])\n")
    )
    raised = _words(
        _written(
            DRIFT.replace("order=1", "order=2")
            + "\n@theorem\ndef it():\n    return lasts(PUSHED, [], [x**2 >= x**2])\n"
        )
    )
    assert lines[0][0] == "field F of (y) through order 1, defined at every point"
    assert raised[0][0] == "field F of (y) through order 2, defined at every point"


def test_a_field_in_an_event_is_refused() -> None:
    message = _problem(
        DRIFT
        + """
@theorem
def pushed_at_an_event():
    step = event([(x, x + F(x))])
    return lasts([(x, 0)], [1 + x**2 > 0], events=[step])
"""
    )
    assert message.startswith("the event 'x -> x + F(x)' has a field in what it makes")
    data = _shifted()
    forged = copy.deepcopy(data)
    statement = forged["statements"][0]
    here = _atom(statement, "F", [0])
    [event] = statement["events"]
    event["when"] = [["==", [["1", [[here, 1]]]]]]
    assert _refused(forged) == (
        "shifted: a field is not in what an event makes, or in when it happens, yet"
    )


_REFUSED = (
    "repeats",
    "settles",
    "settles_at",
    "returns",
    "comes_back",
    "root",
    "no_closed_orbit",
    "reaches",
    "periodic_orbit",
    "encloses",
    "emerges",
    "handover",
    "there_is",
    "there_is_by",
    "refutes",
    "cases",
    "each_n",
)


@pytest.mark.parametrize("rule", _REFUSED)
def test_every_other_rule_refuses_a_field(rule: str) -> None:
    """Each of these rules argues without a field. It gets one only with an argument of its own."""
    jet = {
        "name": "F",
        "coordinates": [[0, [0] * 7]],
        "dimension": [0] * 7,
        "order": 2,
        "arguments": [[[0] * 7, [["1", [[0, 1]]]]]],
        "index": [0],
        "result_dimension": [0] * 7,
    }
    statement = {"rule": rule, "atoms": [{"name": "x"}, {"jet": jet}], "construction": []}
    data = {"format": 2, "theorems": [], "statements": [statement]}
    assert _refused(data) == (
        "a step: a field is only for a claim about numbers or partials that `show` makes, and "
        "for the motions of lasts, happens, hits, eventually, joined, tells, goes"
    )


def test_the_prover_refuses_a_field_under_another_rule_of_motion() -> None:
    message = _problem(
        DRIFT
        + """
@theorem
def it_settles():
    L, w = unknown("L"), unknown("w", above=0)
    with given(c > 0):
        return settles(x**2, [(x, -c * x * (1 + F(x)**2))], at=L, within=w, never_below=0)
"""
    )
    assert message == (
        "a field is not taken in a motion under the rule 'settles' yet; only lasts, happens, "
        "hits, eventually, joined, tells, goes take one"
    )

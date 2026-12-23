"""What holds at every point: open statements, and more refusals of the checker (ADR 113)."""

import copy
import json
from fractions import Fraction
from typing import Any

import pytest
from test_premises_at_every_point import (
    CANONICAL,
    DECAY,
    DECAYS,
    _number,
    _refused,
    _steps,
    _written,
)

from totum import certificates
from totum.certificates.atoms import Atom, Jet
from totum.certificates.core import Claim, Polynomial
from totum.certificates.premises import _check_premises
from totum.certificates.rounds import _check_comes_back
from totum.certificates.statements import Premise, Statement

# A rise that a push F with F^2 <= eps^2 can only slow: x stays at or above where it began.
RISE = """
x, a, eps, y, R = unknown("x"), unknown("a"), unknown("eps"), unknown("y"), unknown("R")
F = field("F", "1", of=[y], order=1)
rise = [(x, eps**2 - F(x)**2)]
up = ending("it stays up", says(always=[x >= R]), some=[R])
SMALL = everywhere([F(y)**2 <= eps**2], at=[y], example=[(F, 0)])

@theorem
def stays_up():
    with SMALL:
        return lasts(rise, always=[], never_falls=[x >= R])

near = answers(up, [stays_up], some=[(R, a)])
"""
FIRST = """
@theorem
def first():
    with SMALL:
        return tells(rise, [x == a], [up], near)
"""
OPEN = """
@theorem
def still_open():
    with SMALL:
        with stated("a method is still to be found"):
            return tells(rise, [x == a], [up])
"""


def test_a_method_that_goes_by_another_takes_its_premise_word_for_word() -> None:
    """With eps there put in as 2 eps, `F(y)^2 <= 4 eps^2` here would pass for the other's premise.

    Then the claim that x stays up would be said of every push up to 2 eps, which is false: with
    eps = 1, a = 0 and F = 2 everywhere, x(t) = -3t.
    """
    data = _written(
        RISE
        + FIRST
        + """
@theorem
def second():
    with SMALL:
        return tells(rise, [x == a], [up], goes_by(first))
"""
    )
    forged = copy.deepcopy(data)
    second = forged["statements"][-1]
    eps = _number(second, "eps")
    [node] = [one for one in _steps_with(second, "statement")]
    first = forged["statements"][node["statement"]]
    node["into"][_number(first, "eps")] = [["2", [[eps, 1]]]]
    [premise] = second["everywhere"]
    premise["claims"][0][1] = [
        ["4", [[eps, 2]]] if term == ["1", [[eps, 2]]] else term for term in premise["claims"][0][1]
    ]
    [proof] = second["examples_shown"][0]
    proof.append(["sum", ">=", [["4", [[eps, 2]]]], [["4", [len(proof) - 1], []]]])
    assert _refused(forged) == "second: an exact number of the start stands for another one"


def _steps_with(record: Any, key: str) -> list[dict[str, Any]]:
    """Every dict that has a key, anywhere in a statement."""
    if isinstance(record, dict):
        found = [record] if key in record else []
        return found + [one for value in record.values() for one in _steps_with(value, key)]
    if isinstance(record, list):
        return [one for value in record for one in _steps_with(value, key)]
    return []


def test_an_open_method_with_a_premise_reads_as_the_shown_one() -> None:
    """Only the method is open. The example is checked, so the premise can be met."""
    data = _written(RISE + FIRST + OPEN)
    replay = certificates.check(data)
    assert not replay.problems, replay.problems
    [(_, [shown])] = [one for one in replay.theorems if one[0] == "first"]
    [(name, [words], [(by, why, opened)])] = replay.resting
    assert (name, by, why) == ("still_open", "still_open", "a method is still to be found")
    assert words == opened == shown
    assert words[1] == "at every point y: eps**2 - F(y)**2 >= 0"


@pytest.mark.parametrize(
    ("change", "message"),
    [
        ({"examples": []}, "still_open: an example gives each field a polynomial"),
        ({"examples": "two eps"}, "still_open: a proof shows something else"),
        ({"examples_shown": []}, "still_open: each premise needs proofs that the example meets it"),
    ],
)
def test_an_open_method_with_a_premise_needs_its_example(
    change: dict[str, Any], message: str
) -> None:
    data = _written(RISE + OPEN)
    forged = copy.deepcopy(data)
    statement = forged["statements"][-1]
    assert statement["open"]
    for word, value in change.items():
        if value == "two eps":
            value = [["F", [["2", [[_number(statement, "eps"), 1]]]]]]
        statement[word] = value
    assert _refused(forged) == message


def test_refuses_a_point_that_is_in_an_event() -> None:
    """The same y would be both any number for the premise and a number that the event makes."""
    data = _written("""
x, y, z, eps = unknown("x"), unknown("y"), unknown("z"), unknown("eps")
F = field("F", "1", of=[y], order=1)

@theorem
def decays():
    with given(eps > 0):
        with everywhere([F(y)**2 <= eps**2], at=[y], example=[(F, 0)]):
            jump = event([(x, z)], when=[eps**2 - z**2 > 0], example=[z == 0, x == 0, eps == 1])
            return lasts([(x, -x + F(x))], [4 * eps**2 - x**2 > 0], events=[jump])
""")
    statement = data["statements"][0]
    y, z = _number(statement, "y"), _number(statement, "z")
    [event] = statement["events"]
    statement["events"] = [json.loads(json.dumps(event).replace(f"[{z}, ", f"[{y}, "))]
    assert _refused(data) == "decays: a point of a premise is in no other part of the statement"


def test_refuses_a_point_that_is_not_shown_to_be_where_the_premise_holds() -> None:
    data = _written(DECAY.replace("at=[y],", "at=[y], where=[y**2 + 1 > 0],") + DECAYS)
    [statement] = data["statements"]
    [step] = _steps(statement["proofs"], "at_point")
    assert len(step[4]) == 1
    [premise] = statement["everywhere"]
    [(kind, of)] = premise["where"]
    premise["where"] = [[kind, [["2", []] if term == ["1", []] else term for term in of]]]
    assert _refused(data) == "decays: the point is not shown to be where the premise holds"


def test_refuses_to_differentiate_an_inequality() -> None:
    """The slopes of two sides with F <= G at every point need not be in that order."""
    data = _written(CANONICAL)
    statement = data["statements"][0]
    a = _number(statement, "a")
    [premise] = statement["everywhere"]
    premise["claims"].append([">=", [["1", [[a, 2]]]]])
    statement["examples_shown"][0].append(
        [["sum", ">=", [["1", [[a, 2]]]], [["1", [], [[["1", [[a, 1]]]]]]]]]
    )
    step = _steps(statement["proofs"], "differentiated")[0]
    step[2] = 1
    assert _refused(data) == ("the_action_is_kept: only an equation of a premise is differentiated")


def test_refuses_an_example_in_what_moves_or_a_field_coordinate_that_is_fixed() -> None:
    data = _written(DECAY + DECAYS)
    moving = copy.deepcopy(data)
    statement = moving["statements"][0]
    statement["examples"] = [["F", [["1", [[_number(statement, "x"), 1]]]]]]
    assert _refused(moving) == (
        "decays: an example is a polynomial in the field's coordinates and in what never changes"
    )
    at_z = DECAY.replace("at=[y]", "at=[z]").replace("F(y)**2", "F(z)**2")
    fixed = _written('z = unknown("z")\n' + at_z + DECAYS)
    statement = fixed["statements"][0]
    statement["fixed"].append(_number(statement, "y"))
    assert _refused(fixed) == "decays: a coordinate of a field with an example is not fixed too"


def test_refuses_an_example_proof_that_is_cut_short() -> None:
    data = _written(DECAY + DECAYS)
    statement = data["statements"][0]
    statement["examples_shown"] = [[]]
    assert _refused(data) == (
        "decays: each claim of a premise needs a proof that the example meets it"
    )


@pytest.mark.parametrize(
    ("change", "message"),
    [
        ("twice", "decays: a premise has one point twice"),
        ("nothing", "decays: a premise says nothing"),
        ("nowhere", "decays: a premise is at no such point"),
        ("examples", "decays: an example names a field twice"),
    ],
)
def test_refuses_a_premise_that_is_not_well_formed(change: str, message: str) -> None:
    data = _written(DECAY + DECAYS)
    statement = data["statements"][0]
    [premise] = statement["everywhere"]
    if change == "twice":
        premise["at"] = premise["at"] * 2
    elif change == "nothing":
        premise["claims"] = []
    elif change == "nowhere":
        premise["at"] = []
    else:
        statement["examples"] = statement["examples"] * 2
    assert _refused(data) == message


_PLAIN = (0,) * 7


def _premised(rule: str) -> Statement:
    """A statement about a field F with one premise at its point y, and the unknown L in it."""
    jet = Jet(((0, _PLAIN),), _PLAIN, 1, (0,), _PLAIN)
    y: Polynomial = {((0, 1),): Fraction(1)}
    atoms = [Atom("unknown", "y"), Atom("unknown", "L"), Atom("jet", "F", members=(y,), jet=jet)]
    claim: Claim = (">=", {((1, 1),): Fraction(1), ((2, 2),): Fraction(-1)})
    return Statement(
        rule,
        atoms,
        given=[],
        always=[],
        start=[],
        throughout=[],
        goal=[("==", {((1, 1),): Fraction(1)})],
        rates={},
        fixed={1},
        everywhere=[Premise((0,), (), (claim,))],
        examples={"F": {}},
    )


def test_refuses_a_premise_about_a_limit() -> None:
    """A limit is a number only once a link shows that there is one, so nothing is taken of it."""
    s = _premised("joined")
    s.limits = {1: {}}
    with pytest.raises(
        certificates.Refused, match=r"^a premise at every point is not about a limit$"
    ):
        _check_premises(s, {"examples_shown": [[[]]]}, [])


def test_a_motion_that_goes_round_does_not_build_on_one_with_a_premise() -> None:
    other = _premised("happens")
    here = Statement("comes_back", other.atoms, [], [], [], [], [], {}, set())
    with pytest.raises(
        certificates.Refused, match=r"^it builds on what takes a premise at every point$"
    ):
        _check_comes_back(here, {"back": 0}, [other])


# --- Fields and premises with whole numbers, `goes`, `same_for_all` and `tangent` ----------------


def _prover_says(source: str) -> str:
    from test_premises_at_every_point import _problem

    return _problem("from totum import *\n" + source)


def test_a_way_of_goes_takes_no_field_in_the_prover_as_in_the_checker() -> None:
    """`goes` is not among the rules that take a field: neither its rates nor what it says."""
    program = (
        DECAY
        + """
w = unknown("w")
stays = ending("it stays", says(always=[F(x)**2 - eps**2 <= 0]))

@theorem
def st():
    with stated("todo"):
        return goes([(x, w)], [x == 0], [stays])
"""
    )
    assert _prover_says(program) == (
        "a field is not taken in a motion under the rule 'goes' yet; only lasts, happens, hits, "
        "eventually, joined, tells take one"
    )


def test_a_goes_with_a_field_is_refused_by_the_checker() -> None:
    """A stated `tells` with a field in its ending, written as a `goes`."""
    data = _written(
        "from totum import *\n"
        + DECAY
        + """
w = unknown("w")
stays = ending("it stays", says(always=[F(x)**2 - eps**2 <= 0]))

@theorem
def st():
    with stated("todo"):
        return tells([(x, w)], [x == 0], [stays])
"""
    )
    [statement] = [one for one in data["statements"] if one["rule"] == "tells"]
    statement["rule"] = "goes"
    statement["ways"] = statement.pop("endings")
    assert _refused(data) == (
        "st: a field is only for a claim about numbers or partials that `show` makes, and for the "
        "motions of lasts, happens, hits, eventually, joined, tells"
    )


SPRING_TANGENT = """
v, dx, dv, k = unknown("v"), unknown("dx"), unknown("dv"), unknown("k", above=0)
spring = tangent([(x, v), (v, -k * x)], along=[(x, dx), (v, dv)], direction=[1, 0])

@theorem
def kept():
    with SMALL:
        return lasts(
            spring, always=[], never_falls=[k * dx**2 + dv**2 - k >= 0, k - k * dx**2 - dv**2 >= 0]
        )

@theorem
def joined_with_a_premise():
    with SMALL:
        return joined([kept], spring, always=[k * dx**2 + dv**2 - k >= 0])
"""


def test_a_tangent_takes_a_premise_about_a_field_that_its_rates_are_without() -> None:
    """The derivatives rest on the rates alone, which have no field (`_is_smooth`), so a premise
    about another field changes nothing of what they are. Both lines are printed."""
    data = _written("from totum import *\n" + DECAY + SPRING_TANGENT)
    replay = certificates.check(data)
    lines = dict((name, shown[0]) for name, shown in replay.theorems)["joined_with_a_premise"]
    assert lines[:2] == [
        "field F of (y) through order 1, defined at every point",
        "at every point y: eps**2 - F(y)**2 >= 0",
    ]
    assert lines[-2:] == [
        "so, at each moment, these are derivatives at h = 0 of x, v at the same time after a start "
        "moved by h times (1, 0) from where it is, with all else as it was: dx, dv once in h",
        "so, from then on: -k + k * dx**2 + dv**2 >= 0",
    ]


def test_a_tangent_takes_no_field_in_its_rates() -> None:
    program = (
        DECAY
        + """
v, dx, dv = unknown("v"), unknown("dx"), unknown("dv")
pushed = tangent([(x, v), (v, -x + F(x))], along=[(x, dx), (v, dv)], direction=[1, 0])

@theorem
def kept():
    with SMALL:
        return lasts(pushed, always=[], never_falls=[dx**2 + dv**2 >= 0])
"""
    )
    assert _prover_says(program) == (
        "a derivative in the start needs rates made of sums, products, roots, one over, waves, e, "
        "logs, atan, erf, Gamma of what never changes, and whole numbers"
    )


SAME = """
from totum import *
x, k, C = unknown("x"), unknown("k"), unknown("C")

@theorem
def it_shrinks():
    with given(k > 0):
        return lasts([(x, -k * x)], always=[], never_falls=[1 - x**2 >= 0])

@theorem
def one_bound():
    with given(k > 0):
        return same_for_all(
            [(C, k + 1)],
            of=[k],
            show=lambda: joined([it_shrinks], [(x, -k * x)], start=[x == 0], always=[C - x**2 > 0]),
        )
"""


def test_numbers_the_same_for_all_take_no_premise_inside() -> None:
    """The driver checks the premises of the statement that it is given, and not of one inside
    it, so a premise there would never be checked: it could be one that no field meets."""
    data = _written(SAME)
    [statement] = [one for one in data["statements"] if one["rule"] == "same_for_all"]
    statement["inner"]["everywhere"] = [{"at": [0], "claims": [[">", [["-1", []]]]]}]
    statement["inner"]["examples"] = []
    statement["inner"]["examples_shown"] = [[]]
    assert _refused(data) == (
        "one_bound: numbers the same for all are not said of what takes something for true at "
        "every point, yet"
    )


def test_a_premise_takes_no_whole_number_yet() -> None:
    program = """
x, y = unknown("x"), unknown("y")
n = unknown("n", whole=True)
F = field("F", "1", of=[y], order=1)

@theorem
def decays():
    with given(n > 0):
        with everywhere([F(y)**2 <= n], at=[y], example=[(F, 0)]):
            return lasts([(x, -x + F(x))], [4 * n - x**2 > 0])
"""
    assert _prover_says(program) == (
        "what holds at every point is a polynomial in unknowns and fields, with no division, root "
        "or other function, and not 'n - F(y)^2'"
    )


def test_a_point_of_a_premise_is_not_in_the_when_of_so() -> None:
    """The `when` of `so` (ADR 117) is read by the rule of `lasts`, after the premises are, so they
    read it from the file, as they read the events: a point y there would read as the y of the
    premise, which is any number."""
    data = _written(DECAY + DECAYS)
    [statement] = data["statements"]
    y = _number(statement, "y")
    statement["when"] = [[">=", [["1", [[y, 1]]]]]]
    assert _refused(data) == "decays: a point of a premise is in no other part of the statement"


def test_a_whole_number_of_a_motion_with_a_field_is_fixed() -> None:
    program = """
from totum import *
x, y, eps = unknown("x"), unknown("y"), unknown("eps")
n = unknown("n", whole=True)
F = field("F", "1", of=[y], order=1)

@theorem
def decays():
    with given(eps > 0, n > 0):
        with everywhere([F(y)**2 <= eps**2], at=[y], example=[(F, 0)]):
            return lasts([(x, -n * x + F(x))], [4 * eps**2 - x**2 > 0])
"""
    data = _written(program)
    [statement] = data["statements"]
    n = next(i for i, one in enumerate(statement["atoms"]) if one.get("whole") == "n")
    assert n in statement["fixed"]
    statement["fixed"].remove(n)
    assert _refused(data) == "decays: a whole number of a motion is fixed: it never changes"


@pytest.mark.parametrize("where", ["event", "joined"])
def test_a_point_of_a_premise_is_not_in_a_moment_of_the_statement(where: str) -> None:
    """The level of an event that has to happen (ADR 117), and the comparison of `first` of a
    joined (ADR 109), are moments of the statement: a point there would read as the premise's y."""
    data = _written(DECAY + DECAYS)
    [statement] = data["statements"]
    y = _number(statement, "y")
    x = _number(statement, "x")
    level = [["1", [[y, 1]]]]
    if where == "event":
        statement["events"] = [{"steps": [[x, [["1", [[x, 1]]]]]], "when": [], "first": level}]
    else:
        statement["rule"] = "joined"
        for word in ("values", "events"):
            statement.pop(word, None)
        statement["first"] = [">=", level]
    assert _refused(data) == "decays: a point of a premise is in no other part of the statement"

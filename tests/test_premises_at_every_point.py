"""What holds of a field at every point, at one point, and differentiated (ADR 113 and ADR 114)."""

import copy
import json
from fractions import Fraction
from textwrap import dedent
from typing import Any

import pytest

from totum import certificates
from totum.certificates.atoms import Atom, Jet
from totum.certificates.points import _instance
from totum.checking.checker import check
from totum.prover.witness.book import Book

# A decay with a push F that is never more than eps, of any shape: x stays below 2 eps.
DECAY = """
x, y, eps = unknown("x"), unknown("y"), unknown("eps")
F = field("F", "1", of=[y], order=1)
SMALL = everywhere([F(y)**2 <= eps**2], at=[y], example=[(F, 0)])
"""
DECAYS = """
@theorem
def decays():
    with given(eps > 0):
        with SMALL:
            return lasts([(x, -x + F(x))], [4 * eps**2 - x**2 > 0])
"""

# The energy H is K(P) at every point, for fields K and P: then P is kept along each motion.
CANONICAL = """
q, p, J, s, a, b = (unknown(name) for name in ("q", "p", "J", "s", "a", "b"))
H = field("H", "1", of=[a, b], order=2)
K = field("K", "1", of=[s], order=2)
P = field("P", "1", of=[a, b], order=2)
RATES = [(q, partial(H(q, p), p)), (p, -partial(H(q, p), q))]

@theorem
def the_action_is_kept():
    with everywhere([H(a, b) == K(P(a, b))], at=[a, b],
                    example=[(H, a**2 + b**2), (K, s), (P, a**2 + b**2)]):
        return lasts(RATES, [], never_falls=[J - P(q, p) >= 0, P(q, p) - J >= 0])
"""


def _written(source: str) -> dict[str, Any]:
    """The proof file of a program that is accepted, checked again by `certificates/`."""
    result = check(dedent(source), "everywhere.totum.py")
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
    result = check(dedent(source), "everywhere.totum.py")
    assert result.problems, "it was accepted"
    return result.problems[0].message


def _number(statement: dict[str, Any], name: str) -> int:
    return next(n for n, atom in enumerate(statement["atoms"]) if atom.get("name") == name)


def _steps(record: Any, kind: str) -> list[list[Any]]:
    """Every step of a kind, anywhere in a statement."""
    if isinstance(record, dict):
        return [step for value in record.values() for step in _steps(value, kind)]
    if isinstance(record, list):
        if record and record[0] == kind:
            return [record]
        return [step for value in record for step in _steps(value, kind)]
    return []


def test_a_decay_with_any_small_push_stays_small() -> None:
    data = _written(DECAY + DECAYS)
    assert _words(data) == [
        [
            "field F of (y) through order 1, defined at every point",
            "at every point y: eps**2 - F(y)**2 >= 0",
            "x changes at the rate -x + F(x)",
            "eps never changes",
            "given: eps > 0",
            "at first: -x**2 + 4 * eps**2 > 0",
            "so, from then on: -x**2 + 4 * eps**2 > 0",
        ]
    ]
    [statement] = data["statements"]
    [step] = _steps(statement["proofs"], "at_point")
    assert step == ["at_point", 0, 0, [[["1", [[_number(statement, "x"), 1]]]]], []]


def test_an_action_is_kept_in_any_canonical_coordinates() -> None:
    data = _written(CANONICAL)
    [lines] = _words(data)
    assert lines[3:6] == [
        "at every point (a, b): H(a, b) - K(P(a, b)) == 0",
        "q changes at the rate H(q, p) [jet b=1]",
        "p changes at the rate -H(q, p) [jet a=1]",
    ]
    assert lines[-1] == "so, from then on: J - P(q, p) >= 0 and -J + P(q, p) >= 0"
    assert _steps(data["statements"], "differentiated")


def test_the_words_change_with_the_premise() -> None:
    """Two statements that differ only in what holds at every point read differently."""
    wider = _words(_written(DECAY.replace("<= eps**2]", "<= 2 * eps**2]") + DECAYS))
    assert wider[0][1] == "at every point y: 2 * eps**2 - F(y)**2 >= 0"
    assert wider != _words(_written(DECAY + DECAYS))


# --- The prover refuses what it cannot write, or what would mean nothing. ---


@pytest.mark.parametrize(
    ("premise", "message"),
    [
        (
            "everywhere([F(y)**2 + 1 <= 0], at=[y], example=[(F, 0)])",
            "the example does not meet '- 1 - F(y)^2 >= 0' at every point, or that cannot be "
            "shown; give fields with which it does",
        ),
        (
            "everywhere([F(y)**2 <= eps**2], at=[y])",
            "give field F an example for which this holds at every point, as "
            "everywhere(..., example=[(F, 0)])",
        ),
        (
            "everywhere([F(y)**2 <= eps**2], at=[unknown('z', above=0)], example=[(F, 0)])",
            "the points of `everywhere` are distinct unknowns with no bound",
        ),
        (
            "everywhere([sqrt(y**2 + 1) * F(y) <= eps], at=[y], example=[(F, 0)])",
            "what holds at every point is a polynomial in unknowns, whole numbers and fields, "
            "with no division, root or other function",
        ),
    ],
)
def test_the_prover_refuses_a_premise_that_says_nothing_or_cannot_be_met(
    premise: str, message: str
) -> None:
    source = DECAY.replace(
        "SMALL = everywhere([F(y)**2 <= eps**2], at=[y], example=[(F, 0)])", f"SMALL = {premise}"
    )
    assert _problem(source + DECAYS).startswith(message)


def test_the_prover_refuses_a_premise_about_what_moves_or_at_a_moving_point() -> None:
    moves = (
        DECAY
        + """
@theorem
def decays():
    with given(eps > 0):
        with everywhere([F(y)**2 <= x**2], at=[y], example=[(F, 0)]):
            return lasts([(x, -x + F(x))], [4 * eps**2 - x**2 > 0])
"""
    )
    assert _problem(moves) == "what holds at every point is about what never changes"
    at_the_state = (
        DECAY
        + """
@theorem
def decays():
    with given(eps > 0):
        with everywhere([F(x)**2 <= eps**2], at=[x], example=[(F, 0)]):
            return lasts([(x, -x + F(x))], [4 * eps**2 - x**2 > 0])
"""
    )
    assert _problem(at_the_state) == (
        "a point of `everywhere` is an unknown that the motion claim does not speak of"
    )


def test_the_prover_refuses_a_claim_about_numbers_under_a_premise() -> None:
    source = (
        DECAY
        + """
@theorem
def bound():
    with given(eps > 0):
        with SMALL:
            return show(F(x)**2 <= eps**2)
"""
    )
    assert _problem(source).startswith(
        "what holds at every point is for a motion of lasts, happens, hits, eventually, joined, "
        "tells, goes, and not for the rule 'numbers'"
    )


def test_the_prover_refuses_a_link_that_does_not_take_its_premise() -> None:
    source = (
        DECAY
        + DECAYS
        + """
@theorem
def again():
    with given(eps > 0):
        return joined([decays], [(x, -x + F(x))], always=[4 * eps**2 - x**2 > 0],
                      start=[4 * eps**2 - x**2 > 0])
"""
    )
    assert _problem(source) == (
        "theorem 'decays' does not fit here: 'decays' takes for true what holds at every point, "
        "which is not taken here: put this claim in the same `everywhere` block"
    )


# --- The second checker refuses each way of making it accept a false claim. ---


def _linked() -> dict[str, Any]:
    return _written(
        DECAY
        + DECAYS
        + """
@theorem
def again():
    with given(eps > 0):
        with SMALL:
            return joined([decays], [(x, -x + F(x))], always=[4 * eps**2 - x**2 > 0],
                          start=[4 * eps**2 - x**2 > 0])
"""
    )


def test_refuses_a_link_without_the_premise_of_what_it_builds_on() -> None:
    """Without it, a claim shown for the fields that meet the premise would be said of all."""
    forged = _linked()
    for word in ("everywhere", "examples", "examples_shown", "everywhere_defined"):
        del forged["statements"][1][word]
    assert _refused(forged) == "again: a premise at every point there is not one here"


def test_refuses_a_link_whose_premise_here_is_another_one() -> None:
    forged = _linked()
    [premise] = forged["statements"][1]["everywhere"]
    eps = _number(forged["statements"][1], "eps")
    premise["claims"][0][1] = [
        ["2", [[eps, 2]]] if term == ["1", [[eps, 2]]] else term for term in premise["claims"][0][1]
    ]
    # The example still meets it: 2 eps^2 is not below 0, as twice what was shown.
    [proof] = forged["statements"][1]["examples_shown"][0]
    proof.append(["sum", ">=", [["2", [[eps, 2]]]], [["2", [len(proof) - 1], []]]])
    assert _refused(forged) == "again: a premise at every point there is not one here"


TELLS = """
x, w, a = unknown("x"), unknown("w"), unknown("a")
N, R, y = unknown("N"), unknown("R"), unknown("y")
F = field("F", "1", of=[y], order=1)
slide = [(x, w * (1 + F(x)**2))]
gets_away = ending("it goes past every mark", says(once=[x > N], always=[x > N], for_each=[N]))
stays = ending("it stays behind a mark", says(always=[x <= R]), some=[R])
BOUNDED = everywhere([F(y)**2 <= 1], at=[y], example=[(F, 0)])

@theorem
def it_gets_past():
    with given(w > 0), BOUNDED:
        return happens(x > N, slide, counts_down=N + 1 - x, by=w)

@theorem
def and_stays_past():
    with given(w > 0), BOUNDED:
        return lasts(slide, always=[x > N])

@theorem
def it_stays_behind():
    with given(w <= 0), BOUNDED:
        return lasts(slide, always=[], never_falls=[x <= R])

away = answers(gets_away, [it_gets_past, and_stays_past])
near = answers(stays, [it_stays_behind], some=[(R, a)])

@theorem
def for_a_fast_one():
    with given(w > 0), BOUNDED:
        return tells(slide, [x == a], [gets_away], away)

@theorem
def for_a_slow_one():
    with given(w <= 0), BOUNDED:
        return tells(slide, [x == a], [stays], near)

@theorem
def together():
    with BOUNDED:
        return tells(slide, [x == a], [gets_away, stays],
                     asks(w > 0, goes_by(for_a_fast_one), goes_by(for_a_slow_one)))
"""


def test_refuses_a_method_that_goes_by_one_without_its_premise() -> None:
    data = _written(TELLS)
    assert _words(data)[-1][1] == "at every point y: -F(y)**2 + 1 >= 0"
    forged = copy.deepcopy(data)
    for word in ("everywhere", "examples", "examples_shown", "everywhere_defined"):
        del forged["statements"][-1][word]
    assert _refused(forged) == "together: a premise at every point there is not one here"


def test_refuses_a_premise_with_a_root_or_a_floor_in_where_it_holds() -> None:
    """`sqrt(-y^2) + 1 > 0` holds only at 0, and `floor(y) + floor(-y) + 1 > 0` at whole y."""
    data = _written(DECAY + DECAYS)
    [statement] = data["statements"]
    y = _number(statement, "y")
    rooted = copy.deepcopy(data)
    atoms = rooted["statements"][0]["atoms"]
    atoms.append({"root": [["-1", [[y, 2]]]]})
    rooted["statements"][0]["everywhere"][0]["where"] = [
        [">", [["1", [[len(atoms) - 1, 1]]], ["1", []]]]
    ]
    assert _refused(rooted) == (
        "decays: where a premise holds is a polynomial in unknowns, whole numbers and fields"
    )
    floored = copy.deepcopy(data)
    floored["statements"][0]["atoms"].append({"floor": [["1", [[y, 1]]]]})
    assert _refused(floored) == (
        "decays: floors are only for what is about numbers: a floor of what moves jumps"
    )


def test_refuses_to_differentiate_where_the_set_is_not_open() -> None:
    """`-a^2 >= 0` holds at 0 only, where G(a) = a and G(a) = 0 agree, and their slopes do not."""
    forged = _written(CANONICAL)
    statement = forged["statements"][0]
    a = _number(statement, "a")
    statement["everywhere"][0]["where"] = [[">=", [["-1", [[a, 2]]]]]]
    assert _refused(forged) == (
        "the_action_is_kept: an equation is differentiated only where it holds on an open set: "
        "each claim of `where` is > or !="
    )


def test_refuses_a_point_with_a_bound_or_one_that_moves() -> None:
    """The point z is not the coordinate y of the field here, which may not have a bound either."""
    at_z = DECAY.replace("at=[y]", "at=[z]").replace("F(y)**2", "F(z)**2")
    data = _written('z = unknown("z")\n' + at_z + DECAYS)
    assert _words(data)[0][1] == "at every point z: eps**2 - F(z)**2 >= 0"
    bounded = copy.deepcopy(data)
    statement = bounded["statements"][0]
    statement["atoms"][_number(statement, "z")]["above"] = "0"
    assert _refused(bounded) == (
        "decays: a point of a premise is an unknown that may be any number"
    )
    moving = copy.deepcopy(data)
    statement = moving["statements"][0]
    statement["everywhere"][0]["at"] = [_number(statement, "x")]
    assert _refused(moving) == ("decays: a point of a premise is in no other part of the statement")


def test_refuses_a_premise_about_what_moves() -> None:
    forged = _written(DECAY + DECAYS)
    statement = forged["statements"][0]
    x = _number(statement, "x")
    statement["everywhere"][0]["claims"][0][1].append(["1", [[x, 2]]])
    assert _refused(forged) == "decays: a premise at every point is about what never changes"


def test_refuses_a_statement_whose_example_is_missing_or_does_not_meet_its_premise() -> None:
    data = _written(DECAY + DECAYS)
    missing = copy.deepcopy(data)
    missing["statements"][0]["examples"] = []
    assert _refused(missing) == "decays: an example gives each field a polynomial"
    wrong = copy.deepcopy(data)
    eps = _number(wrong["statements"][0], "eps")
    wrong["statements"][0]["examples"] = [["F", [["2", [[eps, 1]]]]]]
    assert _refused(wrong) == "decays: a proof shows something else"


def test_refuses_a_premise_that_no_field_meets() -> None:
    """From `F(y)^2 + 1 <= 0` at every point any claim would follow, so its example is asked."""
    forged = _written(DECAY + DECAYS)
    statement = forged["statements"][0]
    y = _number(statement, "y")
    [at_y] = [
        n
        for n, atom in enumerate(statement["atoms"])
        if "jet" in atom and atom["jet"]["arguments"][0][1] == [["1", [[y, 1]]]]
    ]
    statement["everywhere"][0]["claims"] = [[">=", [["-1", [[at_y, 2]]], ["-1", []]]]]
    assert _refused(forged) == "decays: a proof shows something else"


def test_refuses_an_instance_at_a_point_that_has_no_value_or_no_jet() -> None:
    data = _written(DECAY + DECAYS)
    [step] = _steps(data["statements"][0]["proofs"], "at_point")
    step[3] = [[["1", [[_number(data["statements"][0], "eps"), 1]]]]]
    assert _refused(data) == (
        "decays: a premise at that point needs a jet that is not an atom here"
    )
    later = _written(DECAY + DECAYS)
    statement = later["statements"][0]
    statement["atoms"].append({"inverse": [["1", [[_number(statement, "x"), 1]]]]})
    [step] = _steps(statement["proofs"], "at_point")
    step[3] = [[["1", [[len(statement["atoms"]) - 1, 1]]]]]
    assert _refused(later) == "decays: it uses what may have no value"


def test_refuses_a_given_about_a_field_beside_a_premise() -> None:
    """The example says nothing of a value that is given, so it could not show both are met."""
    forged = _written(DECAY + DECAYS)
    statement = forged["statements"][0]
    jet = next(n for n, atom in enumerate(statement["atoms"]) if "jet" in atom)
    statement["given"].append([">=", [["1", [[jet, 2]]]]])
    statement["construction"].append(["given", 1, [["normalized", [["1", [[jet, 2]]]]]]])
    statement["witness"].append([_number(statement, "x"), "0"])
    statement["witness"].append([jet, "0"])
    assert _refused(forged) == (
        "decays: with a premise at every point, what is given is about no field: say it in a "
        "premise"
    )


def test_refuses_what_holds_at_every_point_under_a_rule_about_numbers() -> None:
    statement = {
        "rule": "numbers",
        "atoms": [{"name": "y"}],
        "everywhere": [{"at": [0], "where": [], "claims": [[">=", [["1", [[0, 2]]]]]]}],
        "examples": [],
        "construction": [],
    }
    data = {"format": 2, "theorems": [], "statements": [statement]}
    assert _refused(data) == ("a step: only a motion with a field takes what holds at every point")


def test_an_instance_puts_in_every_point_at_once() -> None:
    """At (a, b) := (b, a), G(a, b) is G(b, a), and not G(a, a) as one after the other would be."""
    plain = (0,) * 7
    coordinates = ((0, plain), (1, plain))
    jet = Jet(coordinates, plain, 1, (0, 0), plain)
    a: dict[tuple[tuple[int, int], ...], Fraction] = {((0, 1),): Fraction(1)}
    b: dict[tuple[tuple[int, int], ...], Fraction] = {((1, 1),): Fraction(1)}
    atoms = [
        Atom("unknown", "a"),
        Atom("unknown", "b"),
        Atom("jet", "G", members=(a, b), jet=jet),
        Atom("jet", "G", members=(b, a), jet=jet),
        Atom("jet", "G", members=(a, a), jet=jet),
    ]

    def same(one: Any, other: Any) -> bool:
        return bool(one == other)

    swapped = _instance(atoms, {((2, 1),): Fraction(1)}, {0: b, 1: a}, same)
    assert swapped == {((3, 1),): Fraction(1)}

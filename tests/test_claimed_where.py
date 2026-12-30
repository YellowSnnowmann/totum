"""The `where` of what is claimed at every point names no number or field that is chosen (ADR 162).

`claimed_everywhere(claims, at=[y], where=[...])` claims of what `same_for_all` chooses that the
claims hold at every point at which `where` does. With a chosen number or field in `where`, the
choice could leave it no point: `C - y**2 > 0` with C = -1 holds nowhere, so a false slope is
"shown" of U = 0, and the words say that U has it on a band. Both the prover and the second
checker refuse it by name; each refusal of the checker is shown in a file changed by hand.
"""

import copy
import json
from textwrap import dedent
from typing import Any

import pytest

from totum import certificates
from totum.checking.checker import check
from totum.prover.witness.book import Book


def written(program: str) -> dict[str, Any]:
    """The proofs of a program, as another program would read them from a file."""
    result = check("from totum import *\n" + dedent(program), "where.totum.py")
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
    result = check("from totum import *\n" + dedent(program), "where.totum.py")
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
    atoms = statement["atoms"]
    [found] = [n for n, one in enumerate(atoms) if one.get("name") == name]
    return found


def slope(statement: dict[str, Any]) -> int:
    """The number of the jet U'(y), the slope of the field at the point y."""
    y = atom(statement, "y")
    for number, one in enumerate(statement["atoms"]):
        found = one.get("jet")
        if (
            found is not None
            and found["index"] == [1]
            and [argument for _, argument in found["arguments"]] == [[["1", [[y, 1]]]]]
        ):
            return number
    raise AssertionError("no such jet")


def claimed(statement: dict[str, Any]) -> dict[str, Any]:
    """The one premise that is claimed: every premise of the statement inside but the witness's."""
    witnessed = {place for _, place in statement.get("field_choice", [])}
    [found] = [p for n, p in enumerate(statement["inner"]["everywhere"]) if n not in witnessed]
    premise: dict[str, Any] = found
    return premise


# A hardening spring on the band |x| < 1. The slope k y + 1 is false at every point for U = 0,
# and C = -1 leaves no point y with C - y^2 > 0: so the claim would hold of U = 0 for nothing,
# and the words would say that U has that slope on a band.
SPRING = """
x, v, E, k, q, y, C = (unknown(n) for n in ("x", "v", "E", "k", "q", "y", "C"))
U = field("U", "1", of=[q], order=2)
spring = [(x, v), (v, -k * x - 4 * x**3)]


@theorem
def a_false_slope_on_an_empty_band():
    with given(k > 0):
        return same_for_all(
            [{numbers}(U, 0)],
            of=[k],
            show=lambda: claimed_everywhere(
                [partial(U(y), y) - k * y - 1 == 0],
                at=[y],
                where=[{where}],
                show=lambda: lasts(
                    spring, [], throughout=[1 - x**2 > 0],
                    never_falls=[E - v**2 / 2 - k * x**2 / 2 - x**4 + U(x) >= 0],
                ),
            ),
        )
"""


def test_the_prover_refuses_a_chosen_number_in_where() -> None:
    assert refused(SPRING.format(numbers="(C, -1), ", where="C - y**2 > 0")) == (
        "the `where` of what is claimed at every point names C, which is chosen: a choice could "
        "leave no point there, and the claim would say nothing. Name in `where` its points and "
        "what the lists hold alone"
    )


def test_the_prover_refuses_a_chosen_field_in_where() -> None:
    """With U = 0 no point has -1 - U(y) > 0: a field chosen in `where` empties it too."""
    assert refused(SPRING.format(numbers="", where="-1 - U(y) > 0")) == (
        "the `where` of what is claimed at every point names U, which is chosen: a choice could "
        "leave no point there, and the claim would say nothing. Name in `where` its points and "
        "what the lists hold alone"
    )


def test_the_prover_refuses_a_chosen_number_in_an_argument_in_where() -> None:
    """A jet of the chosen field at a chosen number is refused as the field."""
    assert refused(SPRING.format(numbers="(C, -1), ", where="-1 - U(C * y) > 0")).startswith(
        "the `where` of what is claimed at every point names U, which is chosen"
    )


# The same spring, true on its band: U' = C y + 4 y^3 with C = k. The band may be set by what the
# list holds, k - y^2 > 0, and C is named in the claim, where it is shown, and not in `where`.
BAND = """
x, v, E, k, q, y, C = (unknown(n) for n in ("x", "v", "E", "k", "q", "y", "C"))
U = field("U", "1", of=[q], order=2)
spring = [(x, v), (v, -k * x - 4 * x**3)]


@theorem
def an_energy_is_kept_on_a_band_of_the_stiffness():
    with given(k - 1 > 0):
        return same_for_all(
            [(C, k), (U, k * q**2 / 2 + q**4)],
            of=[k],
            show=lambda: claimed_everywhere(
                [partial(U(y), y) - C * y - 4 * y**3 == 0],
                at=[y],
                where=[k - y**2 > 0],
                show=lambda: lasts(
                    spring, [], throughout=[1 - x**2 > 0], never_falls=[E - v**2 / 2 - U(x) >= 0]
                ),
            ),
        )
"""

BAND_WORDS = [
    "k never changes",
    "given: k - 1 > 0",
    "there are a number C, made of k alone, and a field U of (q) through order 2, made of k alone "
    "besides (q), defined at every point, with which at every point y with k - y**2 > 0: "
    "-C * y - 4 * y**3 + U(y) [jet q=1] == 0, and all that follows is so",
    "x changes at the rate v",
    "v changes at the rate -x * k - 4 * x**3",
    "E never changes",
    "at every moment: -x**2 + 1 > 0",
    "at first: -(1/2) * v**2 + E - U(x) >= 0",
    "so, from then on: -(1/2) * v**2 + E - U(x) >= 0",
]


@pytest.fixture(scope="module")
def band() -> dict[str, Any]:
    """The spring on a band that the list sets, with C named in the claim alone."""
    return written(BAND)


def test_a_where_of_the_points_and_the_lists_is_taken(band: dict[str, Any]) -> None:
    assert said(band)["an_energy_is_kept_on_a_band_of_the_stiffness"] == BAND_WORDS


WHERE_REFUSED = (
    "an_energy_is_kept_on_a_band_of_the_stiffness: the `where` of what is claimed at every point "
    "names {name}, which is chosen: a choice could leave no point there, and the claim would say "
    "nothing. Name in `where` its points and what the lists hold alone"
)


def test_the_checker_refuses_a_chosen_number_in_where(band: dict[str, Any]) -> None:
    """C - y^2 > 0 in place of k - y^2 > 0: the proof of the claim still shows it there."""
    data = copy.deepcopy(band)
    statement = statement_of(data, "an_energy_is_kept_on_a_band_of_the_stiffness")
    c, y = atom(statement, "C"), atom(statement, "y")
    claimed(statement)["where"] = [[">", [["1", [[c, 1]]], ["-1", [[y, 2]]]]]]
    assert why(data) == WHERE_REFUSED.format(name="C")


def test_the_checker_refuses_a_chosen_field_in_where(band: dict[str, Any]) -> None:
    """1 - U'(y) > 0 beside k - y^2 > 0: the slope of the chosen field sets where it holds."""
    data = copy.deepcopy(band)
    statement = statement_of(data, "an_energy_is_kept_on_a_band_of_the_stiffness")
    premise = claimed(statement)
    premise["where"].append([">", [["1", []], ["-1", [[slope(statement), 1]]]]])
    assert why(data) == WHERE_REFUSED.format(name="U")


def test_the_checker_refuses_a_chosen_number_beside_the_list_in_where(
    band: dict[str, Any],
) -> None:
    """k - C y^2 > 0: a chosen number as a factor, beside what the list holds."""
    data = copy.deepcopy(band)
    statement = statement_of(data, "an_energy_is_kept_on_a_band_of_the_stiffness")
    c, k, y = atom(statement, "C"), atom(statement, "k"), atom(statement, "y")
    claimed(statement)["where"] = [[">", [["1", [[k, 1]]], ["-1", sorted([[c, 1], [y, 2]])]]]]
    assert why(data) == WHERE_REFUSED.format(name="C")


# The oscillator's energy, stated: what is claimed is open, and asked of its shape alone.
STATED = """
x, v, k, q, y, a, b = (unknown(n) for n in ("x", "v", "k", "q", "y", "a", "b"))
U = field("U", "1", of=[q], order=2)
spring = [(x, v), (v, -k * x)]
kept = ending("it keeps its energy", says(always=[b**2 / 2 + U(a) - v**2 / 2 - U(x) >= 0]))


@theorem
def a_stated_energy():
    with given(k > 0):
        with stated("an energy is kept"):
            return same_for_all(
                [U],
                of=[k],
                show=lambda: claimed_everywhere(
                    [partial(U(y), y) - k * y == 0],
                    at=[y],
                    where=[{where}],
                    show=lambda: tells(spring, [x == a, v == b], [kept]),
                ),
            )
"""


def test_the_prover_refuses_a_chosen_field_in_where_inside_stated() -> None:
    assert refused(STATED.format(where="partial(U(y), y) - 1 > 0")) == (
        "the `where` of what is claimed at every point names U, which is chosen: a choice could "
        "leave no point there, and the claim would say nothing. Name in `where` its points and "
        "what the lists hold alone"
    )


def test_the_checker_refuses_a_chosen_field_in_where_inside_stated() -> None:
    """A stated goal is open, and asked so all the same: a solver could choose U to empty it."""
    data = written(STATED.format(where="k - y**2 > 0"))
    statement = statement_of(data, "a_stated_energy")
    premise = claimed(statement)
    premise["where"].append([">", [["-1", []], ["1", [[slope(statement), 1]]]]])
    assert why(data) == (
        "a_stated_energy: the `where` of what is claimed at every point names U, which is chosen: "
        "a choice could leave no point there, and the claim would say nothing. Name in `where` its "
        "points and what the lists hold alone"
    )

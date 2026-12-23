"""Fields that are known to exist: a field chosen in `same_for_all`, with a witness (ADR 121).

The witness is a polynomial in the field's coordinates and its list. It is in the file of proofs
and not in the words, so two witnesses print one text, and a goal can be stated first. What is
claimed of the field at every point is shown with the witness put in, from what is given of the
lists alone. Each way in which a file changed by hand could make the second checker print a false
claim is refused here, with its message.
"""

import copy
import json
from fractions import Fraction
from pathlib import Path
from textwrap import dedent
from typing import Any

import pytest

from totum import certificates
from totum.checking.checker import check
from totum.prover.witness.book import Book

DOCS = Path(__file__).parent.parent / "docs"


def written(program: str) -> dict[str, Any]:
    """The proofs of a program, as another program would read them from a file."""
    result = check("from totum import *\n" + dedent(program), "maps.totum.py")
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
    result = check("from totum import *\n" + dedent(program), "maps.totum.py")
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


def jet(statement: dict[str, Any], arguments: list[int], index: list[int]) -> int:
    """The number of the jet of the one field at these unknowns, with this index."""
    for number, one in enumerate(statement["atoms"]):
        found = one.get("jet")
        if (
            found is not None
            and found["index"] == index
            and [part for _, [[_, [[part, _]]]] in found["arguments"]] == arguments
        ):
            return number
    raise AssertionError("no such jet")


def alone(number: int, scale: str = "1") -> list[Any]:
    """An atom as a polynomial in a file."""
    return [[scale, [[number, 1]]]]


# A spring that hardens, on the band |x| < 1: there is a U, made of k alone, with U' = k y + 4 y^3
# on the band, with which the energy E - v^2/2 - U(x) never falls while the motion stays there.
BAND = """
x, v, E, k, q, y = (unknown(n) for n in ("x", "v", "E", "k", "q", "y"))
U = field("U", "1", of=[q], order=2)
spring = [(x, v), (v, -k * x - 4 * x**3)]


@theorem
def an_energy_is_kept_on_the_band():
    with given(k > 0):
        return same_for_all(
            [(U, {witness})],
            of=[k],
            show=lambda: claimed_everywhere(
                [partial(U(y), y) - k * y - 4 * y**3 == 0],
                at=[y],
                where=[1 - y**2 > 0],
                show=lambda: lasts(
                    spring, [], throughout=[1 - x**2 > 0], never_falls=[E - v**2 / 2 - U(x) >= 0]
                ),
            ),
        )
"""

BAND_WORDS = [
    "k never changes",
    "given: k > 0",
    "there is a field U of (q) through order 2, made of k alone besides (q), defined at every "
    "point, with which at every point y with -y**2 + 1 > 0: -k * y - 4 * y**3 + U(y) [jet q=1] "
    "== 0, and all that follows is so",
    "x changes at the rate v",
    "v changes at the rate -x * k - 4 * x**3",
    "E never changes",
    "at every moment: -x**2 + 1 > 0",
    "at first: -(1/2) * v**2 + E - U(x) >= 0",
    "so, from then on: -(1/2) * v**2 + E - U(x) >= 0",
]


@pytest.fixture(scope="module")
def band() -> dict[str, Any]:
    """The energy on the band, with the witness k q^2/2 + q^4."""
    return written(BAND.format(witness="k * q**2 / 2 + q**4"))


# A damped spring, 0 < c < 1: there is a V, made of c alone, with 2 V >= a^2 + b^2 that never
# rises along the flow, so every motion keeps x^2 + v^2 <= 2 V(x0, v0). The rate of the witness
# a^2 + b^2 + c a b / 2 along the flow is -(3c/2) b^2 - (c/2) a^2 - (c^2/2) a b <= 0, as c^2 < 12.
DAMPED = """
x, v, x0, v0, c = (unknown(n) for n in ("x", "v", "x0", "v0", "c"))
a, b, e, f, p, r = (unknown(n) for n in ("a", "b", "e", "f", "p", "r"))
V = field("V", "1", of=[a, b], order=1)
spring = [(x, v), (v, -x - c * v)]
FLOW = [f * partial(V(e, f), e) - (e + c * f) * partial(V(e, f), f) <= 0]
IT_NEVER_RISES = everywhere(FLOW, at=[e, f], example=[(V, 0)])


@theorem
def it_never_rises():
    with IT_NEVER_RISES:
        return lasts(spring, [], never_falls=[V(x0, v0) - V(x, v) >= 0])


@theorem
def a_damped_spring_has_a_function_that_never_rises():
    with given(c > 0, 1 - c > 0):
        return same_for_all(
            [(V, a**2 + b**2 + c * a * b / 2)],
            of=[c],
            show=lambda: claimed_everywhere(
                [2 * V(p, r) - p**2 - r**2 >= 0],
                at=[p, r],
                show=lambda: claimed_everywhere(
                    FLOW,
                    at=[e, f],
                    show=lambda: joined(
                        [it_never_rises], spring, start=[x == x0, v == v0],
                        always=[2 * V(x0, v0) - x**2 - v**2 >= 0],
                    ),
                ),
            ),
        )
"""


@pytest.fixture(scope="module")
def damped() -> dict[str, Any]:
    """The damped spring and its function that never rises."""
    return written(DAMPED)


# The same oscillator, stated as a method and shown: one text.
METHOD = """
x, v, k, q, y, a, b = (unknown(n) for n in ("x", "v", "k", "q", "y", "a", "b"))
U = field("U", "1", of=[q], order=2)
spring = [(x, v), (v, -k * x)]
kept = ending("it keeps its energy", says(always=[b**2 / 2 + U(a) - v**2 / 2 - U(x) >= 0]))
SLOPE = everywhere([partial(U(y), y) - k * y == 0], at=[y], example=[(U, k * q**2 / 2)])


@theorem
def energy():
    with given(k > 0):
        with SLOPE:
            return lasts(spring, [], never_falls=[b**2 / 2 + U(a) - v**2 / 2 - U(x) >= 0])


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
                    show=lambda: tells(spring, [x == a, v == b], [kept]),
                ),
            )


@theorem
def a_shown_energy():
    with given(k > 0):
        return same_for_all(
            [(U, k * q**2 / 2)],
            of=[k],
            show=lambda: claimed_everywhere(
                [partial(U(y), y) - k * y == 0],
                at=[y],
                show=lambda: tells(spring, [x == a, v == b], [kept], answers(kept, [energy])),
            ),
        )
"""


@pytest.fixture(scope="module")
def method() -> dict[str, Any]:
    """The energy of the oscillator, stated and shown as a method."""
    return written(METHOD)


# --- What it says. ---


def test_an_energy_is_kept_with_a_function_made_of_k_alone(band: dict[str, Any]) -> None:
    assert said(band)["an_energy_is_kept_on_the_band"] == BAND_WORDS
    statement = statement_of(band, "an_energy_is_kept_on_the_band")
    assert statement["chosen"] == []
    assert statement["chosen_fields"] == [["U", [atom(statement, "k")]]]


def test_a_damped_spring_has_a_function_that_never_rises(damped: dict[str, Any]) -> None:
    assert said(damped)["a_damped_spring_has_a_function_that_never_rises"] == [
        "c never changes",
        "given: c > 0 and -c + 1 > 0",
        "there is a field V of (a, b) through order 1, made of c alone besides (a, b), defined at "
        "every point, with which at every point (p, r): -p**2 - r**2 + 2 * V(p, r) >= 0, and at "
        "every point (e, f): c * f * V(e, f) [jet b=1] + e * V(e, f) [jet b=1] - f * V(e, f) "
        "[jet a=1] >= 0, and all that follows is so",
        "x changes at the rate v",
        "v changes at the rate -x - v * c",
        "x0, v0 never change",
        "at first: x - x0 == 0 and v - v0 == 0",
        "so, from then on: -x**2 - v**2 + 2 * V(x0, v0) >= 0",
    ]


def test_two_witnesses_print_one_text(band: dict[str, Any]) -> None:
    other = written(BAND.format(witness="k * q**2 / 2 + q**4 + 7"))
    assert said(other)["an_energy_is_kept_on_the_band"] == BAND_WORDS
    choices = [
        statement_of(data, "an_energy_is_kept_on_the_band")["field_choice"]
        for data in (band, other)
    ]
    assert choices[0] != choices[1]


def test_the_witness_and_its_premise_are_not_printed(band: dict[str, Any]) -> None:
    statement = statement_of(band, "an_energy_is_kept_on_the_band")
    [[_, place]] = statement["field_choice"]
    witness = statement["inner"]["everywhere"][place]
    assert witness["where"] == [] and len(witness["claims"]) == 1
    words = "\n".join(said(band)["an_energy_is_kept_on_the_band"])
    assert "q**4" not in words and "field U of (q) through order 2, defined" not in words


def test_a_stated_goal_prints_the_text_of_its_proof(method: dict[str, Any]) -> None:
    words = said(method)
    assert words["a_stated_energy"] == words["a_shown_energy"]
    assert words["a_shown_energy"][2] == (
        "there is a field U of (q) through order 2, made of k alone besides (q), defined at every "
        "point, with which at every point y: -k * y + U(y) [jet q=1] == 0, and all that follows "
        "is so"
    )
    checked = certificates.check(method)
    assert [name for name, _, _ in checked.resting] == ["a_stated_energy"]
    stated = statement_of(method, "a_stated_energy")
    assert "field_choice" not in stated and stated["inner"]["open"]
    # What is claimed is open, so it has no proof; the witness is not there.
    assert stated["inner"]["examples_shown"] == [[]]


BOTH = """
x, v, E, k, q, y, z, B = (unknown(n) for n in ("x", "v", "E", "k", "q", "y", "z", "B"))
U = field("U", "1", of=[q], order=2)
spring = [(x, v), (v, -k * x)]


@theorem
def a_number_and_a_field():
    with given(k > 0):
        return same_for_all(
            [(B, k), (U, k * q**2 / 2)],
            of=[k],
            show=lambda: claimed_everywhere(
                [partial(U(y), y) - k * y == 0],
                at=[y],
                show=lambda: claimed_everywhere(
                    [U(z) - B * z**2 <= 0],
                    at=[z],
                    show=lambda: lasts(spring, [], never_falls=[E - v**2 / 2 - U(x) >= 0]),
                ),
            ),
        )
"""


def test_a_number_and_a_field_are_chosen_together() -> None:
    """What is claimed at every point may name a chosen number too, with its formula put in."""
    assert said(written(BOTH))["a_number_and_a_field"][2] == (
        "there are a number B, made of k alone, and a field U of (q) through order 2, made of k "
        "alone besides (q), defined at every point, with which at every point y: -k * y + U(y) "
        "[jet q=1] == 0, and at every point z: B * z**2 - U(z) >= 0, and all that follows is so"
    )


DRAG = """
x, v, E, k, q, y, w, s = (unknown(n) for n in ("x", "v", "E", "k", "q", "y", "w", "s"))
U = field("U", "1", of=[q], order=2)
G = field("G", "1", of=[s], order=1)
spring = [(x, v), (v, -k * x - G(v))]


@theorem
def with_any_drag():
    with given(k > 0):
        with everywhere([w * G(w) >= 0], at=[w], example=[(G, 0)]):
            return same_for_all(
                [(U, k * q**2 / 2)],
                of=[k],
                show=lambda: claimed_everywhere(
                    [partial(U(y), y) - k * y == 0],
                    at=[y],
                    show=lambda: lasts(spring, [], never_falls=[E - v**2 / 2 - U(x) >= 0]),
                ),
            )
"""


def test_a_premise_about_another_field_is_taken_for_true_after_the_field_that_is_chosen() -> None:
    """There is U, made of k alone, with which, for every drag G that takes energy, ..."""
    assert said(written(DRAG))["with_any_drag"][2:5] == [
        "there is a field U of (q) through order 2, made of k alone besides (q), defined at every "
        "point, with which at every point y: -k * y + U(y) [jet q=1] == 0, and all that follows "
        "is so",
        "field G of (s) through order 1, defined at every point",
        "at every point w: w * G(w) >= 0",
    ]


def test_the_checker_asks_the_example_of_a_premise_inside() -> None:
    """A premise about G that no G meets would make any claim follow: G = -s does not meet it."""
    data = written(DRAG)
    statement = statement_of(data, "with_any_drag")
    statement["inner"]["examples"] = [
        [name, of] if name != "G" else ["G", alone(atom(statement, "s"), "-1")]
        for name, of in statement["inner"]["examples"]
    ]
    assert why(data) == "with_any_drag: a proof shows something else"


def test_existing_statements_print_as_before(damped: dict[str, Any]) -> None:
    """A statement with a field and a premise, and no `same_for_all`, prints as ADR 113 says."""
    assert said(damped)["it_never_rises"][:2] == [
        "field V of (a, b) through order 1, defined at every point",
        "at every point (e, f): c * f * V(e, f) [jet b=1] + e * V(e, f) [jet b=1] - f * V(e, f) "
        "[jet a=1] >= 0",
    ]


# --- The prover refuses what the checker would refuse, or what would say nothing. ---

SHOWN = BAND.format(witness="k * q**2 / 2 + q**4")


@pytest.mark.parametrize(
    ("program", "message"),
    [
        (
            BAND.format(witness="k * q**2 / 2 + q**4 + q / k"),
            "the witness of field U is a polynomial in its coordinates and its list, so far, with "
            "no division, root, field, or other function, and not '(k q^4 + 1/2 k^2 q^2 + q) / "
            "(k)'",
        ),
        (
            BAND.format(witness="sqrt(k) * q**2"),
            "the witness of field U is a polynomial in its coordinates and its list, so far, with "
            "no division, root, field, or other function, and not 'q^2 sqrt(k)'",
        ),
        (
            BAND.replace(
                "order=2)\n", 'order=2)\nG = field("G", "1", of=[q], order=2)\n', 1
            ).format(witness="k * q**2 / 2 + q**4 + G(q)"),
            "the witness of field U is a polynomial in its coordinates and its list, so far, with "
            "no division, root, field, or other function, and not '1/2 k q^2 + q^4 + G(q)'",
        ),
        (
            BAND.format(witness="k * q**2 / 2 + q**4 + E"),
            "'E + 1/2 k q^2 + q^4', the witness of field U, is made of E, which is neither a "
            "coordinate of the field nor in its list",
        ),
        (
            BAND.format(witness="k * q**2 / 2 + q**4 + q"),
            "cannot show '1 == 0' here, and it is claimed at every point of what is chosen, from "
            "what is given of k alone; it fails for y = -1/2, k = 1/5",
        ),
        (
            SHOWN.replace("- 4 * y**3 == 0]", "- 4 * y**3 == 0, U(y) + E**2 >= 0]"),
            "what is claimed at every point names E, which is not in the list of what it is "
            "claimed of, nor one of its points",
        ),
        (
            SHOWN.replace("throughout=[1 - x**2 > 0]", "throughout=[1 - x**2 > 0, U(0) + 1 > 0]"),
            "'1 + U(0) > 0' is taken for true at every moment, at first, or at an event, and names "
            "a field that `same_for_all` chooses and nothing that moves: claim it with "
            "`claimed_everywhere`, where it is shown",
        ),
        (
            SHOWN.replace(
                "    with given(k > 0):\n        return",
                "    with given(k > 0), everywhere([U(y)**2 >= 0], at=[y], example=[(U, 0)]):\n"
                "        return",
            ),
            "a premise at every point around `same_for_all` names a field or a number that it "
            "chooses: say what is claimed of them with `claimed_everywhere` inside `show`",
        ),
        (
            SHOWN + "\n@theorem\ndef no():\n    return claimed_everywhere([U(y) >= 0], at=[y], "
            "show=lambda: show(k * 0 == 0))\n",
            "`claimed_everywhere` is said inside the `show` of a `same_for_all` that chooses a "
            "field",
        ),
        (
            SHOWN.replace("of=[k]", "of=[k, q]"),
            "the list of field U holds q, which is a coordinate of it: a field is made of its "
            "coordinates, and its list says what else",
        ),
        (
            SHOWN.replace("[(U, k * q**2 / 2 + q**4)]", "[(U, k * q**2 / 2 + q**4), (U, 0)]"),
            "field U is named twice in `numbers`",
        ),
        (
            SHOWN.replace(
                "show=lambda: claimed_everywhere(",
                "show=lambda: lasts(spring, [], never_falls=[E - v**2 / 2 - k * x**2 / 2 - x**4 "
                ">= 0]) or claimed_everywhere(",
            ),
            "what `show` says never names field U, beside its witness",
        ),
        (
            SHOWN.replace(
                "where=[1 - y**2 > 0],",
                "where=[1 - y**2 > 0],\n"
                "                show=lambda: claimed_everywhere([U(y) >= 0], at=[y],",
            ).replace(
                "never_falls=[E - v**2 / 2 - U(x) >= 0]\n                ),",
                "never_falls=[E - v**2 / 2 - U(x) >= 0]\n                )),",
            ),
            "a point of `claimed_everywhere` is a point of another premise at every point: give "
            "each premise points of its own",
        ),
        (
            SHOWN.replace(
                "        return same_for_all(",
                "        with stated('a U'):\n          return same_for_all(",
            ),
            "inside `stated`, `numbers` takes the fields alone, as in [V], and not a field with "
            "its witness",
        ),
    ],
)
def test_the_prover_refuses_a_witness_or_a_claim_that_the_checker_would(
    program: str, message: str
) -> None:
    assert refused(program) == message


# --- Each refusal of the second checker, in a file changed by hand. ---


def _band_statement(data: dict[str, Any]) -> dict[str, Any]:
    return statement_of(data, "an_energy_is_kept_on_the_band")


def _witness_premise(statement: dict[str, Any]) -> dict[str, Any]:
    [[_, place]] = statement["field_choice"]
    found: dict[str, Any] = statement["inner"]["everywhere"][place]
    return found


def _claimed_premise(statement: dict[str, Any]) -> dict[str, Any]:
    [[_, place]] = statement["field_choice"]
    [found] = [p for n, p in enumerate(statement["inner"]["everywhere"]) if n != place]
    premise: dict[str, Any] = found
    return premise


def _with_witness(statement: dict[str, Any], witness: list[Any]) -> None:
    """Put another witness in, with its premise and its example, so that all three agree. The
    witness here is made of the coordinate q alone, and its premise is U(y') - W(y') == 0."""
    premise = _witness_premise(statement)
    [point] = premise["at"]
    field = jet(statement, [point], [0])
    q = statement["atoms"][field]["jet"]["coordinates"][0][0]
    at_point = [
        [str(-Fraction(number)), [[point if one == q else one, power] for one, power in powers]]
        for number, powers in witness
    ]
    premise["claims"] = [["==", [*at_point, ["1", [[field, 1]]]]]]
    statement["field_choice"][0][0] = witness
    statement["inner"]["examples"] = [["U", witness]]


def test_the_checker_refuses_a_witness_with_a_jet_in_it(band: dict[str, Any]) -> None:
    data = copy.deepcopy(band)
    statement = _band_statement(data)
    k = atom(statement, "k")
    jets = [n for n, one in enumerate(statement["atoms"]) if "jet" in one]
    statement["field_choice"][0][0] = [*alone(k), ["1", [[jets[0], 1]]]]
    assert why(data) == (
        "an_energy_is_kept_on_the_band: a witness of a field is a polynomial in its coordinates "
        "and its list alone, so far: not a division, a root, a field, or another function"
    )


@pytest.mark.parametrize("kind", ["inverse", "root"])
def test_the_checker_refuses_a_witness_with_a_division_or_a_root(
    band: dict[str, Any], kind: str
) -> None:
    """1 / k, or sqrt(k), has no value at k = 0, and nothing of the region says where (m2)."""
    data = copy.deepcopy(band)
    statement = _band_statement(data)
    statement["atoms"].append({kind: alone(atom(statement, "k"))})
    statement["field_choice"][0][0] = alone(len(statement["atoms"]) - 1)
    assert why(data) == (
        "an_energy_is_kept_on_the_band: a witness of a field is a polynomial in its coordinates "
        "and its list alone, so far: not a division, a root, a field, or another function"
    )


@pytest.mark.parametrize("name", ["E", "x", "y"])
def test_the_checker_refuses_a_witness_made_of_what_is_not_in_its_list(
    band: dict[str, Any], name: str
) -> None:
    data = copy.deepcopy(band)
    statement = _band_statement(data)
    statement["field_choice"][0][0] = alone(atom(statement, name))
    assert why(data) == (
        "an_energy_is_kept_on_the_band: a witness of a field names something that is neither "
        "its coordinates nor in its list"
    )


def test_the_checker_refuses_a_witness_that_its_premise_does_not_say(
    band: dict[str, Any],
) -> None:
    data = copy.deepcopy(band)
    statement = _band_statement(data)
    statement["field_choice"][0][0] = alone(atom(statement, "k"))
    assert why(data) == (
        "an_energy_is_kept_on_the_band: the premise of a witness is not the field less its witness"
    )


def test_the_checker_refuses_a_witness_that_does_not_meet_what_is_claimed(
    band: dict[str, Any],
) -> None:
    """With U = q the claim U' = k y + 4 y^3 is false at y = 1/2: witness, premise and example
    are changed to agree, and the proof of the claim no longer shows it."""
    data = copy.deepcopy(band)
    statement = _band_statement(data)
    q = statement["atoms"][jet(statement, [atom(statement, "y")], [1])]["jet"]["coordinates"][0][0]
    _with_witness(statement, alone(q))
    assert why(data) == "an_energy_is_kept_on_the_band: a proof shows something else"


def test_the_checker_refuses_a_claim_shown_with_what_is_not_given_of_the_lists() -> None:
    """A claim about the field is shown from what is given of its list alone: here E > 0, which
    is about E, is taken for true in its proof."""
    data = written(SHOWN.replace("with given(k > 0):", "with given(k > 0, E > 0):"))
    statement = _band_statement(data)
    [[steps]] = statement["field_claimed"]
    steps[-1:] = [["given", ">", alone(atom(statement, "E")), True], steps[-1], steps[-1]]
    assert why(data) == "an_energy_is_kept_on_the_band: a proof assumes what it may not"


def test_the_checker_refuses_a_claim_shown_from_another_premise(band: dict[str, Any]) -> None:
    """Not from the witness, nor from what is claimed: the proof has no premise at every point."""
    data = copy.deepcopy(band)
    statement = _band_statement(data)
    [[steps]] = statement["field_claimed"]
    steps.insert(0, ["at_point", 0, 0, [alone(atom(statement, "x"))], []])
    assert why(data) == ("an_energy_is_kept_on_the_band: there is no such premise at every point")


def test_the_checker_refuses_a_witness_premise_at_the_points_of_a_claim(
    damped: dict[str, Any],
) -> None:
    """F8 refuses a point in two premises (m3): here the witness is at the points (p, r)."""
    data = copy.deepcopy(damped)
    statement = statement_of(data, "a_damped_spring_has_a_function_that_never_rises")
    premise = _witness_premise(statement)
    c, p, r = (atom(statement, name) for name in ("c", "p", "r"))
    premise["at"] = [p, r]
    # V(p, r) - (p^2 + r^2 + c p r / 2) == 0, which the witness premise has to say there.
    premise["claims"] = [
        [
            "==",
            [
                ["-1", [[p, 2]]],
                ["-1", [[r, 2]]],
                ["-1/2", sorted([[c, 1], [p, 1], [r, 1]])],
                ["1", [[jet(statement, [p, r], [0, 0]), 1]]],
            ],
        ]
    ]
    assert why(data) == (
        "a_damped_spring_has_a_function_that_never_rises: a point of a premise is in no other part "
        "of the statement"
    )


def _changed(data: dict[str, Any], change: str) -> dict[str, Any]:
    """The band's file, with one part of its field changed by hand."""
    changed = copy.deepcopy(data)
    statement = _band_statement(changed)
    inner = statement["inner"]
    witness = _witness_premise(statement)
    k, x, q = atom(statement, "k"), atom(statement, "x"), atom(statement, "q")
    if change == "where":
        witness["where"] = [[">", alone(k)]]
    elif change == "kind":
        witness["claims"][0][0] = ">="
    elif change == "example":
        inner["examples"] = [["U", alone(q)]]
    elif change == "no such premise":
        statement["field_choice"][0][1] = len(inner["everywhere"])
    elif change == "the claimed premise":
        statement["field_choice"][0][1] = inner["everywhere"].index(_claimed_premise(statement))
    elif change == "no witness":
        del statement["field_choice"]
    elif change == "no proof":
        del statement["field_claimed"]
    elif change == "not a field":
        statement["chosen_fields"][0][0] = "W"
    elif change == "moving list":
        statement["chosen_fields"][0][1].append(x)
    elif change == "axis list":
        statement["chosen_fields"][0][1].append(q)
    elif change == "no field chosen":
        statement["chosen_fields"] = []
        statement["chosen"] = [[atom(statement, "E"), []]]
    elif change == "outside":
        claim = _claimed_premise(statement)["claims"][0][1]
        claim.append(
            [
                "1",
                sorted(
                    [[atom(statement, "E"), 1], [jet(statement, [atom(statement, "y")], [1]), 1]]
                ),
            ]
        )
    elif change == "throughout":
        [point] = witness["at"]
        value = [["1", []], ["1", [[jet(statement, [point], [0]), 1]]]]
        inner["throughout"].append([">", value])
        inner["construction"].append(["throughout", 1, [["normalized", value]]])
    return changed


@pytest.mark.parametrize(
    ("change", "message"),
    [
        (
            "where",
            "the premise of a witness holds at every point, and says one thing, at a point for "
            "each coordinate",
        ),
        ("kind", "the premise of a witness is not the field less its witness"),
        ("example", "the example of a field that is chosen is its witness"),
        ("no such premise", "a witness of a field names no premise of its own"),
        (
            "the claimed premise",
            "the premise of a witness holds at every point, and says one thing, at a point for "
            "each coordinate",
        ),
        ("no witness", "each field needs one witness"),
        ("no proof", "each premise that is claimed of a field needs its proofs"),
        ("not a field", "a field that is chosen is not a field here"),
        ("moving list", "a number, and what it is made of, never change in the motion"),
        ("axis list", "a number, and what it is made of, never change in the motion"),
        # The proof still gives the field its witness, and the number has no formula.
        ("no field chosen", "each number needs one formula"),
        (
            "outside",
            "a premise at every point names what is chosen and what is not in its list: what is "
            "claimed of a field or a number names its list alone, and a premise about them and "
            "another thing is not taken yet",
        ),
        (
            "throughout",
            "what is taken for true at every moment, at first, or at an event names a field that "
            "is chosen and nothing that moves: say it at every point, where it is claimed and "
            "shown",
        ),
    ],
)
def test_the_checker_refuses_a_field_changed_by_hand(
    band: dict[str, Any], change: str, message: str
) -> None:
    assert why(_changed(band, change)) == f"an_energy_is_kept_on_the_band: {message}"


def test_the_checker_refuses_a_witness_premise_at_its_points_in_another_order(
    damped: dict[str, Any],
) -> None:
    """V(b', a') is not V at (a', b'): the field at its points is the jet at them, in order."""
    data = copy.deepcopy(damped)
    statement = statement_of(data, "a_damped_spring_has_a_function_that_never_rises")
    premise = _witness_premise(statement)
    premise["at"] = premise["at"][::-1]
    assert why(data) == (
        "a_damped_spring_has_a_function_that_never_rises: the premise of a witness is not about "
        "the field at its points"
    )


def test_the_checker_refuses_a_proof_of_what_is_stated(method: dict[str, Any]) -> None:
    data = copy.deepcopy(method)
    stated = statement_of(data, "a_stated_energy")
    stated["field_choice"] = statement_of(data, "a_shown_energy")["field_choice"]
    assert why(data) == "a_stated_energy: an open statement has no proof"


def test_the_checker_refuses_a_proof_of_what_is_claimed_in_what_is_stated(
    method: dict[str, Any],
) -> None:
    data = copy.deepcopy(method)
    stated = statement_of(data, "a_stated_energy")
    stated["inner"]["examples_shown"] = [[[["sum", "==", [], []]]]]
    assert why(data) == (
        "a_stated_energy: what is claimed at every point has no proof that an example meets it: "
        "it is shown with the witness put in, or it is open"
    )


def test_the_checker_refuses_a_witness_where_no_field_is_chosen() -> None:
    data = written(
        """
k, C = unknown("k", above=0), unknown("C")

@theorem
def one_over():
    return same_for_all([(C, 1 / k)], of=[k], show=lambda: show(C * k - 1 >= 0))
"""
    )
    statement_of(data, "one_over")["field_choice"] = []
    assert why(data) == "one_over: a proof gives a field a witness, and no field is chosen"


# --- No statement reads one: there, the field would stand for any field. ---

LINKED = (
    DAMPED
    + """

@theorem
def it_stays_below():
    with IT_NEVER_RISES:
        return joined(
            [it_never_rises], spring, start=[V(x0, v0) - V(x, v) >= 0],
            always=[V(x0, v0) - V(x, v) >= 0],
        )
"""
)


def test_the_checker_joins_no_motion_to_a_field_that_is_chosen() -> None:
    data = written(LINKED)
    [number] = next(one["shows"] for one in data["theorems"] if one["name"] == "it_stays_below")
    chosen = next(
        one["shows"][0]
        for one in data["theorems"]
        if one["name"] == "a_damped_spring_has_a_function_that_never_rises"
    )
    data["statements"][number]["links"][0]["statement"] = chosen
    assert why(data) == "it_stays_below: it is not about a motion"


def test_the_checker_uses_no_field_that_is_chosen_in_a_proof(damped: dict[str, Any]) -> None:
    [number] = next(
        one["shows"]
        for one in damped["theorems"]
        if one["name"] == "a_damped_spring_has_a_function_that_never_rises"
    )
    statement = damped["statements"][number]
    use = {
        "rule": "numbers",
        "atoms": [{"name": "c"}],
        "given": [],
        "always": [[">=", [["-1", []]]]],
        "construction": [["always", 0, [["number", "-1"]]]],
        "proofs": [[["use", number, 0, [None] * len(statement["atoms"]), [], []]]],
    }
    changed = copy.deepcopy(damped)
    changed["statements"].append(use)
    changed["theorems"].append(
        {"name": "user", "file": "", "shows": [len(changed["statements"]) - 1]}
    )
    assert why(changed) == (
        "user: only a claim about every number or a checked row or start can be used at one moment"
    )


@pytest.mark.parametrize(
    ("word", "uses"),
    [
        ("using", "show(c**2 >= 0, using=[a_damped_spring_has_a_function_that_never_rises])"),
        (
            "joined",
            "joined([a_damped_spring_has_a_function_that_never_rises], spring, always=[x == x])",
        ),
    ],
)
def test_no_word_builds_on_a_field_that_is_chosen(word: str, uses: str) -> None:
    program = DAMPED + f"\n\n@theorem\ndef user():\n    return {uses}\n"
    assert refused(program) == (
        "theorem 'a_damped_spring_has_a_function_that_never_rises' says that there are numbers "
        f"the same for all of what it shows, and `{word}` cannot build on that yet: there, a "
        "number would stand for any formula"
    )


def test_the_program_on_the_page_of_claims_prints_what_the_page_shows() -> None:
    page = (DOCS / "specs/language/claims.md").read_text(encoding="utf-8")
    section = page.split("## Fields that are known to exist")[1].split("\n## ")[0]
    program = section.split("```python totum\n")[1].split("```")[0]
    shown = section.split("```text\n")[1].split("```")[0]
    assert said(written(program))["an_energy_is_kept_on_the_band"] == shown.splitlines()
    assert shown.splitlines() == BAND_WORDS


def test_the_program_of_the_decision_prints_what_it_shows() -> None:
    page = (DOCS / "adr/0121-fields-known-to-exist.md").read_text(encoding="utf-8")
    program = page.split("```python totum\n")[1].split("```")[0]
    shown = page.split("```text\n")[1].split("```")[0]
    assert said(written(program))["an_energy_is_kept_on_the_band"] == shown.splitlines()


def test_the_prover_refuses_a_premise_around_the_word_about_a_chosen_number() -> None:
    program = BOTH.replace(
        "    with given(k > 0):\n        return",
        "    with given(k > 0), everywhere([B**2 * z**2 >= 0], at=[z]):\n        return",
    )
    assert refused(program) == (
        "a premise at every point around `same_for_all` names a field or a number that it "
        "chooses: say what is claimed of them with `claimed_everywhere` inside `show`"
    )


def test_the_prover_refuses_a_field_chosen_inside_what_another_chooses() -> None:
    program = SHOWN.replace(
        "show=lambda: claimed_everywhere(\n                [partial",
        "show=lambda: same_for_all([(U, q)], of=[k], show=lambda: show(k >= 0)) "
        "and claimed_everywhere(\n                [partial",
    )
    assert refused(program) == (
        "numbers the same for all are not said inside what others are said of"
    )


# --- With the other features of the integration branch. ---


def test_the_prover_refuses_a_whole_number_in_the_list_of_a_field() -> None:
    """A whole number may be in the list of a number (G3), and not of a field, so far: the witness
    is the example of the field, which is a polynomial in plain unknowns that never change."""
    program = SHOWN.replace(
        'U = field("U", "1", of=[q], order=2)',
        'U = field("U", "1", of=[q], order=2)\nn = unknown("n", whole=True)',
    ).replace("of=[k]", "of=[k, n]")
    assert refused(program) == (
        "the list of field U holds n, a whole number: a field is made of plain unknowns beside "
        "its coordinates, so far"
    )


def test_the_checker_refuses_a_whole_number_in_the_list_of_a_field(band: dict[str, Any]) -> None:
    data = copy.deepcopy(band)
    statement = _band_statement(data)
    statement["atoms"].append({"whole": "n"})
    statement["chosen_fields"][0][1].append(len(statement["atoms"]) - 1)
    assert why(data) == (
        "an_energy_is_kept_on_the_band: each unknown that a field is made of is a plain unknown"
    )


AROUND_GOES = """
x, w, a, q, y = unknown("x"), unknown("w"), unknown("a"), unknown("q"), unknown("y")
U = field("U", "1", of=[q], order=1)
slide = [(x, w)]
stays = ending("it stays behind a mark", says(always=[x <= a + 1]))


@theorem
def a_field_around_goes():
    with given(w <= 0), stated("a U for every start"):
        return same_for_all(
            [U],
            of=[a],
            show=lambda: claimed_everywhere(
                [U(y) - y == 0], at=[y], show=lambda: goes(slide, [x == a], [stays])
            ),
        )
"""


def test_the_prover_refuses_a_field_chosen_around_goes() -> None:
    """`goes` takes no field and no premise (ADR 113), and so no field that is chosen (G1): the
    witness and what is claimed are premises at every point."""
    assert refused(AROUND_GOES) == (
        "what holds at every point is for a motion of lasts, happens, hits, eventually, joined, "
        "tells, and not for the rule 'goes'; show a claim about numbers outside the `everywhere` "
        "block"
    )


def test_the_checker_refuses_a_field_chosen_around_goes() -> None:
    data = written(
        """
x, w, a, C = unknown("x"), unknown("w"), unknown("a"), unknown("C")
slide = [(x, w)]
stays = ending("it stays behind a mark", says(always=[x <= C]))


@theorem
def one_mark():
    with given(w <= 0), stated("a mark"):
        return same_for_all([C], of=[a], show=lambda: goes(slide, [x == a], [stays]))
"""
    )
    statement = statement_of(data, "one_mark")
    plain = [0] * 7
    statement["atoms"].append(
        {
            "jet": {
                "name": "U",
                "coordinates": [[atom(statement, "x"), plain]],
                "dimension": plain,
                "order": 1,
                "arguments": [[plain, alone(atom(statement, "a"))]],
                "index": [0],
                "result_dimension": plain,
            }
        }
    )
    statement["chosen_fields"] = [["U", [atom(statement, "a")]]]
    assert why(data) == (
        "one_mark: a field is only for a claim about numbers or partials that `show` makes, and "
        "for the motions of lasts, happens, hits, eventually, joined, tells"
    )


NEVER_COMES = """
x, q = unknown("x"), unknown("q")
U = field("U", "1", of=[q], order=1)


@theorem
def it_gets_to_five():
    return same_for_all(
        [(U, q - 1)],
        of=[],
        show=lambda: joined(
            [], [(x, 1)], once=[x == 5, U(0) <= 0], start=[x == -1], first=U(0) >= 0
        ),
    )
"""


def test_a_first_moment_of_a_field_alone_is_refused_by_the_prover() -> None:
    """With U = q - 1 hidden, U(0) >= 0 never comes, as for a number (M1 of the integration)."""
    assert refused(NEVER_COMES) == (
        "'U(0) >= 0' says which moment is the first, and names a number and nothing that moves, "
        "so the moment may never come: say it in a `given` around `same_for_all`, where it is "
        "claimed and shown"
    )


def test_a_first_moment_of_a_field_alone_is_refused_by_the_checker(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from totum.language import theorems

    monkeypatch.setattr(theorems, "_ask_said", lambda *_: None)
    data = written(NEVER_COMES)
    monkeypatch.undo()
    assert why(data) == (
        "it_gets_to_five: the first moment of something that names a number and nothing that "
        "moves may never come: say it in `given`, where it is claimed and shown"
    )

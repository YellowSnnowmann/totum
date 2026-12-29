"""Premises at every point around a claim about numbers that `show` makes (ADR 150).

`with everywhere([F(y)**2 <= eps**2], at=[y], ...): return show(...)` says: for every value of the
numbers of the claim that meets what is given, and every field that meets each premise at every
point, the claim holds. A proof reads a premise by `at_point` and `differentiated` only. These
tests hold what it prints, shown and stated, alone, under `same_for_all` and under one choice;
the instance of a stated one; and each way a file changed by hand could make the second checker
take a false claim, refused in its words. A table runs the steady numbers through the prover and
the second checker and asks that both refuse in the same words.
"""

import copy
import json
from collections.abc import Callable
from textwrap import dedent
from typing import Any

import pytest

from totum import certificates
from totum.certificates.work import recording
from totum.checking.checker import check
from totum.prover.witness.book import Book
from totum.prover.witness.table import NotWritten

Data = dict[str, Any]

HEAD = """
x, v, y, q, eps, k, C, t = (unknown(n) for n in ("x", "v", "y", "q", "eps", "k", "C", "t"))
F = field("F", "1", of=[y], order=1)
SMALL = everywhere([F(y)**2 <= eps**2], at=[y], example=[(F, 0)])
"""

POWER = """
# A push F never more than eps in size, of any shape: its power F(x) v is at most eps |v|.
@theorem
def the_power_of_a_small_push_is_small():
    with given(eps > 0):
        with SMALL:
            return show(eps**2 * v**2 - (F(x) * v)**2 >= 0)
"""

STATED = """
@theorem(example=[eps == 1, v == 2, x == 0])
def a_stated_power():
    with given(eps > 0):
        with SMALL:
            with stated("the power of a small push is small"):
                return show(eps**2 * v**2 - (F(x) * v)**2 >= 0)
"""

POWER_WORDS = [
    "field F of (y) through order 1, defined at every point",
    "at every point y: eps**2 - F(y)**2 >= 0",
    "given: eps > 0",
    "so: eps**2 * v**2 - v**2 * F(x)**2 >= 0",
]

SMOOTH = """
z, w = unknown("z"), unknown("w")
V = field("V", "1", of=[w], order=4)
SMOOTH = everywhere(
    [partials_at_most(V(w), of=[w], orders=(0, 3), bound=1)], at=[w], example=[(V, 0)]
)


# A planet in a smooth potential V, bounded with its slopes through order 3: the square of its
# slope is bounded with two derivatives.
@theorem(example=[z == 1])
def the_squared_slope_is_bounded():
    with SMOOTH:
        with stated("the squared slope of a smooth potential is bounded with two derivatives"):
            return show(partials_at_most(partial(V(z), z) ** 2, of=[z], orders=(0, 2), bound=4))
"""

AROUND = """
# There is one constant C, made of k alone, for every small push.
@theorem
def one_constant_for_every_small_push():
    with given(k > 0, eps > 0), SMALL:
        return same_for_all(
            [(C, k**2)], of=[k], show=lambda: show(C * eps**2 * v**2 - C * (F(x) * v)**2 >= 0)
        )
"""


def ran(program: str) -> Any:
    return check("from totum import *\n" + HEAD + dedent(program), "around.totum.py")


def written(program: str) -> Data:
    """The proofs of a program, as another program would read them from a file."""
    result = ran(program)
    assert result.ok, [problem.message for problem in result.problems]
    book = Book()
    assert all([book.add(one) for one in result.theorems])
    found: Data = json.loads(json.dumps(book.data()))
    return found


def said(data: Data) -> dict[str, list[str]]:
    """What the second checker prints for each theorem, shown or resting on what is stated."""
    checked = certificates.check(copy.deepcopy(data))
    assert not checked.problems, checked.problems
    shown = [(name, lines) for name, [lines] in checked.theorems]
    resting = [(name, lines) for name, [lines], _ in checked.resting]
    return dict([*shown, *resting])


def why(data: Data) -> str:
    """Why the second checker refuses a file."""
    problems = certificates.check(copy.deepcopy(data)).problems
    assert problems, "it was accepted"
    return str(problems[0])


def refused(program: str) -> str:
    """Why a program is refused: by the prover, or as its proof is written (`Book.add`)."""
    result = ran(program)
    if not result.ok:
        return str(result.problems[0].message)
    book = Book()
    with pytest.raises(NotWritten) as caught:
        for one in result.theorems:
            book.add(one)
    return str(caught.value)


class File:
    """The proof file of a program, with names for the atoms of one of its statements."""

    def __init__(self, data: Data, place: int = 0) -> None:
        self.data = data
        self.statement: Data = data["statements"][place]
        self.atoms: list[Data] = self.statement["atoms"]

    @staticmethod
    def of(program: str, place: int = 0) -> File:
        return File(written(program), place)

    def number(self, name: str) -> int:
        [found] = [n for n, one in enumerate(self.atoms) if one.get("name") == name]
        return found

    def jet_at(self, name: str, field: str = "F", index: int = 0) -> int:
        """The atom of a field at an unknown, of one index."""
        here = [["1", [[self.number(name), 1]]]]
        [found] = [
            n
            for n, one in enumerate(self.atoms)
            if "jet" in one
            and one["jet"]["name"] == field
            and one["jet"]["arguments"][0][1] == here
            and one["jet"]["index"] == [index]
        ]
        return found

    def add(self, atom: Data) -> int:
        self.atoms.append(atom)
        return len(self.atoms) - 1

    def formula(self, *terms: tuple[int | str, dict[str | int, int]]) -> list[Any]:
        """A polynomial as the file writes it: each term a number and the powers of atoms."""
        written = []
        for number, powers in terms:
            monomial = sorted(
                (self.number(name) if isinstance(name, str) else name, power)
                for name, power in powers.items()
            )
            written.append([str(number), [list(pair) for pair in monomial]])
        return written

    def name_in_premise(self, name: str, premise: int = 0, claim: int = 0) -> None:
        """Add the square of an atom to a claim of a premise, which names it then."""
        kind, of = self.statement["everywhere"][premise]["claims"][claim]
        of.append(["1", [[self.number(name), 2]]])
        self.statement["everywhere"][premise]["claims"][claim] = [kind, of]


def spent(data: Data) -> list[int]:
    """The work that the second checker spends on each statement of a file (ADR 129)."""
    with recording() as records:
        assert not certificates.check(copy.deepcopy(data)).problems
    return [record.units for record in records]


# --- What it says, shown and stated. ---


def test_the_power_of_a_small_push_is_small() -> None:
    data = written(POWER)
    assert said(data)["the_power_of_a_small_push_is_small"] == POWER_WORDS
    [step, *_] = data["statements"][0]["proofs"][0]
    assert step[0] == "at_point"


def test_a_stated_power_rests_on_the_same_words() -> None:
    """Stated, it is checked with its example, and prints what the shown one prints."""
    data = written(STATED)
    assert said(data)["a_stated_power"] == POWER_WORDS
    assert certificates.check(copy.deepcopy(data)).rests == [True]


def test_a_smooth_potential_bounds_its_squared_slope_stated() -> None:
    """Its instance takes V = 0 from the example: V'(1)^2 = 0 and its partials are 0."""
    assert said(written(SMOOTH))["the_squared_slope_is_bounded"] == [
        "field V of (w) through order 4, defined at every point",
        "at every point w: V(w) and each of its partial derivatives in w through order 3 has a "
        "value, not above 1 and not below -1",
        "so: V(z) [jet w=1]**2 and each of its partial derivatives in z through order 2 has a "
        "value, not above 4 and not below -4",
    ]


def bound_at_z() -> File:
    """The bound of the premise, at z: stated by the prover, shown by `at_point` by hand, as the
    prover searches for no such step yet (ADR 147)."""
    file = File.of(
        SMOOTH.split("# A planet")[0]
        + """
@theorem(example=[z == 1])
def bounded_at_z():
    with SMOOTH:
        with stated("a smooth potential is bounded at z"):
            return show(partials_at_most(V(z), of=[z], orders=(0, 3), bound=1))
"""
    )
    del file.statement["open"]
    z = file.formula((1, {"z": 1}))
    # The premise's own bound, at z: `at_point` finds the bound of its template there.
    [place] = [
        n for n, one in enumerate(file.atoms) if "partials" in one and one["partials"]["at"] != [z]
    ]
    at_z = copy.deepcopy(file.atoms[place])
    at_z["partials"]["at"] = [z]
    claim = file.formula((1, {}), (-1, {file.add(at_z): 1}))
    file.statement["always"] = [[">=", claim]]
    file.statement["construction"] = [["always", 0, [["normalized", claim]]]]
    file.statement["proofs"] = [[["at_point", 0, 0, [z], []]]]
    return file


def test_a_bound_at_a_point_is_shown_by_its_premise_there() -> None:
    assert said(bound_at_z().data)["bounded_at_z"][-1] == (
        "so: V(z) and each of its partial derivatives in z through order 3 has a value, not above "
        "1 and not below -1"
    )


def test_numbers_the_same_for_all_around_a_claim_with_a_premise() -> None:
    assert said(written(AROUND))["one_constant_for_every_small_push"] == [
        "given: k > 0",
        "there is a number C, made of k alone, with which all that follows is so",
        "field F of (y) through order 1, defined at every point",
        "at every point y: eps**2 - F(y)**2 >= 0",
        "given: eps > 0",
        "so: eps**2 * v**2 * C - v**2 * C * F(x)**2 >= 0",
    ]


def test_numbers_the_same_for_all_stated_around_a_claim_with_a_premise() -> None:
    stated = AROUND.replace(
        "@theorem", "@theorem(example=[k == 1, eps == 1, v == 1, x == 0, C == 1])"
    )
    stated = stated.replace(
        "return same_for_all(\n            [(C, k**2)]",
        'with stated("one C"):\n            return same_for_all(\n            [C]',
    )
    lines = said(written(stated))["one_constant_for_every_small_push"]
    assert lines == said(written(AROUND))["one_constant_for_every_small_push"]


UNDER_ONE_CHOICE = """
@theorem
def one_constant_for_two_claims():
    with given(k > 0, eps > 0), SMALL:
        return same_for_all(
            [(C, k**2)],
            of=[k],
            show=lambda: [show(C * k**2 >= 0), show(C * eps**2 * v**2 - C * (F(x) * v)**2 >= 0)],
        )
"""

PREMISE_WORDS = ("everywhere", "examples", "examples_shown", "everywhere_defined")


def test_the_field_line_under_one_choice_reads_every_claim() -> None:
    """With the premise of the first claim left out, the second still takes it, and the field is
    defined at every point all the same: the line reads each claim, and not the first alone
    (review m3)."""
    data = written(UNDER_ONE_CHOICE)
    first = data["statements"][0]["inner"][0]["inner"]
    for word in PREMISE_WORDS:
        del first[word]
    assert said(data)["one_constant_for_two_claims"] == [
        "given: k > 0",
        "there is a number C, made of k alone, with which each of these 2 claims is so",
        "field F of (y) through order 1, defined at every point",
        "claim 1 of 2:",
        "given: eps > 0",
        "so: k**2 * C >= 0",
        "claim 2 of 2:",
        "at every point y: eps**2 - F(y)**2 >= 0",
        "given: eps > 0",
        "so: eps**2 * C * v**2 - C * v**2 * F(x)**2 >= 0",
    ]


def test_a_claim_about_numbers_with_a_field_and_no_premise_prints_as_before() -> None:
    """Without a premise a jet in a claim is a free number at its arguments (ADR 146): the line
    says nothing of every point, as before (ADR 71)."""
    program = """
@theorem
def a_free_jet():
    with given(eps > 0):
        return show(eps**2 + F(x)**2 > 0)
"""
    assert said(written(program))["a_free_jet"][0] == "field F of (y) through order 1"


def test_an_example_may_be_a_polynomial_in_a_steady_number() -> None:
    """F = x meets F(y)^2 <= eps^2 at every y, from x^2 <= eps^2: x is one number of the claim."""
    program = """
@theorem
def by_its_own_number():
    with given(x**2 <= eps**2):
        with everywhere([F(y)**2 <= eps**2], at=[y], example=[(F, x)]):
            return show(eps**2 - F(x)**2 >= 0)
"""
    assert said(written(program))["by_its_own_number"][-2:] == [
        "given: -x**2 + eps**2 >= 0",
        "so: eps**2 - F(x)**2 >= 0",
    ]


# --- The instance of a stated claim (review M1). ---


def test_a_stated_claim_false_for_the_example_field_is_refused() -> None:
    program = STATED.replace("show(eps**2 * v**2 - (F(x) * v)**2 >= 0)", "show(F(x) - 1 >= 0)")
    assert refused(program) == (
        "theorem 'a_stated_power' fails at its example: the example eps = 1, v = 2, x = 0"
    )


def test_a_stated_claim_whose_given_the_example_does_not_meet_is_refused() -> None:
    program = STATED.replace("eps == 1", "eps == -1")
    assert refused(program) == (
        "theorem example [1 + eps == 0, - 2 + v == 0, x == 0] does not meet any path's givens in "
        "'a_stated_power'"
    )


def test_a_stated_claim_needs_its_instance() -> None:
    program = STATED.replace("@theorem(example=[eps == 1, v == 2, x == 0])", "@theorem")
    assert refused(program) == (
        "unproved theorem 'a_stated_power' speaks of unknowns but has no checked instance; give "
        "one with `@theorem(example=[x == 2, ...])`"
    )


# --- Forged files: each is refused by the second checker, in its words. ---


@pytest.fixture(scope="module")
def power() -> Data:
    return written(POWER)


@pytest.fixture(scope="module")
def stated() -> Data:
    return written(STATED)


SHOWN_AND_STATED = pytest.mark.parametrize(
    ("which", "name"),
    [("power", "the_power_of_a_small_push_is_small"), ("stated", "a_stated_power")],
)


def forged(request: pytest.FixtureRequest, which: str) -> File:
    return File(copy.deepcopy(request.getfixturevalue(which)))


@SHOWN_AND_STATED
def test_a_premise_that_no_field_meets_is_refused(
    request: pytest.FixtureRequest, which: str, name: str
) -> None:
    """A1, A22: -1 - F(y)^2 >= 0 holds of no F, and the example proofs, kept, show another claim."""
    file = forged(request, which)
    jet = file.jet_at("y")
    file.statement["everywhere"][0]["claims"] = [[">=", file.formula((-1, {}), (-1, {jet: 2}))]]
    assert why(file.data) == f"{name}: a proof shows something else"


@SHOWN_AND_STATED
@pytest.mark.parametrize(
    ("change", "words"),
    [
        (lambda s: s.pop("examples_shown"), "each premise needs proofs that the example meets it"),
        (
            lambda s: s.__setitem__("examples_shown", [[]]),
            "each claim of a premise needs a proof that the example meets it",
        ),
        (
            lambda s: s.pop("everywhere_defined"),
            "each premise needs a proof that it has a value where it holds",
        ),
        (
            lambda s: s.__setitem__("everywhere_defined", []),
            "each premise needs a proof that it has a value where it holds",
        ),
    ],
)
def test_the_proofs_of_a_premise_are_each_there(
    request: pytest.FixtureRequest,
    which: str,
    name: str,
    change: Callable[[Data], object],
    words: str,
) -> None:
    """A2, A3: the proofs that the example meets each claim, and that each premise has a value."""
    file = forged(request, which)
    change(file.statement)
    assert why(file.data) == f"{name}: {words}"


@SHOWN_AND_STATED
@pytest.mark.parametrize("other", ["x", "eps"])
def test_a_point_is_in_no_other_part_of_the_statement(
    request: pytest.FixtureRequest, which: str, name: str, other: str
) -> None:
    """A4: a point that is a number of the claim, or of what is given."""
    file = forged(request, which)
    file.statement["everywhere"][0]["at"] = [file.number(other)]
    assert why(file.data) == f"{name}: a point of a premise is in no other part of the statement"


def at_q(file: File) -> int:
    """The premise at a new point q, F(q)^2 <= eps^2: q is no coordinate of F."""
    q = file.add({"name": "q"})
    jet = copy.deepcopy(file.atoms[file.jet_at("y")])
    jet["jet"]["arguments"][0][1] = file.formula((1, {q: 1}))
    at = file.add(jet)
    premise = file.statement["everywhere"][0]
    premise["at"] = [q]
    premise["claims"] = [[">=", file.formula((1, {"eps": 2}), (-1, {at: 2}))]]
    return q


def test_a_point_may_be_any_number_and_is_named_once(power: Data) -> None:
    """A5: a point with a bound, a point twice, and one point in two premises."""
    file = File(copy.deepcopy(power))
    q = at_q(file)
    file.atoms[q]["above"] = "0"
    assert why(file.data) == (
        "the_power_of_a_small_push_is_small: a point of a premise is an unknown that may be any "
        "number"
    )
    file = File(copy.deepcopy(power))
    file.statement["everywhere"][0]["at"] = [0, 0]
    assert why(file.data).endswith("a premise has one point twice")
    file = File(copy.deepcopy(power))
    for word in ("everywhere", "examples_shown", "everywhere_defined"):
        file.statement[word].append(copy.deepcopy(file.statement[word][0]))
    assert why(file.data).endswith("a point of a premise is in no other part of the statement")


def test_what_is_given_names_no_field_beside_a_premise(power: Data) -> None:
    """A6: F(x)^2 >= 0 given, with a witness for F(x)."""
    file = File(copy.deepcopy(power))
    jet = file.jet_at("x")
    square = file.formula((1, {jet: 2}))
    file.statement["given"].append([">=", square])
    file.statement["construction"].append(["given", 1, [["normalized", square]]])
    file.statement["witness"] += [[file.number("x"), "0"], [jet, "0"]]
    assert why(file.data) == (
        "the_power_of_a_small_push_is_small: with a premise at every point, what is given is "
        "about no field: say it in a premise"
    )


@pytest.mark.parametrize(
    ("atom", "words"),
    [
        (
            {"root": [["1", [[1, 1]]]]},
            "a premise at every point is a polynomial in unknowns, whole numbers and fields, with "
            "e to a power or a log of fixed numbers alone",
        ),
        (
            {"inverse": [["1", [[1, 1]]]]},
            "a premise at every point is a polynomial in unknowns, whole numbers and fields, with "
            "e to a power or a log of fixed numbers alone",
        ),
        (
            {"least": [[["1", [[1, 1]]]], [["1", [[2, 1]]]]]},
            "a premise at every point is a polynomial in unknowns, whole numbers and fields, with "
            "e to a power or a log of fixed numbers alone",
        ),
        ({"exp": [["1", [[0, 1]]]]}, "a premise with a power of a point is not taken yet"),
        (
            {"exp": [["1", [[5, 1]]]]},
            "a premise with e to a power or a log of a field is not taken yet",
        ),
    ],
)
def test_a_premise_is_a_polynomial_with_e_to_a_power_of_steady_numbers(
    power: Data, atom: Data, words: str
) -> None:
    """A10, A24: a root, one over, a least; e to a power of the point y, or of the jet F(y)."""
    file = File(copy.deepcopy(power))
    assert file.atoms[0] == {"name": "y"} and file.jet_at("y") == 5
    made = file.add(atom)
    file.statement["everywhere"][0]["claims"][0][1].append(["1", [[made, 2]]])
    assert why(file.data) == f"the_power_of_a_small_push_is_small: {words}"


def test_an_example_is_a_polynomial_in_coordinates_and_steady_numbers(power: Data) -> None:
    """A12: an example that holds a jet, and one that holds a point that is not a coordinate."""
    file = File(copy.deepcopy(power))
    file.statement["examples"] = [["F", file.formula((1, {file.jet_at("x"): 1}))]]
    words = (
        "the_power_of_a_small_push_is_small: an example is a polynomial in the field's coordinates "
        "and in what never changes"
    )
    assert why(file.data) == words
    file = File(copy.deepcopy(power))
    q = at_q(file)
    file.statement["examples"] = [["F", file.formula((1, {q: 1}))]]
    assert why(file.data) == words


def test_a_premise_is_read_at_a_point_only_where_it_holds() -> None:
    """A13: `at_point` at eps needs eps > 0, and the fact x > 0 is not that."""
    program = """
@theorem
def where_it_holds():
    with given(eps > 0, x > 0):
        with everywhere([F(y)**2 <= eps**2], at=[y], where=[y > 0], example=[(F, 0)]):
            return show(eps**2 - F(x)**2 >= 0)
"""
    file = File.of(program)
    [step] = [one for one in file.statement["proofs"][0] if one[0] == "at_point"]
    assert step[3] == [file.formula((1, {"x": 1}))]
    step[3] = [file.formula((1, {"eps": 1}))]
    assert why(file.data) == "where_it_holds: the point is not shown to be where the premise holds"


SLOPE = """
G = field("G", "1", of=[y], order=2)


@theorem
def the_slope_of_a_square():
    with given(x > 0):
        with everywhere([G(y) == y**2], at=[y], where=[y > 0], example=[(G, y**2)]):
            return show(G(x) - x**2 == 0)
"""


def slope_by_hand() -> File:
    """G(y) = y^2 where y > 0, an open set: so G'(x) = 2 x at x > 0, by `differentiated`, by hand,
    as a claim about a slope is written with `partial` and so is of the rule "partials"."""
    file = File.of(SLOPE)
    for name in ("y", "x"):
        jet = copy.deepcopy(file.atoms[file.jet_at(name, "G")])
        jet["jet"]["index"] = [1]
        slope = file.add(jet)
    claim = file.formula((1, {slope: 1}), (-2, {"x": 1}))
    file.statement["always"] = [["==", claim]]
    file.statement["construction"] = [
        one for one in file.statement["construction"] if one[0] != "always"
    ] + [["always", 0, [["normalized", claim]]]]
    x = file.formula((1, {"x": 1}))
    file.statement["proofs"] = [
        [
            ["given", ">", x, False],
            ["differentiated", 0, 0, [file.number("y")], [x], [0]],
            ["sum", "==", claim, [["1", [1], []]]],
        ]
    ]
    return file


def test_a_premise_is_differentiated_in_a_claim_about_numbers() -> None:
    assert said(slope_by_hand().data)["the_slope_of_a_square"][-2:] == [
        "given: x > 0",
        "so: -2 * x + G(x) [jet y=1] == 0",
    ]


def test_a_premise_is_differentiated_only_where_it_holds_on_an_open_set() -> None:
    """A14: with `where` y >= 0, G(y) = y^2 at 0 alone would say nothing of the slope there."""
    file = slope_by_hand()
    file.statement["everywhere"][0]["where"][0][0] = ">="
    assert why(file.data) == (
        "the_slope_of_a_square: an equation is differentiated only where it holds on an open set: "
        "each claim of `where` is > or !="
    )


GROWS = """
@theorem
def grows():
    with given(k > 0, k**2 <= eps**2):
        with everywhere([F(y)**2 <= eps**2, F(y)**2 >= k**2], at=[y], example=[(F, k)]):
            return show(eps**2 - F(x)**2 >= 0)
"""


def test_a_premise_is_not_read_where_one_of_its_numbers_runs_in_a_claim_about_numbers() -> None:
    """A26 (review B1, spot check 2): 1 - 3 k^2 >= 0, false at eps = k = 1 with F = 1, by
    `increases` over eps with the premise read inside. The guard of ADR 113 refuses it."""
    file = File.of(GROWS)
    x = file.formula((1, {"x": 1}))
    one = file.formula((1, {}))
    claim = file.formula((1, {}), (-3, {"k": 2}))
    three = file.formula((3, {"eps": 2}), (-3, {"k": 2}))
    cubic = file.formula((1, {"eps": 3}), (-3, {"eps": 1, "k": 2}))
    inside = [
        ["at_point", 0, 0, [x], []],
        ["import", 0],
        ["sum", ">=", three, [["3", [2], []], ["3", [3], []]]],
    ]
    file.statement["always"] = [[">=", claim]]
    file.statement["construction"] = [
        one for one in file.statement["construction"] if one[0] != "always"
    ] + [["always", 0, [["normalized", claim]]]]
    file.statement["proofs"] = [
        [
            ["at_point", 0, 1, [x], []],
            ["sum", ">", one, [["1", [], []]]],
            ["increases", file.number("eps"), [], one, cubic, 1, inside, False],
        ]
    ]
    assert why(file.data) == (
        "grows: a premise at every point is about one value of each of its numbers: it is not read "
        "where one of them runs"
    )
    # Without the premise inside, the parts do not add up: it was the premise that was used.
    inside[0] = ["sum", ">=", three, [["3", [], []]]]
    del inside[1:]
    assert why(file.data) == "grows: the parts do not add up to the goal"


def test_a_premise_is_read_where_only_its_point_runs() -> None:
    """The point stands for any number, so for each value of one that runs (ADR 113): inside
    `increases` over t the premise is read at t, and t eps^2 does not fall from 0 to 1."""
    program = """
@theorem
def along_a_line():
    with given(eps > 0):
        with SMALL:
            return show(eps**2 - F(x)**2 >= 0)
"""
    file = File.of(program)
    tt = file.add({"name": "t"})
    jet = copy.deepcopy(file.atoms[file.jet_at("y")])
    jet["jet"]["arguments"][0][1] = file.formula((1, {tt: 1}))
    at_t = file.add(jet)
    one = file.formula((1, {}))
    square = file.formula((1, {"eps": 2}))
    inside = [
        ["at_point", 0, 0, [file.formula((1, {tt: 1}))], []],
        ["sum", ">=", square, [["1", [2], []], ["1", [], [[["1", [[at_t, 1]]]]]]]],
    ]
    proof = file.statement["proofs"][0]
    last = len(proof) - 1
    claim = file.statement["always"][0][1]
    proof += [
        ["sum", ">", one, [["1", [], []]]],
        ["increases", tt, [], one, file.formula((1, {tt: 1, "eps": 2})), last + 1, inside, False],
        ["sum", ">=", claim, [["1", [last], []]]],
    ]
    assert said(file.data)["along_a_line"][-1] == "so: eps**2 - F(x)**2 >= 0"
    # The same, with the premise read inside a run over eps, is refused.
    proof[-2][1] = file.number("eps")
    assert why(file.data).endswith("it is not read where one of them runs")


# --- The steady numbers, through the prover and the second checker alike (review M2). ---

INTEGRALS = """
e, edot, e0 = unknown("e"), unknown("edot"), unknown("e0")
A, B2 = by_parts(
    e - e0, t, [(t, 1), (e, edot)], by=t, start=0, end=1, at_start=[(e, e0)], at_end=[(e, e0)]
)
I = integral(eps * t**2, [(t, 1)], t, 0, 1)
"""
"""An integral over t, and one by parts along which e changes at the rate edot: A + B2 is 0."""

STEADY = (
    INTEGRALS
    + """

@theorem
def steady():
    with given(eps > 0):
        with everywhere([F(q)**2 <= eps**2 + {extra}], at=[q], example=[(F, 0)]):
            return show(3 * I - eps + A + B2 + eps**2 + {extra} - F(x)**2 >= 0)
"""
)

POINTED = (
    STEADY.replace("{extra}", "0").replace("F(q)", "F({point})").replace("at=[q]", "at=[{point}]")
)

LISTED = (
    INTEGRALS
    + """

@theorem
def listed():
    with given(eps > 0), everywhere([F(q)**2 <= eps**2], at=[q], example=[(F, 0)]):
        return same_for_all(
            [(C, 1)], of=[{member}], show=lambda: show(C * eps**2 - C * F(x)**2 + A + B2 >= 0)
        )
"""
)

COORDINATE = (
    "a premise at every point around a claim about numbers names no coordinate of a field but at "
    "its points: name it apart"
)
BINDS = (
    "a premise at every point names a number that the claim binds, or that changes inside an "
    "integral: name it apart"
)
POINT_BOUND = (
    "a point of a premise is no name that the claim binds, as the variable of an integral: name it "
    "apart"
)
ONE_NUMBER = (
    "a number that same_for_all is made of is one number of the claim inside: not a point of a "
    "premise, a coordinate, or a name that the claim binds"
)


def named_in_the_premise(name: str) -> File:
    file = File.of(STEADY.replace("{extra}", "0"))
    file.name_in_premise(name)
    return file


def at_the_point(name: str) -> File:
    file = File.of(STEADY.replace("{extra}", "0"))
    file.statement["everywhere"][0]["at"] = [file.number(name)]
    return file


def listed_member(name: str) -> File:
    file = File.of(LISTED.replace("{member}", "k"))
    [[number, _]] = file.statement["chosen"]
    file.statement["chosen"] = [[number, [file.number(name)]]]
    return file


@pytest.mark.parametrize(
    ("program", "forge", "words"),
    [
        # A7: y is the coordinate of F, and q the point.
        (STEADY.replace("{extra}", "y**2"), lambda: named_in_the_premise("y"), COORDINATE),
        # A8: the parameter of an integral, what changes along one by parts, and its rate.
        (STEADY.replace("{extra}", "t**2"), lambda: named_in_the_premise("t"), BINDS),
        (STEADY.replace("{extra}", "e**2"), lambda: named_in_the_premise("e"), BINDS),
        (STEADY.replace("{extra}", "edot**2"), lambda: named_in_the_premise("edot"), BINDS),
        # A28: a member of a list of `same_for_all` that is the point, or a coordinate.
        (LISTED.replace("{member}", "q"), lambda: listed_member("q"), ONE_NUMBER),
        (
            LISTED.replace("{member}", "y"),
            lambda: listed_member("y"),
            "a number, or what it is made of, is an axis of a field",
        ),
        # The rate of what changes along an integral by parts, which is any function there.
        (LISTED.replace("{member}", "edot"), lambda: listed_member("edot"), ONE_NUMBER),
        # A point that an integral of the claim binds or changes: the words would bind it twice,
        # "at every point t" and "... dt" (ADR 150).
        (POINTED.replace("{point}", "t"), lambda: at_the_point("t"), POINT_BOUND),
        (POINTED.replace("{point}", "e"), lambda: at_the_point("e"), POINT_BOUND),
        (POINTED.replace("{point}", "edot"), lambda: at_the_point("edot"), POINT_BOUND),
        # A point that the claim names, in the checker's words on both sides.
        (
            POINTED.replace("{point}", "e0"),
            lambda: at_the_point("e0"),
            "a point of a premise is in no other part of the statement",
        ),
    ],
)
def test_the_prover_and_the_checker_refuse_what_is_not_steady_in_one_way(
    program: str, forge: Callable[[], File], words: str
) -> None:
    assert refused(program) == words
    file = forge()
    [theorem] = file.data["theorems"]
    assert why(file.data) == f"{theorem['name']}: {words}"


def test_a_steady_number_beside_an_integral_by_parts_is_named_by_a_premise() -> None:
    """e0, which never changes along the integral, is one number of the claim (review m2), and the
    premise may name it; the prover writes the file and the checker takes it."""
    program = STEADY.replace("{extra}", "e0**2")
    assert said(written(program))["steady"][1] == "at every point q: eps**2 + e0**2 - F(q)**2 >= 0"
    file = named_in_the_premise("e0")
    # Only the example proofs, kept from the honest file, fail: the premise is steady.
    assert why(file.data) == "steady: a proof shows something else"


def test_a_premise_names_no_point_of_another_premise() -> None:
    """y is the point of the first premise, and so no one number for the second."""
    program = """
G = field("G", "1", of=[t], order=1)


@theorem
def two_premises():
    with given(eps > 0):
        with everywhere([G(q)**2 <= eps**2], at=[q], example=[(G, 0)]):
            with everywhere([F(x)**2 <= eps**2 + {extra}], at=[x], example=[(F, 0)]):
                return show(eps**2 - G(v)**2 >= 0)
"""
    words = "a premise at every point is about what never changes"
    assert refused(program.replace("{extra}", "q**2")) == words
    file = File.of(program.replace("{extra}", "0"))
    file.name_in_premise("q", premise=1)
    assert why(file.data) == f"two_premises: {words}"


# --- Definitions, slots and bounds. ---


def the_top_under_a_push(extra: str = "0", point: str = "qq") -> str:
    """A free ball's top, under a premise of a push G that the claim does not need, at `point`."""
    from test_defined_numbers_in_claims import TOP

    return (
        "from totum import *\n"
        + TOP
        + f"""
qq, eps = unknown("qq"), unknown("eps")
G = field("G", "1", of=[qq], order=1)


@theorem
def the_top_under_a_push():
    with given(eps > 0):
        with everywhere([G({point})**2 <= eps**2 + {extra}], at=[{point}], example=[(G, 0)]):
            return show(
                1 - top.end(y)(0, 1) >= 0,
                using=[ends(top, at=[0, 1], first=where_it_turns, goes=it_turns_in_time)],
            )
"""
    )


@pytest.fixture(scope="module")
def under_a_push() -> Data:
    result = check(the_top_under_a_push(), "top.totum.py")
    assert result.ok, [problem.message for problem in result.problems]
    book = Book()
    assert all([book.add(one) for one in result.theorems])
    found: Data = json.loads(json.dumps(book.data()))
    return found


def top_file(data: Data) -> File:
    [place] = [one["shows"][0] for one in data["theorems"] if one["name"] == "the_top_under_a_push"]
    return File(copy.deepcopy(data), place)


def test_a_premise_names_no_unknown_of_a_plain_definition(under_a_push: Data) -> None:
    """A9b (review m5): y1, an argument of the motion that defines the top, which defines no field,
    is no one number of the claim. ADR 146 asks this only of a definition that holds a field."""
    words = "a premise at every point is about what never changes"
    result = check(the_top_under_a_push("y1**2"), "top.totum.py")
    assert [problem.message for problem in result.problems] == [words]
    file = top_file(under_a_push)
    assert said(file.data)["the_top_under_a_push"][-1] == "so: -top.y(0, 1) + 1 >= 0"
    file.name_in_premise("y1")
    assert why(file.data) == f"the_top_under_a_push: {words}"


POINT_OF_A_DEFINITION = (
    "a point of a premise is no unknown or argument of a motion that defines numbers: name it apart"
)


@pytest.mark.parametrize("point", ["y", "v", "s", "y1", "v1"])
def test_a_point_of_a_premise_is_no_unknown_of_a_plain_definition(
    under_a_push: Data, point: str
) -> None:
    """Review C1: an unknown, the clock or an argument of the motion that defines the top is bound
    by its words, "motion top of (y1, v1)", and "at every point y1" would bind it again, as the
    variable of an integral (ADR 150). ADR 146 refuses it only of a definition that holds a field.
    Both checkers refuse it in one text."""
    result = check(the_top_under_a_push(point=point), "top.totum.py")
    assert [problem.message for problem in result.problems] == [POINT_OF_A_DEFINITION]
    file = top_file(under_a_push)
    file.statement["everywhere"][0]["at"] = [file.number(point)]
    assert why(file.data) == f"the_top_under_a_push: {POINT_OF_A_DEFINITION}"


def the_top_in_a_motion(point: str) -> str:
    """The top of `the_top_under_a_push`, said by a stated `goes` with the premise at `point`."""
    from test_defined_numbers_in_claims import TOP

    return (
        "from totum import *\n"
        + TOP
        + f"""
qq, eps, a, b = unknown("qq"), unknown("eps"), unknown("a"), unknown("b")
G = field("G", "1", of=[qq], order=1)


@theorem
def the_top_in_a_motion():
    with given(eps > 0):
        with everywhere([G({point})**2 <= eps**2], at=[{point}], example=[(G, 0)]):
            with stated("the top is at most 1"):
                return goes(
                    [(a, 0), (b, 0)],
                    [eps > 0],
                    [ending("low", says(always=[1 - top.end(y)(a, b) >= 0]))],
                    example=[a == 0, b == 1, eps == 1],
                )
"""
    )


@pytest.mark.parametrize("point", ["y", "s", "y1"])
def test_a_motion_still_takes_a_point_that_is_an_unknown_of_a_plain_definition(point: str) -> None:
    """W6-P left motions as they were (ADR 150): a point of a premise of a motion claim may still be
    a name of a plain definition, as before review C1, and both checkers take it."""
    result = check(the_top_in_a_motion(point), "top.totum.py")
    assert result.ok, [problem.message for problem in result.problems]
    book = Book()
    assert all([book.add(one) for one in result.theorems])
    checked = certificates.check(json.loads(json.dumps(book.data())))
    assert not checked.problems, checked.problems
    [lines] = [lines for name, [lines], _ in checked.resting if name == "the_top_in_a_motion"]
    assert f"at every point {point}: eps**2 - G({point})**2 >= 0" in lines


def test_a_fixed_written_for_a_claim_about_numbers_widens_nothing() -> None:
    """A19 (review m6): the premises are asked before the rule refuses `fixed`, so the steady set
    reads no `fixed`. With t, the parameter of an integral, written there, an example in t is
    still no polynomial in what is one number of the claim."""
    file = named_in_the_premise("e0")
    file.statement["everywhere"][0]["claims"][0][1].pop()
    file.statement["examples"] = [["F", file.formula((1, {"t": 1}))]]
    words = (
        "steady: an example is a polynomial in the field's coordinates and in what never changes"
    )
    assert why(file.data) == words
    file.statement["fixed"] = [file.number("t")]
    assert why(file.data) == words


@SHOWN_AND_STATED
def test_a_claim_about_numbers_has_no_fixed(
    request: pytest.FixtureRequest, which: str, name: str
) -> None:
    """A19: a `fixed` written for a shown or a stated claim about numbers is refused."""
    file = forged(request, which)
    file.statement["fixed"] = [file.number("eps")]
    assert why(file.data) == f"{name}: what is said of numbers is not about a motion"


def held_definition() -> File:
    """The push gathered over one turn, a motion that defines numbers and holds the field F (ADR
    146), said as a stated claim about numbers with the premise of the stated `goes` it was."""
    from test_fields_inside_a_definition import SMALL as GATHERED
    from test_fields_inside_a_definition import TURN

    return as_a_claim_about_numbers(TURN + GATHERED, 1)


def as_a_claim_about_numbers(program: str, place: int) -> File:
    """The file of a program whose statement at `place` is a stated `goes` with one way, said as a
    stated claim about numbers with that way's claims and the premises of the `goes`."""
    result = check("from totum import *\n" + program, "turn.totum.py")
    assert result.ok, [problem.message for problem in result.problems]
    book = Book()
    assert all([book.add(one) for one in result.theorems])
    file = File(json.loads(json.dumps(book.data())), place)
    s = file.statement
    [way] = s.pop("ways")
    for word in ("rates", "fixed", "start"):
        del s[word]
    s["rule"] = "numbers"
    s["always"] = way["says"][0]["always"]
    s["construction"] = [one for one in s["construction"] if one[0] == "given"]
    s["construction"].append(["always", 0, [["normalized", s["always"][0][1]]]])
    return file


def test_a_premise_names_no_unknown_of_a_definition_that_holds_a_field() -> None:
    """A9a: x1, an argument of the motion that gathers F, is the definition's own (ADR 146)."""
    file = held_definition()
    assert said(file.data)["the_mean_push_is_small"][-1] == (
        "so: 4 * eps**2 * pi**2 - turn.m(a, b)**2 >= 0"
    )
    file.name_in_premise("x1")
    assert why(file.data) == (
        "the_mean_push_is_small: an unknown or an argument of a motion that defines numbers is in "
        "another part of the statement"
    )


HELD_ELSEWHERE = (
    "an unknown or an argument of a motion that defines numbers is in another part of the statement"
)


def gathered_under_a_point(point: str) -> str:
    """A stated claim about the push gathered over one turn, which holds F, under a premise at
    `point`, with an example that no case meets (see the test below this one)."""
    from test_fields_inside_a_definition import TURN

    return (
        TURN
        + f"""
@theorem(example=[a == 1, b == 1, eps == 1])
def gathered():
    with given(eps > 0):
        with everywhere([F({point})**2 <= eps**2], at=[{point}], example=[(F, 0)]):
            with stated("the push gathered over one turn is a number"):
                return show(turn.end(m)(a, b)**2 >= 0)
"""
    )


@pytest.mark.parametrize("point", ["x", "m", "s", "x1", "u1"])
def test_a_point_of_a_premise_is_no_unknown_of_a_definition_that_holds_a_field(point: str) -> None:
    """Review C1 of a motion that holds a field: the checker refuses such a point as it reads the
    premises (ADR 146), before it asks the points, and the prover refuses it in the same words
    first. At q, which the motion does not bind, it goes on to ask its example, which meets what
    is given, and writes the claim, which it does not work out there (ADR 153, part 2)."""
    assert refused(gathered_under_a_point(point)) == HELD_ELSEWHERE
    checked = certificates.check(written(gathered_under_a_point("q")))
    assert checked.problems == []
    assert [name for name, _, _ in checked.resting] == ["gathered"]
    file = held_definition()
    file.statement["everywhere"][0]["at"] = [file.number(point)]
    assert why(file.data) == f"the_mean_push_is_small: {HELD_ELSEWHERE}"


def drift_under_a_point(point: str, stated: str) -> str:
    """drift of ADR 145, which holds top.s in its rates, and a stated claim of drift's number
    alone under a premise of a field G at `point`: `stated` is a `goes` or a `show`."""
    from test_definitions_inside_rates import DRIFT
    from test_definitions_inside_rates import TOP as UP

    claim = (
        "goes([(a, 0), (b, 0)], [eps > 0], "
        "[ending('it is the time', says(always=[drift.end(z)(a, b)**2 >= 0]))], "
        "example=[a == 1, b == 1, eps == 1])"
        if stated == "goes"
        else "show(drift.end(z)(a, b)**2 >= 0)"
    )
    return (
        UP
        + DRIFT
        + f"""
qq, eps = unknown("qq"), unknown("eps")
G = field("G", "1", of=[qq], order=1)


@theorem
def the_gathered_time():
    with given(eps > 0):
        with everywhere([G({point})**2 <= eps**2], at=[{point}], example=[(G, 0)]):
            with stated("the gathered time squared is a number"):
                return {claim}
"""
    )


@pytest.mark.parametrize("point", ["y", "v", "s", "y1", "v1"])
def test_a_point_of_a_premise_is_no_unknown_of_a_motion_that_another_holds(point: str) -> None:
    """Review C1 of top, whose numbers drift's rates hold, when the claim names drift's number
    alone: the checker's motions are all of the statement's, top's too (ADR 145), so it refuses the
    point, and the prover, which walks into drift's rates, refuses it in the same words. At qq it
    goes on to ask its instance."""
    assert refused(drift_under_a_point(point, "show")) == POINT_OF_A_DEFINITION
    assert refused(drift_under_a_point("qq", "show")).startswith(
        "unproved theorem 'the_gathered_time' speaks of unknowns but has no checked instance"
    )
    file = as_a_claim_about_numbers(drift_under_a_point("qq", "goes"), 1)
    file.statement["everywhere"][0]["at"] = [file.number(point)]
    assert why(file.data) == f"the_gathered_time: {POINT_OF_A_DEFINITION}"


def test_a_premise_names_no_unknown_of_a_motion_that_another_holds() -> None:
    """Beside its points, a premise of a claim of drift's number alone names no unknown of top
    either: the checker's steady set leaves out the unknowns of all the statement's motions, and
    the prover, which walks into drift's rates, refuses it in the same words."""
    words = "a premise at every point is about what never changes"
    program = drift_under_a_point("qq", "show").replace(
        "G(qq)**2 <= eps**2]", "G(qq)**2 <= eps**2 + y1**2]"
    )
    assert refused(program) == words
    file = as_a_claim_about_numbers(drift_under_a_point("qq", "goes"), 1)
    file.name_in_premise("y1")
    assert why(file.data) == f"the_gathered_time: {words}"


def test_a_stated_claim_of_a_field_holding_number_needs_an_example_that_meets_what_is_given() -> (
    None
):
    """Its instance would need the numbers that the definition makes of the example field: no
    case works one out, and no theorem of `meets` can show the claim there (ADR 126, review M1).
    Under a premise at every point the instance is still asked, and the example has to meet what
    is given; the claim is not worked out there (ADR 153, part 2, which reverses half of ADR 150's
    decision and needs the maintainer's yes)."""
    from test_fields_inside_a_definition import TURN

    program = """
@theorem(example=[a == 1, b == 1, eps == 1])
def gathered():
    with given(eps > 0):
        with everywhere([F(q)**2 <= eps**2], at=[q], example=[(F, 0)]):
            with stated("the push gathered over one turn is a number"):
                return show(turn.end(m)(a, b)**2 >= 0)
"""
    result = check("from totum import *\n" + TURN + program, "turn.totum.py")
    assert result.ok, [problem.message for problem in result.problems]
    book = Book()
    assert all([book.add(one) for one in result.theorems])
    checked = certificates.check(json.loads(json.dumps(book.data())))
    assert checked.problems == []
    assert [name for name, _, _ in checked.resting] == ["gathered"]
    false = program.replace(
        "example=[a == 1, b == 1, eps == 1]", "example=[a == 1, b == 1, eps == -1]"
    )
    result = check("from totum import *\n" + TURN + false, "turn.totum.py")
    assert [problem.message for problem in result.problems] == [
        "theorem example [- 1 + a == 0, - 1 + b == 0, 1 + eps == 0] does not meet any path's "
        "givens in 'gathered'"
    ]
    plain = program.replace("@theorem(example=[a == 1, b == 1, eps == 1])", "@theorem")
    result = check("from totum import *\n" + TURN + plain, "turn.totum.py")
    assert [problem.message for problem in result.problems] == [
        "unproved theorem 'gathered' speaks of unknowns but has no checked instance; give one "
        "with `@theorem(example=[x == 2, ...])`"
    ]


def test_a_theorems_example_that_names_a_field_is_held_to_the_premises_example() -> None:
    """ADR 152's half that takes effect here: an example of the theorem that names F(x) is read
    so, and F(x) is held to the example of F at every point, 0. With 0 the claim is checked there
    and written; with 1/2 it is refused in words, though the claim holds at F(x) = 1/2 too, as no
    field that meets the premise gives F(x) that value and the example field gives it 0."""
    named = STATED.replace("[eps == 1, v == 2, x == 0]", "[eps == 1, v == 2, x == 0, F(x) == 0]")
    assert said(written(named))["a_stated_power"] == POWER_WORDS
    half = named.replace("F(x) == 0]", "F(x) == Fraction(1, 2)]")
    assert refused("from fractions import Fraction\n" + half) == (
        "the example gives F(x) the value 1/2, but the example of F at every point gives 0 there: "
        "give it that value"
    )


@pytest.fixture(scope="module")
def smooth() -> Data:
    return written(SMOOTH)


def test_a_premise_names_no_slot_of_a_bound(smooth: Data) -> None:
    """A11: a slot is the bound's own unknown (ADR 147), as a point or a number of the premise."""
    file = File(copy.deepcopy(smooth))
    slot = file.number("w_slot")
    file.name_in_premise("w_slot")
    words = (
        "the_squared_slope_is_bounded: the slots of a bound on partial derivatives are unknowns "
        "of it alone, in no other part of the statement, with no bound of their own"
    )
    assert why(file.data) == words
    file = File(copy.deepcopy(smooth))
    file.statement["everywhere"][0]["at"] = [slot]
    assert why(file.data) == words


def test_the_example_of_a_bound_premise_meets_each_partial(smooth: Data) -> None:
    """A23: one partial of the example in the range of the bound, with no proof."""
    file = File(copy.deepcopy(smooth))
    file.statement["examples_shown"][0][0]["partials"].pop()
    assert why(file.data) == (
        "the_squared_slope_is_bounded: each partial derivative of the example in the range of a "
        "bound needs its proof, and B one more past the example's degree"
    )


# --- Where a premise around a claim about numbers is read, and where not. ---


@pytest.mark.parametrize(
    ("rule", "more"),
    [
        ("cases", {}),
        ("partials", {}),
        ("there_is", {}),
        ("refutes", {}),
        ("whether", {}),
        ("repeats", {}),
        ("each_n", {"varies": [0], "grows": 0}),
    ],
)
def test_only_a_claim_about_numbers_that_show_makes_takes_a_premise(rule: str, more: Data) -> None:
    """A18: the rules about numbers but `show`'s take none, whatever else they are."""
    premise = {"at": [0], "where": [], "claims": [[">=", [["1", [[0, 2]]]]]]}
    statement = {"rule": rule, "atoms": [{"name": "y"}], "everywhere": [premise], "examples": []}
    data = {"format": 2, "theorems": [], "statements": [statement | {"construction": []} | more]}
    assert why(data) == (
        "a step: only a motion with a field, or a claim about numbers that `show` makes, takes "
        "what holds at every point"
    )


def test_the_prover_writes_no_premise_around_partial_derivatives_in_words() -> None:
    """A29 (review M2): a claim with `partial(...)` in its words is of the rule "partials", known
    only as it is written. The prover refuses it there, and the second checker refuses the file
    with the premise put in by hand."""
    program = """
@theorem
def a_product_rule():
    with given(eps > 0):
        {around}return show(partial(F(x) * x, x) - F(x) - x * partial(F(x), x) == 0)
"""
    assert refused(program.replace("{around}", "with SMALL:\n            ")) == (
        "what holds at every point is for a claim about numbers that `show` makes, and for a "
        "motion of lasts, happens, hits, eventually, joined, tells, goes, and not for the rule "
        "'partials'"
    )
    file = File.of(program.replace("{around}", ""))
    assert file.statement["rule"] == "partials"
    y = file.number("y")
    jet = copy.deepcopy(file.atoms[file.jet_at("x")])
    jet["jet"]["arguments"][0][1] = file.formula((1, {y: 1}))
    at = file.add(jet)
    file.statement["everywhere"] = [
        {"at": [y], "where": [], "claims": [[">=", file.formula((1, {"eps": 2}), (-1, {at: 2}))]]}
    ]
    file.statement["examples"] = [["F", []]]
    assert why(file.data) == (
        "a_product_rule: only a motion with a field, or a claim about numbers that `show` makes, "
        "takes what holds at every point"
    )


def with_the_premise(file: File) -> None:
    """Put SMALL around a statement given eps > 0 first, as the prover would write it: y and F(y)
    added, and the proofs that F = 0 meets it, and that it has a value."""
    y = file.add({"name": "y"})
    jet = copy.deepcopy(written(POWER)["statements"][0]["atoms"][5])
    jet["jet"]["coordinates"][0][0] = y
    jet["jet"]["arguments"][0][1] = file.formula((1, {y: 1}))
    at = file.add(jet)
    eps, square = file.formula((1, {"eps": 1})), file.formula((1, {"eps": 2}))
    assert file.statement["given"][0] == [">", eps]
    claim = file.formula((1, {"eps": 2}), (-1, {at: 2}))
    file.statement["everywhere"] = [{"at": [y], "where": [], "claims": [[">=", claim]]}]
    file.statement["examples"] = [["F", []]]
    file.statement["examples_shown"] = [
        [[["given", ">", eps, False], ["sum", ">=", square, [["1", [0, 0], []]]]]]
    ]
    file.statement["everywhere_defined"] = [[]]


USED = """
u = unknown("u")


@theorem
def any_number():
    with given(eps > 0):
        return show(eps**2 + u**2 >= 0)
"""


def used_with_a_premise(same: bool) -> File:
    """The review's attack (`use_attack.py`): the claim about every F that meets the premise, used
    with F(x) := u, would give eps^2 - u^2 >= 0 for every u. With `same`, the statement that uses
    it takes the same premise."""
    file = File(written(POWER + USED), 1)
    power = File(file.data, 0)
    into: list[Any] = [None] * len(power.atoms)
    into[power.number("eps")] = file.formula((1, {"eps": 1}))
    into[power.jet_at("x")] = file.formula((1, {"u": 1}))
    claim = file.formula((1, {"eps": 2}), (-1, {"u": 2}))
    file.statement["always"] = [[">=", claim]]
    file.statement["construction"] = [
        one for one in file.statement["construction"] if one[0] != "always"
    ] + [["always", 0, [["normalized", claim]]]]
    file.statement["proofs"] = [
        [["given", ">", file.formula((1, {"eps": 1})), False], ["use", 0, 0, into, [0], []]]
    ]
    if same:
        with_the_premise(file)
    return file


@pytest.mark.parametrize("same", [False, True])
def test_a_claim_with_a_premise_is_used_by_no_other_statement(same: bool) -> None:
    """A15: `use` of it, with or without the same premise where it is used."""
    assert why(used_with_a_premise(same).data) == (
        "any_number: a claim that takes a premise at every point is used by no other statement, "
        "so far"
    )


def test_the_prover_uses_no_claim_with_a_premise() -> None:
    program = (
        POWER
        + """
@theorem
def again():
    with given(eps > 0):
        return show(
            eps**2 * v**2 - (F(x) * v)**2 >= 0, using=[the_power_of_a_small_push_is_small]
        )
"""
    )
    assert refused(program) == (
        "theorem 'the_power_of_a_small_push_is_small' does not fit here: a claim that takes a "
        "premise at every point is used by no other statement, so far"
    )


REFUTED = """
@theorem(example=[eps == 3])
def big():
    with given(eps > 0){around}:
        with stated("eps is big"):
            return show(eps - 2 >= 0)


@theorem
def not_big():
    return refutes(big, witness=[(eps, 1)])
"""


def test_a_refutation_names_no_claim_with_a_premise() -> None:
    """A16 (defence, review m7): the claim names no field, so the premise could not change what
    it says; the refutation is refused all the same."""
    words = (
        "a refutation names a claim that takes a premise at every point: an exact point gives no "
        "field"
    )
    assert refused(REFUTED.format(around=", SMALL")) == words
    file = File.of(REFUTED.format(around=""))
    with_the_premise(file)
    alone = {"format": 2, "theorems": file.data["theorems"][:1], "statements": [file.statement]}
    assert said(alone)["big"][1] == "at every point y: eps**2 - F(y)**2 >= 0"
    assert why(file.data) == f"not_big: {words}"


ASKED = """
@theorem
def is_it_above_zero():
    with given(eps > 0){around}:
        return whether(eps**2 > 0, yes=True)
"""


def test_a_side_of_a_question_takes_no_premise() -> None:
    """A17 (defence, review m7): a question holds no field."""
    words = "a side of a question takes no premise at every point, so far"
    assert refused(ASKED.format(around=", SMALL")) == words
    data = written(ASKED.format(around=""))
    [side] = [n for n, one in enumerate(data["statements"]) if one["rule"] == "numbers"]
    with_the_premise(File(data, side))
    assert why(data) == f"is_it_above_zero: {words}"


# --- Numbers the same for all, and claims under one choice. ---


@pytest.fixture(scope="module")
def around() -> Data:
    return written(AROUND)


def inner_of(data: Data) -> File:
    """The statement inside `same_for_all`, with the atoms of the one around, which it shares."""
    file = File(data)
    file.statement = file.statement["inner"]
    return file


def test_a_premise_inside_same_for_all_names_no_chosen_number(around: Data) -> None:
    """A20: with numbers alone, a premise names no number that is chosen (ADR 122)."""
    file = inner_of(copy.deepcopy(around))
    file.name_in_premise("C")
    assert why(file.data) == (
        "one_constant_for_every_small_push: with numbers alone, a premise at every point names a "
        "number that is chosen: say what is claimed of the numbers in `given`, as a premise about "
        "a number and a field is not taken yet"
    )


def test_an_example_proof_inside_same_for_all_takes_no_formula_of_a_number(around: Data) -> None:
    """A20: the example proofs take what is given but the formulas of the numbers (ADR 122)."""
    file = inner_of(copy.deepcopy(around))
    formula = file.formula((1, {"C": 1}), (-1, {"k": 2}))
    file.statement["examples_shown"][0][0].append(["given", "==", formula, False])
    assert why(file.data) == "one_constant_for_every_small_push: a proof assumes what it may not"


def test_same_for_all_chooses_no_field_around_a_claim_about_numbers(around: Data) -> None:
    """A21: a chosen field needs a motion (W6-P2, later)."""
    data = copy.deepcopy(around)
    k = File(data).number("k")
    data["statements"][0]["chosen_fields"] = [["F", [k]]]
    assert why(data) == (
        "one_constant_for_every_small_push: a field is said to be there only for a motion, so far"
    )
    program = """
W = field("W", "1", of=[q], order=1)


@theorem
def a_chosen_push():
    with given(k > 0, eps > 0), SMALL:
        return same_for_all(
            [(C, k**2), (W, k * q)],
            of=[k],
            show=lambda: show(C * eps**2 - C * F(x)**2 + W(x)**2 - k**2 * x**2 >= 0),
        )
"""
    assert refused(program) == (
        "a field is said to be there only for a motion of lasts, happens, hits, eventually, "
        "joined, tells, goes, so far, and not for 'numbers'"
    )


@pytest.mark.parametrize("claim", [0, 1])
def test_each_claim_under_one_choice_has_its_premise_met(claim: int) -> None:
    """A25: the example proofs of each claim's premise are checked, claim by claim."""
    data = written(UNDER_ONE_CHOICE)
    inner = data["statements"][0]["inner"][claim]["inner"]
    inner["everywhere"][0]["claims"][0][1].append(["1", []])
    assert why(data) == "one_constant_for_two_claims: a proof shows something else"


# --- Work (ADR 129): a program without the feature spends what it spent. ---


def test_a_claim_about_numbers_with_no_premise_spends_what_it_spent() -> None:
    """Spent on 878fab21d too, before W6-P: the steady set is worked out only with a premise."""
    assert spent(written(USED)) == [1887]


def test_a_premise_around_a_claim_about_numbers_spends_for_its_steady_numbers() -> None:
    """What the feature itself charges (review m3): 10 for each atom to work out the steady
    numbers, once for the premises, and around `same_for_all` once more for its members, with 10
    for each member. Each charge is in these numbers, measured."""
    assert spent(written(POWER)) == [4806]
    assert spent(written(AROUND)) == [9428]


def test_a_motion_with_a_premise_spends_what_it_spent() -> None:
    from test_premises_at_every_point import DECAY, DECAYS

    result = check("from totum import *\n" + DECAY + DECAYS, "decay.totum.py")
    book = Book()
    assert all([book.add(one) for one in result.theorems])
    assert spent(json.loads(json.dumps(book.data()))) == [7749]


def test_numbers_the_same_for_all_around_a_motion_with_a_premise_spend_what_they_spent() -> None:
    """The member test M8 is asked only around a claim about numbers with a premise."""
    import test_premises_around_numbers as around_a_motion

    program = around_a_motion.SMALL.split("@theorem\ndef a_stated_band")[0]
    result = check("from totum import *\n" + program, "band.totum.py")
    book = Book()
    assert all([book.add(one) for one in result.theorems])
    assert spent(json.loads(json.dumps(book.data()))) == [16517]


def test_an_increase_with_no_premise_spends_what_it_spent() -> None:
    """A run with a number that runs, and no premise: what B1's guard touches (review "Work")."""
    file = File.of(USED)
    w = file.add({"name": "w"})
    proof = file.statement["proofs"][0]
    last, claim, one = len(proof) - 1, file.statement["always"][0][1], file.formula((1, {}))
    proof += [
        ["sum", ">", one, [["1", [], []]]],
        [
            "increases",
            w,
            [],
            one,
            file.formula((1, {w: 1})),
            last + 1,
            [["sum", ">=", one, [["1", [], []]]]],
            False,
        ],
        ["sum", ">=", claim, [["1", [last], []]]],
    ]
    assert spent(file.data) == [3319]


TWO_FIELDS = """
G = field("G", "1", of=[t], order=1)


@theorem
def two_fields():
    with given(eps > 0):
        with everywhere([G(q)**2 <= eps**2], at=[q], example=[(G, 0)]):
            with everywhere([F(x)**2 <= eps**2], at=[x], example=[(F, 0)]):
                return show(eps**2 - G(v)**2 >= 0)
"""


def test_an_example_is_in_no_coordinate_of_another_field_nor_a_slot(smooth: Data) -> None:
    """A12: y is F's coordinate and not G's, and a slot is the bound's own: neither is one number of
    the claim, so neither is in an example."""
    file = File.of(TWO_FIELDS)
    file.statement["examples"] = [
        ["G", file.formula((1, {"y": 1}))] if name == "G" else [name, of]
        for name, of in file.statement["examples"]
    ]
    words = "an example is a polynomial in the field's coordinates and in what never changes"
    assert why(file.data) == f"two_fields: {words}"
    file = File(copy.deepcopy(smooth))
    file.statement["examples"] = [["V", file.formula((1, {"z_slot": 1}))]]
    assert why(file.data) == f"the_squared_slope_is_bounded: {words}"


def test_the_names_an_atom_binds_are_asked_of_every_kind() -> None:
    """`_binders` names the kinds that bind, and refuses one it does not know (ADR 147)."""
    from totum.certificates.atoms import Atom, Bound
    from totum.certificates.core import Refused
    from totum.certificates.premises import _binders

    assert _binders(Atom("unknown", "x")) == set()
    assert _binders(Atom("integral", by=3)) == {3}
    # By parts: the parameter, what changes along it, and the rate of each.
    one: Any = {((7, 1),): 1}
    rates = {3: {(): 1}, 5: one}
    assert _binders(Atom("open", by=3, rates=rates)) == {3, 5, 7}
    assert _binders(Atom("integral", by=3, rates=rates, against=8)) == {3, 5, 7}
    assert _binders(Atom("partials", bound=Bound((2,), (0,), 0, 1, ()))) == {2}
    with pytest.raises(Refused, match="an atom of an unknown kind"):
        _binders(Atom("a_kind_that_comes_later"))


def test_the_check_of_premises_asks_the_rule_too(power: Data) -> None:
    """A18: the reader refuses a premise under another rule first; `_check_premises` asks it again,
    of a statement that it is given as it is."""
    from dataclasses import replace

    from totum.certificates.core import Refused
    from totum.certificates.premises import _check_premises
    from totum.certificates.statement_reader import _read_statement

    data = copy.deepcopy(power)
    statement = replace(_read_statement(data["statements"][0]), rule="cases")
    with pytest.raises(Refused) as caught:
        _check_premises(statement, data["statements"][0], [])
    assert str(caught.value) == (
        "only a motion with a field, or a claim about numbers that `show` makes, takes what holds "
        "at every point"
    )

"""Fields and premises at every point in `goes` (ADR 122).

`goes` joins the motion rules that take a field: its rates and claims may have jets, it may sit
in `everywhere` blocks, and it takes their premises, with an example, as `tells` does. Each way is
shown by `joined` parts, which take the premises too. A side of a split takes for true no premise
that is not one here, word for word, and the number of a split is not a point of a premise. Each
way in which a file changed by hand could make the second checker print a false claim is refused
here, with its message.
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
    result = check("from totum import *\n" + dedent(program), "goes.totum.py")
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
    result = check("from totum import *\n" + dedent(program), "goes.totum.py")
    assert not result.ok, "it was accepted"
    return result.problems[0].message


def number_of(data: dict[str, Any], name: str) -> int:
    """The number of the statement that a theorem shows."""
    [theorem] = [one for one in data["theorems"] if one["name"] == name]
    [number] = theorem["shows"]
    found: int = number
    return found


def statement_of(data: dict[str, Any], name: str) -> dict[str, Any]:
    """The statement that a theorem shows."""
    found: dict[str, Any] = data["statements"][number_of(data, name)]
    return found


def atom(statement: dict[str, Any], name: str) -> int:
    """The number of an unknown in the atoms of a statement."""
    [found] = [n for n, one in enumerate(statement["atoms"]) if one.get("name") == name]
    return found


def jet_at(statement: dict[str, Any], field: str, argument: list[Any]) -> int:
    """A jet of a field with no derivative at a polynomial: added to the atoms of a statement if
    it is not there, as a copy of one that is."""
    atoms = statement["atoms"]
    jets = [(n, one) for n, one in enumerate(atoms) if "jet" in one and one["jet"]["name"] == field]
    for number, one in jets:
        [[_, found]] = one["jet"]["arguments"]
        if one["jet"]["index"] == [0] and found == argument:
            return number
    added = copy.deepcopy(jets[0][1])
    [[dimension, _]] = added["jet"]["arguments"]
    added["jet"]["arguments"] = [[dimension, argument]]
    added["jet"]["index"] = [0]
    atoms.append(added)
    return len(atoms) - 1


def alone(number: int, scale: str = "1", power: int = 1) -> list[Any]:
    """An atom as a polynomial in a file."""
    return [[scale, [[number, power]]]]


def term(scale: str, *powers: tuple[int, int]) -> list[Any]:
    """A term of a polynomial in a file, its atoms in order."""
    return [scale, [list(pair) for pair in sorted(powers)]]


# x' = -x + F(x) with F^2 <= eps^2: from inside 4 eps^2 - x^2 > 0 it stays inside, as
# p' + p = (x - F)^2 + 4 eps^2 - F^2 > 0 for p = 4 eps^2 - x^2; from outside, it started there.
PUSHED = """
x, x0, eps, y, a, N = (unknown(n) for n in ("x", "x0", "eps", "y", "a", "N"))
F = field("F", "1", of=[y], order=1)
SMALL = everywhere([F(y)**2 <= eps**2], at=[y], example=[(F, 0)])
rates = [(x, -x + F(x))]
inside = ending("it stays in the band", says(always=[4 * eps**2 - x**2 > 0]))
far = ending("it starts far out", says(always=[x0**2 - 4 * eps**2 >= 0]))
pushed = ending("it stays in the band and is pushed little", says(
    always=[5 * eps**2 - x**2 - F(x)**2 > 0]))


@theorem
def decays():
    with given(eps > 0), SMALL:
        return lasts(rates, [4 * eps**2 - x**2 > 0])


@theorem
def far_out():
    with given(eps > 0), SMALL:
        return lasts(rates, [], never_falls=[x0**2 - 4 * eps**2 >= 0])


@theorem
def from_inside():
    with given(eps > 0, 4 * eps**2 - x0**2 > 0), SMALL:
        return goes(rates, [x == x0], [inside], by=answers(inside, [decays]))


@theorem
def from_far():
    with given(eps > 0, x0**2 - 4 * eps**2 >= 0), SMALL:
        return goes(rates, [x == x0], [far], by=answers(far, [far_out]))


@theorem
def every_pushed_decay_stays_in_the_band_or_starts_far_out():
    with given(eps > 0), SMALL:
        return goes(rates, [x == x0], [inside, far],
                    by=either_fixed(4 * eps**2 - x0**2 > 0, from_inside, from_far))


# The way's part reads the premise at the state x: F(x)^2 <= eps^2.
@theorem
def pushed_from_inside():
    with given(eps > 0, 4 * eps**2 - x0**2 > 0), SMALL:
        return goes(rates, [x == x0], [pushed], by=answers(pushed, [decays]))


@theorem
def a_link():
    with given(eps > 0), SMALL:
        return joined([decays], rates, start=[x == 0], always=[4 * eps**2 - x**2 > 0])


@theorem
def a_method():
    with given(eps > 0, 4 * eps**2 - a**2 > 0), SMALL:
        return tells(rates, [x == a], [inside], answers(inside, [decays]))


@theorem
def a_method_that_goes_by_another():
    with given(eps > 0, 4 * eps**2 - a**2 > 0), SMALL:
        return tells(rates, [x == a], [inside], goes_by(a_method))
"""

PUSHED_WORDS = [
    "field F of (y) through order 1, defined at every point",
    "at every point y: eps**2 - F(y)**2 >= 0",
    "x changes at the rate -x + F(x)",
    "x0, eps never change",
    "given: eps > 0",
    "at first: x - x0 == 0",
    "for each motion from such a start, it goes one of these ways, which is then true of it:",
    "the way 'it stays in the band' says that all of this is so",
    "from the start on: -x**2 + 4 * eps**2 > 0",
    "the way 'it starts far out' says that all of this is so",
    "from the start on: x0**2 - 4 * eps**2 >= 0",
]

# Ways shown from what is assumed, with a push in the rate; split by the whole life of a claim
# (`bounded`, `for_good`), and by a comparison of the fixed numbers.
ASSUMED = """
x, w, a, t = unknown("x"), unknown("w"), unknown("a"), unknown("t")
N, R, B, K, M, S, T, q, y = (unknown(n) for n in ("N", "R", "B", "K", "M", "S", "T", "q", "y"))
F = field("F", "1", of=[q], order=1)
SMALL = everywhere([F(y)**2 <= 1], at=[y], example=[(F, 0)])
slide = [(x, w + F(x))]
behind = ending("it stays behind a mark", says(always=[x <= B]), some=[B])
beyond = ending("it gets past each mark", says(once=[x > N], for_each=[N]))
held = ending("held", says(always=[x <= R]), some=[R])
passes = says(once=[x > R], for_each=[R])


@theorem
def when_held():
    with SMALL:
        return goes(slide, [x == a], [behind], assuming=[held],
                    by=answers(behind, [held], some=[(B, R)]))


@theorem
def when_held_by_any_push():
    return goes(slide, [x == a], [behind], assuming=[held],
                by=answers(behind, [held], some=[(B, R)]))


@theorem
def when_not():
    with SMALL:
        return goes(slide, [x == a], [beyond], assuming=[passes],
                    by=answers(beyond, [passes.where([(R, N)])]))


@theorem
def it():
    with SMALL:
        return goes(slide, [x == a], [behind, beyond],
                    by=either(x <= R, when_held, when_not, bounded=R))


@theorem
def with_a_side_for_any_push():
    with SMALL:
        return goes(slide, [x == a], [behind, beyond],
                    by=either(x <= R, when_held_by_any_push, when_not, bounded=R))


@theorem
def fast_and_held():
    with given(w > 0), SMALL:
        return goes(slide, [x == a], [behind], assuming=[held],
                    by=answers(behind, [held], some=[(B, R)]))


@theorem
def slow_and_held():
    with given(w <= 0), SMALL:
        return goes(slide, [x == a], [behind], assuming=[held],
                    by=answers(behind, [held], some=[(B, R)]))


@theorem
def held_either_way():
    with SMALL:
        return goes(slide, [x == a], [behind], assuming=[held],
                    by=either_fixed(w > 0, fast_and_held, slow_and_held))


drift = [(x, w + F(x)), (t, 1)]
for_good = ending("it is past each mark for good", says(once=[x > K], always=[x > K], for_each=[K]))
back = ending("it comes back below a mark", says(once=[x <= M, t > S], for_each=[S]), some=[M])
leaves = says(once=[x > N], always=[x > N], for_each=[N])
returns = ending("returns", says(once=[x <= N, t > T], for_each=[T]), some=[N])


@theorem
def when_it_leaves():
    with SMALL:
        return goes(drift, [x == 0, t == 0], [for_good], assuming=[leaves],
                    by=answers(for_good, [leaves.where([(N, K)])]))


@theorem
def when_it_returns():
    with SMALL:
        return goes(drift, [x == 0, t == 0], [back], assuming=[returns],
                    by=answers(back, [returns.where([(T, S)])], some=[(M, N)]))


@theorem
def it_drifts():
    with SMALL:
        return goes(drift, [x == 0, t == 0], [for_good, back],
                    by=either(x > N, when_it_leaves, when_it_returns, for_good=N, clock=t, after=T))
"""

# A claim with a jet splits the motions; a field only in a premise; and a stated `goes`.
JETS = """
x, w, c, q, y = unknown("x"), unknown("w"), unknown("c"), unknown("q"), unknown("y")
F = field("F", "1", of=[q], order=1)
G = field("G", "1", of=[q], order=1)
SMALL = everywhere([F(y)**2 <= 1], at=[y], example=[(F, 0)])
ONLY = everywhere([G(y)**2 <= 1], at=[y], example=[(G, 0)])
slide = [(x, w + F(x))]
under = ending("it stays under", says(always=[x - c - F(x)**2 <= 0]))
over = ending("it gets over", says(once=[x - c - F(x)**2 > 0]))
under_so = says(always=[x - c - F(x)**2 <= 0])
over_so = says(once=[x - c - F(x)**2 > 0])


@theorem
def when_under():
    with SMALL:
        return goes(slide, [x == 0], [under], assuming=[under_so], by=answers(under, [under_so]))


@theorem
def when_over():
    with SMALL:
        return goes(slide, [x == 0], [over], assuming=[over_so], by=answers(over, [over_so]))


@theorem
def split_by_a_jet():
    with SMALL:
        return goes(slide, [x == 0], [under, over],
                    by=either(x - c - F(x)**2 <= 0, when_under, when_over))


behind = ending("it stays behind c", says(always=[x <= c]))
past = ending("it gets past c", says(once=[x > c]))
stays_so = says(always=[x <= c])
gets_so = says(once=[x > c])


@theorem
def only_behind():
    with ONLY:
        return goes([(x, w)], [x == 0], [behind], assuming=[stays_so],
                    by=answers(behind, [stays_so]))


@theorem
def only_past():
    with ONLY:
        return goes([(x, w)], [x == 0], [past], assuming=[gets_so], by=answers(past, [gets_so]))


@theorem
def only_in_a_premise():
    with ONLY:
        return goes([(x, w)], [x == 0], [behind, past], by=either(x <= c, only_behind, only_past))


@theorem
def only_behind_when_fast():
    with given(w > 0), ONLY:
        return goes([(x, w)], [x == 0], [behind], assuming=[stays_so],
                    by=answers(behind, [stays_so]))


@theorem
def only_behind_when_slow():
    with given(w <= 0), ONLY:
        return goes([(x, w)], [x == 0], [behind], assuming=[stays_so],
                    by=answers(behind, [stays_so]))


@theorem
def only_in_a_premise_by_fixed_numbers():
    with ONLY:
        return goes([(x, w)], [x == 0], [behind], assuming=[stays_so],
                    by=either_fixed(w > 0, only_behind_when_fast, only_behind_when_slow))


@theorem
def stated_goes():
    with SMALL:
        with stated("it stays under or gets over"):
            return goes(slide, [x == 0], [under, over])
"""


@pytest.fixture(scope="module")
def pushed() -> dict[str, Any]:
    """The pushed decay, split by where it starts."""
    return written(PUSHED)


@pytest.fixture(scope="module")
def assumed() -> dict[str, Any]:
    """Ways from what is assumed, with a push in the rate."""
    return written(ASSUMED)


@pytest.fixture(scope="module")
def jets() -> dict[str, Any]:
    """A split by a claim with a jet, a field only in a premise, and a stated `goes`."""
    return written(JETS)


# --- What it says (B1, B5, B6). ---


def test_every_pushed_decay_goes_one_of_two_ways(pushed: dict[str, Any]) -> None:
    words = said(pushed)
    assert words["every_pushed_decay_stays_in_the_band_or_starts_far_out"] == PUSHED_WORDS
    assert words["pushed_from_inside"][-1] == "from the start on: -x**2 - F(x)**2 + 5 * eps**2 > 0"


def test_a_way_reads_a_premise_at_the_state(pushed: dict[str, Any]) -> None:
    """B11: the prover writes the way's `at_point` instance, and the checker reads it."""
    by = json.dumps(statement_of(pushed, "pushed_from_inside")["by"])
    assert '"at_point"' in by


def test_a_goes_with_a_field_in_its_rates_and_no_premise(assumed: dict[str, Any]) -> None:
    words = said(assumed)["when_held_by_any_push"]
    assert words[:3] == [
        "field F of (q) through order 1, defined at every point",
        "x changes at the rate w + F(x)",
        "w, a never change",
    ]
    assert not any(line.startswith("at every point") for line in words)


def test_a_field_in_a_rate_needs_an_order_more(assumed: dict[str, Any]) -> None:
    """ADR 112's rule, for `goes` as for every motion rule: one motion from each start."""
    program = ASSUMED.replace(
        'F = field("F", "1", of=[q], order=1)', 'F = field("F", "1", of=[q], order=0)'
    )
    assert refused(program) == (
        "field F is in a rate with derivatives of order 0, so it needs order 1 for the motion "
        "from a start to be one: declare it so"
    )
    forged = copy.deepcopy(assumed)
    for one in statement_of(forged, "when_held_by_any_push")["atoms"]:
        if "jet" in one:
            one["jet"]["order"] = 0
    assert why(forged) == (
        "when_held_by_any_push: a field in a rate needs one order more than the derivatives of it "
        "there"
    )


def test_a_split_by_a_claim_with_a_jet(jets: dict[str, Any]) -> None:
    words = said(jets)["split_by_a_jet"]
    assert words[1] == "at every point y: -F(y)**2 + 1 >= 0"
    assert "the way 'it gets over' says that all of this is so" in words


def test_a_stated_goes_checks_its_premise_with_its_example(jets: dict[str, Any]) -> None:
    words = said(jets)["stated_goes"]
    assert words[1] == "at every point y: -F(y)**2 + 1 >= 0"
    assert [name for name, _, _ in certificates.check(jets).resting] == ["stated_goes"]
    forged = copy.deepcopy(jets)
    statement_of(forged, "stated_goes")["examples_shown"][0][0][-1][2] = [["2", []]]
    assert why(forged) == "stated_goes: the parts do not add up to the goal"
    forged = copy.deepcopy(jets)
    del statement_of(forged, "stated_goes")["examples_shown"]
    assert why(forged) == "stated_goes: each premise needs proofs that the example meets it"


# --- Rule 1: the numbers of a way and of an assumption (B2). ---

FIXED = "a premise at every point is about what never changes"
ELSEWHERE = "a point of a premise is in no other part of the statement"


@pytest.mark.parametrize(
    ("name", "number"),
    [("when_held", "R"), ("when_not", "R")],
)
def test_a_point_of_a_premise_is_not_a_number_of_an_assumption(
    assumed: dict[str, Any], name: str, number: str
) -> None:
    """R is the `some` of `held` in one, and the `for_each` of `passes` in the other."""
    forged = copy.deepcopy(assumed)
    statement = statement_of(forged, name)
    statement["everywhere"][0]["at"] = [atom(statement, number)]
    assert why(forged) == f"{name}: {ELSEWHERE}"


@pytest.mark.parametrize(
    ("name", "number"),
    [("when_held", "R"), ("when_held", "B"), ("when_not", "N"), ("when_not", "R")],
)
def test_a_premise_names_no_number_of_a_way_or_an_assumption(
    assumed: dict[str, Any], name: str, number: str
) -> None:
    """Attack 8: "F(y)^2 <= R" with R a number of an assumption would be another premise for
    each motion; so too with a way's `some` B or `for_each` N."""
    forged = copy.deepcopy(assumed)
    statement = statement_of(forged, name)
    y, n = atom(statement, "y"), atom(statement, number)
    statement["everywhere"][0]["claims"] = [
        [">=", [term("1", (n, 1)), term("-1", (jet_at(statement, "F", alone(y)), 2))]]
    ]
    assert why(forged) == f"{name}: {FIXED}"


def test_an_example_names_no_number_of_a_way(assumed: dict[str, Any]) -> None:
    forged = copy.deepcopy(assumed)
    statement = statement_of(forged, "when_held")
    statement["examples"] = [["F", alone(atom(statement, "B"))]]
    assert why(forged) == (
        "when_held: an example is a polynomial in the field's coordinates and in what never changes"
    )


def test_the_prover_refuses_a_premise_about_a_number_of_a_way_or_an_assumption() -> None:
    message = (
        "what holds at every point names a number of an ending, a way, or an assumption, which "
        "may be another for each motion: it is about what never changes"
    )
    for number in ("B", "R"):
        program = (
            ASSUMED
            + f"""

@theorem
def about_the_number():
    with SMALL, everywhere([F(y)**2 <= {number}**2], at=[y], example=[(F, 0)]):
        return goes(slide, [x == a], [behind], assuming=[held],
                    by=answers(behind, [held], some=[(B, R)]))
"""
        )
        assert refused(program) == message


# --- Rule 2: a side takes no premise that is not here (B3). ---

NOT_HERE = "a side takes for true at every point what is not taken here"


def _stronger(statement: dict[str, Any]) -> None:
    """The side's premise becomes F(y)^2 <= 1/4, met by its example, F = 0, with a proof."""
    premise = statement["everywhere"][0]
    [[kind, polynomial]] = premise["claims"]
    premise["claims"] = [[kind, [["1/4", []], *(one for one in polynomial if one[1])]]]
    statement["examples_shown"] = [[[["sum", ">=", [["1/4", []]], [["1/4", [], []]]]]]]


@pytest.mark.parametrize(
    ("side", "split"), [("when_held", "it"), ("fast_and_held", "held_either_way")]
)
def test_a_side_with_a_premise_that_is_not_here_is_refused(
    assumed: dict[str, Any], side: str, split: str
) -> None:
    """Attack 6: a side shown only for |F| <= 1/2 would be said of every F with |F| <= 1."""
    forged = copy.deepcopy(assumed)
    _stronger(statement_of(forged, side))
    problems = certificates.check(forged).problems
    assert problems == [f"{split}: {NOT_HERE}"]


def test_a_side_with_the_same_premise_or_none_passes(assumed: dict[str, Any]) -> None:
    words = said(assumed)
    for name in ("it", "held_either_way", "with_a_side_for_any_push", "it_drifts"):
        assert words[name][1] == "at every point y: -F(y)**2 + 1 >= 0", name


@pytest.mark.parametrize(
    ("side", "split"), [("when_held", "it"), ("fast_and_held", "held_either_way")]
)
def test_a_side_whose_premise_has_another_point_is_refused(
    assumed: dict[str, Any], side: str, split: str
) -> None:
    """Word for word: the same claim at a point of another name is another premise. For
    `either` and for `either_fixed`."""
    forged = copy.deepcopy(assumed)
    statement = statement_of(forged, side)
    statement["atoms"][atom(statement, "y")]["name"] = "z"
    assert certificates.check(forged).problems == [f"{split}: {NOT_HERE}"]


@pytest.mark.parametrize(
    ("side", "split"),
    [
        ("only_behind", "only_in_a_premise"),
        ("only_behind_when_fast", "only_in_a_premise_by_fixed_numbers"),
    ],
)
def test_a_side_whose_field_has_another_order_is_refused(
    jets: dict[str, Any], side: str, split: str
) -> None:
    """G is only in the premise, so only the premise tells the two apart. For `either` and for
    `either_fixed`."""
    forged = copy.deepcopy(jets)
    statement = statement_of(forged, side)
    for one in statement["atoms"]:
        if "jet" in one and one["jet"]["name"] == "G":
            one["jet"]["order"] = 2
    assert certificates.check(forged).problems == [f"{split}: {NOT_HERE}"]


def test_the_prover_refuses_a_side_whose_premise_is_not_taken_here() -> None:
    program = (
        ASSUMED
        + """

@theorem
def under_another_premise():
    with everywhere([F(y)**2 <= 4], at=[y], example=[(F, 0)]):
        return goes(slide, [x == a], [behind, beyond],
                    by=either(x <= R, when_held, when_not, bounded=R))
"""
    )
    assert refused(program) == (
        "theorem 'when_held' takes for true what holds at every point, which is not taken here: "
        "put this claim in the same `everywhere` block"
    )


# --- Rule 3: the numbers of a split are not points (B4); a split on fixed numbers (B5). ---


@pytest.mark.parametrize(("name", "word"), [("it", "number"), ("it_drifts", "after")])
def test_the_number_of_a_split_is_not_a_point(
    assumed: dict[str, Any], name: str, word: str
) -> None:
    """Attack 7: a side would assume "there is y ..." of a name that the premise quantifies."""
    forged = copy.deepcopy(assumed)
    statement = statement_of(forged, name)
    statement["by"][word] = atom(statement, "y")
    assert why(forged) == f"{name}: the number of a split is spoken of here"


def test_the_prover_refuses_a_point_as_the_number_of_a_split() -> None:
    program = (
        ASSUMED
        + """

@theorem
def split_at_a_point():
    with SMALL:
        return goes(slide, [x == a], [behind, beyond],
                    by=either(x <= y, when_held, when_not, bounded=y))
"""
    )
    assert refused(program) == "y is spoken of here, so it cannot be split by"


def test_a_split_on_fixed_numbers_names_no_field(assumed: dict[str, Any]) -> None:
    forged = copy.deepcopy(assumed)
    statement = statement_of(forged, "held_either_way")
    statement["by"]["either_fixed"] = [">=", alone(jet_at(statement, "F", []))]
    assert why(forged) == "held_either_way: a split on fixed numbers is about them alone"
    program = (
        ASSUMED
        + """

@theorem
def split_by_a_field():
    with SMALL:
        return goes(slide, [x == a], [behind], assuming=[held],
                    by=either_fixed(F(0) >= 0, fast_and_held, slow_and_held))
"""
    )
    assert refused(program) == (
        "`either_fixed` splits by 'F(0) >= 0', which is not about fixed numbers alone"
    )


# --- A limit of a way's proof is not a point (m7). ---


def test_a_limit_of_a_way_is_not_a_point(pushed: dict[str, Any]) -> None:
    forged = copy.deepcopy(pushed)
    statement = statement_of(forged, "from_inside")
    [part] = statement["by"]["says"]
    part["limits"] = [[atom(statement, "y"), [["1", []]]]]
    assert why(forged) == "from_inside: a limit is not any number"


# --- Numbers the same for all around `goes` (B7, B8). ---

CHOSEN = """
x, w, a, R, B, q = (unknown(n) for n in ("x", "w", "a", "R", "B", "q"))
W = field("W", "1", of=[q], order=1)
behind = ending("it stays behind a mark", says(always=[x <= B]), some=[B])
held = ending("held", says(always=[x <= R]), some=[R])


@theorem
def a_drift_with_a_chosen_push():
    with given(w > 0):
        return same_for_all([(W, w)], of=[w], show=lambda: goes(
            [(x, W(x))], [x == a], [behind], assuming=[held],
            by=answers(behind, [held], some=[(B, R)])))
"""


def test_a_field_is_chosen_around_goes() -> None:
    words = said(written(CHOSEN))["a_drift_with_a_chosen_push"]
    assert words[2:4] == [
        "there is a field W of (q) through order 1, made of w alone besides (q), defined at every "
        "point, with which all that follows is so",
        "x changes at the rate W(x)",
    ]


def test_an_assumption_names_no_chosen_field_alone() -> None:
    program = CHOSEN.replace("assuming=[held]", "assuming=[held, says(always=[W(0) - 2 >= 0])]")
    assert refused(program) == (
        "'- 2 + W(0) >= 0' is taken for true at every moment, at first, or at an event, and names "
        "a field that `same_for_all` chooses and nothing that moves: claim it with "
        "`claimed_everywhere`, where it is shown"
    )
    data = written(CHOSEN)
    statement = statement_of(data, "a_drift_with_a_chosen_push")
    inner = statement["inner"]
    at_zero = jet_at(statement, "W", [])
    [assumption] = inner["assuming"]
    assumption["says"][0]["always"].append([">=", [["-2", []], term("1", (at_zero, 1))]])
    assert why(data) == (
        "a_drift_with_a_chosen_push: what is taken for true at every moment, at first, or at an "
        "event names a field that is chosen and nothing that moves: say it at every point, where "
        "it is claimed and shown"
    )


# A field chosen around a split: each side is a `goes` of its own, in the block that is opened
# around the word. The prover writes this; it cannot write a side that takes the witness premise,
# which is made afresh inside `show`.
SPLIT_AROUND_A_CHOSEN_FIELD = """
x, w, a, R, B, q, y = (unknown(n) for n in ("x", "w", "a", "R", "B", "q", "y"))
W = field("W", "1", of=[q], order=1)
F = field("F", "1", of=[q], order=1)
SMALL = everywhere([F(y)**2 <= 1], at=[y], example=[(F, 0)])
behind = ending("it stays behind a mark", says(always=[x <= B]), some=[B])
held = ending("held", says(always=[x <= R]), some=[R])


@theorem
def yes_side():
    with given(w > 0, a > 0), SMALL:
        return goes([(x, W(x) + F(x))], [x == a], [behind], assuming=[held],
                    by=answers(behind, [held], some=[(B, R)]))


@theorem
def no_side():
    with given(w > 0, a <= 0), SMALL:
        return goes([(x, W(x) + F(x))], [x == a], [behind], assuming=[held],
                    by=answers(behind, [held], some=[(B, R)]))


@theorem
def chosen_and_around():
    with given(w > 0), SMALL:
        return same_for_all([(W, w)], of=[w], show=lambda: goes(
            [(x, W(x) + F(x))], [x == a], [behind], assuming=[held],
            by=either_fixed(a > 0, yes_side, no_side)))
"""


def test_a_split_around_a_chosen_field_takes_sides_in_the_block_around() -> None:
    words = said(written(SPLIT_AROUND_A_CHOSEN_FIELD))["chosen_and_around"]
    assert words[2:6] == [
        "there is a field W of (q) through order 1, made of w alone besides (q), defined at every "
        "point, with which all that follows is so",
        "field F of (q) through order 1, defined at every point",
        "at every point y: -F(y)**2 + 1 >= 0",
        "x changes at the rate W(x) + F(x)",
    ]


def _with_the_witness_premise(data: dict[str, Any], side: str, scale: str) -> None:
    """A side takes, by hand, the premise W(p) - scale w == 0 at a point p of its own, and its
    example of W is scale w, which meets it."""
    around = statement_of(data, "chosen_and_around")
    statement = statement_of(data, side)
    atoms = statement["atoms"]
    # The side names its atoms in the order of the word around it, which then has the point of
    # the witness premise and the field there: the copies keep their places.
    assert around["atoms"][: len(atoms)] == atoms
    atoms += copy.deepcopy(around["atoms"][len(atoms) :])
    point, w = atom(statement, "q #2"), atom(statement, "w")
    claim = [
        "==",
        [term(f"-{scale}", (w, 1)), term("1", (jet_at(statement, "W", alone(point)), 1))],
    ]
    statement["everywhere"].append({"at": [point], "where": [], "claims": [claim]})
    statement["examples"] = [
        [name, alone(w, scale) if name == "W" else of] for name, of in statement["examples"]
    ]
    statement["examples_shown"].append([[["sum", "==", [], []]]])
    # It has a value at every point with no step, as a polynomial in unknowns and a jet (ADR 123).
    statement["everywhere_defined"].append([])


@pytest.mark.parametrize(
    ("scale", "problems"), [("1", []), ("2", [f"chosen_and_around: {NOT_HERE}"])]
)
def test_a_side_that_takes_the_witness_premise_takes_it_word_for_word(
    scale: str, problems: list[str]
) -> None:
    """Written by hand: a side with the witness premise is a `goes` for the one field W = w, which
    is taken; with another witness, W = 2 w, it would say nothing of W = w, and is refused."""
    data = written(SPLIT_AROUND_A_CHOSEN_FIELD)
    for side in ("yes_side", "no_side"):
        _with_the_witness_premise(data, side, scale)
    assert certificates.check(data).problems == problems


AROUND = """
x, x0, k, eps, C, y, v, v0 = (unknown(n) for n in ("x", "x0", "k", "eps", "C", "y", "v", "v0"))
F = field("F", "1", of=[y], order=1)
SMALL = everywhere([F(y)**2 <= eps**2], at=[y], example=[(F, 0)])
rates = [(x, -k * x + F(x))]
inside = ending("it stays in the band", says(always=[4 * eps**2 - C * x**2 > 0]))
far = ending("it starts far out", says(always=[C * x0**2 - 4 * eps**2 >= 0]))


@theorem
def decays():
    with given(k > 0, eps > 0, C - k**2 == 0), SMALL:
        return lasts(rates, [4 * eps**2 - C * x**2 > 0])


@theorem
def far_out():
    with given(k > 0, eps > 0, C - k**2 == 0), SMALL:
        return lasts(rates, [], never_falls=[C * x0**2 - 4 * eps**2 >= 0],
                     example=[x == 0, x0 == 4, k == 1, eps == 1, C == 1])


@theorem
def from_inside():
    with given(k > 0, eps > 0, C - k**2 == 0, 4 * eps**2 - C * x0**2 > 0), SMALL:
        return goes(rates, [x == x0], [inside], by=answers(inside, [decays]))


@theorem
def from_far():
    with given(k > 0, eps > 0, C - k**2 == 0, C * x0**2 - 4 * eps**2 >= 0,
               example=[k == 1, eps == 1, C == 1, x0 == 4]), SMALL:
        return goes(rates, [x == x0], [far], by=answers(far, [far_out]))


# The sides carry the formula given, C - k^2 == 0, and the premise: both are here.
@theorem
def one_band_from_every_start():
    with given(k > 0, eps > 0, C > 0), SMALL:
        return same_for_all([(C, k**2)], of=[k], show=lambda: goes(
            rates, [x == x0], [inside, far],
            by=either_fixed(4 * eps**2 - C * x0**2 > 0, from_inside, from_far)))


energy = ending("its energy stays under", says(
    always=[C * (k * x0**2 + v0**2 + eps**2) - k * x**2 - v**2 >= 0]))


# A damped oscillator under any push of size eps, for each motion that stays where x >= -1:
# its energy stays under one constant, made of k alone, times its start and the push.
@theorem
def one_constant_for_every_push():
    with given(k > 0, eps > 0, C > 0), SMALL:
        with stated("one constant, made of k alone, for every push of size eps"):
            return same_for_all([C], of=[k], show=lambda: goes(
                [(x, v), (v, -k * x - v + F(x))], [x == x0, v == v0], [energy],
                assuming=[says(always=[x + 1 >= 0])]))
"""


def test_numbers_alone_around_goes_with_a_premise() -> None:
    words = said(written(AROUND))
    assert words["one_band_from_every_start"][:5] == [
        "k never changes",
        "given: k > 0",
        "there is a number C, made of k alone, with which C > 0, and all that follows is so",
        "field F of (y) through order 1, defined at every point",
        "at every point y: eps**2 - F(y)**2 >= 0",
    ]
    assert words["one_constant_for_every_push"][2:5] == words["one_band_from_every_start"][2:5]
    assert words["one_constant_for_every_push"][-3:] == [
        "each such motion goes one of these ways, which is then true of it:",
        "the way 'its energy stays under' says that all of this is so",
        "from the start on: -x**2 * k - v**2 + k * x0**2 * C + eps**2 * C + C * v0**2 >= 0",
    ]


# --- What reads a `goes` with premises (B9, B10). ---


def test_a_tangent_with_a_field_in_the_rates_is_refused() -> None:
    program = (
        ASSUMED
        + """

dx = unknown("dx")


@theorem
def with_a_tangent():
    with SMALL:
        return goes(tangent([(x, w + F(x))], along=[(x, dx)], direction=[1]), [x == a], [behind],
                    assuming=[held], by=answers(behind, [held], some=[(B, R)]))
"""
    )
    assert refused(program) == (
        "a derivative in the start needs rates made of sums, products, roots, one over, waves, e, "
        "logs, atan, erf, Gamma of what never changes, and whole numbers"
    )


TANGENT = """
x, v, dx, dv, a, q, y = (unknown(n) for n in ("x", "v", "dx", "dv", "a", "q", "y"))
k = unknown("k", above=0)
G = field("G", "1", of=[q], order=1)
spring = tangent([(x, v), (v, -k * x)], along=[(x, dx), (v, dv)], direction=[1, 0])
size = ending("its derivative keeps its size", says(always=[k * dx**2 + dv**2 - k <= 0]))


@theorem
def kept():
    return lasts(
        spring, always=[], never_falls=[k * dx**2 + dv**2 - k >= 0, k - k * dx**2 - dv**2 >= 0]
    )


@theorem
def with_a_premise():
    with everywhere([G(y)**2 <= 1], at=[y], example=[(G, 0)]):
        return goes(spring, [x == a, v == 0], [size], by=answers(size, [kept]))
"""


def test_a_tangent_with_a_premise_and_no_field_in_the_rates() -> None:
    data = written(TANGENT)
    assert said(data)["with_a_premise"][1] == "at every point y: -G(y)**2 + 1 >= 0"
    # A field in the rates, put there by hand, is refused by the checker too.
    statement = statement_of(data, "with_a_premise")
    x = atom(statement, "x")
    at_x = jet_at(statement, "G", alone(x))
    [rate] = [one for one in statement["rates"] if one[0] == x]
    rate[1] = [*rate[1], term("1", (at_x, 1))]
    assert "a derivative in the start" in why(data)


def test_nothing_but_a_split_reads_a_goes_with_premises(pushed: dict[str, Any]) -> None:
    goes = number_of(pushed, "from_inside")
    forged = copy.deepcopy(pushed)
    [link] = statement_of(forged, "a_link")["links"]
    link["statement"] = goes
    assert why(forged) == "a_link: it is not about a motion"
    forged = copy.deepcopy(pushed)
    method = statement_of(forged, "a_method_that_goes_by_another")["method"]
    method["tree"]["statement"] = goes
    assert why(forged) == "a_method_that_goes_by_another: only a method can go on for another"


@pytest.mark.parametrize(
    ("call", "message"),
    [
        (
            "joined([from_inside], rates, start=[x == x0], always=[4 * eps**2 - x**2 > 0])",
            "theorem 'from_inside' does not fit here: theorem 'from_inside' says how each motion "
            "goes for the rest of its life, and only another `goes` builds on that, with `either` "
            "or `either_fixed`",
        ),
        (
            "tells(rates, [x == a], [inside], goes_by(from_inside))",
            "theorem 'from_inside' does not say that a method tells anything",
        ),
    ],
)
def test_the_prover_lets_nothing_but_a_split_read_a_goes(call: str, message: str) -> None:
    program = (
        PUSHED
        + f"""

@theorem
def reads_it():
    with given(eps > 0, 4 * eps**2 - x0**2 > 0, 4 * eps**2 - a**2 > 0), SMALL:
        return {call}
"""
    )
    assert refused(program) == message


def test_the_prover_lets_comes_back_build_on_no_goes() -> None:
    """`comes_back` takes a `joined` with `once` or a `reaches`, and no premise or field."""
    program = (
        ASSUMED
        + """

@theorem
def round_and_round():
    with SMALL:
        return comes_back(it_drifts, drift, clock=t)
"""
    )
    assert refused(program) == (
        "x changes at 'w + F(x)', which is no polynomial. That one start has one motion is only "
        "known here for rates that are sums and products of unknowns and exact numbers"
    )

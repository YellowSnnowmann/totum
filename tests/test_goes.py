"""What each motion from a start does for the rest of its life, as one of some ways: `goes`."""

import copy
import json
import re
from pathlib import Path
from textwrap import dedent
from typing import Any

import pytest

from totum import certificates
from totum.checking.checker import Result, check
from totum.prover.witness.book import Book

# A body slides at a speed w that never changes. It goes past every mark, or it stays behind one.
SLIDE = """
x, w, a = unknown("x"), unknown("w"), unknown("a")
N, R = unknown("N"), unknown("R")
slide = [(x, w)]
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


@theorem
def when_it_leaves():
    with given(w > 0):
        both = [it_gets_past, and_stays_past]
        return goes(slide, [x == a], [gets_away, stays], by=answers(gets_away, both))


@theorem
def when_it_stays():
    with given(w <= 0):
        return goes(slide, [x == a], [stays], by=answers(stays, [it_stays_behind], some=[(R, a)]))
"""
SPLIT = (
    "goes(slide, [x == a], [gets_away, stays], "
    "by=either_fixed(w > 0, when_it_leaves, when_it_stays))"
)

# Whatever it does, it stays behind some mark at every moment, or it gets past each at some moment.
BOUNDED = """
x, w, a = unknown("x"), unknown("w"), unknown("a")
N, R, B = unknown("N"), unknown("R"), unknown("B")
slide = [(x, w)]
behind = ending("it stays behind a mark", says(always=[x <= B]), some=[B])
beyond = ending("it gets past each mark", says(once=[x > N], for_each=[N]))
held = ending("held", says(always=[x <= R]), some=[R])
passes = says(once=[x > R], for_each=[R])


@theorem
def when_held():
    so = answers(behind, [held], some=[(B, R)])
    return goes(slide, [x == a], [behind], assuming=[held], by=so)


@theorem
def when_not():
    so = answers(beyond, [passes.where([(R, N)])])
    return goes(slide, [x == a], [beyond], assuming=[passes], by=so)
"""
EITHER = (
    "goes(slide, [x == a], [behind, beyond], by=either(x <= R, when_held, when_not, bounded=R))"
)

# The first form: a claim is true at every moment, or it is not at some moment.
ALWAYS = """
x, w, c = unknown("x"), unknown("w"), unknown("c")
slide = [(x, w)]
behind = ending("it stays behind c", says(always=[x <= c]))
past = ending("it gets past c", says(once=[x > c]))
stays_so = says(always=[x <= c])
gets_so = says(once=[x > c])


@theorem
def when_behind():
    return goes(slide, [x == 0], [behind], assuming=[stays_so], by=answers(behind, [stays_so]))


@theorem
def when_past():
    return goes(slide, [x == 0], [past], assuming=[gets_so], by=answers(past, [gets_so]))


@theorem
def it():
    return goes(slide, [x == 0], [behind, past], by=either(x <= c, when_behind, when_past))
"""

# The third form, with a clock: past each mark for good, or below one again and again.
FOR_GOOD = """
x, w, t = unknown("x"), unknown("w"), unknown("t")
N, K, M, S, T = unknown("N"), unknown("K"), unknown("M"), unknown("S"), unknown("T")
drift = [(x, w), (t, 1)]
for_good = ending("it is past each mark for good", says(once=[x > K], always=[x > K], for_each=[K]))
back = ending("it comes back below a mark", says(once=[x <= M, t > S], for_each=[S]), some=[M])
leaves = says(once=[x > N], always=[x > N], for_each=[N])
returns = ending("returns", says(once=[x <= N, t > T], for_each=[T]), some=[N])


@theorem
def when_it_leaves():
    so = answers(for_good, [leaves.where([(N, K)])])
    return goes(drift, [x == 0, t == 0], [for_good], assuming=[leaves], by=so)


@theorem
def when_it_returns():
    return goes(
        drift,
        [x == 0, t == 0],
        [back],
        assuming=[returns],
        by=answers(back, [returns.where([(T, S)])], some=[(M, N)]),
    )


@theorem
def it():
    return goes(
        drift,
        [x == 0, t == 0],
        [for_good, back],
        by=either(x > N, when_it_leaves, when_it_returns, for_good=N, clock=t, after=T),
    )
"""

# An assumption that waits, with a number of the way put in for its own.
ONCE = """
x, w, a = unknown("x"), unknown("w"), unknown("a")
N, M = unknown("N"), unknown("M")
slide = [(x, w)]
far = says(once=[x > M], always=[x > M], for_each=[M])
twice = ending(
    "twice it is past each mark", says(once=[2 * x > N], always=[2 * x > N], for_each=[N])
)
"""
TWICE = (
    "goes(slide, [x == a], [twice], assuming=[far], by=answers(twice, [far.where([(M, N / 2)])]))"
)

# A clock, for an assumed moment that comes before one that the joined has reached.
CLOCK = """
t = unknown("t")
tick = [(t, 1)]
soon = says(once=[t <= 1])
early = ending("it is early", says(once=[t <= 1]))
late = ending("it is late", says(once=[t >= 5]))


@theorem
def it_gets_late():
    return happens(t >= 5, tick, counts_down=5 - t, by=1)


@theorem
def and_stays_late():
    return lasts(tick, always=[], never_falls=[t >= 5])


@theorem
def early_way():
    return goes(tick, [t == 0], [early], assuming=[soon], by=answers(early, [soon]))


@theorem
def late_way():
    so = answers(late, [it_gets_late, and_stays_late])
    return goes(tick, [t == 0], [late], assuming=[soon], by=so)
"""


# A split by a claim with a root, which has a value at every moment as `throughout` says.
ROOT = """
x, w = unknown("x"), unknown("w")
creep = [(x, w)]
stays = ending("it stays at or past 1", says(always=[x >= 1]))


@theorem
def when_real():
    with given(x >= 1):
        return goes(
            creep,
            [x == 1],
            [stays],
            assuming=[says(always=[sqrt(x - 1) >= 0])],
            throughout=[x >= 1],
            by=answers(stays, []),
        )


@theorem
def when_not():
    with given(x >= 1):
        return goes(
            creep,
            [x == 1],
            [stays],
            assuming=[says(once=[sqrt(x - 1) < 0])],
            throughout=[x >= 1],
            by=answers(stays, []),
        )


@theorem
def it():
    with given(x >= 1):
        return goes(
            creep,
            [x == 1],
            [stays],
            throughout=[x >= 1],
            by=either(sqrt(x - 1) >= 0, when_real, when_not),
        )
"""


def ran(head: str, claim: str = "", given: str = "") -> Result:
    program = dedent(head)
    if claim:
        body = f"return {claim}"
        if given:
            body = f"with given({given}):\n        return {claim}"
        program += f"\n\n@theorem\ndef it():\n    {body}\n"
    return check(program, "goes.totum.py")


def problem(head: str, claim: str = "", given: str = "") -> str:
    found = ran(head, claim, given).problems
    assert found, "it was accepted"
    return found[0].message


def written(result: Result) -> dict[str, Any]:
    assert result.ok, result.problems
    book = Book()
    assert all([book.add(one) for one in result.theorems])
    data: dict[str, Any] = json.loads(json.dumps(book.data()))
    assert certificates.check(data).problems == []
    return data


def said(data: dict[str, Any], name: str = "it") -> list[str]:
    checked = certificates.check(data)
    assert not checked.problems, checked.problems
    [shown] = [shown for one, shown in checked.theorems if one == name]
    [lines] = shown
    return lines


def why(data: dict[str, Any]) -> str:
    problems = certificates.check(data).problems
    assert problems, "it was accepted"
    return problems[0].split(": ", 1)[1]


def statement(data: dict[str, Any], name: str = "it") -> dict[str, Any]:
    [number] = next(one["shows"] for one in data["theorems"] if one["name"] == name)
    found: dict[str, Any] = data["statements"][number]
    return found


def atom(told: dict[str, Any], name: str) -> int:
    [found] = [n for n, one in enumerate(told["atoms"]) if one.get("name") == name]
    return found


def plain(number: int) -> list[Any]:
    return [["1", [[number, 1]]]]


@pytest.fixture(scope="module")
def split() -> dict[str, Any]:
    return written(ran(SLIDE, SPLIT))


@pytest.fixture(scope="module")
def bounded() -> dict[str, Any]:
    return written(ran(BOUNDED, EITHER))


@pytest.fixture(scope="module")
def always() -> dict[str, Any]:
    return written(ran(ALWAYS))


@pytest.fixture(scope="module")
def for_good() -> dict[str, Any]:
    return written(ran(FOR_GOOD))


@pytest.fixture(scope="module")
def once() -> dict[str, Any]:
    return written(ran(ONCE, TWICE))


@pytest.fixture(scope="module")
def clock() -> dict[str, Any]:
    return written(ran(CLOCK))


# --- What it shows. ---


def test_a_motion_goes_one_of_its_ways_by_a_split_of_the_fixed_numbers(
    split: dict[str, Any],
) -> None:
    assert said(split) == [
        "x changes at the rate w",
        "w, a never change",
        "at first: x - a == 0",
        "for each motion from such a start, it goes one of these ways, which is then true of it:",
        "the way 'it goes past every mark' says that all of this is so",
        "for each number N there is a moment, at the start or later, unless the motion ends "
        "first: x - N > 0",
        "from that moment on, for that N: x - N > 0",
        "the way 'it stays behind a mark' says that there is a number R with which all of this "
        "is so",
        "from the start on: -x + R >= 0",
    ]
    assert said(split, "when_it_stays")[2] == "given: -w >= 0"


def test_what_is_assumed_of_each_motion_is_said_before_its_ways(bounded: dict[str, Any]) -> None:
    assert said(bounded, "when_held")[3:] == [
        "for each motion from such a start that goes as follows:",
        "assumed: there is a number R with which all of this is so",
        "from the start on: -x + R >= 0",
        "each such motion goes one of these ways, which is then true of it:",
        "the way 'it stays behind a mark' says that there is a number B with which all of this "
        "is so",
        "from the start on: -x + B >= 0",
    ]
    assert said(bounded, "when_not")[4:6] == [
        "assumed: all of this is so",
        "for each number R there is a moment, at the start or later, unless the motion ends "
        "first: x - R > 0",
    ]
    # Split by the whole life of a claim, each motion is on a side: nothing is assumed of it.
    assert said(bounded)[3] == (
        "for each motion from such a start, it goes one of these ways, which is then true of it:"
    )


def test_each_form_of_a_split_by_the_whole_life_of_a_claim_is_checked(
    always: dict[str, Any], for_good: dict[str, Any]
) -> None:
    assert said(always)[-2:] == [
        "the way 'it gets past c' says that all of this is so",
        "at the start or later, unless the motion ends first: x - c > 0",
    ]
    assert said(for_good)[-2:] == [
        "the way 'it comes back below a mark' says that there is a number M with which all of "
        "this is so",
        "for each number S there is a moment, at the start or later, unless the motion ends "
        "first: -x + M >= 0 and t - S > 0",
    ]


def test_an_assumed_moment_is_waited_for_with_a_number_of_the_way(once: dict[str, Any]) -> None:
    assert said(once)[-3:] == [
        "the way 'twice it is past each mark' says that all of this is so",
        "for each number N there is a moment, at the start or later, unless the motion ends "
        "first: 2 * x - N > 0",
        "from that moment on, for that N: 2 * x - N > 0",
    ]
    [link] = statement(once)["by"]["says"][0]["links"]
    assert link["assumed"] == [0, 0] and len(link["each"]) == 1


def test_an_assumed_moment_says_that_a_motion_that_ends_first_meets_it(
    once: dict[str, Any],
) -> None:
    """A motion that ends, as at a collision, meets an assumed `once`: the words say so, plainly."""
    lines = said(once)
    assert lines[4:7] == [
        "assumed: all of this is so",
        "for each number M there is a moment, at the start or later, unless the motion ends "
        "first: x - M > 0",
        "from that moment on, for that M: x - M > 0",
    ]
    # And what a way says of a later moment is so unless the motion ends first, as for `happens`.
    assert lines[-2].startswith(
        "for each number N there is a moment, at the start or later, unless"
    )


def test_exact_speaks_only_of_fractions() -> None:
    claim = SPLIT.replace("by=", "exact=True, by=")
    lines = said(written(ran(SLIDE, claim)))
    assert lines[1] == "w, a are exact numbers, fractions such as 3/7, and never change"
    # A side for fractions alone does not show it for every number.
    more = SLIDE.replace("[stays], by=", "[stays], exact=True, by=")
    assert "speaks only of fractions" in problem(more, SPLIT)


def test_what_is_true_at_every_moment_is_said_and_cuts_the_motion() -> None:
    more = SLIDE.replace("[x == a], [stays]", "[x == a], [stays], throughout=[x <= a]").replace(
        "[it_stays_behind], some=[(R, a)]", "[], some=[(R, a)]"
    )
    lines = said(written(ran(more)), "when_it_stays")
    assert "at every moment: -x + a >= 0" in lines


def test_a_way_may_be_stated_and_shown_later() -> None:
    claim = """stated("each motion goes one of these ways"):
        return goes(slide, [x == a], [gets_away, stays])"""
    program = dedent(SLIDE) + f"\n\n@theorem\ndef it():\n    with {claim}\n"
    result = check(program, "goes.totum.py")
    assert result.ok, result.problems
    book = Book()
    assert all([book.add(one) for one in result.theorems])
    data = json.loads(json.dumps(book.data()))
    checked = certificates.check(data)
    assert checked.problems == []
    [(name, _, opened)] = checked.resting
    assert name == "it" and opened[0][1] == "each motion goes one of these ways"


def test_refuses_a_goes_that_is_neither_open_nor_shown_by_name() -> None:
    claim = """stated("each motion goes one of these ways"):
        return goes(slide, [x == a], [gets_away, stays])"""
    program = dedent(SLIDE) + f"\n\n@theorem\ndef it():\n    with {claim}\n"
    result = check(program, "goes.totum.py")
    book = Book()
    assert all([book.add(one) for one in result.theorems])
    data = json.loads(json.dumps(book.data()))
    del statement(data)["open"]
    assert why(data) == "nothing shows how it goes"


def test_two_proofs_of_one_way_print_the_same(always: dict[str, Any]) -> None:
    twice = ALWAYS.replace(
        "by=answers(behind, [stays_so])", "by=answers(behind, [stays_so, stays_so])"
    )
    assert said(written(ran(twice)), "when_behind") == said(always, "when_behind")


def test_a_side_may_assume_in_another_order_and_the_words_keep_their_own() -> None:
    more = (
        BOUNDED.replace("assuming=[held]", "assuming=[held, ahead]")
        .replace("assuming=[passes]", "assuming=[ahead, passes]")
        .replace(
            "passes = says(once=[x > R], for_each=[R])",
            "passes = says(once=[x > R], for_each=[R])\nahead = says(always=[w >= 0])",
        )
    )
    claim = EITHER.replace("by=", "assuming=[ahead], by=")
    lines = said(written(ran(more, claim)))
    assert lines[3:6] == [
        "for each motion from such a start that goes as follows:",
        "assumed: all of this is so",
        "from the start on: w >= 0",
    ]


# --- What is refused before anything is written. ---


@pytest.mark.parametrize(
    ("claim", "given", "said"),
    [
        ("joined([when_it_leaves], slide, always=[x > a])", "w > 0", "only another `goes` builds"),
        ("show(x > a, using=[when_it_leaves], rates=slide)", "w > 0", "only another `goes` builds"),
        ("show(w > -1, using=[when_it_leaves])", "w > 0", "is about a motion"),
        (
            "tells(slide, [x == a], [gets_away, stays], goes_by(when_it_leaves))",
            "w > 0",
            "does not say that a method tells anything",
        ),
        ("handed_over(when_it_leaves, when_it_stays)", "", "takes `reaches` or `emerges`"),
    ],
)
def test_nothing_but_goes_builds_on_a_goes(claim: str, given: str, said: str) -> None:
    assert said in problem(SLIDE, claim, given)


def test_an_assumption_and_a_way_have_no_number_in_common() -> None:
    claim = (
        "goes(slide, [x == a], [stays], assuming=[ending('held', says(always=[x <= R]), "
        "some=[R])], by=answers(stays, [], some=[(R, a)]))"
    )
    assert "is a number of a way and of an assumption" in problem(SLIDE, claim)


@pytest.mark.parametrize("bound", ["above=0", "below=5", "between=(0, 5)"])
def test_a_number_of_a_way_or_a_split_has_no_bound(bound: str) -> None:
    """Such a number is any number; one with a bound would say less than the words."""
    head = BOUNDED.replace('unknown("B")', f'unknown("B", {bound})')
    assert "any number" in problem(head, EITHER)
    split = BOUNDED.replace(
        'N, R, B = unknown("N"), unknown("R"), unknown("B")',
        f'N, R, B, Q = unknown("N"), unknown("R"), unknown("B"), unknown("Q", {bound})',
    )
    claim = EITHER.replace("x <= R, when_held", "x <= Q, when_held").replace(
        "bounded=R", "bounded=Q"
    )
    assert "any number" in problem(split, claim)


def test_an_assumption_is_put_in_for_with_what_never_changes() -> None:
    claim = TWICE.replace("(M, N / 2)", "(M, x + 1)")
    assert "which may change" in problem(ONCE, claim)


def test_a_clock_changes_at_the_rate_one() -> None:
    wrong = FOR_GOOD.replace("clock=t", "clock=x")
    assert "is no clock" in problem(wrong)


def test_a_side_is_about_the_same_motion_and_assumes_what_the_split_makes() -> None:
    other = SPLIT.replace("[x == a]", "[x == 2 * a]")
    assert "is about another motion" in problem(SLIDE, other)
    swapped = EITHER.replace("when_held, when_not", "when_not, when_held")
    assert "assumes something else than this side" in problem(BOUNDED, swapped)
    few = EITHER.replace("[behind, beyond]", "[behind]")
    assert "which is not among `ways` here" in problem(BOUNDED, few)


# --- What the checker refuses of a written proof. ---


def test_a_split_is_by_a_claim_that_has_a_value_at_every_moment() -> None:
    """Where the root has no value, neither side would be so: so `value` has to show that it has."""
    data = written(ran(ROOT))
    told = statement(data)
    assert told["by"]["value"]
    told["by"]["value"] = []
    assert why(data) == "the claim may have no value at some moment"


def test_an_assumed_moment_is_not_used_after_the_joined_has_waited(clock: dict[str, Any]) -> None:
    """An assumed moment may come before one that was reached: t <= 1, and then t >= 5."""
    data = copy.deepcopy(clock)
    early, late = statement(data, "early_way"), statement(data, "late_way")
    assert early["atoms"] == late["atoms"]
    [mine], [theirs] = early["by"]["says"], late["by"]["says"]
    early["ways"][0]["says"][0]["goal"] += late["ways"][0]["says"][0]["goal"]
    mine["links"] = [*theirs["links"], *mine["links"]]
    mine["proofs"] += theirs["proofs"]
    assert why(data) == "a proof assumes what it may not"


def test_a_number_of_a_way_is_chosen_from_what_never_changes(split: dict[str, Any]) -> None:
    data = copy.deepcopy(split)
    told = statement(data, "when_it_stays")
    told["by"]["some"][0][1] = plain(atom(told, "x"))
    assert why(data) == "a number of an ending is chosen from what is not known by then"


def test_an_assumption_is_put_in_for_only_with_what_never_changes(once: dict[str, Any]) -> None:
    data = copy.deepcopy(once)
    told = statement(data)
    [link] = told["by"]["says"][0]["links"]
    link["each"][0][1] = plain(atom(told, "x"))
    assert why(data) == "a number of an assumption is put in for what may change"
    link["each"] = []
    assert why(data) == "each number of an assumption needs a value"
    link["assumed"] = [1, 0]
    assert why(data) == "there is no such assumption"


def test_a_way_and_an_assumption_have_no_number_in_common(bounded: dict[str, Any]) -> None:
    data = copy.deepcopy(bounded)
    told = statement(data, "when_held")
    told["assuming"][0]["some"] = told["ways"][0]["some"]
    assert why(data) == "an assumption and a way speak of one number"


def test_only_the_joined_of_a_way_takes_an_assumption(split: dict[str, Any]) -> None:
    data = copy.deepcopy(split)
    told = statement(data, "when_it_leaves")
    links = told["by"]["says"][0]["links"]
    links.insert(0, {"assumed": [0, 0], "each": [], "value": []})
    assert why(data) == "only what says how a motion goes may assume how it goes"


def test_an_assumed_link_is_refused_in_a_joined_of_the_file() -> None:
    claim = "joined([it_gets_past, and_stays_past], slide, always=[x > N], once=[x > N])"
    data = written(ran(SLIDE, claim, "w > 0"))
    told = statement(data)
    assert told["rule"] == "joined"
    told["links"].insert(0, {"assumed": [0, 0], "each": [], "value": []})
    assert why(data) == "only what says how a motion goes may assume how it goes"


def test_a_goes_is_no_link_of_a_joined() -> None:
    claim = "joined([it_gets_past, and_stays_past], slide, always=[x > N], once=[x > N])"
    data = written(ran(SLIDE, claim, "w > 0"))
    told = statement(data)
    [goes] = next(one["shows"] for one in data["theorems"] if one["name"] == "when_it_leaves")
    told["links"][0]["statement"] = goes
    assert why(data) == "it is not about a motion"


def test_a_side_is_an_earlier_goes(split: dict[str, Any]) -> None:
    data = copy.deepcopy(split)
    told = statement(data)
    sides = told["by"]["sides"]
    happens = next(n for n, one in enumerate(data["statements"]) if one["rule"] == "happens")
    told["by"]["sides"] = [happens, sides[1]]
    assert why(data) == "only how a motion goes can be one side of a split"
    told["by"]["sides"] = [len(data["statements"]) - 1, sides[1]]
    assert why(data) == "no such statement yet"


def test_a_side_is_given_only_the_split_beside_what_is_given_here(split: dict[str, Any]) -> None:
    data = copy.deepcopy(split)
    told = statement(data)
    told["by"]["either_fixed"][1][0][0] = "2"  # 2 w > 0 is not w > 0, word for word.
    assert why(data) == "a side is given something else"


def test_a_side_has_the_same_start_and_the_same_claims_at_every_moment(
    split: dict[str, Any],
) -> None:
    data = copy.deepcopy(split)
    told = statement(data)
    told["start"][0][1][0][0] = "2"
    assert why(data) == "a side is about another motion"
    data = copy.deepcopy(split)
    told = statement(data)
    told["throughout"] = [[">=", plain(atom(told, "w"))]]
    assert why(data) == "a side is about another motion"


def test_a_side_goes_only_ways_that_are_here(bounded: dict[str, Any]) -> None:
    data = copy.deepcopy(bounded)
    told = statement(data)
    told["ways"] = told["ways"][:1]
    assert why(data) == "a side goes a way that is not one here"


def test_each_side_assumes_what_the_checker_makes_of_the_claim(bounded: dict[str, Any]) -> None:
    for change in (
        {"either": [">", statement(bounded)["by"]["either"][1]]},
        {"sides": list(reversed(statement(bounded)["by"]["sides"]))},
    ):
        data = copy.deepcopy(bounded)
        statement(data)["by"].update(change)
        assert why(data) == "a side assumes something else"


def test_a_number_of_a_split_is_one_that_is_not_spoken_of(bounded: dict[str, Any]) -> None:
    data = copy.deepcopy(bounded)
    told = statement(data)
    told["by"]["number"] = atom(told, "B")
    assert why(data) == "the number of a split is spoken of here"


def test_a_split_with_a_clock_needs_one_of_rate_one(for_good: dict[str, Any]) -> None:
    data = copy.deepcopy(for_good)
    told = statement(data)
    told["by"]["clock"] = atom(told, "x")
    assert why(data) == "a clock changes at the rate 1"


def test_a_part_that_says_only_always_does_not_wait_for_an_assumed_moment(
    always: dict[str, Any],
) -> None:
    data = copy.deepcopy(always)
    told = statement(data, "when_behind")
    part = told["assuming"][0]["says"][0]
    part["goal"], part["always"] = part["always"], []
    assert why(data) == "it has to say what it waits for, and to wait for what it says"


def test_a_split_on_fixed_numbers_is_about_them_alone(split: dict[str, Any]) -> None:
    data = copy.deepcopy(split)
    told = statement(data)
    told["by"]["either_fixed"][1] = plain(atom(told, "x"))
    assert why(data) == "a split on fixed numbers is about them alone"


def test_a_way_with_a_number_put_in_twice_or_a_field_more_is_refused(
    once: dict[str, Any],
) -> None:
    data = copy.deepcopy(once)
    [link] = statement(data)["by"]["says"][0]["links"]
    link["fits"] = []
    assert why(data) == "a link has a field that is not read"
    data = copy.deepcopy(once)
    statement(data)["by"]["splits"] = []
    assert why(data) == "an answer has a field that is not read"


# --- Each refusal of the checker, with its message, on a file that was tampered with. ---


def _new(told: dict[str, Any], one: dict[str, Any]) -> int:
    told["atoms"].append(one)
    return len(told["atoms"]) - 1


def _link(told: dict[str, Any]) -> dict[str, Any]:
    found: dict[str, Any] = told["by"]["says"][0]["links"][0]
    return found


def _x(told: dict[str, Any], name: str = "x") -> list[Any]:
    return plain(atom(told, name))


_TAMPERS: list[tuple[str, str, str, Any, str]] = [
    # How it is shown.
    ("split", "it", "by", lambda t: t.update(by=[]), "nothing shows how it goes"),
    (
        "split",
        "it",
        "by",
        lambda t: t.update(by={}),
        "it shows one way, or splits the motions in two",
    ),
    (
        "once",
        "it",
        "bound",
        lambda t: (
            t["atoms"][atom(t, "x")].update(above="0"),
            t["by"]["value"].append(["above", atom(t, "x")]),
        ),
        "a bound is used of what is not fixed",
    ),
    # A split of the fixed numbers.
    (
        "split",
        "it",
        "value",
        lambda t: t["by"].update(either_fixed=[">", plain(_new(t, {"inverse": _x(t, "w")}))]),
        "what a split asks may have no value",
    ),
    (
        "split",
        "it",
        "sides",
        lambda t: t["by"].update(sides=t["by"]["sides"][:1]),
        "a split has two sides",
    ),
    (
        "split",
        "it",
        "field",
        lambda t: t["by"].update(extra=1),
        "a split has a field that is not read",
    ),
    # A split by the whole life of a claim.
    (
        "bounded",
        "it",
        "value",
        lambda t: t["by"].update(value=[["moving"]]),
        "a proof is about nothing",
    ),
    (
        "bounded",
        "it",
        "form",
        lambda t: t["by"].update(form="sometimes"),
        "a split is of no known form",
    ),
    (
        "always",
        "it",
        "number",
        lambda t: t["by"].update(number=atom(t, "c")),
        "a split is of another form",
    ),
    (
        "bounded",
        "it",
        "free",
        lambda t: t["by"]["either"][1].append(["1", [[atom(t, "B"), 1]]]),
        "the claim of a split has a free unknown",
    ),
    (
        "bounded",
        "it",
        "fixed",
        lambda t: t["by"].update(number=atom(t, "w")),
        "the number of a split is spoken of here",
    ),
    # An assumed link.
    (
        "once",
        "it",
        "twice",
        lambda t: _link(t)["each"].append(_link(t)["each"][0]),
        "a number of an assumption is put in twice",
    ),
    (
        "once",
        "it",
        "inside",
        lambda t: t["assuming"][0]["says"][0].update(
            goal=[
                [
                    ">",
                    [
                        [
                            "1",
                            [
                                [
                                    _new(
                                        t,
                                        {
                                            "root": [
                                                ["1", [[atom(t, "M"), 2]]],
                                                ["1", [[atom(t, "x"), 2]]],
                                            ]
                                        },
                                    ),
                                    1,
                                ]
                            ],
                        ],
                        ["-1", [[atom(t, "M"), 1]]],
                    ],
                ]
            ]
        ),
        "a number of an assumption is inside a formula that it cannot be put in for",
    ),
    (
        "once",
        "it",
        "inverse",
        lambda t: _link(t)["each"][0].__setitem__(1, plain(_new(t, {"inverse": _x(t, "w")}))),
        "a number of an assumption may have no value",
    ),
    (
        "once",
        "it",
        "limit",
        lambda t: t["by"]["says"][0].update(limits=[[atom(t, "M"), _x(t)]]),
        "a limit is not any number",
    ),
    # What a "goes" says, as it is read.
    ("once", "it", "rates", lambda t: t.update(rates=[]), "nothing moves"),
    (
        "once",
        "it",
        "always",
        lambda t: t.update(always=[[">", _x(t)]]),
        "what a motion does is in its ways",
    ),
    (
        "once",
        "it",
        "rate",
        lambda t: t["rates"][0].__setitem__(1, _x(t, "N")),
        "a rate is not all of the start",
    ),
    (
        "once",
        "it",
        "given",
        lambda t: t.update(given=[[">", _x(t)]]),
        "what is given is not about the fixed numbers alone",
    ),
    (
        "once",
        "it",
        "start",
        lambda t: t["start"][0][1].append(["1", [[atom(t, "N"), 1]]]),
        "the start, or what holds at every moment, has a free unknown",
    ),
    (
        "bounded",
        "when_held",
        "assumed",
        lambda t: t.update(assuming=t["assuming"] * 2),
        "two assumptions speak of one number",
    ),
    (
        "split",
        "it",
        "some",
        lambda t: t["ways"][1].update(some=t["ways"][0]["says"][0]["each"]),
        "one unknown is both some number and any number",
    ),
    ("split", "it", "says", lambda t: t["ways"][1].update(says=[]), "an ending says nothing"),
    (
        "split",
        "it",
        "spoken",
        lambda t: t["ways"][1]["some"].append(_new(t, {"name": "Z"})),
        "an ending chooses a number that it does not speak of",
    ),
    (
        "split",
        "it",
        "free",
        lambda t: t["ways"][1]["says"][0]["always"][0][1].append(
            ["1", [[_new(t, {"name": "Z"}), 1]]]
        ),
        "an ending has a free unknown",
    ),
    (
        "split",
        "it",
        "bounded",
        lambda t: t["atoms"][atom(t, "R")].update(below="5"),
        "a number of an ending has a bound",
    ),
    ("once", "it", "list", lambda t: t.update(assuming={}), "the assumptions are not a list"),
    (
        "once",
        "it",
        "named",
        lambda t: t["assuming"][0].update(name="far"),
        "an assumption has a field that is not read",
    ),
    (
        "once",
        "it",
        "exact",
        lambda t: t.update(exact="yes"),
        "it is not said whether the fixed numbers are fractions",
    ),
]


@pytest.mark.parametrize(
    ("fixture", "name", "what", "change", "said"),
    _TAMPERS,
    ids=[f"{name}-{what}-{said[:24]}" for _, name, what, _, said in _TAMPERS],
)
def test_the_checker_refuses_each_tampered_part(
    fixture: str, name: str, what: str, change: Any, said: str, request: pytest.FixtureRequest
) -> None:
    data = copy.deepcopy(request.getfixturevalue(fixture))
    change(statement(data, name))
    assert why(data) == said


def test_a_side_that_speaks_only_of_fractions_is_refused_by_the_checker(
    split: dict[str, Any],
) -> None:
    data = copy.deepcopy(split)
    yes, _ = statement(data)["by"]["sides"]
    data["statements"][yes]["exact"] = True
    assert why(data) == "a side speaks only of fractions"


# The sides use the bound w > 0. It is taken for true here too, and said.
BOUND = """
x, w, a, N = unknown("x"), unknown("w", above=0), unknown("a"), unknown("N")
slide = [(x, w)]
away = ending("it goes past every mark", says(once=[x > N], always=[x > N], for_each=[N]))
still = ending("it stays", says(always=[x >= a]))


@theorem
def gets_past():
    return happens(x > N, slide, counts_down=N + 1 - x, by=w)


@theorem
def stays_past():
    return lasts(slide, always=[x > N])


@theorem
def leaves():
    with given(a > 0):
        return goes(slide, [x == a], [away], by=answers(away, [gets_past, stays_past]))


@theorem
def other():
    with given(a <= 0):
        return goes(slide, [x == a], [away], by=answers(away, [gets_past, stays_past]))


@theorem
def it():
    return goes(slide, [x == a], [away, still], by=either_fixed(a > 0, leaves, other))
"""


def test_a_bound_that_a_side_used_is_said_here_and_needed_here() -> None:
    data = written(ran(BOUND))
    assert said(data)[2] == "given: w > 0"
    told = statement(data)
    told["atoms"][atom(told, "w")] = {"name": "w"}
    assert why(data) == "a bound was used there, and is not one here"


def test_the_program_on_the_page_prints_what_the_page_shows() -> None:
    page = (Path(__file__).parents[1] / "docs/specs/goes.md").read_text(encoding="utf-8")
    [source] = re.findall(r"^```python totum\n(.*?)^```", page, re.M | re.S)
    [shown] = re.findall(
        r"^The checker prints, for the last theorem:\n\n```text\n(.*?)^```", page, re.M | re.S
    )
    data = written(check(source, "goes.totum.py"))
    assert "\n".join(said(data, "each_puck_goes_one_way")) + "\n" == shown

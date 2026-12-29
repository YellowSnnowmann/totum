"""One method that tells how a motion ends, for every exact start: `tells`."""

import copy
import json
from textwrap import dedent
from typing import Any

import pytest

from totum import certificates
from totum.checking.checker import Result, check
from totum.prover.witness.book import Book

# A body that slides at a steady speed. It goes past every mark, or it stays behind one.
HEAD = """
x, w, a = unknown("x"), unknown("w"), unknown("a")
N, R, n = unknown("N"), unknown("R"), unknown("n")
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


away = answers(gets_away, [it_gets_past, and_stays_past])
near = answers(stays, [it_stays_behind], some=[(R, a)])
BOTH = [gets_away, stays]
"""
PUCK = "tells(slide, start=[x == a], endings=BOTH, method=asks(w > 0, away, near))"
# The same question, asked after counting down from a number of the start.
COUNTS = """tells(
        slide,
        start=[x == a],
        endings=BOTH,
        begins=[(n, a**2)],
        keeps=[n >= 0],
        counts_down=n,
        by=1,
        method=asks(n >= 1, goes_on([(n, n - 1)]), asks(w > 0, away, near)),
    )"""


def ran(claim: str = PUCK, more: str = "", given: str = "") -> Result:
    body = f"return {claim}"
    if given:
        body = f"with given({given}):\n        return {claim}"
    program = f"{dedent(HEAD)}{dedent(more)}\n\n@theorem\ndef it():\n    {body}\n"
    return check(program, "method.totum.py")


def problem(claim: str, more: str = "", given: str = "") -> str:
    found = ran(claim, more, given).problems
    assert found, "it was accepted"
    return found[0].message


def written(result: Result) -> dict[str, Any]:
    assert result.ok, result.problems
    book = Book()
    assert all([book.add(one) for one in result.theorems])
    data: dict[str, Any] = json.loads(json.dumps(book.data()))
    assert certificates.check(data).problems == []
    return data


def words(result: Result) -> list[str]:
    [told] = certificates.check(written(result)).theorems[-1][1]
    return told


def why(data: dict[str, Any]) -> str:
    problems = certificates.check(data).problems
    assert problems, "it was accepted"
    return problems[0].removeprefix("it: ")


@pytest.fixture(scope="module")
def puck() -> dict[str, Any]:
    return written(ran())


@pytest.fixture(scope="module")
def counts() -> dict[str, Any]:
    return written(ran(COUNTS))


def test_refuses_a_tells_that_is_neither_open_nor_shown_by_name(puck: dict[str, Any]) -> None:
    data, told, _ = copied(puck)
    del told["method"]
    assert why(data) == "there is no method"


def copied(data: dict[str, Any]) -> tuple[dict[str, Any], dict[str, Any], dict[str, Any]]:
    """A copy of the file, with the statement that tells, and its method."""
    data = copy.deepcopy(data)
    told = data["statements"][-1]
    assert told["rule"] == "tells"
    return data, told, told["method"]


def atom(told: dict[str, Any], name: str) -> int:
    [found] = [n for n, one in enumerate(told["atoms"]) if one.get("name") == name]
    return found


def plain(number: int) -> list[Any]:
    return [["1", [[number, 1]]]]


# --- What it shows. ---


def test_a_method_tells_which_way_a_motion_goes() -> None:
    assert words(ran()) == [
        "x changes at the rate w",
        "w, a are exact numbers, fractions such as 3/7, and never change",
        "at first: x - a == 0",
        "there is one method of exact steps, the same for every such start, that always stops and "
        "gives one of these answers, which is then true of each motion from that start",
        "the answer 'it goes past every mark' says that all of this is so",
        "for each number N there is a moment, at the start or later, unless the motion ends "
        "first: x - N > 0",
        "from that moment on, for that N: x - N > 0",
        "the answer 'it stays behind a mark' says that there is a number R with which all of this "
        "is so",
        "from the start on: -x + R >= 0",
    ]


def test_the_words_say_that_each_number_has_a_moment_of_its_own() -> None:
    """One moment for every N would say more than was checked: that x is past all numbers then."""
    more = """
    M = unknown("M")
    goes = ending(
        "it goes past both",
        says(once=[x > N + M**2], always=[x > N + M**2], for_each=[N, M]),
    )
    low = ending("it stays low", says(always=[x <= a + N**2], for_each=[N]))


    @theorem
    def a_square_is_no_loss():
        return show(a <= a + N**2)
    """
    past = "it_gets_past.where([(N, N + M**2)]), and_stays_past.where([(N, N + M**2)])"
    claim = (
        f"tells(slide, [x == a], [goes, low], asks(w > 0, answers(goes, [{past}]), "
        "answers(low, [it_stays_behind.where([(R, a)]), a_square_is_no_loss])))"
    )
    assert words(ran(claim, more))[4:] == [
        "the answer 'it goes past both' says that all of this is so",
        "for all numbers M and N there is a moment, at the start or later, unless the motion ends "
        "first: x - N - M**2 > 0",
        "from that moment on, for those M and N: x - N - M**2 > 0",
        "the answer 'it stays low' says that all of this is so",
        "for each number N, from the start on: -x + a + N**2 >= 0",
    ]


def test_the_words_do_not_depend_on_the_method() -> None:
    assert words(ran(COUNTS)) == words(ran())


def test_a_method_may_go_on_as_long_as_something_counts_down() -> None:
    assert ran(COUNTS).ok


def test_what_is_given_says_for_which_starts_it_is() -> None:
    told = words(ran("tells(slide, [x == a], BOTH, away)", given="w > 0"))
    assert told[2] == "given: w > 0"


def test_an_ending_may_say_several_things() -> None:
    both = """
    stuck = ending(
        "it never leaves", says(always=[x <= R]), says(once=[x <= N + R], for_each=[N]), some=[R]
    )

    @theorem
    def a_small_one():
        with given(N >= 0):
            return show(a <= N + a)
    """
    method = "answers(stuck, [[it_stays_behind], [it_stays_behind]], some=[(R, a)])"
    found = problem(f"tells(slide, [x == a], [stuck], {method})", both, "w <= 0")
    assert "cannot show" in found  # It is not so for each N, as N may be below zero.
    more = both.replace("x <= N + R", "x <= N**2 + R")
    assert ran(f"tells(slide, [x == a], [stuck], {method})", more, "w <= 0").ok


def test_a_number_of_an_ending_may_be_made_with_a_division() -> None:
    method = "answers(stays, [it_stays_behind], some=[(R, a + 1 / w**2)])"
    assert written(ran(f"tells(slide, [x == a], [stays], {method})", given="w < 0"))


def test_what_helps_may_give_a_number_its_value() -> None:
    """The number is made where it has a value, and has to have one again where it is used."""
    more = """
    @theorem
    def it_is_above_two():
        with given(a**3 > 8):
            return show(a > 2)


    @theorem
    def near_a():
        with given(w <= 0, a**3 > 8):
            with given(a > 2):
                size = a + 1 / (a - 2)
            method = answers(stays, [it_stays_behind], some=[(R, size)], using=[USING])
            return tells(slide, [x == a], [stays], method)
    """
    assert ran("show(a**2 >= 0)", more.replace("USING", "it_is_above_two")).ok
    nothing = more.replace("USING", "").replace("w <= 0, a**3 > 8", "w <= 0")
    found = problem("show(a**2 >= 0)", nothing)
    assert "which may have no value there" in found
    assert "no formula by itself" in problem("show(a**2 >= 0)", more.replace("USING", "a"))


# --- What the prover refuses. ---


@pytest.mark.parametrize(
    ("claim", "said"),
    [
        (
            "tells(slide, [x == a], BOTH, asks(w > 0, near, away))",
            "for the answer 'it stays behind a mark': theorem 'it_stays_behind' does not fit here",
        ),
        (
            "tells(slide, [x == a], BOTH, asks(x > 0, away, near))",
            "it asks whether 'x > 0', but x moves, and the method has only its start",
        ),
        (
            "tells(slide, [x == a], BOTH, asks(N > 0, away, near))",
            "it asks whether 'N > 0', but N is no number that the method has",
        ),
        (
            "tells(slide, [x == a], BOTH, asks(sqrt(a**2 + 1) > 2, away, near))",
            "a method cannot work out 'sqrt(1 + a^2)' exactly",
        ),
        (
            "tells(slide, [x == a], [stays], asks(w > 0, away, near))",
            "the method answers ending('it goes past every mark'), which is not in `endings`",
        ),
        ("tells(slide, [], BOTH, away)", "say in `start` where x begins"),
        ("tells(slide, [x >= a], BOTH, away)", "does not say where one unknown begins"),
        ("tells(slide, [x == a, x == w], BOTH, away)", "does not say where one unknown begins"),
        ("tells(slide, [x == N], BOTH, away)", "does not say where one unknown begins"),
        ("tells([], [x == a], BOTH, away)", "nothing moves"),
        ("tells(slide, [x == a], [], away)", "`endings` takes what `ending` makes"),
        ("tells(slide, [x == a], [stays, 3], away)", "`endings` takes what `ending` makes"),
        ("tells(slide, [x == a], [stays, stays], away)", "two endings have the same name"),
        (
            "tells(slide, [x == a], BOTH, 3)",
            "a method is made of `asks`, `goes_on`, `goes_by`, and `answers`",
        ),
        (
            "tells(slide, [x == a], BOTH, asks(w > 0, goes_on([(n, n - 1)]), near))",
            "it is not a number that the method keeps in mind",
        ),
        (
            "tells(slide, [x == a], BOTH, asks(w > 0, goes_on([(n, n - 1)]), near), [(n, 0)])",
            "a method that goes on has to stop some day",
        ),
        (
            "tells(slide, [x == a], BOTH, away, [(x, 0)])",
            "x cannot be both: it has a rate, and the method keeps it in mind",
        ),
        (
            "tells(slide, [x == a], BOTH, away, [(N, 0)])",
            "N cannot be both: the method keeps it in mind, and it is any number in an ending",
        ),
        ("tells(slide, [x == a], BOTH, away, [(n, x)])", "x is no exact number of the start"),
        ("tells(slide, [x == a], BOTH, away, [(n, 1 / a)])", "division by a, which could be zero"),
        (
            "tells(slide, [x == a], BOTH, away, [(n, 0)], keeps=[n > 0])",
            "the method keeps it, so it has to be so at first",
        ),
        (
            "tells(slide, [x == a], BOTH, away, counts_down=3)",
            "`counts_down` and `by` go together",
        ),
        (
            "tells(slide, [x == a], BOTH, away, counts_down=x, by=1)",
            "`counts_down` has x in it, which the method has not",
        ),
        (
            "tells(slide, [x == a], BOTH, away, [(n, 0)], counts_down=n, by=n)",
            "`by` has n in it",
        ),
        (
            "tells(slide, [x == a], BOTH, away, counts_down=a, by=0)",
            "`by` has to be above zero",
        ),
        (
            "tells(slide, [x == a], BOTH, answers(stays, [it_stays_behind]))",
            "say in `some` which number each of these is: R",
        ),
        (
            "tells(slide, [x == a], BOTH, answers(stays, [it_stays_behind], some=[(R, N)]))",
            "N is no number that the method has",
        ),
        (
            "tells(slide, [x == a], BOTH, answers(stays, [it_stays_behind], some=[(R, x)]))",
            "x moves, and the method has only its start",
        ),
        (
            "tells(slide, [x == a], BOTH, answers(stays, [3], some=[(R, a)]))",
            "`because` takes theorems by name, without calling them, and not 3",
        ),
        (
            "tells(slide, [x == a], BOTH, asks(w > 0, answers(gets_away, [it_gets_past, "
            "and_stays_past, it_gets_past.where([(N, R)])]), near))",
            "a theorem in `because` is about R, of which neither the ending nor the method speaks. "
            "Say which number it is, as in theorem.where([(R, 0)]), or leave that theorem out",
        ),
        ("asks(3, away, near)", "a method asks for a comparison of unknowns"),
        (
            "asks(w > 0, away, 3)",
            "a method goes on with `asks`, `goes_on`, `goes_by`, or `answers`",
        ),
        ("answers(3)", "a method answers with an `ending`, and not with 3"),
        ("goes_on([])", "say what the step changes"),
        ("says()", "say what is then so"),
        ("says(always=[x > 0], for_each=[N])", "N is in `for_each`, and nothing that is said"),
        ("says(always=[x > 0], for_each=[3])", "`for_each` takes ordinary unknowns"),
        ("says(always=[x > N], for_each=[N, N])", "`for_each` has N twice"),
        ("ending('it ends')", "say what an ending means"),
        ("ending('it ends', 3)", "say what an ending means"),
        ("ending('it: ends', says(always=[x > 0]))", "an ending has a name of plain words"),
        ("ending('it  ends', says(always=[x > 0]))", "an ending has a name of plain words"),
        ("ending('', says(always=[x > 0]))", "an ending has a name of plain words"),
        ("ending('it ends', says(always=[x > 0]), some=[R])", "R is in `some`, and nothing"),
        (
            "ending('it ends', says(always=[x > N], for_each=[N]), some=[N])",
            "N cannot be both some number and any number",
        ),
    ],
)
def test_refuses_what_is_no_method(claim: str, said: str) -> None:
    assert said in problem(claim)


def test_refuses_a_number_of_an_ending_with_a_bound_of_its_own() -> None:
    more = 'M = unknown("M", above=0)\n'
    assert "M is above 0 by its own bound" in problem("says(always=[x > M], for_each=[M])", more)


def test_refuses_an_ending_that_speaks_of_a_number_that_is_not_said_to_be_free() -> None:
    claim = "tells(slide, [x == a], [ending('it ends', says(always=[x > N])), gets_away], away)"
    assert "speaks of N, so put it in `for_each` or in `some`" in problem(claim, given="w > 0")


def test_refuses_a_step_that_does_not_count_down() -> None:
    assert "what counts down has to fall by that much" in problem(
        COUNTS.replace("(n, n - 1)", "(n, n - 1 / 2)")
    )


def test_refuses_a_step_that_does_not_keep_what_it_has_to() -> None:
    assert "each step has to keep it" in problem(COUNTS.replace("n >= 1", "n >= 1 / 2"))


def test_refuses_a_count_that_may_be_below_zero() -> None:
    claim = COUNTS.replace("keeps=[n >= 0]", "keeps=[]").replace("n >= 1,", "n <= 1,")
    assert "what counts down is not below zero" in problem(claim)


def test_refuses_to_use_branch_specific_endings_as_common_claims() -> None:
    more = f"\n\n@theorem\ndef told():\n    return {PUCK}\n"
    assert "give `rates` to `show`" in problem("show(a > 0, using=[told])", more)
    joined = "joined([told], slide, start=[x == a], always=[x > a])"
    assert "no common claim that holds from the start" in problem(joined, more)


def test_an_answer_from_the_start_on_is_not_shown_by_what_comes_later() -> None:
    more = "\nfar = ending('it is past a', says(always=[x > a - 1]))\n"
    method = "answers(far, [it_gets_past.where([(N, a)]), and_stays_past.where([(N, a - 1)])])"
    found = problem(f"tells(slide, [x == a], [far], {method})", more, "w > 0")
    assert "shown only from a later moment on" in found


# --- What the second checker refuses. It trusts nothing of the prover, so each is written by hand.


def test_the_second_checker_refuses_the_other_answer(puck: dict[str, Any]) -> None:
    data, _, method = copied(puck)
    tree = method["tree"]
    tree["yes"], tree["no"] = tree["no"], tree["yes"]
    assert why(data) == "a proof assumes what it may not"


def test_the_second_checker_refuses_another_question(puck: dict[str, Any]) -> None:
    for kind in (">=", "==", "!="):
        data, _, method = copied(puck)
        method["tree"]["ask"][0] = kind
        assert why(data) == "a proof assumes what it may not"


def test_the_second_checker_refuses_a_question_about_what_moves(puck: dict[str, Any]) -> None:
    data, told, method = copied(puck)
    method["tree"]["ask"][1] = plain(atom(told, "x"))
    assert why(data).startswith("a method works only with sums, products, and divisions")


def test_the_second_checker_refuses_a_root_in_a_question(puck: dict[str, Any]) -> None:
    data, told, method = copied(puck)
    told["atoms"].append({"root": [["1", [[atom(told, "a"), 2]]]]})
    method["tree"]["ask"][1] = plain(len(told["atoms"]) - 1)
    assert why(data).startswith("a method works only with sums, products, and divisions")


def test_the_second_checker_refuses_a_division_by_what_may_be_zero(puck: dict[str, Any]) -> None:
    data, told, method = copied(puck)
    told["atoms"].append({"inverse": plain(atom(told, "a"))})
    method["tree"]["ask"][1] = plain(len(told["atoms"]) - 1)
    assert why(data) == "a method divides by zero"


def test_the_second_checker_takes_no_value_from_the_motion(puck: dict[str, Any]) -> None:
    data, told, method = copied(puck)
    inverse = len(told["atoms"])
    told["atoms"].append({"inverse": plain(atom(told, "a"))})
    told["rates"][0][1] = plain(inverse)
    method["tree"]["ask"][1], method["tree"]["value"] = plain(inverse), [["moving"]]
    assert why(data) == "a method divides by zero"


def test_the_second_checker_refuses_a_step_that_does_not_stop(counts: dict[str, Any]) -> None:
    number = [["1", []]]
    for least, said in (
        ([], "a proof shows something else"),
        ([["-1", []]], "a proof shows something else"),
        ([["2", []]], "a proof shows something else"),
    ):
        data, _, method = copied(counts)
        assert method["count"][1] == number
        method["count"][1] = least
        assert why(data) == said
    data, _, method = copied(counts)
    method["count"], method["sure"] = None, []
    assert why(data) == "nothing says that the method stops"


def test_the_second_checker_refuses_a_count_of_what_the_method_has_not(
    counts: dict[str, Any],
) -> None:
    data, told, method = copied(counts)
    method["count"][0] = plain(atom(told, "x"))
    assert why(data) == "a count is made of what the method has not"
    data, told, method = copied(counts)
    method["count"][1] = plain(atom(told, "n"))
    assert why(data) == "how much a count falls has to be fixed"


def test_the_second_checker_refuses_another_step(counts: dict[str, Any]) -> None:
    data, told, method = copied(counts)
    step = method["tree"]["yes"]
    n = atom(told, "n")
    step["go_on"] = [[n, [["-1", []], ["1", [[n, 1]]], ["1", [[atom(told, "a"), 2]]]]]]
    assert why(data) == "a step is another one"
    data, told, method = copied(counts)
    a = atom(told, "a")
    method["tree"]["yes"]["go_on"] = [[a, plain(a)]]
    assert why(data) == "a step changes what it may not"
    data, told, method = copied(counts)
    method["tree"]["yes"]["go_on"] *= 2
    assert why(data) == "a step changes a number twice"
    data, told, method = copied(counts)
    method["tree"]["yes"]["go_on"] = []
    assert why(data) == "a step changes what it may not"


def test_the_second_checker_asks_for_each_proof_that_something_is_kept(
    counts: dict[str, Any],
) -> None:
    data, _, method = copied(counts)
    method["first"] = []
    assert why(data) == "each claim that is kept needs a proof"
    data, _, method = copied(counts)
    method["tree"]["yes"]["keeps"] = []
    assert why(data) == "each claim that is kept needs a proof"
    data, told, method = copied(counts)
    method["keeps"][0][1] = plain(atom(told, "x"))
    assert why(data) == "a method keeps what it has not"


def test_the_second_checker_refuses_a_number_that_is_chosen_too_late(puck: dict[str, Any]) -> None:
    for name in ("N", "x"):
        data, told, method = copied(puck)
        number, chosen = atom(told, "R"), atom(told, name)
        less = [["1", [[min(number, chosen), 1]]], ["-1", [[max(number, chosen), 1]]]]
        method["tree"]["no"]["some"] = [[number, plain(chosen), less]]
        assert why(data) == "a number of an ending is chosen from what is not known by then"


def test_the_second_checker_refuses_another_number_in_the_proof(puck: dict[str, Any]) -> None:
    data, _, method = copied(puck)
    method["tree"]["no"]["some"][0][2] = [["1", []]]
    assert why(data) == "a number of an ending is another one in its proof"
    data, _, method = copied(puck)
    method["tree"]["no"]["some"] = []
    assert why(data) == "an ending needs a number that is not chosen"
    data, _, method = copied(puck)
    method["tree"]["no"]["some"] *= 2
    assert why(data) == "a number of an ending is chosen twice"


def test_the_second_checker_refuses_an_ending_that_is_not_there(puck: dict[str, Any]) -> None:
    for which in (2, -1, True, "0"):
        data, _, method = copied(puck)
        method["tree"]["yes"]["say"] = which
        assert why(data) == "there is no such ending"
    data, _, method = copied(puck)
    method["tree"]["yes"]["says"] = []
    assert why(data) == "each thing that an ending says needs a proof"


def test_the_second_checker_refuses_a_start_that_is_not_one_state(puck: dict[str, Any]) -> None:
    said = "the start does not say where each unknown begins"
    data, told, _ = copied(puck)
    x, a = atom(told, "x"), atom(told, "a")
    for start, found in (
        ([], "an unknown that moves has no start"),
        ([[">=", told["start"][0][1]]], said),
        ([["==", [["1", [[x, 2]]]]]], said),
        ([["==", [["1", [[x, 1], [a, 1]]]]]], said),
        ([["==", [["1", [[x, 1]]], ["-1", [[atom(told, "N"), 1]]]]]], said),
        (told["start"] * 2, "an unknown begins twice"),
    ):
        data, told, _ = copied(puck)
        told["start"] = start
        assert why(data) == found


def test_the_second_checker_refuses_words_that_mean_nothing(puck: dict[str, Any]) -> None:
    x, N, R, a = (atom(copied(puck)[1], name) for name in "xNRa")
    free = [["1", [[x, 1]]], ["-1", [[N, 1]]]]
    changes: list[tuple[str, Any, str]] = [
        ("given", [[">", plain(x)]], "what is given is not about the exact numbers of the start"),
        ("given", [[">", plain(N)]], "what is given is not about the exact numbers of the start"),
        ("rates", [], "nothing moves"),
        ("rates", [[x, plain(N)]], "a rate is not all of the start"),
        ("always", [[">", plain(x)]], "what a method tells is in its endings"),
        ("throughout", [[">", plain(x)]], "what a method tells is in its endings"),
        ("endings", [], "there is no ending to tell"),
        ("endings", None, "there is no ending to tell"),
        (
            "endings",
            [{"name": "it ends", "some": [], "says": []}],
            "an ending says nothing",
        ),
        (
            "endings",
            [{"name": "it ends", "some": [], "says": [{"each": [], "goal": [], "always": []}]}],
            "an ending says nothing",
        ),
        (
            "endings",
            [
                {
                    "name": "it ends",
                    "some": [],
                    "says": [{"each": [], "goal": [], "always": [[">", free]]}],
                }
            ],
            "an ending has a free unknown",
        ),
        (
            "endings",
            [
                {
                    "name": "it ends",
                    "some": [],
                    "says": [{"each": [N, R], "goal": [], "always": [[">", free]]}],
                }
            ],
            "an ending chooses a number that it does not speak of",
        ),
        (
            "endings",
            [
                {
                    "name": "it ends",
                    "some": [N],
                    "says": [{"each": [N], "goal": [], "always": [[">", free]]}],
                }
            ],
            "one unknown is both some number and any number",
        ),
        (
            "endings",
            [
                {
                    "name": "it ends",
                    "some": [],
                    "says": [{"each": [a], "goal": [], "always": [[">", plain(a)]]}],
                }
            ],
            "an ending chooses a number that is not free",
        ),
    ]
    for word, value, said in changes:
        data, told, _ = copied(puck)
        told[word] = value
        assert why(data).startswith(said), (word, value)


@pytest.mark.parametrize(
    "name", ["", "x > 0", "it's", "a\nb", "a  b", " a", "1 a", "a: b", "é", "a" * 81, 3, None]
)
def test_the_second_checker_refuses_a_name_that_is_not_plain(
    puck: dict[str, Any], name: object
) -> None:
    data, told, _ = copied(puck)
    told["endings"][0]["name"] = name
    assert why(data) == "the name of an ending is plain words"


def test_the_second_checker_refuses_two_endings_that_read_alike(puck: dict[str, Any]) -> None:
    data, told, _ = copied(puck)
    told["endings"][0]["name"] = told["endings"][1]["name"].upper()
    assert why(data) == "two endings have one name"


def test_the_second_checker_refuses_a_field_that_it_does_not_read(counts: dict[str, Any]) -> None:
    def places(told: dict[str, Any]) -> list[tuple[dict[str, Any], str]]:
        method = told["method"]
        step, rest = method["tree"]["yes"], method["tree"]["no"]
        answer = rest["yes"]
        return [
            (told["endings"][0], "an ending has a field that is not read"),
            (told["endings"][0]["says"][0], "an ending has a field that is not read"),
            (method, "a method has a field that is not read"),
            (method["tree"], "a question has a field that is not read"),
            (step, "a step of a method has a field that is not read"),
            (step["falls"], "a proof has a field that is not read"),
            (answer, "an answer has a field that is not read"),
            (answer["says"][0], "a proof has a field that is not read"),
            (answer["says"][0]["links"][0], "a link has a field that is not read"),
        ]

    for number in range(len(places(copied(counts)[1]))):
        data, told, _ = copied(counts)
        place, said = places(told)[number]
        place["unread"] = 1
        assert why(data) == said


def test_the_second_checker_refuses_a_number_kept_that_stands_for_another(
    counts: dict[str, Any],
) -> None:
    for name in "xNRa":
        data, told, method = copied(counts)
        method["starts"][0][0] = atom(told, name)
        assert why(data) == "a method keeps a number that stands for another"
    data, told, _ = copied(counts)
    told["atoms"][atom(told, "n")]["above"] = "0"
    assert why(data) == "what a method keeps has a bound"


def test_the_second_checker_refuses_a_limit_that_is_another_number(puck: dict[str, Any]) -> None:
    for name in "xNwa":
        data, told, method = copied(puck)
        method["tree"]["yes"]["says"][0]["limits"] = [[atom(told, name), []]]
        assert why(data) == "a limit is not any number"


def test_a_statement_may_be_read_without_its_method(puck: dict[str, Any]) -> None:
    """The words of a goal that nobody has shown yet are made in this way."""
    _, told, _ = copied(puck)
    del told["method"]
    statement = certificates.statement_reader._read_statement(told)
    assert certificates.in_words(statement) == words(ran())


# --- One method that goes by others: a question that is split, and put together again. ---

SPLIT = """


@theorem
def for_a_fast_one():
    with given(w > 0):
        return tells(slide, [x == a], [gets_away], away)


@theorem
def for_a_slow_one():
    with given(w <= 0):
        return tells(slide, [x == a], [stays], near)
"""
TOGETHER = (
    "tells(slide, [x == a], BOTH, asks(w > 0, goes_by(for_a_fast_one), goes_by(for_a_slow_one)))"
)


@pytest.fixture(scope="module")
def together() -> dict[str, Any]:
    return written(ran(TOGETHER, SPLIT))


def test_a_question_that_is_split_can_be_put_together() -> None:
    assert words(ran(TOGETHER, SPLIT)) == words(ran())


@pytest.mark.parametrize(
    ("claim", "said"),
    [
        (
            TOGETHER.replace("w > 0", "w > -1"),
            "cannot show 'w > 0' here, and theorem 'for_a_fast_one' was given it",
        ),
        (
            "tells(slide, [x == a], [stays], asks(w > 0, goes_by(for_a_fast_one), near))",
            "may answer ending('it goes past every mark'), which is not in `endings` here",
        ),
        (
            "tells(slide, [x == 2 * a], BOTH, asks(w > 0, goes_by(for_a_fast_one), near))",
            "theorem 'for_a_fast_one' is about another motion, or another start",
        ),
        (
            "tells([(x, 2 * w)], [x == a], BOTH, asks(w > 0, goes_by(for_a_fast_one), near))",
            "theorem 'for_a_fast_one' is about another motion, or another start",
        ),
        ("goes_by(it_gets_past)", None),
        ("goes_by(3)", "`goes_by` takes a theorem by name, without calling it, not 3"),
        ("goes_by(for_a_fast_one.where([(a, 2)]))", "takes a theorem as it is, without `where`"),
        (
            "tells(slide, [x == a], BOTH, goes_by(it_gets_past))",
            "theorem 'it_gets_past' does not say that a method tells anything",
        ),
    ],
)
def test_refuses_to_go_by_what_does_not_fit(claim: str, said: str | None) -> None:
    assert (said or "must return True or False") in problem(claim, SPLIT)


def test_an_ending_made_twice_in_the_same_words_is_one_ending() -> None:
    more = SPLIT + 'again = ending("it stays behind a mark", says(always=[x <= R]), some=[R])\n'
    claim = "tells(slide, [x == a], [again], goes_by(for_a_slow_one))"
    assert ran(claim, more, "w <= 0").ok
    other = more.replace("says(always=[x <= R]), some=[R])\n", "says(always=[x < R]), some=[R])\n")
    assert "which is not in `endings` here" in problem(claim, other, "w <= 0")


def test_one_ending_is_the_same_whatever_its_statement_met_first() -> None:
    """What is given has b first in one of them, so its formulas are numbered in another order."""
    more = """
    b = unknown("b")
    high = ending(
        "it stays there", says(always=[x <= R + 1 / (a**2 + 1) + 1 / (b**2 + 1)]), some=[R]
    )


    @theorem
    def these_are_above_zero():
        return show(1 / (a**2 + 1) > 0) and show(1 / (b**2 + 1) > 0)


    @theorem
    def by_itself():
        with given(w <= 0, 1 / (b**2 + 1) > 1 / 2):
            return tells(
                slide,
                [x == a],
                [high],
                answers(high, [it_stays_behind, these_are_above_zero], some=[(R, a)]),
            )
    """
    given = "w <= 0, 1 / (a**2 + 1) > 1 / 2, 1 / (b**2 + 1) > 1 / 2"
    assert words(ran("tells(slide, [x == a], [high], goes_by(by_itself))", more, given))


def test_the_second_checker_asks_for_what_the_other_method_was_given(
    together: dict[str, Any],
) -> None:
    data, _, method = copied(together)
    tree = method["tree"]
    tree["yes"], tree["no"] = tree["no"], tree["yes"]
    assert why(data) == "a proof assumes what it may not"
    data, _, method = copied(together)
    method["tree"]["yes"]["given"] = []
    assert why(data) == "each claim that is needed has to be shown"


def test_the_second_checker_refuses_a_method_for_something_else(together: dict[str, Any]) -> None:
    def fast(data: dict[str, Any], method: dict[str, Any]) -> dict[str, Any]:
        found: dict[str, Any] = data["statements"][method["tree"]["yes"]["statement"]]
        return found

    data, told, method = copied(together)
    told["endings"] = told["endings"][1:]
    assert why(data) == "that method gives an answer that is not one here"
    data, told, method = copied(together)
    told["endings"][0]["says"][0]["always"] = []
    assert why(data) == "that method gives an answer that is not one here"
    data, told, method = copied(together)
    told["start"][0][1] = [["2", [[atom(told, "x"), 1]]], ["-1", [[atom(told, "a"), 1]]]]
    assert why(data) == "that method is for another motion"
    data, told, method = copied(together)
    told["rates"][0][1] = [["2", [[atom(told, "w"), 1]]]]
    assert why(data) == "that method is for another motion"
    data, told, method = copied(together)
    other = fast(data, method)
    method["tree"]["yes"]["into"][atom(other, "w")] = plain(atom(told, "a"))
    assert why(data) == "an exact number of the start stands for another one"
    for number in (-1, 99, True, None):
        data, _, method = copied(together)
        method["tree"]["yes"]["statement"] = number
        assert why(data) == "no such statement yet"
    data, _, method = copied(together)
    method["tree"]["yes"]["statement"] = 0
    assert why(data) == "only a method can go on for another"


def test_the_second_checker_asks_for_a_bound_that_the_other_method_used() -> None:
    more = """
    s = unknown("s", above=0)
    quick = [(x, s)]


    @theorem
    def past():
        return happens(x > N, quick, counts_down=N + 1 - x, by=s)


    @theorem
    def still_past():
        return lasts(quick, always=[x > N])


    @theorem
    def by_itself():
        return tells(quick, [x == a], [gets_away], answers(gets_away, [past, still_past]))
    """
    result = ran("tells(quick, [x == a], BOTH, goes_by(by_itself))", more)
    assert words(result)[2] == "given: s > 0"
    data, _, method = copied(written(result))
    assert method["tree"]["bounds"]
    method["tree"]["bounds"] = []
    assert why(data) == "a bound was used there, and is not shown here"

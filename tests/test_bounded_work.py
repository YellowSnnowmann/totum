"""The work that the second checker may do for each statement, and what it may keep (ADR 129).

`certificates/work.py` holds the unit and the budgets: a statement may spend 5,000,000 units and
10,000 for each byte that it writes, each spend is taken from every budget that the current one is a
part of, a public call with no budget open takes a fresh allowance of its own, and the prover's
calls, inside `unbounded()`, spend nothing. These tests hold the budgets, the size of a statement,
and the charges of the primitives to what ADR 129 says.
"""

import json
import random
import sys
import threading
from fractions import Fraction
from typing import Any

import pytest

from totum import certificates
from totum.certificates import Tube
from totum.certificates.atoms import Atom
from totum.certificates.core import Polynomial, Refused
from totum.certificates.intervals import _MOST_BITS, _exact, _exact_power
from totum.certificates.work import (
    _BASE,
    _CALL_TOO_MUCH,
    _DATA_TOO_MUCH,
    _KEPT_TOO_LARGE,
    _MOST_HELD,
    _OUTER,
    _PER_BYTE,
    _PLAIN,
    _TOO_LARGE,
    _TOO_MUCH,
    Spent,
    _add_numbers,
    _add_work,
    _allowance,
    _Budget,
    _budget_for,
    _bytes,
    _current,
    _divide_numbers,
    _file_too_much,
    _keeping,
    _multiply_numbers,
    _one_term_power_work,
    _opened,
    _part_bytes,
    _pass_work,
    _record,
    _spend,
    _Spooled,
    _statement_bytes,
    _subtract_numbers,
    _times_work,
    _TooMuchWork,
    _walked,
    _within,
    _words,
    bounded,
    bounded_by_size,
    recording,
    unbounded,
)


def refused(action: Any, *arguments: Any) -> str:
    """What a refusal for work says."""
    with pytest.raises(_TooMuchWork) as caught:
        action(*arguments)
    return str(caught.value)


# --- Budgets. --------------------------------------------------------------------------------


def test_a_budget_takes_all_of_its_allowance_and_refuses_a_unit_more() -> None:
    budget = _Budget(10, "too much")
    budget.spend(10)
    assert budget.left == 0 and budget.spent() == 10
    assert refused(budget.spend, 1) == "too much"
    assert issubclass(_TooMuchWork, Refused)


def test_a_spend_is_taken_from_every_budget_that_one_is_a_part_of() -> None:
    whole = _Budget(100, "the whole")
    part = _Budget(1_000, "the part", parent=whole)
    part.spend(60)
    assert (part.left, whole.left) == (940, 40)
    assert part.room() == 40
    # The innermost that runs out speaks: here the whole, as the part has plenty left.
    assert refused(part.spend, 41) == "the whole"
    inner = _Budget(5, "the inner part", parent=whole)
    assert refused(inner.spend, 6) == "the inner part"


def test_a_budget_keeps_the_index_of_atoms_of_derivatives_in_the_start() -> None:
    """The index of ADR 125 moves here unchanged: the first atom of each kind and formula."""
    atoms = [
        Atom("unknown", "x"),
        Atom("sin", of={((0, 1),): Fraction(1)}),
        Atom("sin", of={((0, 1),): Fraction(1)}),
    ]
    budget = _Budget(1, "too large", atoms)
    assert budget.atoms == tuple(atoms)
    assert budget.first[("sin", frozenset({((0, 1),): Fraction(1)}.items()))] == 1
    assert _Budget(1, "too large").atoms is None


def test_nothing_is_spent_with_no_budget_current_and_a_budget_spends_while_it_is_open() -> None:
    assert _current() is None
    _spend(10**12)
    budget = _Budget(100, "too much")
    with _opened(budget):
        assert _current() is budget
        _spend(30)
    assert budget.left == 70
    assert _current() is None


def test_a_budget_for_a_statement_is_sized_by_its_bytes_and_part_of_the_current_one() -> None:
    statement = {"rule": "numbers", "given": []}
    size = len(json.dumps(statement, separators=(",", ":")))
    alone = _budget_for(statement)
    assert alone.allowance == _BASE + _PER_BYTE * size == _allowance(size)
    assert alone.parent is None and alone.why == _TOO_MUCH
    whole = _Budget(10**9, _file_too_much(10**9))
    with _opened(whole):
        assert _budget_for(statement).parent is whole
    assert _file_too_much(40_000_000) == (
        "the file asks for more work than this check allows (40,000,000)"
    )


# --- Calls of the checker. -------------------------------------------------------------------


@bounded
def _work(units: int) -> int | None:
    """Spend some units, and say what is left of the budget that was current."""
    _spend(units)
    budget = _current()
    return None if budget is None else budget.left


def test_a_public_call_with_no_budget_open_takes_a_fresh_allowance_of_its_own() -> None:
    assert _work(_BASE) == 0
    # Each call has its own: the one before left nothing, and this one has all of it.
    assert _work(_BASE - 1) == 1
    assert refused(_work, _BASE + 1) == _CALL_TOO_MUCH
    assert _CALL_TOO_MUCH == (
        "the call asks for more work than one call of the checker allows: 5,000,000"
    )
    assert _current() is None


def test_a_public_call_inside_a_budget_spends_from_it_and_adds_no_allowance() -> None:
    budget = _Budget(100, "too much")
    with _opened(budget):
        assert _work(40) == 60
        assert refused(_work, 61) == "too much"


def test_the_prover_spends_nothing_inside_unbounded_but_a_budget_opened_there_is_real() -> None:
    with unbounded():
        assert _work(10 * _BASE) is None
        budget = _budget_for({})
        assert budget.parent is None
        with _opened(budget):
            assert refused(_spend, budget.allowance + 1) == _TOO_MUCH
        assert _work(10 * _BASE) is None
    assert refused(_work, _BASE + 1) == _CALL_TOO_MUCH


@unbounded()
def _searched(units: int) -> int | None:
    """What a function of the prover that is marked unbounded spends."""
    return _work(units)


def test_unbounded_is_a_decorator_too() -> None:
    assert _searched(10 * _BASE) is None
    assert _current() is None


@bounded_by_size
def _certificate(data: Any, units: int) -> int | None:
    """A public check of a certificate that spends some units."""
    return _work(units)


def test_a_certificate_check_is_allowed_by_the_size_of_its_data() -> None:
    data = {"rows": [["1/2", "3"], ["4", "5"]]}
    allowance = _BASE + _PER_BYTE * len(json.dumps(data, separators=(",", ":")))
    assert _certificate(data, allowance) == 0
    assert refused(_certificate, data, allowance + 1) == _DATA_TOO_MUCH
    with unbounded():
        assert _certificate(data, 10 * allowance) is None


def test_two_threads_keep_their_own_budgets() -> None:
    """Each thread spends from the budget that it opened, while the other spends from its own."""
    seen: dict[Any, Any] = {}
    gate = threading.Barrier(2)

    def run(name: str, units: int) -> None:
        seen[name, "before"] = _current()
        budget = _Budget(1_000, name)
        with _opened(budget):
            gate.wait()
            _spend(units)
            gate.wait()
            seen[name] = budget.left, _current() is budget

    threads = [threading.Thread(target=run, args=(n, u)) for n, u in (("a", 100), ("b", 7))]
    for one in threads:
        one.start()
    for one in threads:
        one.join()
    assert (seen["a"], seen["b"]) == ((900, True), (993, True))
    assert seen["a", "before"] is None and seen["b", "before"] is None
    assert _current() is None


# --- Caps of their own, and what is kept. ------------------------------------------------------


def test_a_refusal_inside_a_cap_says_the_caps_words_first() -> None:
    statement = _Budget(100, _TOO_MUCH)
    cap = _Budget(1_000, "derivatives in the start too large to check: the checker would ...")
    with _opened(statement), _within("derivatives in the start too large to check"):
        cap.spend(50)
        _spend(50)
        assert refused(_spend, 51) == (f"derivatives in the start too large to check; {_TOO_MUCH}")
    with _opened(_Budget(100, _TOO_MUCH)), _within("the names of this statement"):
        # The cap itself refuses with its own words alone.
        assert refused(cap.spend, 1_000) == cap.why
        with _within("a cap inside"):
            assert refused(_spend, 101).startswith("a cap inside; the statement asks")
    with _within("no budget"):
        _spend(10**12)


def test_what_a_statement_keeps_counts_against_it_and_is_given_back_after() -> None:
    budget = _Budget(10, _TOO_MUCH)
    with _opened(budget):
        with _keeping() as kept:
            kept.add(_MOST_HELD - 100)
            assert budget.held() == _MOST_HELD - 100
            assert budget.making() == 100
            kept.drop(50)
            assert budget.making() == 150
            assert refused(kept.add, 151) == _KEPT_TOO_LARGE
        assert budget.kept == 0 and budget.making() == _MOST_HELD
    with _keeping() as nothing:
        nothing.add(10 * _MOST_HELD)
    assert _KEPT_TOO_LARGE == "a proof keeps more than 4,500,000 terms and factors"


def test_a_formula_too_large_is_refused_in_the_words_of_what_is_too_large() -> None:
    budget = _Budget(10, _TOO_MUCH)
    assert refused(budget.too_large, _MOST_HELD + 1) == _TOO_LARGE
    assert _TOO_LARGE == "a formula would have more than 4,500,000 terms and factors"
    budget.keep(10)
    assert refused(budget.too_large, _MOST_HELD) == _KEPT_TOO_LARGE
    with _opened(budget), _within("the start"):
        assert refused(budget.too_large, _MOST_HELD + 1) == f"the start; {_TOO_LARGE}"


def test_the_kept_of_a_whole_counts_for_each_of_its_parts() -> None:
    whole = _Budget(100, "the whole")
    whole.keep(_MOST_HELD - 10)
    part = _Budget(100, "the part", parent=whole)
    assert part.making() == 10
    assert refused(part.keep, 11) == _KEPT_TOO_LARGE


def test_what_is_spent_is_recorded_only_while_it_is_recorded() -> None:
    budget = _Budget(100, _TOO_MUCH)
    budget.spend(30)
    _record("statement", 0, budget)
    with recording() as found:
        _record("statement", 3, budget)
        _record("law", 0, _Budget(5, _TOO_MUCH))
    _record("statement", 4, budget)
    assert found == [Spent("statement", 3, 30, 100), Spent("law", 0, 0, 5)]


# --- The units of the primitives. -------------------------------------------------------------


def test_the_words_of_a_number_are_its_top_and_its_bottom_in_64_bits() -> None:
    assert _words(0) == _words(1) == _words(Fraction(1, 3)) == 1
    assert _words(2**62 - 1) == 1 and _words(2**62) == 2 and _words(-(2**62)) == 2
    assert _words(Fraction(2**200 + 1, 3**100)) == 1 + (201 + 159) // 64


def test_the_charges_of_products_sums_passes_and_powers() -> None:
    one = Fraction(1)
    a: Polynomial = {((0, 1),): one, (): Fraction(2)}
    b: Polynomial = {((0, 1), (1, 2)): Fraction(2**70)}
    assert _pass_work(a) == 10 + (10 + 1) + (10 + 0)
    # 10, each term of each times the terms of the other, and the words of their numbers.
    assert _times_work(a, b) == 10 + 2 * (10 + 2) + 1 * (21) + (1 + 1) * 2
    # A merge costs the words of the one times those of the other; a scale past one word, each.
    assert _add_work(a, a) == 10 + 21 + 21 + 1 * 1 + 1 * 1
    assert _add_work(a, b) == 10 + 21 + 12 + 2 * 1
    big = Fraction(2**130)
    assert _add_work(a, b, big) == 10 + 21 + 12 + 2 + 3 * 2
    # x to the 1,000,000 of 3: at least 1,000,001 bits by ADR 98, made at once.
    words = 1 + (1_000_000 * 1 + 1 + 1) // 64
    assert _one_term_power_work(Fraction(3), 1, 1_000_000) == 20 + 1 + words * words
    assert _one_term_power_work(Fraction(-1), 2, 10**9) == 20 + 2 + 1


def test_an_operation_on_two_numbers_is_charged_before_it_is_made() -> None:
    budget = _Budget(10 + 1 + 10 + 1 + 10 + 1 + 10 + 1, _TOO_MUCH)
    with _opened(budget):
        assert _add_numbers(Fraction(1, 2), 3) == Fraction(7, 2)
        assert _subtract_numbers(Fraction(1, 2), 3) == Fraction(-5, 2)
        assert _multiply_numbers(Fraction(1, 2), 3) == Fraction(3, 2)
        assert _divide_numbers(1, 3) == Fraction(1, 3)
        assert budget.left == 0
        large = 2**6400
        assert refused(_multiply_numbers, large, large) == _TOO_MUCH


# --- The size of a statement. ---------------------------------------------------------------


def _compact(data: Any) -> int:
    return len(
        json.dumps(data, separators=(",", ":"), ensure_ascii=False).encode("utf-8", "surrogatepass")
    )


def _random_json(chooser: random.Random, depth: int = 0) -> Any:
    """Data as a proof file may hold it, with steps that cite and fields that name statements."""
    kind = chooser.randrange(12 if depth < 4 else 6)
    if kind == 0:
        return chooser.randrange(-(10 ** chooser.randrange(1, 30)), 10 ** chooser.randrange(1, 30))
    if kind == 1:
        return chooser.choice(["1/3", "é", 'a "quoted" \\ text', "\ud800", "use", "\n", ""])
    if kind == 2:
        return chooser.choice([True, False, None, 1.5, float("nan"), -0.0])
    if kind in (3, 4, 5):
        return chooser.randrange(0, 100_000)
    if kind == 6:
        word = chooser.choice(["use", "kept", "ends", "at_end", "sum", "given"])
        return [word, *(_random_json(chooser, depth + 1) for _ in range(chooser.randrange(9)))]
    if kind == 7:
        keys = ["statement", "theorem", "sides", "of", "back", "uses", "links", "proofs", "é"]
        return {
            chooser.choice(keys): _random_json(chooser, depth + 1)
            for _ in range(chooser.randrange(5))
        }
    return [_random_json(chooser, depth + 1) for _ in range(chooser.randrange(5))]


def test_the_bytes_of_data_are_those_of_its_compact_json_in_utf_8() -> None:
    chooser = random.Random(129)
    for _ in range(2_000):
        data = _random_json(chooser)
        assert _bytes(data) == _compact(data) == _walked(data, _PLAIN, False)


def test_the_size_of_a_statement_is_the_same_worked_out_from_its_text_or_part_by_part() -> None:
    chooser = random.Random(1290)
    for _ in range(2_000):
        data = {
            "rule": "numbers",
            "of": chooser.randrange(10**5),
            "uses": [_random_json(chooser) for _ in range(chooser.randrange(3))],
            "proofs": _random_json(chooser),
        }
        assert _statement_bytes(data) == _walked(data, _OUTER, True)
        assert _part_bytes(data["proofs"]) == _walked(data["proofs"], _PLAIN, True)


def _renumbered(data: Any, by: int) -> Any:
    """The same statement in a file whose statements are numbered `by` more."""
    if isinstance(data, dict):
        return {
            key: value + by
            if key in ("statement", "of", "back") and type(value) is int
            else [n + by if type(n) is int else n for n in value]
            if key == "sides"
            else _renumbered(value, by)
            for key, value in data.items()
        }
    if isinstance(data, list):
        places = {"use": (1,), "kept": (1,), "ends": (3, 6), "at_end": (3,)}
        at = places.get(data[0], ()) if data and type(data[0]) is str else ()
        return [
            item + by if index in at and type(item) is int else _renumbered(item, by)
            for index, item in enumerate(data)
        ]
    return data


def test_numbering_the_statements_of_a_file_again_changes_no_size() -> None:
    statement = {
        "rule": "refutes",
        "of": 3,
        "back": 4,
        "proofs": [
            ["use", 5, 0, [], [], []],
            ["kept", 6, 0, "start", [None], [], []],
            ["ends", 0, [], 7, [0], [], 8, [0], [], [], 1],
            ["at_end", 0, [], 9, [0], []],
            ["sum", ">=", [["1", []]], [["1", [0], []]]],
        ],
        "links": [{"statement": 10, "into": []}],
        "by": {"sides": [11, 12], "number": 13},
        "answer": {"side": "yes", "statement": 14},
    }
    size = _statement_bytes(statement)
    for by in (0, 90, 99_990, 10**9):
        moved = _renumbered(statement, by)
        assert moved != statement or by == 0
        assert _statement_bytes(moved) == size
    # A number that names no statement, as the atom of a split, counts as written.
    assert _statement_bytes({**statement, "by": {"sides": [11, 12], "number": 13_000}}) == size + 3
    # Each named statement counts for 6 bytes, whatever its digits.
    cited = [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14]
    assert size == _compact(statement) + 6 * len(cited) - sum(len(str(n)) for n in cited)


def test_a_law_counts_the_laws_and_the_theorems_that_it_uses_at_a_fixed_width() -> None:
    law = {"name": "f", "uses": [[0, []], [1, [], [], []], {"theorem": 2, "proof": []}]}
    moved = {"name": "f", "uses": [[500, []], [501, [], [], []], {"theorem": 502, "proof": []}]}
    assert _statement_bytes(law) == _statement_bytes(moved) == _compact(law) + 3 * 5


def test_spooled_steps_count_as_the_list_that_they_stand_for() -> None:
    steps = [["use", 12, 0, [], [], []], ["given", ">=", [["1", []]], True]]

    class Steps(_Spooled):
        size = 2 + sum(_part_bytes(step) for step in steps) + len(steps) - 1

    listed = {"rule": "reaches", "steps": steps}
    spooled = {"rule": "reaches", "steps": Steps()}
    assert _statement_bytes(spooled) == _statement_bytes(listed)
    assert _walked(spooled, _OUTER, True) == _statement_bytes(listed)


def test_a_long_whole_number_is_measured_whatever_python_allows_str_to_write() -> None:
    number = 10**5000 + 7
    limit = sys.get_int_max_str_digits()
    sys.set_int_max_str_digits(640)
    try:
        assert _bytes([number, -number, 10**700, 10**699 - 1]) == 5001 + 5002 + 701 + 699 + 5
    finally:
        sys.set_int_max_str_digits(limit)


def test_data_that_holds_itself_is_measured_and_holds_no_call() -> None:
    looped: list[Any] = [1, "x"]
    looped.append(looped)
    assert _bytes(looped) == len('[1,"x",null]')
    deep: list[Any] = []
    for _ in range(100_000):
        deep = [deep]
    assert _bytes(deep) == 200_002


def test_what_json_does_not_hold_counts_as_null() -> None:
    assert _bytes([object(), Fraction(1, 3), {2: 2, None: 3, True: 4}]) == len(
        '[null,null,{"2":2,"null":3,"true":4}]'
    )
    assert _bytes({(1, 2): 3}) == len('{"null":3}')


# --- The cap on exact numbers refuses for size. -----------------------------------------------

TOO_MANY_BITS = (
    "an exact bound would need more than 131,072 bits; "
    "write smaller numbers, lower powers, or formulas that nest less deep"
)


def test_the_cap_on_exact_numbers_is_a_refusal_for_size_in_its_own_words() -> None:
    """ADR 128's cap is asked where exact arithmetic makes a number, and refuses as the budget
    does, so that the prover refuses it first."""
    assert refused(_exact, Fraction(2**_MOST_BITS, 3)) == TOO_MANY_BITS
    assert refused(_exact_power, Fraction(3), 100_000_000) == TOO_MANY_BITS
    big = Tube({(0,): 2**70_000}, 0, 1)
    assert refused(big.times, big, (2, 4, 0)) == TOO_MANY_BITS


def _numbers(given: list[Any], witness: list[Any], steps: list[Any] | None = None) -> Any:
    """Given each `given >= 0` at the witness, that 1 >= 0, as the sum of 1, or by `steps`."""
    always = [["1", []]]
    return {
        "rule": "numbers",
        "proofs": [steps or [["sum", ">=", always, [["1", [], []]]]]],
        "given": [[">=", one] for one in given],
        "always": [[">=", always]],
        "start": [],
        "throughout": [],
        "goal": [],
        "construction": [
            *(["given", n, [["normalized", one]]] for n, one in enumerate(given)),
            ["always", 0, [["normalized", always]]],
        ],
        "witness": witness,
        "atoms": [{"name": "x"}],
    }


def _chain(levels: int) -> Any:
    """Given c > 0 at x = 3, where c is one over 1 plus the square of the one before."""
    statement = _numbers([[["1", [[levels, 1]]]]], [[0, "3"]])
    for _ in range(levels):
        before = len(statement["atoms"]) - 1
        statement["atoms"].append({"inverse": [["1", []], ["1", [[before, 2]]]]})
    statement["given"][0][0] = ">"
    return statement


def test_a_statement_over_the_cap_on_exact_numbers_leaves_the_others_checked_as_before() -> None:
    """The words and the outcome of each statement are those of a2d22974, before the cap was a
    refusal for size: two over the cap, one that uses one of them, and two that are taken."""
    power = [["1", [[0, 1000]]]]
    statements = [
        _numbers([power], [[0, str(10**4299 + 7)]]),
        _numbers([power], [[0, "3"]]),
        _chain(20),
        _numbers([], [], [["use", 0, 0, [], [], []]]),
        _chain(10),
    ]
    theorems = [{"name": f"t{n}", "file": "", "shows": [n]} for n in range(5)]
    data = {"format": 2, "theorems": theorems, "statements": statements}
    assert certificates.check(data).problems == [
        f"t0: {TOO_MANY_BITS}",
        f"t2: {TOO_MANY_BITS}",
        "t3: only a claim about every number or a checked row or start can be used at one moment",
    ]
    taken = {"format": 2, "theorems": [{"name": "t", "file": "", "shows": [0, 1]}]}
    assert not certificates.check({**taken, "statements": [statements[1], statements[4]]}).problems

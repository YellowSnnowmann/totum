"""The charges of the second checker outside its polynomial primitives (ADR 129).

Exact numbers, matrices, tubes, runs and walks over atoms each charge the current budget before
they work: an operation on two numbers `_TERM` and the words of one times those of the other, a
visit of an atom `_TERM`, a pass over a formula `work._pass_work`. These tests hold each charge to
what it stands for, ask that a budget below it refuses before the work is done, and that the same
calls with no budget open do what they did before.
"""

import random
import time
from collections.abc import Callable, Iterator
from contextlib import contextmanager
from fractions import Fraction
from typing import Any

import pytest
from conftest import add_normalized_construction

from totum import certificates
from totum.certificates import (
    Tube,
    box_roots,
    check_markov_certificate,
    crystallographic,
    exponentials,
    finite_states,
    laws,
    linear_programs,
    lyapunov,
    network_certificates,
    rank_certificates,
    spectral_certificates,
)
from totum.certificates.atom_reader import _read_atoms
from totum.certificates.atoms import Atom, _atoms_in, _in_order
from totum.certificates.core import Polynomial, Refused
from totum.certificates.finite_states import _reaching
from totum.certificates.follows import _again, _carried
from totum.certificates.intervals import (
    _MOST_BITS,
    _TOO_MANY_BITS,
    _derivative,
    _exact_power,
    _exp_point,
    _interval_of,
    _interval_sum,
    _log_point,
    _rational_log_bounds,
    _scaled,
    _times_interval,
)
from totum.certificates.polynomials import _weight
from totum.certificates.rational import _determinant, _dot, _multiply_rational_matrices
from totum.certificates.rules_motion import _carried as _carried_by_links
from totum.certificates.rules_motion import _integral_over_cycle
from totum.certificates.same_for_all import _value_at
from totum.certificates.shapes import _AsWritten, _Keys
from totum.certificates.statements import Statement
from totum.certificates.steps import Placed, Run
from totum.certificates.work import (
    _CALL_TOO_MUCH,
    _DATA_TOO_MUCH,
    _KEPT_TOO_LARGE,
    _LAW_TOO_MUCH,
    _MOST_HELD,
    _TERM,
    _TOO_MUCH,
    _allowance,
    _Budget,
    _bytes,
    _current,
    _number_work,
    _opened,
    _pass_work,
    _power_bits,
    _statement_bytes,
    _TooMuchWork,
    _words,
    recording,
    unbounded,
)


@contextmanager
def _nothing() -> Iterator[None]:
    """A block that asks nothing of what it raises: a call that does not raise passes."""
    yield


NUMBER = "a number is a whole number or a fraction a/b, with at most 4,300 digits in each"


def spent(call: Callable[..., Any], *arguments: Any) -> tuple[Any, int]:
    """What a call gives, and the units that it spends from a budget that never runs out."""
    budget = _Budget(10**18, _TOO_MUCH)
    with _opened(budget):
        found = call(*arguments)
    return found, budget.spent()


def refused_within(units: int, call: Callable[..., Any], *arguments: Any) -> str:
    """The words with which a call is refused by a budget of `units`."""
    with _opened(_Budget(units, _TOO_MUCH)), pytest.raises(_TooMuchWork) as refused:
        call(*arguments)
    return str(refused.value)


# --- Passes over a formula. --------------------------------------------------------------------


def test_a_pass_over_the_atoms_of_a_formula_is_charged_as_a_pass() -> None:
    a: Polynomial = {((0, 1), (2, 3)): Fraction(1), ((1, 1),): Fraction(-2), (): Fraction(5)}
    found, units = spent(_atoms_in, a)
    assert found == {0, 1, 2} and units == _pass_work(a) == 10 + (10 + 2) + (10 + 1) + 10
    assert spent(lambda: list(_in_order(a)))[1] == _pass_work(a)
    assert refused_within(_pass_work(a) - 1, _atoms_in, a) == _TOO_MUCH
    # With no budget open, nothing is spent and nothing is refused, as before.
    assert _atoms_in(a) == {0, 1, 2}


# --- Exact numbers in intervals. ---------------------------------------------------------------


def test_a_sum_and_a_product_of_intervals_are_charged_by_the_words_of_their_ends() -> None:
    big = Fraction(2**200 + 1, 3)
    a, b = (Fraction(1, 2), big), (Fraction(-1), Fraction(1))
    assert spent(_interval_sum, a, b) == (
        (Fraction(-1, 2), big + 1),
        _number_work(a[0], b[0]) + _number_work(a[1], b[1]),
    )
    found, units = spent(_times_interval, a, b)
    assert found == (-big, big)
    assert units == 10 * _TERM + 4 * _words(big) * 1
    assert spent(_scaled, a, Fraction(-3))[1] == 4 * _TERM + 2 * _words(big) * 1
    assert refused_within(units - 1, _times_interval, a, b) == _TOO_MUCH


def test_a_power_is_charged_by_the_words_that_it_will_have_after_its_bits_are_asked() -> None:
    three = Fraction(3, 7)
    found, units = spent(_exact_power, three, 1000)
    # The top and the bottom apart, each by the square of the words that it will have at least.
    words = [1 + _power_bits(part, 1000) // 64 for part in (3, 7)]
    assert found == three**1000 and units == 2 * _TERM + sum(w * w for w in words)
    # One over the cap is refused for its size, in its own words, before any of it is spent.
    with _opened(_Budget(1, _TOO_MUCH)), pytest.raises(Refused, match="131,072 bits"):
        _exact_power(Fraction(3), _MOST_BITS)
    assert str(_TOO_MANY_BITS).startswith("an exact bound would need more than 131,072 bits")
    assert refused_within(units - 1, _exact_power, three, 1000) == _TOO_MUCH


def test_a_formula_over_a_box_is_charged_for_each_power_product_and_sum() -> None:
    x = {((0, 2),): Fraction(1), ((0, 1),): Fraction(-3), (): Fraction(1, 7)}
    box = {0: (Fraction(-1, 3), Fraction(5, 2))}
    found, units = spent(_interval_of, x, box)
    assert found == _interval_of(x, box)
    # Three terms: each a scale and a sum, and two of them a power of each end and a product of
    # it with the point 1.
    assert units >= 2 * (2 * 2 * _TERM + 4 * _TERM) + 2 * 4 * _TERM + _TERM + 3 * 2 * _TERM
    # At an exact point, as at a witness, each is made once, and costs less.
    found, once = spent(_interval_of, x, {0: (Fraction(3), Fraction(3))})
    assert found == (Fraction(1, 7), Fraction(1, 7)) and once < units


def test_the_series_of_exp_and_log_are_charged_by_their_grid() -> None:
    _, small = spent(_exp_point, Fraction(1, 3), 2**96)
    _, large = spent(_exp_point, Fraction(1, 3), 2**2000)
    # More terms, each of more words: much more than in proportion to the grid's bits.
    assert large > 1000 * small
    assert refused_within(small - 1, _exp_point, Fraction(1, 3), 2**96) == _TOO_MUCH
    assert spent(_log_point, Fraction(7, 2), 2**96)[0] == _log_point(Fraction(7, 2), 2**96)
    assert refused_within(1_000_000, _log_point, Fraction(7, 2), 2**10_000) == _TOO_MUCH
    huge = Fraction(2**5000 + 3, 3**2000)
    assert refused_within(10_000, _rational_log_bounds, huge) == _TOO_MUCH
    assert spent(_rational_log_bounds, huge)[0] == _rational_log_bounds(huge)


def test_the_derivative_of_a_polynomial_charges_each_number_that_it_works_out() -> None:
    big = Fraction(2**300, 7)
    a: Polynomial = {((0, 3),): big, ((0, 1), (1, 1)): Fraction(2), ((1, 2),): Fraction(1)}
    found, units = spent(_derivative, a, 0)
    assert found == {((0, 2),): 3 * big, ((1, 1),): Fraction(2)}
    # The pass, and for each term with the atom: its number times its power, and the sum.
    assert units == (
        _pass_work(a)
        + _number_work(big, 3)
        + _number_work(0, 3 * big)
        + _number_work(Fraction(2), 1)
        + _number_work(0, Fraction(2))
    )


# --- Matrices and the certificates that stand alone. -------------------------------------------


def _determinant_as_before(rows: list[list[Fraction]]) -> Fraction:
    """The determinant by the elimination that `rational._determinant` makes, uncharged."""
    size, table, result = len(rows), [list(row) for row in rows], Fraction(1)
    for column in range(size):
        pivot = next((row for row in range(column, size) if table[row][column]), None)
        if pivot is None:
            return Fraction(0)
        if pivot != column:
            table[column], table[pivot] = table[pivot], table[column]
            result = -result
        value = table[column][column]
        result *= value
        for row in range(column + 1, size):
            scale = table[row][column] / value
            for index in range(column + 1, size):
                table[row][index] -= scale * table[column][index]
    return result


def test_a_determinant_charges_each_operation_and_is_the_same_number() -> None:
    chooser = random.Random(129)
    for _ in range(200):
        size = chooser.randrange(1, 7)
        rows = [
            [Fraction(chooser.randrange(-9, 10), chooser.randrange(1, 5)) for _ in range(size)]
            for _ in range(size)
        ]
        if chooser.random() < 0.2:
            rows[-1] = list(rows[0])
        found, units = spent(_determinant, rows)
        assert found == _determinant_as_before(rows)
        assert units >= _TERM * size
    rows = [
        [Fraction(chooser.getrandbits(400) + 1, chooser.getrandbits(300) + 1) for _ in range(12)]
        for _ in range(12)
    ]
    found, units = spent(_determinant, rows)
    assert found == _determinant_as_before(rows) and found != 0
    assert refused_within(units // 2, _determinant, rows) == _TOO_MUCH
    assert spent(_multiply_rational_matrices, rows, rows)[1] > 12**3 * _number_work(
        rows[0][0], rows[0][0]
    )


def _reaching_as_before(rows: list[list[Fraction]], targets: set[int]) -> set[int]:
    """The states that reach a target, grown by a pass over every state until none is added."""
    reached = set(targets)
    while True:
        grown = {
            state
            for state, row in enumerate(rows)
            if state not in reached and any(p > 0 and t in reached for t, p in enumerate(row))
        }
        if not grown:
            return reached
        reached |= grown


def test_the_states_that_reach_a_target_are_found_by_one_search_back() -> None:
    chooser = random.Random(1290)
    for _ in range(300):
        size = chooser.randrange(1, 12)
        rows = [[Fraction(chooser.random() < 0.2) for _ in range(size)] for _ in range(size)]
        targets = set(chooser.sample(range(size), chooser.randrange(1, size + 1)))
        assert _reaching(rows, targets) == _reaching_as_before(rows, targets)
    # Three hundred states in a line, each into the next: once, and not once for each state.
    line = 300
    data = {
        "kind": "absorption",
        "transition": [
            ["1" if j == min(i + 1, line - 1) else "0" for j in range(line)] for i in range(line)
        ],
        "targets": [line - 1],
        "values": ["1"] * line,
    }
    began = time.process_time()
    assert check_markov_certificate(data)
    assert time.process_time() - began < 3


_CERTIFICATES = [
    (box_roots, "check_krawczyk_certificate", "_check_krawczyk_certificate"),
    (crystallographic, "check_crystallographic_certificate", "_check_crystallographic_certificate"),
    (exponentials, "check_exponential_certificate", "_check_exponential_certificate"),
    (exponentials, "check_linear_motion_certificate", "_check_linear_motion_certificate"),
    (finite_states, "check_markov_certificate", "_check_markov_certificate"),
    (finite_states, "check_state_certificate", "_check_state_graph"),
    (linear_programs, "check_linear_program_certificate", "_check_linear_program_certificate"),
    (lyapunov, "check_instability_certificate", "_check_instability_certificate"),
    (lyapunov, "check_routh_hurwitz_certificate", "_check_routh_hurwitz_certificate"),
    (lyapunov, "check_stability_certificate", "_check_stability_certificate"),
    (network_certificates, "check_network_certificate", "_ask"),
    (rank_certificates, "check_rank_certificate", "_check_rank_certificate"),
    (
        rank_certificates,
        "check_partial_derivative_certificate",
        "_check_partial_derivative_certificate",
    ),
    (spectral_certificates, "check_spectral_certificate", "_spectral_claim"),
]
"""Each public check of a certificate, and what it calls first, which these tests stand in for."""


@pytest.mark.parametrize(("module", "public", "inside"), _CERTIFICATES)
def test_each_certificate_check_takes_an_allowance_by_the_size_of_its_data(
    module: Any, public: str, inside: str, monkeypatch: pytest.MonkeyPatch
) -> None:
    seen: list[Any] = []

    def look(*arguments: Any) -> None:
        seen.append(_current())
        raise Refused("seen")

    monkeypatch.setattr(module, inside, look)
    data = {"rows": [["1/2", "3"]], "kind": "x"}
    check = getattr(certificates, public)
    assert check is getattr(module, public)
    # The network's check refuses by raising; the others say False.
    raising = public == "check_network_certificate"
    outer = _Budget(1_000, _TOO_MUCH)
    for around in (_nothing(), _opened(outer), unbounded()):
        with around, pytest.raises(Refused) if raising else _nothing():
            assert check(data) is False
    first, inner, none = seen
    assert first is not None and first.allowance == _allowance(_bytes(data))
    assert first.why == _DATA_TOO_MUCH and first.parent is None
    # Inside a budget it spends from that one, and inside `unbounded()` from none.
    assert (inner, none) == (outer, None)


# --- What a run keeps, and what it walks. --------------------------------------------------------


X = [["1", [[0, 1]]]]
"""The first atom, as a polynomial in the file."""
X_SQUARED_PLUS_ONE = [["1", [[0, 2]]], ["1", []]]


def _numbers(atoms: list[Any], always: list[Any], proofs: list[Any]) -> dict[str, Any]:
    """A file of one claim about numbers, written by hand."""
    statement = {
        "rule": "numbers",
        "proofs": proofs,
        "given": [],
        "always": always,
        "start": [],
        "throughout": [],
        "goal": [],
        "witness": [],
        "atoms": atoms,
    }
    return add_normalized_construction(
        {
            "format": 2,
            "theorems": [{"name": "t", "file": "", "shows": [0]}],
            "statements": [statement],
        }
    )


def test_the_facts_of_a_run_are_kept_while_it_lasts_and_given_back_after() -> None:
    atoms = [Atom("unknown", "x")]
    budget = _Budget(10**12, _TOO_MUCH)
    with _opened(budget):
        run = Run(atoms, [])
        run.go([["given", ">", X_SQUARED_PLUS_ONE, True], ["square", 0]])
        kept = sum(_weight(of) for _, of in run.facts)
        # x^2 + 1, and its square x^4 + 2 x^2 + 1: a unit for each term and each factor.
        assert budget.kept == kept == (2 + 1) + (2 + 2 + 1)
        # A proof inside a proof: the facts of both are kept while both last.
        inside = run._between(0, {}, {(): Fraction(1)}, [])
        assert len(inside.facts) == 2
        assert budget.kept == kept + sum(_weight(of) for _, of in inside.facts)
        del inside
        assert budget.kept == kept
        # Facts that are set, rather than added, are kept as they are.
        run.facts = [(">", {((0, 1),): Fraction(1)})]
        assert budget.kept == 2
        del run
        assert budget.kept == 0


def test_a_run_that_keeps_too_much_is_refused_in_the_words_of_what_is_kept() -> None:
    budget = _Budget(10**12, _TOO_MUCH)
    budget.keep(_MOST_HELD - 5)
    with _opened(budget):
        run = Run([Atom("unknown", "x")], [])
        run.go([["given", ">", X_SQUARED_PLUS_ONE, True]])
        with pytest.raises(_TooMuchWork) as refused:
            run.go([["square", 0]])
    assert str(refused.value) == _KEPT_TOO_LARGE


def test_a_value_that_one_proof_shows_is_not_there_for_another_proof() -> None:
    """Each run begins with what has a value whatever is shown, and no other: an atom that one
    proof lets exist has no value in the next proof of the same statement."""
    atoms = [{"name": "x"}, {"inverse": X_SQUARED_PLUS_ONE}]
    over = [["1", [[0, 2], [1, 1]]], ["1", [[1, 1]]]]
    always = [[">", X_SQUARED_PLUS_ONE], [">", over]]
    first = ["sum", ">", X_SQUARED_PLUS_ONE, [["1", [], [X]], ["1", [], []]]]
    lets_it_exist = [first, ["exists", 1, 0], first]
    second = [["sum", ">", over, [["1", [], []]]]]
    shown = certificates.check(
        _numbers(atoms, always, [lets_it_exist, [first, ["exists", 1, 0], *second]])
    )
    assert not shown.problems
    refused = certificates.check(_numbers(atoms, always, [lets_it_exist, second]))
    assert refused.problems == ["t: it uses what may have no value"]


def test_a_number_of_a_sum_is_read_as_every_number_of_the_file() -> None:
    atoms = [{"name": "x"}]
    always = [[">=", X_SQUARED_PLUS_ONE]]
    for number in ("1e3", "0.5", "1_0", " 1"):
        proof = [["sum", ">=", X_SQUARED_PLUS_ONE, [[number, [], [X]], ["1", [], []]]]]
        assert certificates.check(_numbers(atoms, always, [proof])).problems == [f"t: {NUMBER}"]
    proof = [["sum", ">=", X_SQUARED_PLUS_ONE, [["1", [], [X]], ["2/2", [], []]]]]
    assert not certificates.check(_numbers(atoms, always, [proof])).problems


# --- Walks over the atoms of a statement. --------------------------------------------------------


def _chain(depth: int) -> list[Atom]:
    """x, and then each the sine of the one before: a chain of atoms each made of one."""
    atoms = [Atom("unknown", "x")]
    for n in range(depth):
        atoms.append(Atom("sin", of={((n, 1),): Fraction(1)}))
    return atoms


def test_a_key_charges_each_atom_that_it_works_out_whatever_was_worked_out_before() -> None:
    atoms = _chain(50)
    first = spent(_Keys(atoms).atom, 50)
    # The shapes are in the table now, and a new walk is charged as much: each statement pays for
    # its own atoms, so its charges do not depend on what was checked before it.
    again = spent(_Keys(atoms).atom, 50)
    assert first[0] is again[0] and first[1] == again[1] >= 51 * _TERM
    keys = _Keys(atoms)
    keys.atom(50)
    assert spent(keys.atom, 50)[1] == 0
    formula = {((0, 1), (50, 2)): Fraction(3), (): Fraction(-1)}
    assert spent(_Keys(atoms).formula, formula)[1] > first[1]


def test_numbers_of_terms_that_are_one_as_written_are_added_by_the_charged_sum() -> None:
    atoms = [Atom("unknown", "x"), Atom("unknown", "y")]
    written = _AsWritten(atoms, {0: "a", 1: "a"}, ())
    big = Fraction(2**500, 3)
    # x and y are both named a, so the two terms are one, with their numbers added.
    shape, units = spent(written.formula, {((0, 1),): big, ((1, 1),): Fraction(1)})
    assert shape is _AsWritten(atoms, {0: "a", 1: "a"}, ()).formula({((0, 1),): big + 1})
    assert units >= _number_work(big, 1) + _number_work(0, big)


def test_a_look_through_the_atoms_for_one_that_is_there_is_charged_for_each_atom() -> None:
    here = _chain(200)
    of = {((150, 1),): Fraction(1)}
    found, units = spent(_again, here, "sin", of)
    assert found == {((151, 1),): Fraction(1)}
    # Each atom is looked at, and each sine before the one that is found compared with it.
    assert units == _TERM * len(here) + 151 * (_TERM + 1)
    assert refused_within(_TERM * len(here), _again, here, "sin", of) == _TOO_MUCH


def test_what_carried_makes_again_is_kept_while_it_works_and_given_back_after() -> None:
    there = _chain(30)
    budget = _Budget(10**12, _TOO_MUCH)
    with _opened(budget):
        found = _carried(there, there, {((30, 1),): Fraction(1)}, {0: {((0, 1),): Fraction(1)}})
    assert found == {((30, 1),): Fraction(1)} and budget.kept == 0
    full = _Budget(10**12, _TOO_MUCH)
    full.keep(_MOST_HELD - 10)
    with _opened(full), pytest.raises(_TooMuchWork) as refused:
        _carried(there, there, {((30, 1),): Fraction(1)}, {0: {((0, 1),): Fraction(1)}})
    assert str(refused.value) == _KEPT_TOO_LARGE


# --- Rules about a motion. -----------------------------------------------------------------------


def _carried_as_before(s: Statement, followed: set[int]) -> bool:
    """`rules_motion._carried` by passes over all the rates until none is added, as it was."""
    carried = followed & s.rates.keys()
    if any(not _atoms_in(s.rates[atom]) <= s.rates.keys() | s.fixed for atom in carried):
        return False
    more = True
    while more:
        more = False
        for atom, rate in s.rates.items():
            if atom not in carried and _atoms_in(rate) <= carried | s.fixed:
                carried.add(atom)
                more = True
    return carried >= s.rates.keys()


def test_what_a_joined_carries_is_found_in_one_pass_and_is_what_passes_found() -> None:
    chooser = random.Random(12_900)
    for _ in range(2_000):
        size = chooser.randrange(1, 9)
        atoms = [Atom("unknown", f"x{n}") for n in range(size)] + [
            Atom("root", of={((0, 1),): Fraction(1)})
        ]
        moving = set(chooser.sample(range(size), chooser.randrange(0, size + 1)))
        fixed = set(range(size)) - moving if chooser.random() < 0.5 else set()
        rates: dict[int, Polynomial] = {}
        for atom in sorted(moving):
            leans = sorted(chooser.sample(range(size + 1), 2))
            rates[atom] = {tuple((part, 1) for part in leans): Fraction(1), (): Fraction(1)}
            if chooser.random() < 0.3:
                rates[atom] = {(): Fraction(2)}
        s = Statement("joined", atoms, [], [], [], [], [], rates, fixed)
        followed = set(chooser.sample(range(size + 1), chooser.randrange(0, size + 2)))
        assert _carried_by_links(s, set(followed)) == _carried_as_before(s, set(followed))
    # A chain of rates, each leaning on the next: one pass, and not one for each link of it.
    long = 2_000
    atoms = [Atom("unknown", f"x{n}") for n in range(long)]
    chain: dict[int, Polynomial] = {n: {((n + 1, 1),): Fraction(1)} for n in range(long - 1)}
    s = Statement("joined", atoms, [], [], [], [], [], chain, {long - 1})
    assert spent(_carried_by_links, s, set())[1] < 1_000 * long


def test_an_integral_over_a_cycle_adds_and_divides_its_numbers_charged() -> None:
    big = Fraction(2**300 + 1, 7)
    rate = {((0, 2), (1, 1)): big, ((1, 1),): Fraction(1), (): Fraction(3)}
    found, units = spent(_integral_over_cycle, rate, 0, 2)
    assert found == {((1, 1), (2, 3)): big / 3, ((1, 1), (2, 1)): Fraction(1), ((2, 1),): 3}
    assert units >= _pass_work(rate) + _number_work(big, 3) + _number_work(0, big / 3)


# --- Laws. ---------------------------------------------------------------------------------------


def _core_law(name: str, **more: Any) -> dict[str, Any]:
    """A law of the core, with a source and nothing to prove."""
    return {
        "name": name,
        "file": "",
        "standing": "core",
        "source": "a book",
        "atoms": [],
        "parameters": [],
        "range": [],
        "claim": None,
        "uses": [],
        "ranges": [],
        "proof": [],
        **more,
    }


def _with_laws(*laws: Any) -> dict[str, Any]:
    return {"format": 2, "theorems": [], "statements": [], "laws": list(laws)}


def test_each_law_is_checked_with_a_budget_of_its_own_and_recorded(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    seen: list[Any] = []

    def look(data: Any) -> Any:
        seen.append(_current())
        return _read_atoms(data)

    monkeypatch.setattr(laws, "_read_atoms", look)
    first, second = _core_law("first"), _core_law("second", source="another " * 50)
    whole = _Budget(10**12, _TOO_MUCH)
    with recording() as found, _opened(whole):
        checked = certificates.check(_with_laws(first, second))
    assert not checked.problems and checked.laws == [("first", "core"), ("second", "core")]
    assert [budget.why for budget in seen] == [_LAW_TOO_MUCH, _LAW_TOO_MUCH]
    assert [budget.allowance for budget in seen] == [
        _allowance(_statement_bytes(first)),
        _allowance(_statement_bytes(second)),
    ]
    assert all(budget.parent is whole for budget in seen)
    assert [(one.kind, one.number, one.allowance) for one in found] == [
        ("law", 0, seen[0].allowance),
        ("law", 1, seen[1].allowance),
    ]


def test_a_law_nested_deeper_than_a_statement_may_is_refused_as_it_is_read() -> None:
    deep: Any = []
    for _ in range(200):
        deep = [deep]
    checked = certificates.check(_with_laws(_core_law("deep", atoms=deep)))
    assert checked.problems == ["a statement nests at most 200 levels deep"]
    shallow: Any = []
    for _ in range(198):
        shallow = [shallow]
    assert certificates.check(_with_laws(_core_law("shallow", atoms=shallow))).problems != [
        "a statement nests at most 200 levels deep"
    ]


# --- Tubes. --------------------------------------------------------------------------------------


def _tube(terms: int, many: int, number: int = 3) -> Tube:
    """A tube of `terms` terms, each a power of one of s1 ... s_many, and time to its power."""
    found = {(0,) * (many + 1): 0}
    for n in range(terms):
        powers = [n % 3] + [0] * many
        powers[1 + n % many] = 1 + n // (3 * many)
        found[tuple(powers)] = number + n
    return Tube(found, 1, 2**40)


def test_a_product_of_tubes_charges_each_pair_of_terms_before_it_is_made() -> None:
    a, b = _tube(30, 4), _tube(40, 4)
    most = [10, 100, 4]
    found, units = spent(a.times, b, most)
    assert found == a.times(b, most)
    # Each pair of terms, its powers and its numbers.
    assert units >= (len(a.terms) - 1) * (len(b.terms) - 1) * (_TERM + 5)
    assert refused_within(units // 2, a.times, b, most) == _TOO_MUCH


def test_a_product_of_tubes_may_not_make_more_than_a_statement_may_hold() -> None:
    a, b = _tube(300, 4), _tube(300, 4)
    most = [10, 1000, 4]
    full = _Budget(10**12, _TOO_MUCH)
    full.keep(_MOST_HELD - 10_000)
    with _opened(full), pytest.raises(_TooMuchWork) as refused:
        a.times(b, most)
    assert str(refused.value) == _KEPT_TOO_LARGE
    assert len(a.times(b, most).terms) * 6 > 10_000


def test_a_public_method_of_a_tube_takes_an_allowance_of_its_own() -> None:
    huge = _tube(2_000, 4)
    with pytest.raises(_TooMuchWork) as refused:
        huge.times(huge, [10, 10**6, 4])
    assert str(refused.value) == _CALL_TOO_MUCH
    with unbounded():
        assert huge.size() == sum(map(abs, huge.terms.values()))


# --- Numbers the same for all, and the public methods of runs. ---------------------------------


def _value_as_before(s: Statement, formula: Polynomial, values: dict[int, Fraction]) -> Fraction:
    """`same_for_all._value_at` as it was: each atom worked out again for each way down to it, in
    calls."""

    def total(of: Polynomial) -> Fraction:
        found = Fraction(0)
        for monomial, number in of.items():
            term = number
            for atom, power in monomial:
                term *= value(atom) ** power
            found += term
        return found

    def value(atom: int) -> Fraction:
        one = s.atoms[atom]
        if one.kind in ("unknown", "whole"):
            if atom not in values:
                raise Refused("the witness gives no value to what a number is made of")
            return values[atom]
        below = total(one.of)
        if below == 0:
            raise Refused("a formula of a number has no value at the witness")
        return 1 / below

    return total(formula)


def _outcome(call: Callable[..., Any], *arguments: Any) -> Any:
    try:
        return call(*arguments)
    except Refused as refused:
        return str(refused)


def test_a_number_at_a_witness_works_each_atom_out_once_with_the_same_value() -> None:
    chooser = random.Random(121)
    for _ in range(300):
        atoms = [Atom("unknown", f"x{n}") for n in range(3)]
        for _ in range(chooser.randrange(1, 8)):
            parts = chooser.sample(range(len(atoms)), min(len(atoms), 2))
            of: Polynomial = {
                ((part, chooser.randrange(1, 3)),): Fraction(chooser.randrange(-2, 3))
                for part in parts
            }
            of[()] = Fraction(chooser.randrange(-2, 3))
            atoms.append(Atom("inverse", of=of))
        values = {n: Fraction(chooser.randrange(-3, 4)) for n in range(3) if chooser.random() < 0.9}
        s = Statement("numbers", atoms, [], [], [], [], [], {}, set())
        formula = {((len(atoms) - 1, 1),): Fraction(1), ((0, 1),): Fraction(2)}
        assert _outcome(_value_at, s, formula, values) == _outcome(
            _value_as_before, s, formula, values
        )
    # A chain of one over a formula of the one before, in which each is twice: as many ways down
    # to the first as 2 to the length, but each atom is worked out once, with no call in a call.
    atoms = [Atom("unknown", "x")]
    for n in range(4_095):
        twice: Polynomial = {((n, 1),): Fraction(0), ((n, 2),): Fraction(0), (): Fraction(1)}
        atoms.append(Atom("inverse", of=twice))
    s = Statement("numbers", atoms, [], [], [], [], [], {}, set())
    found, units = spent(_value_at, s, {((4_095, 1),): Fraction(1)}, {0: Fraction(1)})
    assert found == 1 and units < 4_096 * 1_000


def test_each_public_method_of_a_run_and_of_what_it_places_takes_an_allowance_of_its_own() -> None:
    methods: list[object] = [Run.__init__, Run.go, Run.last, Run.fact, Run.read, Run.same]
    methods += [Placed.__init__, Placed.put, Placed.ask_for, Placed.ask_for_premises]
    methods += [Placed.ask_for_bounds, Tube.plus, Tube.times, Tube.size, Tube.least, Tube.at]
    methods += [Tube.when, Tube.slope]
    for method in methods:
        assert hasattr(method, "__wrapped__"), method
    many = [Atom("unknown", f"x{n}") for n in range(600_000)]
    with pytest.raises(_TooMuchWork) as refused:
        Run(many, [])
    assert str(refused.value) == _CALL_TOO_MUCH


def test_a_product_of_tubes_may_have_a_tube_with_no_term() -> None:
    """The prover makes tubes of no term, and multiplies them: the charge asks either for the
    powers of a term."""
    other = _tube(3, 2)
    empty = Tube({}, 0, other.one)
    assert empty.times(other, [3, 3, 1]) == other.times(empty, [3, 3, 1]) == empty


def test_a_sum_of_products_passes_over_zeros_and_is_the_same_sum() -> None:
    chooser = random.Random(97)
    for _ in range(500):
        pairs = [
            (
                Fraction(chooser.randrange(-3, 4), chooser.randrange(1, 4)),
                Fraction(chooser.randrange(-2, 3)),
            )
            for _ in range(chooser.randrange(0, 12))
        ]
        found, units = spent(_dot, pairs)
        assert found == sum((x * y for x, y in pairs), Fraction())
        # Each product, and each sum, of a pair with no zero in it.
        total, charged = Fraction(), 0
        for x, y in pairs:
            if x and y:
                charged += _number_work(x, y) + _number_work(total, x * y)
                total += x * y
        assert units == charged

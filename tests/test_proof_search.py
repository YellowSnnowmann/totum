"""The search for proofs: what it finds, what it still refuses, and what it does first."""

import itertools
import json
import random
from collections.abc import Iterator
from fractions import Fraction
from textwrap import dedent
from typing import Any

import pytest

from totum import ChemError, certificates, given, prover, quantity, show, unknown
from totum.checking.checker import check
from totum.checking.evidence import gather
from totum.prover import nothing_given, polynomials
from totum.prover.core import search as prover_search
from totum.prover.polynomials import Polynomial, solve_nonnegative
from totum.prover.witness.book import Book


@pytest.fixture(autouse=True)
def _inside_a_claim(request: pytest.FixtureRequest) -> Iterator[None]:
    """`given` is refused outside a claim, so each test is the body of one."""
    with gather("a test", request.function.__code__), nothing_given():
        yield


HEAD = """
from totum import *
x, y, z = unknown("x"), unknown("y"), unknown("z")
a, b, c, d = unknown("a"), unknown("b"), unknown("c"), unknown("d")
v, w = unknown("v", "m/s"), unknown("w", "m/s")
m = unknown("m", "kg", above=0)
"""


def checked(body: str) -> list[str]:
    """What is wrong with a program, to the checker or to the second checker of its proofs."""
    result = check(dedent(HEAD) + dedent(body), "proofs.totum.py")
    if not result.ok:
        return [problem.message for problem in result.problems]
    book = Book()
    for one in result.theorems:
        assert book.add(one)
    return certificates.check(json.loads(json.dumps(book.data()))).problems


def one(claim: str, known: str = "") -> list[str]:
    """The same for one theorem that returns this claim, with something given or not."""
    inside = f"with given({known}):\n        return {claim}" if known else f"return {claim}"
    return checked(f"@theorem\ndef it():\n    {inside}\n")


# --- Products of what is given. ---


def test_two_numbers_below_zero_have_a_product_above_it() -> None:
    x, y, z = unknown("x"), unknown("y"), unknown("z")
    with given(x <= 0, y < 0):
        assert show(x * y >= 0)
        with pytest.raises(ChemError, match="it fails for x = 0"):
            show(x * y > 0)
    with given(x < 0, y < 0):
        assert show(x * y > 0)
        assert show(x**3 * y > 0)
        assert show(x**3 * y**2 < 0)
    with given(x < 0, y < 0, z < 0):
        assert show(x * y * z < 0)


def test_a_number_below_another_that_is_below_zero_is_below_zero() -> None:
    x, y = unknown("x"), unknown("y")
    with given(x < y, y < 0):
        assert show(x * y > 0)


def test_two_given_facts_are_multiplied_whatever_they_are_about() -> None:
    a, b, c, d = (unknown(name) for name in "abcd")
    with given(a >= b, c >= d):
        assert show((a - b) * (c - d) >= 0)
        with pytest.raises(ChemError, match="it fails for"):
            show((a - b) * (c + d) >= 0)


def test_charges_of_one_sign_push_each_other_away() -> None:
    q, p = unknown("q", "C"), unknown("p", "C")
    with given(q < quantity("0 C"), p < quantity("0 C")):
        assert show(q * p > quantity("0 C^2"))


# --- What is given as not zero, and as equal. ---


def test_the_square_of_what_is_not_zero_is_above_zero() -> None:
    x, y = unknown("x"), unknown("y")
    with given(x != 0):
        assert show(x**2 > 0)
        assert show(x**4 > 0)
        with pytest.raises(ChemError, match="it fails for"):
            show(x**3 > 0)
    with given(x != y):
        assert show((x - y) ** 2 > 0)
    with pytest.raises(ChemError, match="it fails for x = 0"):
        show(x**2 > 0)


def test_what_moves_has_energy() -> None:
    v, m = unknown("v", "m/s"), unknown("m", "kg", above=0)
    with given(v != quantity("0 m/s")):
        assert show(m * v**2 / 2 > quantity("0 J"))


def test_what_is_not_zero_under_a_line_has_a_square_above_zero() -> None:
    x, y = unknown("x"), unknown("y")
    with given(y > 0), given(x / y != 0):
        assert show(x**2 > 0)


def test_what_is_given_as_equal_is_put_in_for_either_side() -> None:
    x, y, z = unknown("x"), unknown("y"), unknown("z")
    with given(x == y):
        assert show(x**2 == y**2)
        assert show(x * z == y * z)
        with pytest.raises(ChemError, match="it fails for"):
            show(x**2 == y)
    with given(x == y + 1):
        assert show(x**2 == y**2 + 2 * y + 1)
    with given(x >= y, y >= x):
        assert show(x * z == y * z)


def test_equal_speeds_give_equal_energies() -> None:
    v, w, m = unknown("v", "m/s"), unknown("w", "m/s"), unknown("m", "kg", above=0)
    with given(v == w):
        assert show(m * v**2 / 2 == m * w**2 / 2)


# --- Squares of sums. ---


def test_a_square_of_three_terms_is_found() -> None:
    x, y, z = unknown("x"), unknown("y"), unknown("z")
    assert show((x + y + z) ** 2 >= 0)
    assert show((x + y + z) ** 2 + 1 > 0)
    assert show(2 * x**2 + 2 * y**2 + z**2 + 2 * x * z + 2 * y * z >= 0)
    with pytest.raises(ChemError, match="it fails for"):
        show((x + y + z) ** 2 > 0)


def test_a_number_left_beside_a_square_keeps_the_claim_above_zero() -> None:
    """The number is the last to go into a square, so that what is left of it is above zero."""
    x, y, z = unknown("x"), unknown("y"), unknown("z")
    assert show((3 * x + z - 1) ** 2 + 2 > 0)
    assert show(2 * (y - z - 2) ** 2 + 3 * (y - z) ** 2 > 0)
    with given(z > y):
        assert show((z + 3 * y - x + 3) ** 2 + (z + y) ** 2 + z - y > 0)


def test_a_square_of_four_lengths_is_found() -> None:
    lengths = [unknown(name, "m") for name in "rstu"]
    assert show(sum(lengths) ** 2 >= quantity("0 m^2"))


def test_what_is_left_beside_the_squares_is_searched_for() -> None:
    x, y, z = unknown("x"), unknown("y"), unknown("z")
    with given(x > 0):
        assert show((x + y + z) ** 2 + x > 0)
        assert show((x + y + z) ** 2 + x * y**2 >= 0)
        with pytest.raises(ChemError):
            show((x + y + z) ** 2 + y > 0)


def test_the_triangle_inequality_for_three_follows_from_the_one_for_two() -> None:
    assert not checked(
        """
        @theorem
        def two():
            return show(abs(a) + abs(b) >= abs(a + b))

        @theorem
        def three():
            return show(
                abs(x) + abs(y) + abs(z) >= abs(x + y + z),
                using=[two.where([(a, x), (b, y)]), two.where([(a, x + y), (b, z)])],
            )
        """
    )


# --- What is searched first. ---


def sizes_of_programs(monkeypatch: pytest.MonkeyPatch) -> list[int]:
    """How many columns each linear program has that the search asks for from now on."""
    seen: list[int] = []
    solve = solve_nonnegative

    def noted(
        columns: list[Polynomial], target: Polynomial, preferred: list[bool]
    ) -> list[Fraction] | None:
        seen.append(len(columns))
        return solve(columns, target, preferred)

    monkeypatch.setattr(prover_search, "solve_nonnegative", noted)
    return seen


def long_searches(monkeypatch: pytest.MonkeyPatch) -> list[Polynomial]:
    """The goal of each long search from now on."""
    seen: list[Polynomial] = []
    searched = prover._searched

    def noted(goal: Polynomial, *rest: Any, **how: Any) -> Any:
        if not how.get("quick"):
            seen.append(goal)
        return searched(goal, *rest, **how)

    monkeypatch.setattr(prover_search, "_searched", noted)
    return seen


def test_a_division_that_is_given_does_not_hold_up_a_goal_without_one(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The goal needs the rule for roots, which is not tried on the form with a name for 1 / y."""
    x, y = unknown("x"), unknown("y")
    with given(y < 0), given(x / y <= 2):
        seen = sizes_of_programs(monkeypatch)
        assert show(abs(x) + abs(y) >= abs(x + y))
    assert max(seen) < prover._COLUMNS


def test_a_claim_that_fails_in_a_case_gets_no_long_search(monkeypatch: pytest.MonkeyPatch) -> None:
    """Twenty tries find no such case here, and four hundred do."""
    x, y, z = unknown("x"), unknown("y"), unknown("z")
    with given(2 * z + y + x > 0, 2 * x + 2 * z < 0):
        seen = long_searches(monkeypatch)
        with pytest.raises(ChemError, match="it fails for"):
            show(3 * y**2 - (2 * x + 2 * z) + 2 * (2 * x + y + z) ** 2 == 0)
    assert not seen


def test_schurs_inequality_is_shown() -> None:
    a, b, c = (unknown(name, above=0) for name in "abc")
    assert show(a * (a - b) * (a - c) + b * (b - a) * (b - c) + c * (c - a) * (c - b) >= 0)


# --- Single cases. ---


def test_a_case_is_found_in_a_narrow_gap() -> None:
    w = unknown("w")
    with given(*(w - n > 0 for n in range(30))):
        with pytest.raises(ChemError, match=r"it fails for w = 30$"):
            bool(w - 30 > 0)
        assert w - 29 > 0
    with given(w > 29, w <= 30):
        assert show(w**2 > 841)


def test_a_case_is_found_when_claims_tie_two_names_together() -> None:
    """Drawing the names apart, or reading one at a time, never meets a claim about both."""
    x, y = unknown("x"), unknown("y")
    assert prover._a_case([x + y == 5, x - y == 1]) is not None
    # The same system as brackets: a thin band, not a point, so it is not exactness that was wrong.
    near = Fraction(1, 100)
    band = [x + y > 5 - near, x + y < 5 + near, x - y > 1 - near, x - y < 1 + near]
    assert prover._a_case(band) is not None
    z = unknown("z")
    assert prover._a_case([x + y + z == 6, x - y == 0, z - y == 1]) is not None
    # Claims that disagree still have no case, however they are written.
    assert prover._a_case([x + y == 5, x + y == 6]) is None
    assert prover._a_case([x + y > 5, x + y < 4]) is None


def test_a_gap_that_is_closed_has_no_case() -> None:
    w = unknown("w", above=0)
    with pytest.raises(ChemError, match="no case was found"), given(w > 29, w < 29):
        pass
    with pytest.raises(ChemError, match="no case was found"), given(w <= 0):
        pass


def test_a_case_is_worked_out_from_what_is_given_as_equal() -> None:
    """Numbers drawn at random never meet three equalities between products."""
    pressure, volume, later, wider = (unknown(name, above=0) for name in ("P1", "V1", "P2", "V2"))
    amount, constant, heat = (unknown(name, above=0) for name in "nRT")
    gas = amount * constant * heat
    with given(pressure * volume == gas, later * wider == gas, wider == 2 * volume):
        assert show(later * wider == pressure * volume)
        assert show(later == pressure / 2)
    x, y = unknown("x"), unknown("y")
    with given(x**2 + y == 7, x == 3):
        assert show(y == -2)


def test_a_case_that_is_worked_out_still_has_to_fit() -> None:
    x, y = unknown("x", above=0), unknown("y", above=0)
    with pytest.raises(ChemError, match="no case was found"), given(x + y == 0):
        pass


# --- The linear programs. ---


def adds_up(columns: list[Polynomial], target: Polynomial, shares: list[Fraction]) -> bool:
    total: dict[Any, Fraction] = {}
    for share, column in zip(shares, columns, strict=True):
        for monomial, number in column.items():
            total[monomial] = total.get(monomial, Fraction(0)) + share * number
    return {monomial: number for monomial, number in total.items() if number} == dict(target)


def a_column(chance: random.Random, rows: int) -> Polynomial:
    numbers = [Fraction(chance.randint(-3, 3), chance.randint(1, 4)) for _ in range(rows)]
    return {((row, 1),): number for row, number in enumerate(numbers) if number}


def test_shares_add_up_to_the_target_exactly() -> None:
    chance = random.Random(0)
    for _ in range(200):
        columns = [a_column(chance, 5) for _ in range(chance.randint(1, 9))]
        mixed = [Fraction(chance.randint(0, 3), chance.randint(1, 3)) for _ in columns]
        target: Polynomial = {}
        for share, column in zip(mixed, columns, strict=True):
            for monomial, number in column.items():
                target = {**target, monomial: target.get(monomial, Fraction(0)) + share * number}
        target = {monomial: number for monomial, number in target.items() if number}
        shares = solve_nonnegative(columns, target, [False] * len(columns))
        assert shares is not None and min(shares, default=Fraction(0)) >= 0
        assert adds_up(columns, target, shares)


def test_no_shares_are_found_where_there_are_none() -> None:
    """Farkas: if some weights make every column at most zero and the target above it, none fit."""
    chance = random.Random(1)
    found = 0
    for _ in range(300):
        columns = [a_column(chance, 3) for _ in range(chance.randint(1, 5))]
        target = a_column(chance, 3)
        if not target or set(target) - set().union(*columns):
            continue
        shares = solve_nonnegative(columns, target, [False] * len(columns))
        weights = itertools.product(range(-3, 4), repeat=3)
        against = any(
            all(sum(w[m[0][0]] * n for m, n in column.items()) <= 0 for column in columns)
            and sum(w[m[0][0]] * n for m, n in target.items()) > 0
            for w in weights
        )
        if shares is None:
            found += 1
        else:
            assert not against and adds_up(columns, target, shares)
            assert min(shares) >= 0
    assert found > 50


def test_a_preferred_column_gets_a_share_if_it_can() -> None:
    one_x: Polynomial = {((0, 1),): Fraction(1)}
    half_x: Polynomial = {((0, 1),): Fraction(1, 2)}
    assert solve_nonnegative([one_x, half_x], one_x, [False, True]) == [Fraction(0), Fraction(2)]
    assert solve_nonnegative([one_x, half_x], one_x, [True, False]) == [Fraction(1), Fraction(0)]
    minus_x: Polynomial = {((0, 1),): Fraction(-1)}
    assert solve_nonnegative([minus_x, half_x], one_x, [True, False]) == [Fraction(0), Fraction(2)]
    assert solve_nonnegative([minus_x], one_x, [True]) is None


def test_shares_stay_exact_with_large_and_small_numbers() -> None:
    large, small = Fraction(10**30 + 1, 3), Fraction(7, 10**30 + 9)
    row, other = ((0, 1),), ((1, 1),)
    columns: list[Polynomial] = [{row: large, other: small}, {row: small, other: -large}]
    target: Polynomial = {row: large + 2 * small, other: small - 2 * large}
    assert solve_nonnegative(columns, target, [False, False]) == [Fraction(1), Fraction(2)]


@pytest.mark.parametrize("size", [2**20, 2**40, 2**62 - 1, 2**62, 2**63 - 1, 2**63, 2**70])
def test_shares_stay_exact_where_rows_outgrow_the_slots_they_are_packed_in(size: int) -> None:
    """Rows are packed in slots of 64 bits while they fit, and taken out of each other while that
    still fits. Entries near the edge, and steps that cross it, give exact shares all the same."""
    chance = random.Random(size)
    for _ in range(20):
        columns: list[Polynomial] = []
        for _ in range(chance.randint(2, 7)):
            numbers = {((row, 1),): Fraction(chance.randint(-size, size)) for row in range(4)}
            columns.append({monomial: number for monomial, number in numbers.items() if number})
        mixed = [Fraction(chance.randint(0, 3), chance.randint(1, 3)) for _ in columns]
        target: dict[Any, Fraction] = {}
        for share, column in zip(mixed, columns, strict=True):
            for monomial, number in column.items():
                target[monomial] = target.get(monomial, Fraction(0)) + share * number
        target = {monomial: number for monomial, number in target.items() if number}
        shares = solve_nonnegative(columns, target, [False] * len(columns))
        assert shares is not None and min(shares) >= 0
        assert adds_up(columns, target, shares)


@pytest.mark.parametrize("bits", [16, 32, 64])
def test_a_packed_row_keeps_each_entry_up_to_the_edge_of_its_slot(bits: int) -> None:
    code = polynomials._CODES[[16, 32, 64].index(bits)]
    edge = 2 ** (bits - 1) - 1
    inner = 2 ** (bits // 2 - 1)  # Across the slot's own halves: 2^31 in a slot of 64 bits.
    numbers = [edge, -edge, 0, 1, -1, inner, -inner - 1, edge - 1, -edge + 1]
    packing = polynomials._packing(code, len(numbers))
    assert packing.slot == bits and packing.half == edge + 1
    row = polynomials._row(numbers, packing)
    assert row.packed is not None and row.bound == edge
    assert polynomials._unpacked(row.packed, packing) == numbers
    wider = polynomials._packing(code, 10)
    assert polynomials._row([*numbers, edge + 1], wider).packed is None
    assert polynomials._row([-(edge + 1)], polynomials._packing(code, 1)).packed is None


# --- The second checker, which has no new rule for any of this. ---


@pytest.mark.parametrize(
    ("known", "claim"),
    [
        ("x <= 0, y < 0", "show(x * y >= 0)"),
        ("x < 0, y < 0, z < 0", "show(x * y * z < 0)"),
        ("a >= b, c >= d", "show((a - b) * (c - d) >= 0)"),
        ("x != 0", "show(x**2 > 0)"),
        ("x != y", "show((x - y) ** 2 > 0)"),
        ("v != quantity('0 m/s')", "show(m * v**2 / 2 > quantity('0 J'))"),
        ("x == y", "show(x**2 == y**2)"),
        ("x == y + 1", "show(x**2 == y**2 + 2 * y + 1)"),
        ("v == w", "show(m * v**2 / 2 == m * w**2 / 2)"),
        ("", "show((x + y + z) ** 2 >= 0)"),
        ("", "show((a + b + c + d) ** 2 + 1 > 0)"),
        ("x > 0", "show((x + y + z) ** 2 + x > 0)"),
    ],
)
def test_the_second_checker_takes_what_is_found(known: str, claim: str) -> None:
    assert not one(claim, known)


def test_the_second_checker_takes_a_division_that_is_not_zero() -> None:
    assert not checked(
        """
        @theorem
        def it():
            with given(y > 0), given(x / y != 0):
                return show(x**2 > 0)
        """
    )


def test_the_second_checker_refuses_a_square_of_what_may_be_zero() -> None:
    """The step that a given `!=` is written with is refused for a given `>=`."""
    result = check(
        dedent(HEAD)
        + "@theorem\ndef it():\n    with given(x != 0):\n        return show(x**2 > 0)\n",
        "proofs.totum.py",
    )
    book = Book()
    assert result.ok and book.add(result.theorems[0])
    data = json.loads(json.dumps(book.data()))
    assert not certificates.check(data).problems
    [statement] = data["statements"]
    statement["given"] = [[">=", polynomial] for _, polynomial in statement["given"]]
    for proof in statement["proofs"]:
        for step in proof:
            if step[0] == "given":
                step[1] = ">="
    # The witness of `x != 0` may be below zero. Give `x >= 0` one that meets it, so the file is
    # refused for the square and not for its witness.
    statement["witness"] = [[atom, "1"] for atom, _ in statement["witness"]]
    assert certificates.check(data).problems == ["it: that may be zero"]


# --- No claim that is false may be shown. ---

GRID = [Fraction(n, 2) for n in range(-6, 7)]


def a_form(chance: random.Random) -> str:
    names = chance.sample("xy", chance.choice((1, 2)))
    terms = [f"{chance.choice((1, 2, -1, -2))} * {name}" for name in names]
    return "(" + " + ".join([*terms, *(["1"] if chance.random() < 0.3 else [])]) + ")"


def test_what_is_shown_of_random_claims_holds_in_every_case_tried() -> None:
    """Claims made of what is given, and often spoilt. Each one shown is tried on fractions."""
    chance = random.Random(4)
    names = {name: unknown(name) for name in "xy"}
    shown = cases = 0
    for _ in range(100):
        kinds = [chance.choice((">=", ">", "<=", "<", "==", "!=")) for _ in range(2)]
        forms = [a_form(chance) for _ in kinds]
        known = [f"{form} {kind} 0" for form, kind in zip(forms, kinds, strict=True)]
        sign = "- " if sum(kind in ("<=", "<") for kind in kinds) % 2 else ""
        goal = sign + " * ".join(forms)
        if chance.random() < 0.5:
            goal += f" + {chance.choice((1, -1))} * {a_form(chance)}**2"
        goal += f" {chance.choice(('>=', '>', '=='))} 0"
        try:
            with given(*(eval(text, {}, names) for text in known)):
                show(eval(goal, {}, names))
        except ChemError:
            continue
        shown += 1
        for values in itertools.product(GRID, repeat=2):
            case = dict(zip("xy", values, strict=True))
            if all(eval(text, {}, case) for text in known):
                cases += 1
                assert eval(goal, {}, case), (known, goal, case)
    assert shown >= 10 and cases >= 500

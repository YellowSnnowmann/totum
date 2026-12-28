"""Shorter ways to the same answers: the prover's linear programs and products of parts, and the
second checker's change of a formula.

Each is held here to the longer way that it stands for, on random input: answer for answer, with
the order of terms, and with the work that the second checker spends (ADR 129).
"""

import random
from collections.abc import Iterator
from fractions import Fraction
from functools import lru_cache
from typing import Any

import pytest

from totum.certificates.atoms import Atom
from totum.certificates.formulas import _Budget, _change
from totum.certificates.polynomials import _powers_of
from totum.certificates.work import _opened
from totum.prover import polynomials
from totum.prover.core import arithmetic
from totum.prover.core.arithmetic import _multiply, _power, _written_out
from totum.prover.core.state import _PLAIN, _names
from totum.prover.core.unknowns import _expanded, _expanded_terms, _named
from totum.prover.polynomials import Monomial, Polynomial, add, constant, solve_nonnegative
from totum.prover.proofs import _Fact


def random_polynomial(
    choose: random.Random, names: list[int], terms: int, power: int, size: int = 9
) -> dict[Monomial, Fraction]:
    """A polynomial in some of these names, with numbers up to `size` over small ones."""
    found: dict[Monomial, Fraction] = {}
    for _ in range(choose.randint(0, terms)):
        powers = {
            choose.choice(names): choose.randint(1, power) for _ in range(choose.randint(0, 3))
        }
        monomial = tuple(sorted(powers.items()))
        number = Fraction(choose.randint(-size, size), choose.choice([1, 1, 2, 3, 7]))
        found[monomial] = found.get(monomial, Fraction(0)) + number
    return {monomial: number for monomial, number in found.items() if number}


# --- The linear programs of the search. ---


def random_program(
    choose: random.Random,
) -> tuple[list[Polynomial], Polynomial, list[bool]]:
    """Columns, a target and the columns preferred, with numbers small and large. Half of the
    targets are some of the columns, so that there is an answer; a column may hold a zero."""
    size = choose.choice([3, 3, 9, 10**4, 10**9, 10**25])
    names = list(range(choose.randint(1, 6)))
    columns: list[Polynomial] = []
    for _ in range(choose.randint(1, 18)):
        column = random_polynomial(choose, names, 5, 2, size)
        if column and choose.random() < 0.1:
            column[next(iter(column))] = Fraction(0)
        columns.append(column)
    if choose.random() < 0.5:
        target: Polynomial = {}
        for some in columns:
            target = add(target, some, Fraction(choose.randint(0, 3), choose.randint(1, 4)))
    else:
        target = random_polynomial(choose, names, 6, 2, size)
    return columns, target, [choose.random() < 0.3 for _ in columns]


@pytest.mark.parametrize("seed", range(3))
def test_a_table_read_by_columns_is_the_table_read_entry_by_entry(seed: int) -> None:
    """Each row of the first table, from the columns that have an entry in it, is the row of whole
    numbers that the textbook's row of fractions gives, with the target's sign taken out."""
    choose = random.Random(7100 + seed)
    for _ in range(300):
        columns, target, _preferred = random_program(choose)
        rows = sorted(set(target).union(*columns))
        if set(target) - set().union(*columns):
            continue
        width = len(columns)
        for row, entries in zip(rows, polynomials._by_row(columns, rows, target), strict=True):
            goal = target.get(row, Fraction(0))
            sign = -1 if goal < 0 else 1
            exact = [sign * column.get(row, Fraction(0)) for column in columns] + [sign * goal]
            assert polynomials._whole_sparse(entries, width + 1, sign) == polynomials._whole(exact)


@pytest.mark.parametrize("seed", range(3))
def test_the_gains_of_the_preferred_columns_are_those_of_their_fractions(seed: int) -> None:
    """The second round's gains, worked out in whole numbers, are the whole numbers with no common
    factor of the preferred columns less each preferred row over its own entry, in fractions."""
    choose = random.Random(7200 + seed)
    for _ in range(500):
        width = choose.randint(1, 9)
        preferred = [choose.random() < 0.5 for _ in range(width)]
        basis = choose.sample(range(width), choose.randint(0, width))
        lines = []
        for b in basis:
            line = [choose.randint(-50, 50) for _ in range(width + 1)]
            line[b] = choose.choice([-1, 1]) * choose.randint(1, 30)
            lines.append(line)
        wanted = [Fraction(int(p)) for p in preferred] + [Fraction(0)]
        for b, line in zip(basis, lines, strict=True):
            if preferred[b]:
                wanted = [w - Fraction(x, line[b]) for w, x in zip(wanted, line, strict=True)]
        gains = polynomials._preferred_gains(preferred, basis, lines)
        assert gains == polynomials._whole(wanted)


@pytest.mark.parametrize("seed", range(3))
def test_the_width_of_a_slot_changes_no_answer(seed: int, monkeypatch: pytest.MonkeyPatch) -> None:
    """Rows packed in slots of 16 bits first, and wider once one would not fit, give the answers of
    rows packed in slots of 64 bits from the start, and of rows not packed at all."""
    choose = random.Random(7300 + seed)
    programs = [random_program(choose) for _ in range(400)]
    answers = [solve_nonnegative(*program) for program in programs]
    assert any(answers) and None in answers
    for codes in ((polynomials._CODES[-1],), ("b",)):
        # A slot of 8 bits holds no entry of 2^7 or more, so nearly every row is a list.
        monkeypatch.setattr(polynomials, "_CODES", codes)
        assert [solve_nonnegative(*program) for program in programs] == answers


def test_a_table_is_packed_again_when_a_row_outgrows_its_slots(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """A program that starts in slots of 16 bits, and whose rows grow past 2^15 as it goes, is
    packed again in slots of 32 or 64 bits, and gives the answer of slots of 64 bits."""
    chosen: list[int] = []
    narrowest = polynomials._narrowest

    def noted(packings: list[polynomials._Packing], largest: int) -> polynomials._Packing:
        found = narrowest(packings, largest)
        chosen.append(found.slot)
        return found

    choose = random.Random(7400)
    widened = []
    for _ in range(300):
        program = random_program(choose)
        chosen.clear()
        with monkeypatch.context() as patch:
            patch.setattr(polynomials, "_narrowest", noted)
            answer = solve_nonnegative(*program)
        if chosen[:1] == [16] and len(chosen) > 1:
            widened.append((program, answer, list(chosen)))
    assert widened
    assert all(slots[1] > 16 for _, _, slots in widened)
    with monkeypatch.context() as patch:
        patch.setattr(polynomials, "_CODES", polynomials._CODES[-1:])
        assert all(solve_nonnegative(*program) == answer for program, answer, _ in widened)


def test_a_sum_and_a_product_are_the_numbers_of_the_sums_and_products_written_out() -> None:
    """`add` and `_multiply` give, term for term and in order, what `total.get(m, Fraction(0)) +
    scale * n` and `+ p * q` give, of the same kind: fractions from whole numbers, and zeros left
    out."""
    choose = random.Random(7450)

    def number() -> Any:
        return choose.choice(
            [Fraction(choose.randint(-4, 4), choose.randint(1, 3)), choose.randint(-3, 3)]
        )

    def any_polynomial() -> dict[Monomial, Any]:
        return {
            tuple(
                sorted(
                    {
                        choose.randint(0, 3): choose.randint(1, 2)
                        for _ in range(choose.randint(0, 2))
                    }.items()
                )
            ): number()
            for _ in range(choose.randint(0, 6))
        }

    for _ in range(3000):
        a, b = any_polynomial(), any_polynomial()
        scale: Any = choose.choice([1, 1, -1, 2, Fraction(1), Fraction(1, 2)])
        total = dict(a)
        for monomial, n in b.items():
            found = total.get(monomial, Fraction(0)) + scale * n
            if found:
                total[monomial] = found
            else:
                total.pop(monomial, None)
        assert [(m, n, type(n)) for m, n in add(a, b, scale).items()] == [
            (m, n, type(n)) for m, n in total.items()
        ]
        product: dict[Monomial, Any] = {}
        for one, p in a.items():
            for two, q in b.items():
                monomial = polynomials.times(one, two)
                product[monomial] = product.get(monomial, Fraction(0)) + p * q
        want = [(m, n, type(n)) for m, n in product.items() if n]
        got = _multiply(a, b)
        assert [(m, n, type(n)) for m, n in got.items()] == want


# --- Products of the parts of a search, and squares of roots written out. ---


@pytest.fixture
def roots() -> Iterator[list[int]]:
    """Four plain names, and four roots of polynomials in them and in the roots before."""
    plain = [_named(f"p{i}", _PLAIN).number for i in range(4)]
    made = list(plain)
    choose = random.Random(7500)
    for i in range(4):
        square = random_polynomial(choose, made, 3, 3) or constant(2)
        made.append(_named(f"r{i}", _PLAIN, square=square).number)
    yield made


def written_out_then(a: Polynomial) -> Polynomial:
    """`_written_out` as it was: each term written out with its number, and added to the sum."""
    result: Polynomial = {}
    for monomial, number in a.items():
        kept = [(x, n % 2 if _names[x].square is not None else n) for x, n in monomial]
        part: Polynomial = {tuple((x, n) for x, n in kept if n): number}
        for x, n in monomial:
            square = _names[x].square
            if square is not None and n > 1:
                part = written_out_then(_multiply(part, _power(square, n // 2)))
        result = add(result, part)
    return result


def test_squares_of_roots_are_written_out_as_before_term_for_term(roots: list[int]) -> None:
    """With roots of roots to every power, odd terms and numbers of every sign, the terms and their
    order are those of the code before, which added each term's part to a copy of the sum."""
    choose = random.Random(7600)
    for _ in range(3000):
        a = dict(random_polynomial(choose, roots, 8, 5))
        if choose.random() < 0.1:
            a[((roots[-1], -1),)] = Fraction(1)  # A root to a power below zero is not taken out.
            a[((roots[0], 2), (roots[1], 1))] = Fraction(0)
        assert list(_written_out(a).items()) == list(written_out_then(a).items())


def test_a_product_of_parts_is_kept_with_the_order_of_its_terms(roots: list[int]) -> None:
    """A part multiplied out is what the product gives afresh, in its order, whether it was kept
    or not; facts with the same terms in another order give their own order; and a change to what
    was given back is not kept."""
    choose = random.Random(7700)
    for _ in range(500):
        facts = tuple(
            _Fact(random_polynomial(choose, roots, 4, 2), False)
            for _ in range(choose.randint(0, 2))
        )
        squares = tuple(random_polynomial(choose, roots, 3, 2) for _ in range(choose.randint(0, 2)))
        number = Fraction(choose.randint(1, 5), choose.randint(1, 3))
        total = constant(number)
        for fact in facts:
            total = _multiply(total, fact.of)
        for square in squares:
            total = _multiply(total, _multiply(square, square))
        afresh = list(written_out_then(total).items())
        first = _expanded((number, facts, squares))
        assert list(first.items()) == afresh
        assert isinstance(first, dict)
        first[()] = Fraction(99)
        assert list(_expanded((number, facts, squares)).items()) == afresh
        turned = tuple(_Fact(dict(reversed(list(fact.of.items()))), False) for fact in facts)
        product = constant(number)
        for fact in turned:
            product = _multiply(product, fact.of)
        for square in squares:
            product = _multiply(product, _multiply(square, square))
        want = list(written_out_then(product).items())
        assert list(_expanded((number, turned, squares)).items()) == want


def test_what_is_kept_is_a_function_of_its_arguments_alone() -> None:
    """The kept products and terms take their arguments by place only, without defaults, as a
    cache needs (AGENTS.md)."""
    for kept in (_expanded_terms, arithmetic._written_out_one):
        assert isinstance(kept, type(lru_cache()(lambda: None)))
        code = kept.__wrapped__.__code__
        assert code.co_posonlyargcount == code.co_argcount
        assert kept.__wrapped__.__defaults__ is None


# --- The second checker's change of a formula. ---


def by_power_then(a: dict[Monomial, Fraction], atom: int) -> dict[int, Polynomial]:
    """`_by_power` as it was, but for its work: each term written again without the atom."""
    found: dict[int, dict[Monomial, Fraction]] = {}
    for monomial, number in a.items():
        power = dict(monomial).get(atom, 0)
        rest = tuple(pair for pair in monomial if pair[0] != atom)
        found.setdefault(power, {})[rest] = number
    return dict(found)


@pytest.mark.parametrize("seed", range(3))
def test_the_powers_of_an_atom_are_found_as_before_in_order(seed: int) -> None:
    """For every atom of a formula, and one that is not in it, its powers and their parts, in
    order, are those of the code before, also with an atom written twice in a term, or to the
    power 0 or below."""
    choose = random.Random(7800 + seed)
    for _ in range(3000):
        a: dict[Monomial, Fraction] = {}
        for _ in range(choose.randint(0, 10)):
            pairs = [
                (choose.randint(0, 5), choose.randint(1, 3)) for _ in range(choose.randint(0, 4))
            ]
            if choose.random() < 0.85:
                pairs = sorted(dict(pairs).items())
            elif pairs:
                pairs[0] = (pairs[0][0], choose.choice([0, -1]))
            a[tuple(pairs)] = Fraction(choose.randint(-9, 9), choose.randint(1, 4))
        atoms = {atom for monomial in a for atom, _ in monomial}
        for atom in (*sorted(atoms), 99):
            got, want = _powers_of(a, atom), by_power_then(a, atom)
            assert [(p, list(part.items())) for p, part in got.items()] == [
                (p, list(part.items())) for p, part in want.items()
            ]


def test_a_change_spends_a_pass_for_each_atom_that_moves() -> None:
    """The change of a formula spends, for each atom with a rate, one pass over the formula, as
    `_by_power` spends it, though the work of that pass is worked out once: the work of a waved,
    rooted formula in two unknowns is what it was before (by the code of main 6786611ea)."""
    atoms = [
        Atom("unknown", "x"),
        Atom("unknown", "y"),
        Atom("root", of={((0, 2),): Fraction(1), ((1, 1),): Fraction(3)}),
        Atom("sin", of={((0, 1),): Fraction(1, 2)}),
        Atom("cos", of={((0, 1),): Fraction(1, 2)}),
        Atom("inverse", of={((2, 1),): Fraction(1)}),
    ]
    formula = {
        ((0, 3), (2, 1)): Fraction(2),
        ((1, 2), (3, 2)): Fraction(-5, 3),
        ((2, 2), (4, 1)): Fraction(7),
        ((0, 1), (1, 1)): Fraction(1),
        (): Fraction(4),
    }
    rates: dict[int, dict[Monomial, Fraction]] = {
        0: {((1, 1),): Fraction(1)},
        1: {(): Fraction(-2)},
    }
    budget = _Budget(10**12, "too much")
    with _opened(budget):
        needed: set[int] = set()
        _change(atoms, formula, rates, needed)
    assert needed == {0, 1, 2, 3, 4, 5}
    assert budget.spent() == 3322

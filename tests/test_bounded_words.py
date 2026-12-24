"""What printing the words of a statement may cost, and how long the words may be (ADR 129).

The printer spends from the current budget before it joins each text: ten units for the text and
for each atom that it visits, and one for each character that it copies. It makes the words of
each atom once in a print, however many paths lead to the atom, so a print costs what it prints.
No text, and no statement's words in all, may be longer than 16,000,000 characters, and no number
in them may have more than 14,284 bits in its top or its bottom. The work of names is spent from
the budget too, and a statement that runs out of it there is told so with the words of the names'
own cap first. The formula of a name is read as every formula is: its numbers by the one reader of
numbers, and its powers at most 1,000.
"""

import json
import random
from dataclasses import replace
from fractions import Fraction
from textwrap import dedent
from typing import Any

import pytest

from totum import ChemError, certificates
from totum.certificates import lets, words
from totum.certificates.atoms import Atom
from totum.certificates.core import Polynomial, Refused
from totum.certificates.polynomials import _atom, _number, _says, _times
from totum.certificates.statements import Definition, Let, Statement
from totum.certificates.work import _Budget, _opened, _spend, _TooMuchWork
from totum.checking.checker import check
from totum.prover.witness.book import Book

Data = dict[str, Any]


def one(atom: int, power: int = 1, number: Fraction | int = 1) -> Polynomial:
    """One term: a number times an atom to a power."""
    return {((atom, power),): Fraction(number)}


def plus(*formulas: Polynomial) -> Polynomial:
    """A sum of formulas whose terms are all different."""
    total: Polynomial = {}
    for formula in formulas:
        total.update(formula)
    return total


def ladder(depth: int) -> list[Atom]:
    """x, y, and roots each of 1 and the squares of the two before it: the root at the top is
    reached on as many paths as a Fibonacci number."""
    atoms = [Atom("unknown", "x"), Atom("unknown", "y")]
    for _ in range(depth):
        a, b = len(atoms) - 1, len(atoms) - 2
        atoms.append(Atom("root", of=plus(one(b, 2), one(a, 2), _number(1))))
    return atoms


def per_path(atoms: list[Atom], atom: int) -> str:
    """The words of an atom of a ladder, made the long way, once for each path."""
    if atoms[atom].kind == "unknown":
        return atoms[atom].name
    return f"sqrt({per_path(atoms, atom - 2)}**2 + {per_path(atoms, atom - 1)}**2 + 1)"


def printed(atoms: list[Atom], *formulas: Polynomial, naming: Any = None) -> list[str]:
    """Some formulas in words, in one print, as `in_words` prints a statement's."""
    token = words._PRINTING.set(words._Print(atoms))
    try:
        return [words._formula_in_words(atoms, formula, naming) for formula in formulas]
    finally:
        words._PRINTING.reset(token)


def written(program: str) -> Data:
    """The proofs of a program, as another program would read them from a file."""
    result = check("from totum import *\n" + dedent(program), "words.totum.py")
    assert result.ok, [problem.message for problem in result.problems]
    book = Book()
    assert all([book.add(one) for one in result.theorems])
    found: Data = json.loads(json.dumps(book.data()))
    return found


def numbers_statement(atoms: list[Atom], *claims: Polynomial) -> Statement:
    """A statement of numbers that says that each formula is at least 0."""
    return Statement("numbers", atoms, [], [(">=", of) for of in claims], [], [], [], {}, set())


# --- The words of each atom, once in a print. ---


def test_each_atom_of_a_ladder_is_printed_once_however_many_paths_lead_to_it(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    atoms = ladder(20)
    made: list[int] = []
    real = words._atom_in_words

    def counted(atoms: Any, atom: int, naming: Any) -> Any:
        made.append(atom)
        return real(atoms, atom, naming)

    monkeypatch.setattr(words, "_atom_in_words", counted)
    [text] = printed(atoms, one(len(atoms) - 1))
    assert text == per_path(atoms, len(atoms) - 1)
    assert sorted(made) == list(range(2, len(atoms)))


def test_a_print_spends_what_it_prints_and_not_what_its_paths_would() -> None:
    """The top of a ladder of 22 roots prints 927,341 characters, and its first root is reached
    on 17,711 paths. Its print spends about twice what the roots' words hold, once for each root's
    formula and once for the root: not once for each path."""
    atoms = ladder(22)
    budget = _Budget(10**9, "too much")
    with _opened(budget):
        [text] = printed(atoms, one(len(atoms) - 1))
    made = sum(len(per_path(atoms, atom)) for atom in range(2, len(atoms)))
    assert len(text) == len(per_path(atoms, len(atoms) - 1))
    assert made < budget.spent() < 3 * made


def test_a_print_kept_past_its_cap_says_the_same_words() -> None:
    """With no room to keep the words of atoms, each is printed again where it is asked, as by the
    calls before: the same words, at the cost of each path."""
    atoms = ladder(16)
    kept, again = _Budget(10**9, "too much"), _Budget(10**9, "too much")
    with _opened(kept):
        first = printed(atoms, one(len(atoms) - 1), one(len(atoms) - 2))
    with pytest.MonkeyPatch.context() as patch, _opened(again):
        patch.setattr(words, "_MOST_KEPT", 0)
        second = printed(atoms, one(len(atoms) - 1), one(len(atoms) - 2))
    assert first == second
    assert again.spent() > 5 * kept.spent()


def _random_atoms(rng: random.Random) -> list[Atom]:
    """Unknowns, then atoms of the kinds that print what they are of, each of earlier atoms."""
    atoms = [Atom("unknown", name) for name in ("x", "y", "z")[: rng.randint(1, 3)]]
    for _ in range(rng.randint(1, 12)):
        kind = rng.choice(["sin", "cos", "exp", "log", "root", "inverse", "floor"])
        atoms.append(Atom(kind, of=_random_formula(rng, len(atoms))))
    return atoms


def _random_formula(rng: random.Random, atoms: int, terms: int = 3) -> Polynomial:
    """A formula of a few terms in the first `atoms` atoms."""
    found: Polynomial = {}
    for _ in range(rng.randint(1, terms)):
        factors = sorted(rng.sample(range(atoms), rng.randint(0, min(2, atoms))))
        monomial = tuple((atom, rng.randint(1, 2)) for atom in factors)
        found[monomial] = Fraction(rng.choice([1, -1, 2, -3]), rng.choice([1, 1, 2, 7]))
    return found


def test_the_words_of_atoms_kept_in_a_print_are_those_made_on_every_path() -> None:
    """On random atoms that share parts, random formulas and random names: one print that keeps
    the words of atoms, and one that keeps none, say the same, use the same names, list the same
    lines of names, and spend the same work of names."""
    rng = random.Random(129)
    for _ in range(300):
        atoms = _random_atoms(rng)
        names: list[Let] = []
        for j in range(rng.randint(0, 3)):
            expansion = _random_formula(rng, len(atoms), 2)
            if len(expansion) > 1 and all(one.expansion != expansion for one in names):
                names.append(Let(f"N{j}", expansion))
        formulas = [_random_formula(rng, len(atoms), 4) for _ in range(rng.randint(1, 4))]
        results = []
        for kept in (words._MOST_KEPT, 0):
            with pytest.MonkeyPatch.context() as patch:
                patch.setattr(words, "_MOST_KEPT", kept)
                naming = words._Names(len(atoms), names) if names else None
                texts = printed(atoms, *formulas, naming=naming)
                lines = naming.lines(atoms) if naming is not None else []
                used = naming.used if naming is not None else set()
                left = naming.work.left if naming is not None else 0
                results.append((texts, lines, used, left))
        assert results[0] == results[1]


def test_an_unknown_and_pi_print_with_no_step_of_their_own(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    atoms = [Atom("unknown", "x"), Atom("unknown", "y z"), Atom("pi"), Atom("whole", "n")]
    made: list[int] = []
    real = words._atom_in_words

    def counted(atoms: Any, atom: int, naming: Any) -> Any:
        made.append(atom)
        return real(atoms, atom, naming)

    monkeypatch.setattr(words, "_atom_in_words", counted)
    formula = plus(one(0, 2), one(1), one(2, 1, 3), one(3))
    assert printed(atoms, formula) == ["x**2 + (y z) + 3 * pi + n"]
    assert made == []


def test_what_a_wave_integral_is_of_is_not_printed(monkeypatch: pytest.MonkeyPatch) -> None:
    """Its words are its factor and its wave: what it is of, the factor times the wave, is never
    in them, so it is not printed, and no name is marked used for it."""
    t, k = Atom("unknown", "t"), Atom("unknown", "k")
    sine = Atom("sin", of=one(0))
    integral = Atom(
        "integral",
        of={((1, 1), (2, 1)): Fraction(1)},
        by=0,
        rates={0: _number(1)},
        at_from={0: {}},
        at_to={0: _number(1)},
        wave="sin",
        factor=one(1),
    )
    atoms = [t, k, sine, integral]
    asked: list[Polynomial] = []
    real = words._formula_steps

    def recorded(a: Any, naming: Any, atoms: Any) -> Any:
        asked.append(a)
        return real(a, naming, atoms)

    monkeypatch.setattr(words, "_formula_steps", recorded)
    assert printed(atoms, one(3)) == ["integral((k) * |sin(t)|, t, from 0 to 1)"]
    assert integral.of not in asked


# --- How long the words may be. ---


def test_a_text_longer_than_the_words_of_a_statement_may_be_is_refused_before_it_is_made(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setattr(words, "_MOST_WORDS", 50)
    atoms = ladder(4)
    assert len(printed(atoms, one(3))[0]) == 41
    with pytest.raises(_TooMuchWork) as caught:
        printed(atoms, one(4))  # 81 characters, of a formula of 75.
    assert (
        str(caught.value)
        == "the words of this statement would be longer than 16,000,000 characters"
    )


def test_formulas_printed_past_the_words_of_a_statement_in_all_are_refused(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Each formula is short enough, but together they are not: so the print stops at the one that
    passes the cap, before the lines are put together."""
    monkeypatch.setattr(words, "_MOST_WORDS", 100)
    atoms = ladder(4)
    with pytest.raises(_TooMuchWork, match="would be longer than"):
        printed(atoms, one(4), one(4), one(4))


def test_a_claim_said_twice_counts_once_among_the_words(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(words, "_MOST_WORDS", 100)
    atoms = ladder(4)
    s = numbers_statement(atoms, one(4), one(4), one(4))
    assert words.in_words(s) == [f"so: {per_path(atoms, 4)} >= 0"]


def test_the_lines_of_a_statement_longer_in_all_than_its_words_may_be_are_refused(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Each formula fits, but all the lines together, with the names of what never changes, do
    not."""
    names = [f"u{n}{'q' * 20}" for n in range(8)]
    atoms = [Atom("unknown", name) for name in names]
    claim = plus(*(one(n) for n in range(8)))
    s = replace(numbers_statement(atoms, claim), rule="tells", fixed=set(range(8)))
    lines = words.in_words(s)
    monkeypatch.setattr(words, "_MOST_WORDS", sum(map(len, lines)) - 1)
    with pytest.raises(_TooMuchWork, match="would be longer than"):
        words.in_words(s)


def test_a_number_of_more_than_14284_bits_is_refused_before_it_is_written() -> None:
    """14,284 bits hold at most 4,300 digits, which `str` writes under the interpreter's limit;
    14,285 bits may hold 4,301."""
    atoms = [Atom("unknown", "x")]
    largest = 2**14284 - 1
    [text] = printed(atoms, one(0, 1, largest))
    assert text == f"{largest} * x"
    for number in (Fraction(2**14284), Fraction(1, 2**14284), Fraction(-(2**14284), 3)):
        with pytest.raises(_TooMuchWork) as caught:
            printed(atoms, one(0, 1, number))
        assert str(caught.value) == "a number in the words would have more than 14,284 bits"


def test_a_point_of_a_number_too_long_to_write_is_refused_in_the_same_words() -> None:
    atoms = [Atom("unknown", "x")]
    s = replace(
        numbers_statement(atoms, one(0)), rule="there_is", point_witness={0: Fraction(2**14284)}
    )
    with pytest.raises(_TooMuchWork, match="more than 14,284 bits"):
        words.in_words(s)


# --- The work of printing, spent before it is done. ---


def test_a_print_that_asks_more_than_the_budget_is_refused_with_its_words() -> None:
    atoms = ladder(30)
    with _opened(_Budget(1_000_000, "too much")), pytest.raises(_TooMuchWork) as caught:
        printed(atoms, one(len(atoms) - 1))
    assert str(caught.value) == "too much"


def test_a_division_by_a_name_spends_each_operation_on_two_numbers() -> None:
    big = Fraction(3**200, 7**90)
    a = plus(one(0, 2, big), one(0, 1, big), _number(big))
    by = plus(one(0, 1), _number(1))
    name = words._named(1, by)
    plenty = _Budget(10**9, "too much")
    with _opened(plenty):
        found = words._divided(a, by, name[2], words._Work(10**6))
    assert found == words._divided(a, by, name[2], words._Work(10**6))
    assert plenty.spent() > 0
    with _opened(_Budget(plenty.spent() - 1, "too much")), pytest.raises(_TooMuchWork):
        words._divided(a, by, name[2], words._Work(10**6))


def test_putting_names_back_spends_each_sum_of_two_numbers() -> None:
    form = plus(one(3, 2), one(0, 1))
    back = {3: plus(one(1, 1), one(2, 1))}
    budget = _Budget(10**9, "too much")
    with _opened(budget):
        assert words._put_names(form, back, words._Work(100)) == words._put_names(
            form, back, words._Work(100)
        )
    assert budget.spent() > 0


def test_names_that_run_out_of_the_statement_budget_say_so_with_their_own_words_first(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Where the statement's budget runs out while names are folded, the refusal says what the
    names' own cap says, and then what the budget says."""
    atoms = [Atom("unknown", "x"), Atom("unknown", "y")]
    s = numbers_statement(atoms, plus(one(0, 2), one(1, 2), _number(1)))
    s.lets = (Let("A", plus(one(0, 2), one(1, 2))),)
    real = words._fold

    def costly(*arguments: Any) -> Any:
        _spend(10**9)
        return real(*arguments)

    monkeypatch.setattr(words, "_fold", costly)
    with _opened(_Budget(10**6, "too much")), pytest.raises(_TooMuchWork) as caught:
        words.in_words(s)
    assert str(caught.value) == (
        "the names of this statement take too much work to print; name fewer or smaller "
        "formulas; too much"
    )


def test_names_whose_formulas_run_out_of_the_statement_budget_say_so_with_their_own_words(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    atoms = [Atom("unknown", "x"), Atom("unknown", "y")]
    s = numbers_statement(atoms, one(0))
    real = _times

    def costly(a: Any, b: Any) -> Any:
        _spend(10**9)
        return real(a, b)

    monkeypatch.setattr(lets, "_times", costly)
    data = [["A", [["1", [[0, 1]]], ["1", [[1, 1]]]]], ["B", [["1", [["A", 2]]]]]]
    with _opened(_Budget(10**6, "too much")), pytest.raises(_TooMuchWork) as caught:
        lets._read_lets(data, s, ())
    assert str(caught.value) == (
        "the formulas of the names take too much work to work out; name smaller parts; too much"
    )


# --- The formula of a name, read as every formula is. ---


@pytest.mark.parametrize("number", ["0.5", "1e3", "1_000", " 1", "+1", "1/0", "x"])
def test_a_number_of_a_name_is_written_as_every_number_of_a_file(number: str) -> None:
    atoms = [Atom("unknown", "x"), Atom("unknown", "y")]
    s = numbers_statement(atoms, one(0))
    with pytest.raises(Refused) as caught:
        lets._read_lets([["A", [[number, [[0, 1]]], ["1", [[1, 1]]]]]], s, ())
    assert str(caught.value) == "a number of a name's formula is not exact"


def test_a_number_of_a_name_has_at_most_4300_digits_in_each_part() -> None:
    atoms = [Atom("unknown", "x"), Atom("unknown", "y")]
    s = numbers_statement(atoms, one(0))
    most = "9" * 4300
    [taken] = lets._read_lets([["A", [[f"-{most}/7", [[0, 1]]], [3, [[1, 1]]]]]], s, ())
    assert taken.expansion == plus(one(0, 1, Fraction(-int(most), 7)), one(1, 1, 3))
    with pytest.raises(Refused) as caught:
        lets._read_lets([["A", [[most + "9", [[0, 1]]], ["1", [[1, 1]]]]]], s, ())
    assert str(caught.value) == (
        "a number is a whole number or a fraction a/b, with at most 4,300 digits in each"
    )


def test_a_power_in_a_name_is_at_most_1000_in_the_checker_and_in_the_prover() -> None:
    """Every formula that a file writes holds its powers to 1,000, and so does a name's, so the
    checker refuses the same names as the prover, which writes a name's formula as any other. The
    claim is x**2 + y**2 >= 0, made from the name, so that only the name holds the power."""
    program = """
        x, y = unknown("x"), unknown("y")
        A = let("A", x**{power} + y)

        @theorem
        def it():
            return show(A - x**{power} + x**2 + y**2 - y >= 0)
        """
    data = written(program.format(power=1000))
    [(name, formula)] = data["statements"][0]["let"]
    [factor] = [pair for _, factors in formula for pair in factors if pair[1] == 1000]
    assert name == "A"
    assert not certificates.check(data).problems
    factor[1] = 1001
    assert certificates.check(data).problems == ["it: a power in a formula is at most 1,000"]
    with pytest.raises(ChemError, match="a power in a formula is at most 1,000"):
        written(program.format(power=1001))


# --- Walks of the words that look once at each part. ---


def _old_clocks(s: Statement) -> set[int]:
    """`_clocks` as it was, with a pass over the other rates for each unknown."""
    found = set()
    for atom, rate in s.rates.items():
        others = {n for one, of in s.rates.items() if one != atom for m in of for n, _ in m}
        if (
            rate == _number(1)
            and atom not in others
            and _says(s.start, "==", _atom(atom))
            and _says(s.goal, ">", _atom(atom))
        ):
            found.add(atom)
    return found


def test_the_clocks_are_found_with_one_look_at_each_rate() -> None:
    rng = random.Random(7)
    for _ in range(500):
        count = rng.randint(1, 6)
        atoms = [Atom("unknown", f"u{n}") for n in range(count)]
        rates = {
            n: _number(1) if rng.random() < 0.5 else _random_formula(rng, count)
            for n in range(count)
            if rng.random() < 0.8
        }
        start = [("==", _atom(n)) for n in range(count) if rng.random() < 0.7]
        goal = [(">", _atom(n)) for n in range(count) if rng.random() < 0.7]
        s = Statement("comes_back", atoms, [], [], start, [], goal, rates, set())
        assert words._clocks(s) == _old_clocks(s)


def _old_letter(names: set[str]) -> str:
    """`_unused_letter` as it was, which read every name for each letter that it tried."""
    letter = "h"
    while any(
        name == letter or (name.startswith(letter) and name[len(letter) :].isdigit())
        for name in names
    ):
        letter += "h"
    return letter


def test_the_letter_of_the_moves_reads_each_name_once() -> None:
    rng = random.Random(11)
    pieces = ["h", "hh", "hhh", "1", "2", "x", "h1", "²", ""]
    for _ in range(2000):
        names = {"".join(rng.choices(pieces, k=rng.randint(1, 4))) for _ in range(6)} - {""}
        atoms = [Atom("unknown", name) for name in sorted(names)]
        s = Statement("joined", atoms, [], [], [], [], [], {}, set())
        assert words._unused_letter(s) == _old_letter(names)
    many = {"h" * n for n in range(1, 1001)}
    atoms = [Atom("unknown", name) for name in sorted(many)]
    s = Statement("joined", atoms, [], [], [], [], [], {}, set())
    assert words._unused_letter(s) == "h" * 1001


def test_a_motion_finds_the_rate_and_the_start_of_an_unknown_by_its_place() -> None:
    d = Definition(
        "m", (4, 2, 4), (), (one(4), one(2), _number(7)), (_number(1), {}, _number(3)), 4, {}
    )
    assert d.rate(2) == one(2) and d.begins(2) == {}
    assert d.rate(4) == one(4) and d.begins(4) == _number(1)
    with pytest.raises(ValueError):
        d.rate(5)
    assert replace(d, unknowns=(2, 4, 9)).rate(4) == one(2)

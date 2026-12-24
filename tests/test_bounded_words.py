"""The formula of a name in the words of a statement, read as every formula of a file is (ADR 129).

Its numbers are read by the one reader of numbers, with no exponent, point or `_`, and at most 4,300
digits in a part, and its powers are at most 1,000, as the prover writes them.
"""

import json
from fractions import Fraction
from textwrap import dedent
from typing import Any

import pytest

from totum import ChemError, certificates
from totum.certificates import lets
from totum.certificates.atoms import Atom
from totum.certificates.core import Polynomial, Refused
from totum.certificates.statements import Statement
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

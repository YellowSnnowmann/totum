"""The charges of the second checker outside its polynomial primitives (ADR 129).

Exact numbers, matrices, tubes, runs and walks over atoms each charge the current budget before
they work: an operation on two numbers `_TERM` and the words of one times those of the other, a
visit of an atom `_TERM`, a pass over a formula `work._pass_work`. These tests hold each charge to
what it stands for, ask that a budget below it refuses before the work is done, and that the same
calls with no budget open do what they did before.
"""

from collections.abc import Callable
from fractions import Fraction
from typing import Any

import pytest

from totum.certificates.atoms import _atoms_in, _in_order
from totum.certificates.core import Polynomial, Refused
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
from totum.certificates.work import (
    _TERM,
    _TOO_MUCH,
    _Budget,
    _number_work,
    _one_term_power_work,
    _opened,
    _pass_work,
    _TooMuchWork,
    _words,
)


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
    assert found == three**1000 and units == _one_term_power_work(three, 0, 1000)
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
    # Three terms: each a scale and a sum, and two of them a power and a product.
    assert units > 3 * (4 * _TERM + 2 * _TERM) + 2 * 10 * _TERM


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

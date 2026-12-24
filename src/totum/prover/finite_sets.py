"""Finite extrema and the facts and proofs that use their members."""

from collections.abc import Sequence
from fractions import Fraction

from totum.errors import ChemError
from totum.prover.core.arithmetic import _multiply
from totum.prover.core.search import _shown
from totum.prover.core.state import _PLAIN, _Name
from totum.prover.core.unknowns import (
    Unknown,
    _forgotten,
    _formula,
    _is_plain,
    _is_plain_zero,
    _key,
    _named,
    _names_in,
    _said_of_forgotten,
    _text,
)
from totum.prover.polynomials import (
    Polynomial,
    add,
    constant,
)
from totum.prover.proofs import (
    ByLeast,
    FromName,
    _Fact,
)

_ATTAINED = 6
"""The most members that a least has, for the search to be given that it is one of them."""


def _least_alone(goal: Polynomial) -> tuple[_Name, Polynomial] | None:
    """The least that is alone in the goal with the number 1, and the rest, if there is one."""
    for name in _names_in(goal):
        if name.least is None:
            continue
        part = {m: number for m, number in goal.items() if name.number in dict(m)}
        if part == {((name.number, 1),): Fraction(1)}:
            return name, add(goal, part, -1)
    return None


def _by_least(
    goal: Polynomial,
    strict: bool,
    hints: Sequence[Polynomial],
    quick: bool = False,
    pi_bounds: bool = False,
) -> ByLeast | None:
    """A goal `least + rest`, with each member of the least plus `rest` shown, if that can be.

    The least has to be alone in the goal, with the number 1, and `rest` has to be without it.
    That the least is one of its members is all that this uses: a number that is one of some
    numbers, each of which is above zero when `rest` is added, is so itself.
    """
    found = _least_alone(goal)
    if found is None:
        return None
    name, rest = found
    assert name.least is not None
    shown = []
    for member in name.least:
        one = _shown(add(member, rest), strict, hints, quick=quick, pi_bounds=pi_bounds)
        if one is None:
            return None
        shown.append(one)
    return ByLeast(goal, strict, name, rest, tuple(shown))


_leasts: dict[tuple[object, ...], _Name] = {}


def _members(members: tuple[object, ...], word: str) -> list[Unknown]:
    """The formulas to take the least or the greatest of: given one by one, or as one list."""
    if len(members) == 1 and isinstance(members[0], list | tuple | set | frozenset):
        members = tuple(members[0])
    if not members:
        raise ChemError(f"{word} of no numbers is nothing: a set has to have a member")
    formulas = [_formula(one) for one in members]
    found = [one for one in formulas if one is not None]
    if len(found) != len(formulas):
        raise ChemError(f"{word} takes formulas, such as unknowns and numbers")
    for one in found:
        lost = _forgotten(one)
        if lost:
            raise ChemError(
                f"{word} takes polynomials in unknowns, and {one} was made with "
                f"{_said_of_forgotten(lost[0])}"
            )
        if not _is_plain(one):
            raise ChemError(
                f"{word} takes polynomials in unknowns, with no root, fraction, integral, "
                f"or another {word}, and not {one}"
            )
    units = {one.dimension for one in found if not _is_plain_zero(one)}
    if len(units) > 1:
        raise ChemError(f"{word} takes numbers with one unit, and these have several")
    return found


def least(*members: object) -> Unknown:
    """The least of some formulas: one of them, and not above any of them.

    The members are given one by one, `least(a, b, c)`, or as one list, `least([a, b, c])`. They
    are polynomials in unknowns with one unit, and there is at least one. The least is a number
    that is in every case one of them and not above any, and what is known of it is only this:

        least(a, b) <= a,    least(a, b) <= b,    (a - least(a, b)) * (b - least(a, b)) == 0.

    The product is 0 where the least is one of the members. So the least is attained at a member,
    and bounds every member from below. A claim that rests on more than that has to be shown from
    these. It has no rate, so it is only for claims about numbers, and it cannot be put in for
    another name or used by another theorem yet.
    """
    forms = _members(members, "least")
    unit = next((one.dimension for one in forms if not _is_plain_zero(one)), _PLAIN)
    tops = {_key(one.top): one.top for one in forms}
    chosen = tuple(top for _, top in sorted(tops.items(), key=lambda pair: sorted(pair[0])))
    if len(chosen) == 1:
        return Unknown(chosen[0], {}, unit)
    key = tuple(_key(top) for top in chosen)
    if key not in _leasts:
        text = ", ".join(_text(top) for top in chosen)
        _leasts[key] = _named(f"least({text})", unit, least=chosen)
    found = _leasts[key]
    return Unknown({((found.number, 1),): Fraction(1)}, {}, unit)


def greatest(*members: object) -> Unknown:
    """The greatest of some formulas: one of them, and not below any of them.

    It is minus the least of their negatives, so it is attained at a member, and it bounds every
    member from above. It is for claims about numbers, as the least is.
    """
    forms = _members(members, "greatest")
    return -least([-one for one in forms])


def _least_facts(name: _Name, alone: Polynomial) -> list[_Fact]:
    """The member bounds and, for a small set, the attainment equation."""
    assert name.least is not None
    facts: list[_Fact] = []
    # The least is not above any member, and it is one of them: the product is zero.
    attained = len(name.least) <= _ATTAINED
    product = constant(1)
    for index, member in enumerate(name.least):
        gap = add(member, alone, -1)
        facts.append(_Fact(gap, False, FromName(name, "least", index)))
        if attained:
            product = _multiply(product, gap)
    if attained:
        # The product of many gaps has too many terms for a search to be of use, so it is
        # not even worked out for them.
        facts.append(_Fact(product, False, FromName(name, "least", len(name.least))))
        facts.append(
            _Fact(add({}, product, -1), False, FromName(name, "least turned", len(name.least)))
        )
    return facts

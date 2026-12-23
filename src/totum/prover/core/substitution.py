"""Putting formulas in for unknowns: `_replaced`, `_put_in`.

`theorem.where([(x, 2 * y)])` and `joined` replace some unknowns by formulas. A name that is a
root, a power, a log or an integral has to be rebuilt from what it was made of, with the rule that
made it, so that the result is the formula that the program would have written. A certified root
cannot be replaced, and nor can an unknown inside a complex Gamma rule: these are refused.
"""

from collections.abc import Mapping
from fractions import Fraction
from typing import TYPE_CHECKING

from totum.errors import ChemError
from totum.prover.core.arithmetic import _NO_PARTS
from totum.prover.core.state import _PLAIN, _Name, _names
from totum.prover.core.unknowns import Unknown, _all_names_in, _mentions, _parts_of
from totum.prover.core.waves import _POSITIVE_ARGUMENT, analytic, wave
from totum.prover.polynomials import Polynomial, constant

if TYPE_CHECKING:
    from totum.prover.integrals.records import _Integral


def _replaced(
    formula: Unknown,
    by: Mapping[int, Unknown],
    with_e: bool = False,
    *,
    specialize_jets: bool = False,
) -> Unknown:
    """The formula with other formulas for some of its names, all put in at once.

    It is worked out again from its parts, by the same arithmetic that made it. So what is divided
    by has to be shown not to be zero, and what a root is taken of not to be below it.

    With `with_e`, e to a power and a log are made again too, and a log needs what it is the log
    of to be shown above zero where it is asked for. `intervals.py` asks for it, to write a
    formula at an end of an interval or along a segment, and so do `where` and `joined`. The second
    checker takes that by ADR 72. Without it, as for `repeats` and an event, one is refused only
    if it is made of a name that is put in for, or is put in for itself. One made of none of them,
    as `exp(2 N log(p))` when only x is put in for, is the same number after, and stays as it is
    (ADR 123).
    """
    formula._without_partial("substitute into")
    if not _mentions(formula, by):
        return formula
    names = _all_names_in(*_parts_of(formula))
    if not specialize_jets and any(name.jet is not None for name in names):
        raise ChemError(
            "cannot substitute into field applications; apply the field at new arguments"
        )
    if any(
        name.opened is not None
        or name.least is not None
        or (name.integral is not None and (name.number in by or not _total_integral(name.integral)))
        for name in names
    ):
        raise ChemError("an integral or a least cannot be put in for another name yet")
    # One that is made of none of the names put in, and is not put in for itself, stays as it is,
    # as `_one_put_in` leaves it: e to a power of fixed numbers in a premise, with jets put in.
    if not with_e and any(
        (name.exp is not None or name.log is not None)
        and (name.number in by or name.arg is None or _mentions(name.arg, by))
        for name in names
    ):
        raise ChemError("e to a power, or a log, cannot be put in for another name yet")
    # The numbers in a polynomial have no unit of their own, so all of this is without units.
    result = Unknown({}, {}, _PLAIN, True, None, True)
    powers: dict[tuple[int, int], Unknown] = {}
    for under, top in formula.pieces.items():
        part = _put_in(top, by, with_e, specialize_jets=specialize_jets, powers=powers)
        for key, power in under:
            part = (
                part
                / _put_in(key.base, by, with_e, specialize_jets=specialize_jets, powers=powers)
                ** power
            )
        result = result + part
    for number in sorted(formula.needs):
        # A root or a log that cancelled is made again of what is put in, and still counts.
        alone = Unknown({((number, 1),): Fraction(1)}, {}, _PLAIN, needs=frozenset({number}))
        again = (
            _one_put_in(_names[number], by, with_e, specialize_jets=specialize_jets)
            if _mentions(alone, by)
            else alone
        )
        result = result + 0 * again
    # It is only compared from here on, so it does not say whether it can be below zero.
    return Unknown(
        result.top, result.below, formula.dimension, pieces=result.pieces, needs=result.needs
    )


def _put_in(
    a: Polynomial,
    by: Mapping[int, Unknown],
    with_e: bool = False,
    *,
    specialize_jets: bool = False,
    powers: dict[tuple[int, int], Unknown] | None = None,
) -> Unknown:
    """A polynomial with formulas put in for names.

    `powers` keeps each power of a name once it is put in, for the other polynomials of one
    formula that are put in with the same formulas, so that a name which many terms share is
    worked out once.
    """
    powers = {} if powers is None else powers
    total = Unknown({}, {}, _PLAIN, True, None, True)
    for monomial, number in a.items():
        part = Unknown(constant(number), {}, _PLAIN, number >= 0, None, number >= 0)
        for x, power in monomial:
            if (x, power) not in powers:
                one = _one_put_in(_names[x], by, with_e, specialize_jets=specialize_jets)
                powers[x, power] = one**power
            part = part * powers[x, power]
        total = total + part
    return total


def _total_integral(one: _Integral) -> bool:
    """Whether the endpoint value needs no hypotheses about the integration domain."""
    return not one.between and not one.opaque and one.against is None


def _one_put_in(
    name: _Name, by: Mapping[int, Unknown], with_e: bool = False, *, specialize_jets: bool = False
) -> Unknown:
    if name.number in by:
        if name.box_root is not None:
            raise ChemError(f"cannot put a formula in for {name.text}: it is a certified root")
        one = by[name.number]
        return Unknown(
            one.top, one.below, _PLAIN, one.never_negative, one.pieces, one.everywhere, one.needs
        )
    if name.follow is not None:
        applied = name.follow
        arguments = tuple(_replaced(arg, by, with_e) for arg in applied.arguments)
        value = applied.definition._entry(applied.unknown, applied.by, arguments)
        return Unknown(value.top, {}, _PLAIN, needs=value.needs)
    if name.jet is not None and specialize_jets:
        jet = name.jet
        arguments = tuple(_replaced(arg, by, with_e, specialize_jets=True) for arg in jet.arguments)
        value = jet.field._entry(arguments, jet.index)
        return Unknown(value.top, {}, _PLAIN, needs=value.needs)
    if name.inverse is not None and _mentions(Unknown(name.inverse, {}, _PLAIN), by):
        return _put_in(name.inverse, by, with_e, specialize_jets=specialize_jets)._inverse()
    if name.complex_rule is not None and any(
        _mentions(Unknown(arg, {}, _PLAIN), by) for arg in name.complex_rule.arguments
    ):
        raise ChemError("substitution into a complex Gamma rule is not supported")
    if name.analytic is not None and name.arg is not None and _mentions(name.arg, by):
        return analytic(
            _replaced(name.arg, by, with_e, specialize_jets=specialize_jets), name.analytic
        )
    if name.integral is not None and _total_integral(name.integral):
        return _put_in(name.integral.value, by, with_e, specialize_jets=specialize_jets)
    if with_e and name.arg is not None and _mentions(name.arg, by):
        inside = _replaced(name.arg, by, with_e, specialize_jets=specialize_jets)
        again = inside.exponential() if name.exp is not None else inside.logarithm()
        assert isinstance(again, Unknown)
        return again
    if name.trig is not None and name.wave_angle is not None:
        angle = name.wave_angle
        if _mentions(angle, by):
            put = wave(_replaced(angle, by, with_e, specialize_jets=specialize_jets), name.trig)
            assert put is not None
            return put
    partial = (
        name.square is not None
        or name.log is not None
        or name.complex_rule is not None
        or name.analytic in _POSITIVE_ARGUMENT
    )
    alone = Unknown(
        {((name.number, 1),): Fraction(1)},
        {},
        _PLAIN,
        name.square is not None,
        None,
        name.sure,
        frozenset({name.number}) if partial else _NO_PARTS,
    )
    if name.square is None or not _mentions(alone, by):
        return alone
    return _put_in(name.square, by, with_e, specialize_jets=specialize_jets).square_root()

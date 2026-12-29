"""Putting formulas in for unknowns: `_replaced`, `_put_in`.

`theorem.where([(x, 2 * y)])` and `joined` replace some unknowns by formulas. A name that is a
root, a power, a log or an integral has to be rebuilt from what it was made of, with the rule that
made it, so that the result is the formula that the program would have written. A certified root
cannot be replaced, and nor can an unknown inside a complex Gamma rule: these are refused.
"""

from collections.abc import Mapping
from dataclasses import dataclass, field
from fractions import Fraction
from typing import TYPE_CHECKING

from totum.certificates.polynomials import _square_root
from totum.errors import ChemError
from totum.prover.core.arithmetic import _NO_PARTS, _Below, _Key, _multiply, _power
from totum.prover.core.state import _PLAIN, _Name, _names
from totum.prover.core.unknowns import (
    Unknown,
    _all_names_in,
    _key,
    _mentions,
    _number_alone,
    _parts_of,
)
from totum.prover.core.waves import _POSITIVE_ARGUMENT, analytic, wave
from totum.prover.polynomials import Polynomial, constant

if TYPE_CHECKING:
    from totum.prover.integrals.records import _Integral


@dataclass
class _Formal:
    """That formulas are put in as if each part of the result had a value (ADR 134).

    A claim that held at the moment at which a motion ends had a value there, and so has the same
    claim of the numbers that the motion defines. So `ends`, `at_end` and a derivative put the
    numbers in with nothing asked: each divisor is taken not to be zero, or above zero where it was
    written so, and each root and log to have a value. Nothing else puts formulas in so.
    """

    signed: dict[_Key, Polynomial] = field(default_factory=dict)
    """Each divisor that was put in as above zero, by its terms. The sign is one that the caller
    has to show, as nothing here did."""

    def over(self, base: Unknown, signed: bool, power: int) -> Unknown:
        """One over a power of a divisor with the formulas put in, kept as one divisor and not taken
        apart. What the divisor itself is over goes above: at y = 1 / b, one over x + y is b over
        b x + 1. The second checker makes one over x + 1 / b of it (`follow_keys._again`), so the
        writer puts in the atoms of that too (`_Table.carried`)."""
        number = _number_alone(base)
        if number is not None or not base.top:
            return (1 / base) ** power
        top = constant(1)
        for key, many in base.below.items():
            top = _multiply(top, _power(key.base, many * power))
        number = _number_alone(Unknown(base.top, {}, _PLAIN))
        if number is not None:
            return Unknown(_multiply(top, constant(1 / number**power)), {}, _PLAIN)
        if signed:
            self.signed[_key(base.top)] = base.top
        return Unknown(
            top, {_Below(_key(base.top), signed): power}, _PLAIN, signed, None, False, base.needs
        )

    def root(self, inside: Unknown) -> Unknown:
        """The root of what is taken not to be below zero."""
        return inside.square_root() if _number_alone(inside) is not None else inside._root()

    def log(self, inside: Unknown) -> Unknown:
        """The log of what is taken to be above zero."""
        return inside.logarithm() if _number_alone(inside) is not None else inside._log()


def _replaced(
    formula: Unknown,
    by: Mapping[int, Unknown],
    with_e: bool = False,
    *,
    specialize_jets: bool = False,
    formal: _Formal | None = None,
    squares: bool = False,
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

    With `formal`, nothing is asked of what is put in: see `_Formal`.

    With `squares`, nothing is asked of a root of what is written as a square, q * q, as `abs`
    writes |q|, where asking would stop for a number that a motion defines with no value: with
    what is put in, it is the square of q with that put in, which is not below zero wherever that
    has a value. What the asking notes before it stops is noted. All else is asked as without it.
    The check of an example (`given._met_by_theorems`) puts its numbers in so: a number that a
    motion defines has no value there to ask with, and the check only compares what comes out with
    what a theorem of `meets` shows (ADR 126).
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
        part = _put_in(
            top,
            by,
            with_e,
            specialize_jets=specialize_jets,
            formal=formal,
            squares=squares,
            powers=powers,
        )
        for key, power in under:
            base = _put_in(
                key.base,
                by,
                with_e,
                specialize_jets=specialize_jets,
                formal=formal,
                squares=squares,
                powers=powers,
            )
            if formal is None:
                part = part / base**power
            else:
                part = part * formal.over(base, key.signed, power)
        result = result + part
    for number in sorted(formula.needs):
        # A root or a log that cancelled is made again of what is put in, and still counts.
        alone = Unknown({((number, 1),): Fraction(1)}, {}, _PLAIN, needs=frozenset({number}))
        again = (
            _one_put_in(
                _names[number],
                by,
                with_e,
                specialize_jets=specialize_jets,
                formal=formal,
                squares=squares,
            )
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
    formal: _Formal | None = None,
    squares: bool = False,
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
                one = _one_put_in(
                    _names[x],
                    by,
                    with_e,
                    specialize_jets=specialize_jets,
                    formal=formal,
                    squares=squares,
                )
                powers[x, power] = one**power
            part = part * powers[x, power]
        total = total + part
    return total


def _total_integral(one: _Integral) -> bool:
    """Whether the endpoint value needs no hypotheses about the integration domain."""
    return not one.between and not one.opaque and one.against is None


def _one_put_in(
    name: _Name,
    by: Mapping[int, Unknown],
    with_e: bool = False,
    *,
    specialize_jets: bool = False,
    formal: _Formal | None = None,
    squares: bool = False,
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
        arguments = tuple(
            _replaced(
                arg, by, with_e, specialize_jets=specialize_jets, formal=formal, squares=squares
            )
            for arg in applied.arguments
        )
        if applied.extreme is not None:
            # A least or greatest over a window, at the arguments put in (ADR 148).
            value = applied.definition._extreme_entry(applied.extreme, arguments)
            return Unknown(value.top, {}, _PLAIN, needs=value.needs)
        assert applied.unknown is not None
        value = applied.definition._entry(applied.unknown, applied.by, arguments)
        return Unknown(value.top, {}, _PLAIN, needs=value.needs)
    if name.jet is not None and specialize_jets:
        jet = name.jet
        arguments = tuple(
            _replaced(arg, by, with_e, specialize_jets=True, formal=formal, squares=squares)
            for arg in jet.arguments
        )
        value = jet.field._entry(arguments, jet.index)
        return Unknown(value.top, {}, _PLAIN, needs=value.needs)
    if name.inverse is not None and _mentions(Unknown(name.inverse, {}, _PLAIN), by):
        base = _put_in(
            name.inverse,
            by,
            with_e,
            specialize_jets=specialize_jets,
            formal=formal,
            squares=squares,
        )
        return base._inverse() if formal is None else formal.over(base, True, 1)
    if name.complex_rule is not None and any(
        _mentions(Unknown(arg, {}, _PLAIN), by) for arg in name.complex_rule.arguments
    ):
        raise ChemError("substitution into a complex Gamma rule is not supported")
    if name.analytic is not None and name.arg is not None and _mentions(name.arg, by):
        return analytic(
            _replaced(
                name.arg,
                by,
                with_e,
                specialize_jets=specialize_jets,
                formal=formal,
                squares=squares,
            ),
            name.analytic,
        )
    if name.integral is not None and _total_integral(name.integral):
        return _put_in(
            name.integral.value,
            by,
            with_e,
            specialize_jets=specialize_jets,
            formal=formal,
            squares=squares,
        )
    if with_e and name.arg is not None and _mentions(name.arg, by):
        inside = _replaced(
            name.arg, by, with_e, specialize_jets=specialize_jets, formal=formal, squares=squares
        )
        if name.exp is None and formal is not None:
            return formal.log(inside)
        again = inside.exponential() if name.exp is not None else inside.logarithm()
        assert isinstance(again, Unknown)
        return again
    if name.trig is not None and name.wave_angle is not None:
        angle = name.wave_angle
        if _mentions(angle, by):
            put = wave(
                _replaced(
                    angle,
                    by,
                    with_e,
                    specialize_jets=specialize_jets,
                    formal=formal,
                    squares=squares,
                ),
                name.trig,
            )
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
    inside = _put_in(
        name.square,
        by,
        with_e,
        specialize_jets=specialize_jets,
        formal=formal,
        squares=squares,
    )
    if formal is not None:
        return formal.root(inside)
    if squares and not inside.never_negative and _square_root(dict(name.square)) is not None:
        # Imported here: both import this module.
        from totum.prover.core.claims import Claim
        from totum.prover.core.domains import _is_defined

        # `square_root` asks this, and stops only where a number that a motion defines in it has
        # no value. There alone nothing is asked, as name.square is q * q as written, so what is
        # put in is (q put in)^2. What the asked way notes before it stops is noted all the same.
        asked: Claim = inside >= inside * 0
        if not _is_defined(asked.of) and asked._waits_for_an_end():
            asked._note_what_it_speaks_of()
            return inside._root()
    return inside.square_root()

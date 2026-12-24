"""Integrals of a wave that is split where it changes sign, and the angle of a wave.

Sines and cosines of an angle in turns of pi change sign at quarter turns. This works out which
quarter an end is in, the magnitude of a wave at an end, and whether a wave is nonnegative on a
stretch, so that an integral of its absolute value can be written as a sum of integrals. It also
puts the end of a wave in for an atom. Each look through the atoms for a wave or a root of one,
and each atom that the walk to the angles of waves visits, is charged `work._TERM` before it is
made, and the numbers of a formula are added by `work`'s charged operations (ADR 129).

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

from collections.abc import Sequence
from fractions import Fraction

from .atoms import Atom, _atoms_in
from .core import Polynomial, _ask
from .formulas import _exact_angle_wave, _settle_waves
from .polynomials import _add, _atom, _number, _power, _put_atoms, _times
from .work import _TERM, _add_numbers, _multiply_numbers, _pass_work, _spend

_MOST_QUARTERS = 64
"""The most quarter turns that a sign-split integral may cross. The prover has the same."""


def _pi_units(atoms: Sequence[Atom], end: Polynomial) -> Fraction | None:
    """How many pi an end is, if it is a sum of pi and of whole turns by a literal number of turns.

    Only a half number of pi counts, as only those have a sine and cosine that are exactly known.
    """
    total = Fraction(0)
    for monomial, number in end.items():
        if len(monomial) != 1 or monomial[0][1] != 1:
            return None
        one = atoms[monomial[0][0]]
        if one.kind == "pi":
            total = _add_numbers(total, number)
        elif one.kind == "whole_turn" and set(one.of) <= {()}:
            turns = _multiply_numbers(_multiply_numbers(number, 2), one.of.get((), Fraction(0)))
            total = _add_numbers(total, turns)
        else:
            return None
    return total if _multiply_numbers(total, 2).denominator == 1 else None


def _quarter_wave(kind: str, quarter: int) -> int:
    """The sine or cosine at `quarter` halves of pi: 0, 1, 0, -1 around for the sine."""
    return (0, 1, 0, -1)[quarter % 4] if kind == "sin" else (1, 0, -1, 0)[quarter % 4]


def _quarter_sign(kind: str, quarter: int) -> int:
    """The sign of the sine or cosine between `quarter` and `quarter + 1` halves of pi.

    One of its two values there is 0 and the other is 1 or -1, as read off the exact values. The
    sine is zero only at the multiples of pi and the cosine only at the odd multiples of pi / 2,
    which are the ends of such a stretch, so it has no zero inside, and the sign is that of the
    end that is not zero.
    """
    one, two = _quarter_wave(kind, quarter), _quarter_wave(kind, quarter + 1)
    _ask(one * two == 0 and one != two, "a stretch has a zero inside, or at neither end")
    return 1 if one + two > 0 else -1


def _abs_atoms_ok(atoms: Sequence[Atom], one: Polynomial, by: int) -> bool:
    """Whether a polynomial is only in sin(by), cos(by), and fixed unknowns other than by."""
    for atom in _atoms_in(one):
        item = atoms[atom]
        if item.kind == "unknown":
            if atom == by:
                return False
        elif item.kind not in ("sin", "cos") or item.of != _atom(by):
            return False
    return True


def _nonnegative_factor(atoms: Sequence[Atom], factor: Polynomial) -> bool:
    """Whether a factor is not below zero for any angle: numbers not below zero, times even powers
    of sines and cosines of the parameter."""
    for monomial, number in factor.items():
        if number < 0:
            return False
        for atom, power in monomial:
            if atoms[atom].kind not in ("sin", "cos") or power % 2:
                return False
    return True


def _wave_atom(atoms: Sequence[Atom], kind: str, angle: Polynomial) -> int | None:
    """The atom for the sine or cosine of exactly this angle, if there is one."""
    _spend(_TERM * len(atoms))
    return next((n for n, a in enumerate(atoms) if a.kind == kind and a.of == angle), None)


def _vanishing_part(
    atoms: Sequence[Atom], top: Polynomial, by: int, kind: str
) -> Polynomial | None:
    """R with F = W R, if F is a polynomial that is zero wherever the wave W is, or None.

    A sine of power two or more is one less the cosine squared, so F = F0(c) + s F1(c) with a sine
    of power at most 1 after `_settle_waves`. It is zero where s is, where c is 1 or -1, exactly if
    F0 has a factor 1 - c^2, which is s^2; then F = s (s G + F1) with F0 = (1 - c^2) G. A cosine is
    zero where it is, with s = 1 or -1, exactly if each term has a cosine.
    """
    sine, cosine = _wave_atom(atoms, "sin", _atom(by)), _wave_atom(atoms, "cos", _atom(by))
    if sine is None or cosine is None:
        return None
    top = _settle_waves(atoms, top)
    if kind == "cos":
        _spend(_pass_work(top))
        found: Polynomial = {}
        for monomial, number in top.items():
            powers = dict(monomial)
            if not powers.get(cosine):
                return None
            powers[cosine] -= 1
            made = tuple(sorted((x, n) for x, n in powers.items() if n))
            found[made] = _add_numbers(found.get(made, Fraction(0)), number)
        return {m: n for m, n in found.items() if n}
    even: dict[int, Polynomial] = {}
    odd: Polynomial = {}
    for monomial, number in top.items():
        powers = dict(monomial)
        if powers.get(sine, 0) > 1:
            return None
        if powers.pop(sine, 0):
            odd = _add(odd, {tuple(sorted((x, n) for x, n in powers.items() if n)): number})
            continue
        degree = powers.pop(cosine, 0)
        rest = {tuple(sorted((x, n) for x, n in powers.items() if n)): number}
        even[degree] = _add(even.get(degree, {}), rest)
    quotient: dict[int, Polynomial] = {}
    # Dividing by 1 - c^2 pushes a remainder down by two degrees, so go down every degree.
    for degree in range(max(even, default=0), 1, -1):
        if even.get(degree):
            quotient[degree - 2] = even[degree]
            even[degree - 2] = _add(even.get(degree - 2, {}), even[degree])
            even[degree] = {}
    if even.get(0) or even.get(1):
        return None
    result = dict(odd)
    for degree, part in quotient.items():
        shape = _times(_atom(sine), _power(_atom(cosine), degree))
        result = _add(result, _times(shape, part), -1)
    return result


def _end_wave_magnitude(atoms: Sequence[Atom], kind: str, end: Polynomial) -> Polynomial:
    """|sin| or |cos| at an end: exact where the angle is known, or else a root that is it.

    The root atom must already be there, and be the root of the square of the genuine wave atom
    of that angle, taken down by the circle. Nothing is invented here.
    """
    exact = _exact_angle_wave(atoms, kind, end)
    if exact is not None:
        return _number(abs(exact))
    wave = _wave_atom(atoms, kind, end)
    _ask(wave is not None, "a symbolic end of a sign-split integral has no genuine wave atom")
    assert wave is not None
    square = _settle_waves(atoms, _times(_atom(wave), _atom(wave)))
    _spend(_TERM * len(atoms))
    root = next((n for n, a in enumerate(atoms) if a.kind == "root" and a.of == square), None)
    _ask(root is not None, "a symbolic end of a sign-split integral has no root for its magnitude")
    assert root is not None
    return _atom(root)


def _put_wave_end(
    atoms: Sequence[Atom],
    antiderivative: Polynomial,
    by: int,
    end: Polynomial,
    ends: dict[int, Polynomial] | None = None,
) -> Polynomial:
    """Evaluate a wave antiderivative at one end, rebuilding every wave at that angle.

    No endpoint value is read from the certificate. At a symbolic angle, the exact wave atom must
    already be present with the same kind and angle; this local rule never invents a new atom.
    """
    replacements = {atom: value for atom, value in (ends or {}).items() if atom != by}
    replacements[by] = end
    for atom in _atoms_in(antiderivative):
        one = atoms[atom]
        if one.kind not in ("sin", "cos"):
            continue
        angle = _put_atoms(one.of, {by: end}, keep=True)
        exact = _exact_angle_wave(atoms, one.kind, angle)
        if exact is not None:
            replacements[atom] = _number(exact)
            continue
        _spend(_TERM * len(atoms))
        found = next(
            (n for n, other in enumerate(atoms) if other.kind == one.kind and other.of == angle),
            None,
        )
        _ask(found is not None, "a symbolic end of a wave integral has no genuine wave atom")
        assert found is not None
        replacements[atom] = _atom(found)
    return _put_atoms(antiderivative, replacements, keep=True)


def _written_with(one: Atom) -> set[int]:
    """Every atom that an atom is written with, in any of its fields, whatever its kind.

    Each kind keeps what it is made of in its own fields: a root in `of`, a least in `members`, an
    integral in its value, its antiderivative, its ends and more. This reads them all, so that a
    walk that has to see everything misses nothing, and a kind added later is read too.
    """
    found: set[int] = set()
    for formula in (one.of, one.value, one.antiderivative, one.factor, *one.members):
        found |= _atoms_in(formula)
    for ends in (one.rates, one.at_from, one.at_to):
        found |= set(ends) | {atom for f in ends.values() for atom in _atoms_in(f)}
    return found | {atom for atom in (one.by, one.against) if atom is not None}


def _wave_angle_atoms(atoms: Sequence[Atom]) -> set[int]:
    """Every atom that a wave's angle is made of, all the way down, through every kind of atom.

    That is inside a root, below a line, in the members of a least, and in all that an integral
    is written with, not only in its value. More is held than may be needed, which only refuses
    more.
    """
    found: set[int] = set()
    _spend(_TERM * len(atoms))
    waiting = [atom for one in atoms if one.kind in ("sin", "cos") for atom in _atoms_in(one.of)]
    while waiting:
        atom = waiting.pop()
        if atom not in found:
            _spend(_TERM)
            found.add(atom)
            waiting += _written_with(atoms[atom])
    return found

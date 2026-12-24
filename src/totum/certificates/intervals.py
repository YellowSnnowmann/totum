"""Exact interval arithmetic and bounds on `e` and logs, with whole numbers only.

An `Interval` is a pair of fractions. This adds, multiplies, and raises intervals to powers,
brackets `exp` and `log` of a point with series, and takes the derivative of a polynomial.
No float appears. Every bound is outward: what it says holds for every number in the interval.
Each sum, product and power that it makes is asked to have at most `_MOST_BITS` bits in its top
and its bottom (ADR 128); the series of `exp` and `log` round each term to their grid instead.

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

from fractions import Fraction
from math import ceil, floor

from .core import _MOST_POWER, Interval, Json, Polynomial, _ask, _read_number
from .work import _TooMuchWork

_MOST_BITS = 131_072
"""The most bits in the top or the bottom of a number that exact arithmetic of a check makes and
keeps (ADR 128): an end of an interval, a value at a witness, a whole number of a tube.

Exact bounds grow as they are worked out. At a witness, one over 1 plus a square doubles the digits
of the number before it, and a power p of a part of k bits has at least p (k - 1) + 1 bits (ADR 98).
So the work of a check is bounded by its numbers and not by how long the machine is given. No number
that the proofs of the library and the examples make has more than 3,564 bits in its top or its
bottom, 36 times below this."""


_TOO_MANY_BITS = (
    f"an exact bound would need more than {_MOST_BITS:,} bits; "
    "write smaller numbers, lower powers, or formulas that nest less deep"
)


def _exact(number: Fraction) -> Fraction:
    """The number, if neither its top nor its bottom has more than `_MOST_BITS` bits."""
    if number.numerator.bit_length() > _MOST_BITS or number.denominator.bit_length() > _MOST_BITS:
        raise _TooMuchWork(_TOO_MANY_BITS)
    return number


def _exact_power(number: Fraction, power: int) -> Fraction:
    """A whole power of an exact number, refused before it is made if it would be too large.

    A part of k bits is at least 2^(k - 1), so its power p has at least p (k - 1) + 1 bits, as
    ADR 98 says. A power that this puts over `_MOST_BITS` is refused before it is made, as 3 to the
    power 100,000,000 took over a minute. One that passes is made, and asked again: it may pass the
    cap, but by less than twice.
    """
    times = abs(power)
    for part in (number.numerator, number.denominator):
        bits = part.bit_length()
        if bits > 1 and times * (bits - 1) + 1 > _MOST_BITS:
            raise _TooMuchWork(_TOO_MANY_BITS)
    return _exact(number**power)


def _interval_sum(a: Interval, b: Interval) -> Interval:
    return _exact(a[0] + b[0]), _exact(a[1] + b[1])


def _dyadic_interval(low: Fraction, high: Fraction, one: int) -> Interval:
    return Fraction(floor(low * one), one), Fraction(ceil(high * one), one)


def _exp_point(x: Fraction, one: int) -> Interval:
    """Enclose exp(x) using its positive Taylor series on [0, 1/2], then square."""
    _ask(x <= 1024, "an exponential argument is too large to follow")
    if x <= -one.bit_length():
        # e > 2, so this is smaller than one grid unit.
        return Fraction(0), Fraction(1, one)
    y = abs(x)
    shifts = max(0, y.numerator.bit_length() - y.denominator.bit_length() + 2)
    y /= 1 << shifts
    fine = one << (shifts + 8)
    a, b = _dyadic_interval(y, y, fine)
    low = high = term_low = term_high = Fraction(1)
    n = 0
    while term_high > Fraction(1, fine):
        n += 1
        term_low, term_high = _dyadic_interval(term_low * a / n, term_high * b / n, fine)
        low, high = low + term_low, high + term_high
    # The next term and the rest sum to at most the last term: b <= 1/2.
    high += term_high
    for _ in range(shifts):
        low, high = _dyadic_interval(low * low, high * high, fine)
    if x < 0:
        low, high = 1 / high, 1 / low
    return _dyadic_interval(low, high, one)


def _log_unit(x: Fraction, one: int) -> Interval:
    """Enclose log(x) for 1 <= x <= 2 by the odd series in (x - 1)/(x + 1)."""
    z = (x - 1) / (x + 1)
    a, b = _dyadic_interval(z, z, one)
    low = high = Fraction(0)
    power_low, power_high = a, b
    n = 1
    while power_high > Fraction(1, one):
        low, high = low + 2 * power_low / n, high + 2 * power_high / n
        power_low, power_high = _dyadic_interval(power_low * a * a, power_high * b * b, one)
        n += 2
    # b <= 1/2, so 2 times the first omitted power times 4/3 bounds the tail.
    return low, high + 3 * power_high


def _log_point(x: Fraction, one: int) -> Interval:
    """Enclose log(x) by scaling to [1, 2] and bounding log(2) by the same series."""
    _ask(x > 0, "a log argument may be zero or negative")
    shift = x.numerator.bit_length() - x.denominator.bit_length()
    y = x / (1 << shift) if shift >= 0 else x * (1 << -shift)
    if y < 1:
        shift, y = shift - 1, 2 * y
    fine = one << (abs(shift).bit_length() + 8)
    low, high = _log_unit(y, fine)
    if shift:
        a, b = _scaled(_log_unit(Fraction(2), fine), Fraction(shift))
        low, high = low + a, high + b
    return _dyadic_interval(low, high, one)


def _fraction(text: Json, why: str) -> Fraction:
    """An exact number, written as text: a whole number or a fraction of two. Nothing else is read.

    It is read as every number of a file is (`core._read_number`, ADR 127): another form, or a
    fraction over 0, is refused with `why`, and a part of more than 4,300 digits in the reader's own
    words, whatever Python allows. `Fraction(text)` read it before, which failed on `1/00` and took
    as many digits as the interpreter allowed.
    """
    return _read_number(text, why)


def _rational_log_bounds(x: Fraction) -> Interval:
    """Enclose the log of a positive rational using log(x) = log(m) + k log(2)."""
    if x == 1:
        return Fraction(0), Fraction(0)
    k = x.numerator.bit_length() - x.denominator.bit_length()
    reduced = x * Fraction(2) ** -k
    if reduced < 1:
        reduced *= 2
        k -= 1
    low, high = _log_series_bounds(reduced)
    two_low, two_high = _log_series_bounds(Fraction(2))
    return (
        low + k * (two_low if k >= 0 else two_high),
        high + k * (two_high if k >= 0 else two_low),
    )


def _log_series_bounds(argument: Fraction) -> Interval:
    """Enclose log of a rational from 1 to 2, via the series for twice atanh(z)."""
    scale = 2**160
    z = (argument - 1) / (argument + 1)
    power = int(z * scale)
    square = int(z**2 * scale)
    total = 0
    for n in range(48):
        total += power // (2 * n + 1)
        power = power * square // scale
    # 0 <= z <= 1/3. Each power loses less than 3 units: the previous loss is
    # divided by at least 9, and rounding the square and product costs less than 2.
    # The term division loses less than one more unit. The geometric tail of
    # twice the series is at most 2 * (1/3)^97 / (1 - 1/9) < 2^-151.
    return Fraction(2 * total, scale), Fraction(2 * total + 2 * 48 * 4 + 512, scale)


def _scaled(a: Interval, number: Fraction) -> Interval:
    one, two = _exact(a[0] * number), _exact(a[1] * number)
    return (min(one, two), max(one, two))


def _times_interval(a: Interval, b: Interval) -> Interval:
    products = [_exact(x * y) for x in a for y in b]
    return (min(products), max(products))


def _power_interval(a: Interval, power: int) -> Interval:
    """All powers that a number in the interval may have, as tight as an interval can be.

    Each end is raised with `_exact_power`, so a power too large to make is refused before it is.
    """
    low, high = _exact_power(a[0], power), _exact_power(a[1], power)
    if power % 2 == 0 and a[0] < 0 < a[1]:
        return (Fraction(0), max(low, high))
    if power % 2 == 0 and a[1] <= 0:
        return (high, low)
    return (low, high)


def _interval_of(
    a: Polynomial, box: dict[int, Interval], *, most_power: int | None = _MOST_POWER
) -> Interval:
    """An interval that holds the formula at every point of the box. It may be wider than needed.

    Each power is asked by its size before it is made (`_exact_power`), and each product and sum
    after (`_exact`), also with `most_power` None, as at an exact witness, where a power has no
    cap of its own.
    """
    low = high = Fraction(0)
    for monomial, number in a.items():
        part: Interval = (Fraction(1), Fraction(1))
        for atom, power in monomial:
            _ask(most_power is None or power <= most_power, "a power is too high to be followed")
            part = _times_interval(part, _power_interval(box[atom], power))
        part = _scaled(part, number)
        low, high = _exact(low + part[0]), _exact(high + part[1])
    return (low, high)


def _derivative(a: Polynomial, atom: int) -> Polynomial:
    found: Polynomial = {}
    for monomial, number in a.items():
        powers = dict(monomial)
        power = powers.get(atom, 0)
        if power:
            powers[atom] = power - 1
            rest = tuple(sorted((n, p) for n, p in powers.items() if p))
            found[rest] = found.get(rest, Fraction(0)) + number * power
    return {monomial: number for monomial, number in found.items() if number}

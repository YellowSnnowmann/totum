"""Exact polynomials with rational coefficients, and the linear programs that search for proofs.

A polynomial maps each product of powers to its coefficient. The names in it are whole numbers, and
what those stand for is the business of `totum.prover.core`.
"""

import sys
from array import array
from collections.abc import Mapping
from dataclasses import dataclass, replace
from fractions import Fraction
from functools import partial
from itertools import compress
from math import gcd, lcm
from operator import lt

Monomial = tuple[tuple[int, int], ...]
"""The power of each name, in the order of the names. No power is zero."""

Polynomial = Mapping[Monomial, Fraction]
ONE: Monomial = ()


def constant(number: Fraction | int) -> Polynomial:
    """A polynomial that is one number."""
    return {ONE: Fraction(number)} if number else {}


def times(a: Monomial, b: Monomial) -> Monomial:
    """The product of two products of powers."""
    powers = dict(a)
    for name, power in b:
        powers[name] = powers.get(name, 0) + power
    return tuple(sorted(powers.items()))


def over(a: Monomial, b: Monomial) -> Monomial | None:
    """`a` divided by `b`, or `None` if that leaves a power below zero."""
    powers = dict(a)
    for name, power in b:
        powers[name] = powers.get(name, 0) - power
    if any(power < 0 for power in powers.values()):
        return None
    return tuple(sorted((name, power) for name, power in powers.items() if power))


def take_out(a: Monomial, part: Monomial) -> Monomial:
    """`a` divided by a part that it is known to have."""
    rest = over(a, part)
    if rest is None:
        raise ArithmeticError(f"{part} is not a part of {a}")
    return rest


def add(a: Polynomial, b: Polynomial, scale: Fraction | int = 1) -> Polynomial:
    """`a + scale * b`.

    Each term is `total.get(monomial, Fraction(0)) + scale * number`, worked out without a zero
    made for each term, or a product by the whole number 1: a new term is the fraction that it
    is, and anything else is made a fraction, as 0 + it.
    """
    total = dict(a)
    get = total.get
    one = type(scale) is int and scale == 1
    for monomial, number in b.items():
        value = number if one else scale * number
        have = get(monomial)
        if have is not None:
            found = have + value
        else:
            found = value if type(value) is Fraction else Fraction(0) + value
        if found:
            total[monomial] = found
        else:
            total.pop(monomial, None)
    return total


def divided(a: Polynomial, by: Polynomial) -> tuple[Polynomial, Polynomial]:
    """What `a` is in terms of `by`: `a = first * by + second`.

    No term of the second can be divided by the largest term of `by`, in the order of a dictionary.
    """
    names = sorted({name for part in (a, by) for monomial in part for name, _ in monomial})

    def size(monomial: Monomial) -> tuple[int, ...]:
        powers = dict(monomial)
        return tuple(powers.get(name, 0) for name in names)

    largest = max(by, key=size)
    first: Polynomial = {}
    second: Polynomial = {}
    while a:
        top = max(a, key=size)
        share = over(top, largest)
        if share is None:
            second = add(second, {top: a[top]})
            a = add(a, {top: a[top]}, -1)
            continue
        number = a[top] / by[largest]
        first = add(first, {share: number})
        a = add(a, {times(share, monomial): number * n for monomial, n in by.items()}, -1)
    return first, second


def solve_nonnegative(
    columns: list[Polynomial], target: Polynomial, preferred: list[bool]
) -> list[Fraction] | None:
    """Numbers, none below zero, with which the columns add up to the target, or `None`.

    If it can, it gives a share to a `preferred` column. This is the simplex method, with the rule
    of Bland, which never goes in circles. Nobody has to trust it: whoever asks can add up the
    columns.

    Each row of the table is kept in whole numbers: it is the row of the textbook, times a number
    above zero that nobody needs to know. So no fraction is brought to its lowest terms on the way.
    `gains` says how much the total would gain by each column, and is kept up to date like a row.
    """
    rows = sorted(set(target).union(*columns))
    if set(target) - set().union(*columns):
        return None
    width = len(columns)
    packings = [_packing(code, width + 1) for code in _CODES]
    lines: list[list[int]] = []
    total = [Fraction(0)] * (width + 1)
    for entries in _by_row(columns, rows, target):
        sign = -1 if entries.get(width, 0) < 0 else 1
        line = _whole_sparse(entries, width + 1, sign)
        for j, number in entries.items():
            total[j] += sign * number
        lines.append(line)
    first = _whole(total)
    packing = _narrowest(packings, max(_largest(line) for line in (*lines, first)))
    table = [_row(line, packing) for line in lines]
    # Each row starts with a column of its own, which is not written down. Those have to go.
    basis = [width + i for i in range(len(rows))]
    gains = _row(first, packing)

    def widen() -> None:
        """Pack every row in wider slots, once a row no longer fits in a narrow one."""
        nonlocal gains, packing
        packing = _narrowest(packings, max(_largest(line.numbers) for line in (*table, gains)))
        table[:] = [_row(line.numbers, packing) for line in table]
        gains = _row(gains.numbers, packing)

    def pivot(at: int, entering: int) -> None:
        nonlocal gains
        # The row is taken out of many lines, so its bound is made as small as it can be first.
        row = table[at] = replace(table[at], bound=_largest(table[at].numbers))
        share = row.numbers[entering]
        spilled = False
        for i, line in enumerate(table):
            by = line.numbers[entering]
            if i != at and by:
                table[i] = made = _without(line, row, share, by, packing)
                spilled |= made.packed is None
        if gains.numbers[entering]:
            gains = _without(gains, row, share, gains.numbers[entering], packing)
            spilled |= gains.packed is None
        basis[at] = entering
        if spilled and packing is not packings[-1]:
            widen()

    def improve() -> None:
        """Raise the total gain as far as it goes."""
        while True:
            # The first column that gains, in order: the rule of Bland.
            entering = next(compress(range(width), map(_above_zero, gains.numbers)), None)
            if entering is None:
                return
            at = -1
            for i, row in enumerate(table):
                line = row.numbers
                if line[entering] <= 0:
                    continue
                if at >= 0:
                    # The row gives way first for which line[-1] / line[entering] is the least.
                    best = table[at].numbers
                    here, there = line[-1] * best[entering], best[-1] * line[entering]
                    if here > there or (here == there and basis[i] > basis[at]):
                        continue
                at = i
            if at < 0:
                return
            pivot(at, entering)

    improve()
    if any(b >= width and left.numbers[-1] for b, left in zip(basis, table, strict=True)):
        return None
    gains = _row([0] * (width + 1), packing)
    for i in range(len(basis)):
        if basis[i] >= width:
            line = table[i].numbers
            entering = next((j for j in range(width) if line[j] and j not in basis), None)
            if entering is not None:
                if line[entering] < 0:  # The row says that nothing is nothing, either way.
                    table[i] = _negated(table[i])
                pivot(i, entering)
    kept = [i for i, b in enumerate(basis) if b < width]  # The rest say that nothing is nothing.
    table[:], basis[:] = [table[i] for i in kept], [basis[i] for i in kept]
    if any(preferred):
        gains = _row(_preferred_gains(preferred, basis, [row.numbers for row in table]), packing)
        if gains.packed is None and packing is not packings[-1]:
            widen()
        improve()
    found = [Fraction(0)] * width
    for b, kept_row in zip(basis, table, strict=True):
        found[b] = Fraction(kept_row.numbers[-1], kept_row.numbers[b])
    return found


_above_zero = partial(lt, 0)
"""Whether a number is above zero."""


def _whole(line: list[Fraction]) -> list[int]:
    """The same row times a number above zero, in whole numbers with no common factor."""
    by = lcm(*(number.denominator for number in line))
    return _lowest([number.numerator * (by // number.denominator) for number in line])


def _preferred_gains(preferred: list[bool], basis: list[int], lines: list[list[int]]) -> list[int]:
    """How much the total gains by each column, for the second round: the row of `_whole` of the
    preferred columns, less each row of a preferred column over its own entry there.

    It is worked out times the least number that each of those entries divides, so in whole
    numbers from the start. The row of whole numbers with no common factor is the same either way.
    """
    chosen = [(b, line) for b, line in zip(basis, lines, strict=True) if preferred[b]]
    scale = lcm(*(abs(line[b]) for b, line in chosen))
    wanted = [scale * int(p) for p in preferred] + [0]
    for b, line in chosen:
        by = scale // line[b]
        wanted = [w - by * x for w, x in zip(wanted, line, strict=True)]
    return _lowest(wanted)


def _by_row(
    columns: list[Polynomial], rows: list[Monomial], target: Polynomial
) -> list[dict[int, Fraction]]:
    """For each row, the entry of each column that has one there, and the target's after them.

    The table is mostly empty, so it is read column by column, and not entry by entry.
    """
    index = {row: i for i, row in enumerate(rows)}
    entries: list[dict[int, Fraction]] = [{} for _ in rows]
    for j, column in enumerate(columns):
        for monomial, number in column.items():
            if number:
                entries[index[monomial]][j] = number
    width = len(columns)
    for monomial, number in target.items():
        if number:
            entries[index[monomial]][width] = number
    return entries


def _whole_sparse(entries: Mapping[int, Fraction], size: int, sign: int) -> list[int]:
    """`_whole` of the row of `size` entries that is `sign` times `entries`, and 0 elsewhere."""
    by = lcm(*(number.denominator for number in entries.values()))
    line = [0] * size
    for j, number in entries.items():
        line[j] = sign * number.numerator * (by // number.denominator)
    return _lowest(line)


def _lowest(line: list[int]) -> list[int]:
    """The same row with no common factor, so the one row of whole numbers that it stands for."""
    shared = gcd(*line)
    return [number // shared for number in line] if shared > 1 else line


# Most of the time goes into taking one row of the table out of another, entry by entry. So a row
# is also kept as one long whole number, in which each entry has a slot of some bits: the row is
# the sum of each entry times its own power of two. Taking one row out of another is then two
# products and a difference of whole numbers, which Python works out in C, and not a step of Python
# for each entry. The entries are read back all at once, through an `array`. This is exact while no
# entry is half of what a slot holds or further from zero, so each row carries a bound to show
# that it is not.
#
# A slot is as narrow as the table allows: 16 bits while every entry is less than 2^15 from zero,
# then 32, then 64 (`_CODES`). The work of a product and of the way back grows with the slots, and
# most tables keep small entries. Once a row would not fit, every row is packed again in the next
# width (`widen` in `solve_nonnegative`). The entries are the same in any width, so the answer is.


@dataclass(frozen=True, slots=True)
class _Packing:
    """How a table packs its rows: `code` is the code of `array` for a slot of `slot` bits, no
    entry is `half` or further from zero, and `offset` is `half` in each of `size` slots."""

    code: str
    slot: int
    half: int
    offset: int
    size: int


def _packing(code: str, size: int) -> _Packing:
    """The packing of rows of `size` entries in slots of the array code `code`."""
    slot = 8 * array(code).itemsize
    half = 1 << (slot - 1)
    offset = int.from_bytes(half.to_bytes(slot // 8, sys.byteorder) * size, sys.byteorder)
    return _Packing(code, slot, half, offset, size)


_CODES = tuple(next(code for code in "hilq" if array(code).itemsize == size) for size in (2, 4, 8))
"""The codes of `array` for slots of 16, 32 and 64 bits, narrowest first."""


def _narrowest(packings: list[_Packing], largest: int) -> _Packing:
    """The narrowest packing in which an entry this far from zero fits, or else the widest."""
    return next((one for one in packings if largest < one.half), packings[-1])


@dataclass(frozen=True, slots=True)
class _Row:
    """A row of the table in whole numbers with no common factor.

    `packed` is the same row as one whole number, or `None` if an entry does not fit in a slot.
    No entry is further from zero than `bound`.
    """

    numbers: list[int]
    packed: int | None
    bound: int


def _largest(numbers: list[int]) -> int:
    """How far from zero the entry furthest from it is."""
    return max(max(numbers), -min(numbers))


def _row(numbers: list[int], packing: _Packing) -> _Row:
    """A row of whole numbers with no common factor, packed if every entry fits in a slot."""
    bound = _largest(numbers)
    if bound >= packing.half:
        return _Row(numbers, None, bound)
    # Each slot holds its entry in two's complement. With the top bit turned over, it holds the
    # entry plus `half` instead, which is between 0 and `2 * half`, so slots do not overlap.
    offset = packing.offset
    raised = int.from_bytes(array(packing.code, numbers).tobytes(), sys.byteorder) ^ offset
    return _Row(numbers, raised - offset, bound)


def _unpacked(packed: int, packing: _Packing) -> list[int]:
    """The entries of a packed row, each of which is less than `half` from zero."""
    offset = packing.offset
    raised = (packed + offset) ^ offset  # The way back from `_row`.
    size = packing.size * packing.slot // 8
    return array(packing.code, raised.to_bytes(size, sys.byteorder)).tolist()


def _negated(row: _Row) -> _Row:
    """The row times minus one."""
    packed = None if row.packed is None else -row.packed
    return _Row([-number for number in row.numbers], packed, row.bound)


def _without(line: _Row, row: _Row, share: int, by: int, packing: _Packing) -> _Row:
    """The line with as much of the row taken out as leaves nothing of it in one column.

    `share` is the entry of the row in that column, which is above zero, and `by` is that of the
    line. The answer is `share * line - by * row`, which still stands for the same line, with no
    common factor. What `share` and `by` have in common divides every entry, so it is taken out of
    them first. No entry is further from zero than `share * line.bound + |by| * row.bound`, so if
    that is below the packing's `half`, the packed rows give the answer. A bound grows looser as
    rows are taken out of each other, so when it is too large, the true one is worked out before
    giving up.
    """
    shared = gcd(share, by)
    if shared > 1:
        share, by = share // shared, by // shared
    half = packing.half
    bound = share * line.bound + abs(by) * row.bound
    if bound >= half:
        bound = share * _largest(line.numbers) + abs(by) * row.bound
    if bound >= half or line.packed is None or row.packed is None:
        numbers = [share * x - by * y for x, y in zip(line.numbers, row.numbers, strict=True)]
        return _row(_lowest(numbers), packing)
    packed = (line.packed if share == 1 else share * line.packed) - by * row.packed
    numbers = _unpacked(packed, packing)
    common = gcd(*numbers)
    if common > 1:
        # Each entry is a multiple of `common`, so the packed row is too, slot by slot.
        packed //= common
        numbers = _unpacked(packed, packing)
        bound //= common
    return _Row(numbers, packed, bound)

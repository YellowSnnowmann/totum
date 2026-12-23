"""Derivatives in the start: unknowns that say how the state at a time changes with the start.

A statement of "joined", "tells" or "goes" may carry `in_start` (ADR 125): moves of the start, each
a direction or an unknown that never changes and is moved wherever it is, and blocks of unknowns,
each with a multi-index. Its words then say that at each moment each unknown of a block is the
derivative at h = 0 of its tracked unknown at the same time, that many times in each h, after a
start moved so, with all else as it was. `_read_in_start` reads the field, `_read_tangent` reads
the older `tangent` of ADR 116 as one direction with the block (1), and `_check_in_start` asks
what makes the words true.

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

from collections.abc import Sequence

from .atoms import Atom
from .core import Claim, Json, Polynomial, _ask
from .formulas import _change, _has_a_value, _reachable, _unknowns, _vanishes
from .polynomials import _add, _atom, _number, _polynomial, _says
from .statements import InStart, Move, Statement

_MOST_ORDER = 12
"""The largest order of a block: the sum of its multi-index."""

_MOST_TERMS = 20000
"""The most terms, in all, of the rates and starts that the checker works out for one statement.
A file could otherwise ask for a high order of a large motion and hold the checker for minutes.
Order 2 of the 12 unknowns of three masses in the plane works out 7,764, in about 1 s, and order 3
69,666, in 9 s (ADR 125)."""

_SMOOTH_OR_WHOLE = ("unknown", "pi", "sin", "cos", "root", "inverse", "exp", "log", "whole")
_ANALYTIC_SMOOTH = ("atan", "erf_integral", "gamma", "gamma_prime")

_NOT_SMOOTH = (
    "a derivative in the start needs rates made of sums, products, roots, one over, waves, e, "
    "logs, atan, erf, Gamma, and whole numbers"
)
_TOO_LARGE = (
    f"derivatives in the start too large to check: what the checker works out has more than "
    f"{_MOST_TERMS} terms in all"
)
_MOTION_ITSELF = (
    "the rates may have no derivative where the motion goes: what that needs is not in the rates "
    "of the motion itself"
)


def _read_tangent(data: Json, atoms: Sequence[Atom]) -> InStart:
    """Read the older field of ADR 116, `[[x, vx, d], ...]`, as one direction and the block (1)."""
    _ask(isinstance(data, list) and bool(data), "a derivative in the start names its pairs")
    tracked, ws, direction = [], [], []
    for one in data:
        _ask(
            isinstance(one, list) and len(one) == 3 and all(type(n) is int for n in one[:2]),
            "a derivative in the start is an unknown, its derivative, and a direction",
        )
        x, v, d = one
        _ask(
            all(0 <= n < len(atoms) and atoms[n].kind == "unknown" for n in (x, v)),
            "a derivative in the start is of an unknown",
        )
        tracked.append(x)
        ws.append(v)
        direction.append(_polynomial(d, len(atoms)))
    return InStart(tuple(tracked), (Move(direction=tuple(direction)),), (((1,), tuple(ws)),))


def _read_in_start(data: Json, atoms: Sequence[Atom]) -> InStart:
    """Read `{"moves": [...], "blocks": [...]}`, each unknown by its number.

    A move is `{"along": [[x, d], ...]}`, a direction with a formula for each tracked unknown, or
    `{"unknown": p}`. A block is `[[a1, ..., am], [[x, w], ...]]`: a whole number for each move,
    and for each tracked unknown, in the same order in every block and direction, its derivative.
    """
    _ask(
        isinstance(data, dict) and set(data) == {"moves", "blocks"},
        "derivatives in the start are its moves and its blocks",
    )
    moves_data, blocks_data = data["moves"], data["blocks"]
    _ask(
        isinstance(moves_data, list) and bool(moves_data),
        "derivatives in the start name their moves",
    )
    _ask(
        isinstance(blocks_data, list) and bool(blocks_data),
        "derivatives in the start name their blocks",
    )

    def unknown(n: object) -> int:
        _ask(
            type(n) is int and 0 <= n < len(atoms) and atoms[n].kind == "unknown",
            "a derivative in the start is of an unknown",
        )
        assert type(n) is int
        return n

    tracked: tuple[int, ...] | None = None
    blocks: list[tuple[tuple[int, ...], tuple[int, ...]]] = []
    for one in blocks_data:
        _ask(
            isinstance(one, list)
            and len(one) == 2
            and isinstance(one[0], list)
            and isinstance(one[1], list)
            and bool(one[1]),
            "a block of derivatives in the start is a multi-index and its pairs",
        )
        index, pairs = one
        _ask(
            len(index) == len(moves_data)
            and all(type(n) is int and n >= 0 for n in index)
            and sum(index) > 0,
            "the multi-index of a block has a whole number for each move, none below 0, and not "
            "all 0",
        )
        _ask(
            all(isinstance(pair, list) and len(pair) == 2 for pair in pairs),
            "a block pairs each tracked unknown with its derivative",
        )
        xs = tuple(unknown(x) for x, _ in pairs)
        _ask(
            tracked is None or xs == tracked,
            "every block names the tracked unknowns in one order",
        )
        tracked = xs
        blocks.append((tuple(index), tuple(unknown(w) for _, w in pairs)))
    assert tracked is not None
    moves: list[Move] = []
    for one in moves_data:
        _ask(
            isinstance(one, dict) and len(one) == 1 and set(one) <= {"along", "unknown"},
            "a move is a direction along the tracked unknowns, or an unknown",
        )
        if "unknown" in one:
            # What kind of atom it is is asked by `_check_in_start`, with what else it may be.
            number = one["unknown"]
            _ask(type(number) is int and 0 <= number < len(atoms), "a moved number is an atom")
            moves.append(Move(parameter=number))
            continue
        along = one["along"]
        _ask(
            isinstance(along, list)
            and all(isinstance(pair, list) and len(pair) == 2 for pair in along)
            and tuple(unknown(x) for x, _ in along) == tracked,
            "a direction has a formula for each tracked unknown, in the order of the blocks",
        )
        moves.append(Move(direction=tuple(_polynomial(d, len(atoms)) for _, d in along)))
    return InStart(tracked, tuple(moves), tuple(blocks))


def _start_of(atoms: Sequence[Atom], claim: Claim, unknown: int) -> Polynomial | None:
    """S, if the claim is `u - S == 0` or `S - u == 0` with no u in S, and else `None`."""
    kind, of = claim
    plain = ((unknown, 1),)
    sign = of.get(plain)
    if kind != "==" or sign not in (1, -1):
        return None
    rest = _add(of, {plain: sign}, -1)
    if unknown in _unknowns(atoms, rest):
        return None
    return _add({}, rest, -sign)


def _moved_start(s: Statement) -> dict[int, Polynomial]:
    """The start of each tracked unknown, from its one claim `x - S == 0`, when a number is moved.

    `_check_in_start` asks that there is exactly one claim at first that names each, and that it
    has that form, so this is what the words print as the start that is moved.
    """
    found = s.in_start
    assert found is not None
    moved: dict[int, Polynomial] = {}
    for x in found.tracked:
        naming = [claim for claim in s.start if x in _unknowns(s.atoms, claim[1])]
        _ask(
            len(naming) == 1 and _start_of(s.atoms, naming[0], x) is not None,
            "when a number is moved, the start of each tracked unknown is one claim x - S == 0 at "
            "first, and no other claim at first names it",
        )
        start = _start_of(s.atoms, naming[0], x)
        assert start is not None
        moved[x] = start
    return moved


def _smooth_or_whole(atoms: Sequence[Atom], *formulas: Polynomial) -> bool:
    """Whether every atom of these formulas, at any depth, is one that `_change` differentiates
    where it has a value, or a whole number, which never changes in a motion (ADR 108)."""
    return all(
        atoms[atom].kind in (*_SMOOTH_OR_WHOLE, *_ANALYTIC_SMOOTH)
        for atom in _reachable(atoms, *formulas)
    )


def _unit(size: int, i: int) -> tuple[int, ...]:
    return tuple(int(j == i) for j in range(size))


def _below(index: tuple[int, ...], i: int) -> tuple[int, ...]:
    return tuple(n - (j == i) for j, n in enumerate(index))


class _Count:
    """The terms that the checker has worked out so far, up to `_MOST_TERMS` in all."""

    def __init__(self) -> None:
        self.terms = 0

    def __call__(self, a: Polynomial) -> Polynomial:
        self.terms += len(a)
        _ask(self.terms <= _MOST_TERMS, _TOO_LARGE)
        return a


def _levels(
    atoms: Sequence[Atom], start: set[int], along: Sequence[int], order: int, needed: set[int]
) -> None:
    """Add to `needed` what the derivatives of these atoms need, along each of `along`, through
    `order`: level 1 is what `_change` of each atom of `start` needs, and level j + 1 what that of
    each atom of level j needs. An atom whose derivatives are worked out once need not be again."""
    seen, frontier = set(start), set(start)
    for _ in range(order):
        level: set[int] = set()
        for atom in sorted(frontier):
            for y in along:
                _change(atoms, _atom(atom), {y: _number(1)}, level)
        needed |= level
        frontier = level - seen
        seen |= level
        if not frontier:
            return


def _check_in_start(s: Statement) -> None:
    """Ask what makes each block the derivative of its tracked unknown in the start, so moved.

    With T the unknowns of the blocks, B the other unknowns that move, X the tracked ones, O the
    rest of B, P the moved numbers, and K the largest order, it asks:

    1. **Shape.** X and T are named once each, apart, and have rates; the multi-indices are apart,
       of order K at most `_MOST_ORDER`, hold the first order of each move, and are closed
       downwards: with a block, each block one below it in a move is there too. A moved number is a
       plain unknown that is fixed, not a limit, and moved once.
    2. No rate of B has an unknown of T in it, at any depth.
    3. Every unknown in the rates of B moves or is fixed, so B is a flow with fixed numbers.
    4. Every rate, of B and of T, is made of atoms that `_change` differentiates where they have a
       value, or of whole numbers, which are fixed (ADR 108) and which `_change` passes over.
    5. No rate of O has an unknown of X or of P in it. A direction is made of fixed unknowns that
       are not limits and not moved. With P, each x of X has one claim at first that names it,
       `x - S == 0`, with S made of such unknowns, smooth atoms and whole numbers; and a claim at
       first that names P is one of those, or the start of a block.
    6. **The starts.** A block of the first order along a direction starts at that direction,
       written as it is (`_says`). A block with two or more units of directions, or one of a
       direction and one of P, starts at 0, as no direction holds P. A block of P alone starts at
       a formula V of fixed unknowns, `w - V == 0`, and V less the same derivative of S in P
       vanishes.
    7. **The rates are the derivative.** For each move i, Delta_i is `_change` with the slopes
       w_(e_i) for x, w_(b + e_i) for w_b, and 1 for the moved number. Each block's rate, from
       the lowest order up, is Delta_i of the one below it, worked out from that computed form
       and not from the written rate; the written rate less it vanishes. What is worked out has at
       most `_MOST_TERMS` terms in all.
    8. **C^K where the motion goes, and no shorter.** Each atom that the derivatives through K of
       the atoms of the rates of B, along B and P, need, and each that step 7 needed, is in the
       rates of B or has a value whatever is true; so is each atom of the rates of T, whose
       unknowns are in B, T, or fixed.
    9. **The start is C^K in P.** Each atom that the derivatives through K of S along P need, and
       that step 6 needed, is in the claims at first or has a value whatever is true.

    **Why that is enough.** Let U be the states of B, with P near its value, at which every atom of
    the rates of B has a value. By 8 every atom that a derivative through K asks for has one there
    too, and each is smooth on an open set where it and what it asks for have a value (ADR 116), so
    U is open and the rates are C^K in the state and P on it. A whole number is one fixed number.
    A motion of B stays in U. The flow from xi(h) = S(p + h_P) + sum h_i d_i, with the rates at
    p + h_P, is then C^K in h near 0 at each moment of the motion, and d/dt commutes with the
    derivatives in h (Hartman, Ordinary Differential Equations, chapter V, section 4, "Higher
    Order Differentiability"); xi is C^K by 9, as `_change` refuses every atom that it cannot
    differentiate. Differentiating x' = f in h gives W_a' = Delta^a f, by the chain rule along h,
    which is what `_change` with those slopes works out where the atoms it needs have a value;
    by 5 O does not move with h, and the other fixed numbers are "all else as it was". At the
    start W_a is the derivative of xi, which is what 6 asks. By 7 the written rates are that
    wherever the rates of B have a value. The system is triangular: the rate of w_a is Df w_a and
    terms of lower blocks, with coefficients that are continuous along the motion, so by induction
    on the order each block is the one solution from its start, and it goes on as long as B's.
    """
    found = s.in_start
    assert found is not None
    atoms = s.atoms
    tracked, moves, blocks = found.tracked, found.moves, found.blocks
    derivatives = found.derivatives()
    named = [*tracked, *derivatives]
    _ask(len(set(named)) == len(named), "a derivative in the start names an unknown twice")
    _ask(set(named) <= s.rates.keys(), "a derivative in the start is of an unknown that moves")
    indices = [index for index, _ in blocks]
    table = dict(blocks)
    _ask(len(table) == len(blocks), "two blocks of derivatives in the start have one multi-index")
    _ask(
        found.order() <= _MOST_ORDER,
        f"a derivative in the start is of order {_MOST_ORDER} at most",
    )
    size = len(moves)
    _ask(
        all(_unit(size, i) in table for i in range(size)),
        "each move of a derivative in the start has a block of the first order",
    )
    _ask(
        all(
            sum(_below(index, i)) == 0 or _below(index, i) in table
            for index in indices
            for i in range(size)
            if index[i]
        ),
        "a block of derivatives in the start needs each block one below it in a move",
    )
    moved = [move.parameter for move in moves if move.parameter is not None]
    still = s.fixed - s.limits.keys()
    for p in moved:
        _ask(atoms[p].kind == "unknown", "a moved number is a plain unknown")
        _ask(
            p in s.fixed and p not in s.rates,
            "a moved number is one that never changes in the motion: it is fixed",
        )
        _ask(p not in s.limits, "a moved number is not where something settles")
    _ask(len(set(moved)) == len(moved), "a number is moved twice")
    # A number of a way, of what is assumed, or of a premise at every point is no one number.
    bound = {
        n
        for ending in (*s.endings, *s.assumed)
        for n in (*ending.some, *(m for part in ending.says for m in part.each))
    } | {n for premise in s.everywhere for n in premise.at}
    _ask(not set(moved) & bound, "a moved number is one number, not one that a claim binds")
    params = set(moved)
    ts = set(derivatives)
    base = s.rates.keys() - ts
    rates = {atom: s.rates[atom] for atom in sorted(base)}
    _ask(
        not _unknowns(atoms, *rates.values()) & ts,
        "the motion leans on a derivative in its start",
    )
    _ask(
        _unknowns(atoms, *rates.values()) <= base | s.fixed,
        "an unknown in the rates has no rate and is not fixed, so there is no derivative in the "
        "start",
    )
    _ask(_smooth_or_whole(atoms, *s.rates.values()), _NOT_SMOOTH)
    others = base - set(tracked)
    unmoved = _unknowns(atoms, *(rates[atom] for atom in others))
    _ask(
        not unmoved & set(tracked),
        "an unknown that the start does not move changes with one that it does",
    )
    _ask(
        not unmoved & params, "an unknown that the start does not move changes with a moved number"
    )
    for move in moves:
        for d in move.direction or ():
            # It has a value at the start, where its block is it, and it is one number throughout.
            _ask(_unknowns(atoms, d) <= still, "a direction is made of what never changes")
            _ask(
                not _unknowns(atoms, d) & params,
                "a direction holds no moved number: move the number on its own",
            )
    order = found.order()
    _capped = _Count()
    used: set[int] = set()
    begins: dict[int, Polynomial] = {}
    needed_start: set[int] = set()
    if params:
        begins = _moved_start(s)
        for x, at in begins.items():
            _ask(
                _unknowns(atoms, at) <= still and _smooth_or_whole(atoms, at),
                "the start of a tracked unknown, when a number is moved, is made of what never "
                "changes, with sums, products, roots, one over, waves, e, logs, atan, erf, Gamma, "
                "and whole numbers",
            )
            used |= {n for n, claim in enumerate(s.start) if x in _unknowns(atoms, claim[1])}
    # The derivatives of each start in P, through each block of P alone.
    of_p: dict[tuple[int, ...], list[Polynomial]] = {
        (0,) * size: [begins.get(x, {}) for x in tracked]
    }
    for index in sorted(indices, key=lambda one: (sum(one), one)):
        ws = table[index]
        directions = sum(n for n, move in zip(index, moves, strict=True) if move.parameter is None)
        if directions == 1 and sum(index) == 1:
            i = index.index(1)
            direction = moves[i].direction
            assert direction is not None
            for w, d in zip(ws, direction, strict=True):
                expected = _add(_atom(w), d, -1)
                _ask(
                    _says(s.start, "==", expected),
                    "a derivative in the start does not start at its direction",
                )
                used |= _matching(s.start, expected)
            continue
        if directions:
            for w in ws:
                _ask(
                    _says(s.start, "==", _atom(w)),
                    "a derivative in the start along a direction and another move, or twice "
                    "along a direction, does not start at 0",
                )
                used |= _matching(s.start, _atom(w))
            continue
        i = max(j for j, n in enumerate(index) if n)
        number = moves[i].parameter
        assert number is not None
        lower = of_p[_below(index, i)]
        of_p[index] = [
            _capped(_change(atoms, one, {number: _number(1)}, needed_start)) for one in lower
        ]
        for w, expected in zip(ws, of_p[index], strict=True):
            starts = [
                (n, value)
                for n, claim in enumerate(s.start)
                if (value := _start_of(atoms, claim, w)) is not None
                and _unknowns(atoms, value) <= still
                and _vanishes(atoms, _add(value, expected, -1))
            ]
            _ask(
                bool(starts),
                "a derivative in a moved number does not start at that derivative of the start",
            )
            used |= {n for n, _ in starts}
    for n, (_, of) in enumerate(s.start):
        _ask(
            n in used or not _unknowns(atoms, of) & params,
            "a claim at first that holds a moved number is the start of a tracked unknown or of "
            "a derivative",
        )
    needed: set[int] = set()
    slopes = []
    for i, move in enumerate(moves):
        slope = {x: _atom(w) for x, w in zip(tracked, table[_unit(size, i)], strict=True)}
        for index, ws in blocks:
            up = tuple(n + (j == i) for j, n in enumerate(index))
            if up in table:
                slope |= {w: _atom(v) for w, v in zip(ws, table[up], strict=True)}
        if move.parameter is not None:
            slope[move.parameter] = _number(1)
        slopes.append(slope)
    worked: dict[tuple[int, ...], list[Polynomial]] = {(0,) * size: [rates[x] for x in tracked]}
    for index in sorted(indices, key=lambda one: (sum(one), one)):
        i = max(j for j, n in enumerate(index) if n)
        lower = worked[_below(index, i)]
        _ask(
            all(_unknowns(atoms, one) & ts <= slopes[i].keys() for one in lower),
            "a derivative in the start is of a block that has no block above it",
        )
        worked[index] = [_capped(_change(atoms, one, slopes[i], needed)) for one in lower]
        for w, expected in zip(table[index], worked[index], strict=True):
            _ask(
                _vanishes(atoms, _add(s.rates[w], expected, -1)),
                "the rate of a derivative in the start is not the derivative of the rates along it",
            )
    there = _reachable(atoms, *rates.values())
    _levels(atoms, there, sorted(base | params), order, needed)
    # In the motion's own rates, so that the motion with its derivatives goes on exactly as long.
    _ask(all(atom in there or _has_a_value(atoms, atom) for atom in needed), _MOTION_ITSELF)
    _ask(
        all(
            atom in there or _has_a_value(atoms, atom)
            for atom in _reachable(atoms, *(s.rates[w] for w in derivatives))
        ),
        "the rate of a derivative in the start has what the rates of the motion itself do not have",
    )
    _ask(
        _unknowns(atoms, *(s.rates[w] for w in derivatives)) <= s.rates.keys() | s.fixed,
        "the rate of a derivative in the start has an unknown that has no rate and is not fixed",
    )
    if params:
        _levels(atoms, _reachable(atoms, *begins.values()), sorted(params), order, needed_start)
        at_first = _reachable(atoms, *(of for _, of in s.start))
        _ask(
            all(atom in at_first or _has_a_value(atoms, atom) for atom in needed_start),
            "the start may have no derivative in a moved number: what that needs is not in the "
            "claims at first",
        )


def _matching(claims: Sequence[Claim], of: Polynomial) -> set[int]:
    """The places of the claims `of == 0`, either way round, as `_says` finds them."""
    sides = [of, _add({}, of, -1)]
    return {n for n, (kind, here) in enumerate(claims) if kind == "==" and here in sides}

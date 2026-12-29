"""Numbers that a motion defines in what `claimed_everywhere` claims, asked as `certificates/` asks.

In a stated `same_for_all`, what is claimed at every point of a chosen field may hold a number
that a motion defines, as `drift.end(x)(Z(q), q) - Z(q) == 0` (ADR 156). `_ask_claimed_values`
asks of such a premise what `certificates.fields_chosen._ask_premises_claimed` and
`certificates.claimed_values` ask of it, in their words and their order, before the file is
written: no chosen number inside one; no field read through its motion; not in a shown
`same_for_all`; and a polynomial around each and in its arguments.
"""

from collections.abc import Iterable, Sequence

from totum.certificates.claimed_values import (
    _NOT_AT_POLYNOMIALS,
    _SAID_NOT_SHOWN,
    _read_through,
)
from totum.errors import ChemError
from totum.prover.core.claims import Claim
from totum.prover.core.state import _Name
from totum.prover.core.unknowns import Unknown, _all_names_in, _is_unknown, _parts_of
from totum.prover.polynomials import Polynomial

_PLAIN_FACTOR = (
    "what is claimed of the numbers has one inside a root, a division, or another atom, so far: "
    "write each as a plain factor"
)
"""As `certificates.fields_chosen._ask_premises_claimed` says it of a chosen number inside an
atom."""


def _names_of(formulas: Iterable[Unknown]) -> list[_Name]:
    """Every name that these formulas reach, as the checker's walk of their atoms does."""
    return _all_names_in(*(part for one in formulas for part in _parts_of(one)))


def _defined_names(formulas: Iterable[Unknown]) -> list[_Name]:
    """The numbers that a motion defines among the names of these formulas, at any depth."""
    return [name for name in _names_of(formulas) if name.follow is not None]


def _arguments_of(name: _Name) -> tuple[Unknown, ...]:
    """The arguments of a number that a motion defines, or of a jet of a field."""
    if name.follow is not None:
        return name.follow.arguments
    assert name.jet is not None
    return tuple(name.jet.arguments)


def _inside(name: _Name) -> list[Polynomial]:
    """What one name is made of beside what `_all_names_in` walks: under a root, one over, e to a
    power, a log, a wave or another function."""
    found = [
        one
        for one in (name.square, name.inverse, name.exp, name.log, name.analytic_of)
        if one is not None
    ]
    found += list(name.least or ())
    found += [
        part for one in (name.wave_angle, name.arg) if one is not None for part in _parts_of(one)
    ]
    return found


def _every_name(formulas: Iterable[Unknown]) -> list[_Name]:
    """Every name that these formulas reach, also under a root, a log, a wave or another
    function, each once, in the order of their numbers."""
    found: dict[int, _Name] = {}
    waiting = [part for one in formulas for part in _parts_of(one)]
    while waiting:
        for one in _all_names_in(waiting.pop()):
            if one.number not in found:
                found[one.number] = one
                waiting += _inside(one)
    return [found[n] for n in sorted(found)]


def _reaches(name: _Name, numbers: set[int]) -> bool:
    """Whether a name is made of one of `numbers`, at any depth."""
    waiting, seen = _inside(name), {name.number}
    while waiting:
        for one in _all_names_in(waiting.pop()):
            if one.number in numbers:
                return True
            if one.number not in seen:
                seen.add(one.number)
                waiting += _inside(one)
    return False


def _ask_claimed_values(
    claims: Sequence[Claim],
    where: Sequence[Claim],
    lists: Iterable[int],
    shown: bool,
) -> frozenset[int]:
    """Ask what the checker asks of the numbers that a motion defines in a claimed premise.

    `lists` are the numbers that `same_for_all` chooses, and `shown` that it is shown. Gives the
    numbers of those names and of the jets at them, which the premise's shape may hold. A premise
    without such a number is not asked, and gives none.
    """
    formulas = [claim.of for claim in (*where, *claims)]
    defined = _defined_names(formulas)
    if not defined:
        return frozenset()
    chosen = set(lists)
    for name in defined:
        if any(part.number in chosen for part in _names_of(name.follow.arguments)):  # type: ignore[union-attr]
            raise ChemError(_PLAIN_FACTOR)
    why = _field_through(defined)
    if why is not None:
        raise ChemError(why)
    if shown:
        raise ChemError(_SAID_NOT_SHOWN)
    numbers = {name.number for name in defined}
    names = _names_of(claim.of for claim in claims)
    jets = [
        name
        for name in names
        if name.jet is not None
        and any(one.number in numbers for one in _names_of(name.jet.arguments))
    ]
    valued = numbers | {name.number for name in jets}
    for name in [*defined, *jets]:
        for part in _names_of(_arguments_of(name)):
            if not (_is_unknown(part) or part.jet is not None or part.number in numbers):
                raise ChemError(_NOT_AT_POLYNOMIALS)
    # One over such a number. A root, a wave or another function of one was refused above, as a
    # name outside the lists, and e to a power or a log of one is refused after this, by
    # `_ask_polynomial`, in the words that the checker says first.
    for claim in claims:
        below = [part for key in claim.of.below for part in _all_names_in(key.base)]
        if any(part.number in valued or _reaches(part, valued) for part in below):
            raise ChemError(_NOT_AT_POLYNOMIALS)
    return frozenset(valued)


def _field_through(defined: Sequence[_Name]) -> str | None:
    """The checker's refusal of a field that these numbers read through their motions, at any
    depth, or `None` (`certificates.claimed_values._field_through`): the first field by name, of
    the first motion by name that holds it, among the motions met from these numbers through the
    numbers that their rates and ends hold, each once."""
    waiting = [name.follow.definition for name in defined]  # type: ignore[union-attr]
    met: dict[int, object] = {}
    found: list[tuple[str, str]] = []
    while waiting:
        definition = waiting.pop()
        if id(definition) in met:
            continue
        met[id(definition)] = definition
        base = [definition.rates[one.number] for one in definition.base()]
        held = _every_name([*base, definition.until])
        found += [
            (name.jet.field._name, definition.name)
            for name in [*held, *_every_name(definition.start.values())]
            if name.jet is not None
        ]
        waiting += [name.follow.definition for name in held if name.follow is not None]
    return _read_through(*min(found)) if found else None

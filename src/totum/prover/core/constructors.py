"""The words that make an unknown: `unknown`, `unknown_like`, and `measured_unknown`.

`unknown("x", "m")` is a length that nobody has chosen. It makes a `_Name` with its unit, bounds,
role, and the evidence for where it came from, and the same name each time that a claim runs
again. `measured_unknown` is one that has a value and a bound, and keeps the `measured` mark.
`_plain_name_or_refuse` is the check of names that `angle` and `integer` share.
"""

from collections.abc import Sequence
from copy import copy
from fractions import Fraction
from types import FunctionType

from totum.certificates.names import _LONGEST_NAME, _TOO_LONG, _plain_name
from totum.checking.evidence import UnknownEvidence, keep_declaration, note
from totum.errors import ChemError
from totum.numbers.dimensions import _unit_name
from totum.numbers.unit_parsing import parse_unit
from totum.numbers.units import Quantity, as_quantity
from totum.prover.core.state import _PLAIN, _Name, _names, _now
from totum.prover.core.unknowns import (
    Unknown,
    _all_names_in,
    _alone,
    _is_unknown,
    _named,
    _names_in,
    _partial_sources,
    _parts_of,
)
from totum.prover.motion import Shown


# --- What a program uses. ---
def _plain_name_or_refuse(name: object, advice: str) -> None:
    """Refuse a name that is not a plain word, as the checker would, so that none is printed.

    A name longer than the checker reads (ADR 127) is refused with the checker's words.
    """
    if not isinstance(name, str) or not name.strip():
        raise ChemError(advice)
    if len(name) > _LONGEST_NAME:
        raise ChemError(_TOO_LONG)
    if not _plain_name(name):
        raise ChemError(
            f"{name!r} cannot name an unknown: a name is ASCII letters, digits, and _ ' ^ | #, "
            "in words with single spaces, with a letter in it, so that it cannot pass for part of "
            "a claim when a proof is printed"
        )


def unknown_like(name: str, like: Unknown) -> Unknown:
    """An unknown with no value chosen, and the dimension of `like`: for words that make state."""
    cases = _now.cases
    made = cases.name(name, like.dimension, None) if cases else _named(name, like.dimension, None)
    return Unknown({((made.number, 1),): Fraction(1)}, {}, like.dimension)


def _unknown_evidence(
    function: object,
    statements: Sequence[object],
    declarations: Sequence[object],
    fixed: frozenset[str] = frozenset(),
) -> list[UnknownEvidence]:
    """Read unknowns named in theorem code, without treating other globals as its own."""
    if not isinstance(function, FunctionType):
        return []
    found: dict[int, UnknownEvidence] = {}
    derived: dict[int, UnknownEvidence] = {}
    shown = [statement for statement in statements if isinstance(statement, Shown)]
    moving = {
        number for statement in shown if statement.rates is not None for number in statement.rates
    }
    facts = [claim for statement in shown for claim in (*statement.given, *statement.always)]
    used = {name.number for claim in facts for name in _all_names_in(*_parts_of(claim.of))}
    for claim in facts:
        if claim.of._has_partial:
            for source, axis in _partial_sources(claim.of, include_first_order=True):
                used.add(axis.number)
                used.update(name.number for name in _all_names_in(*_parts_of(source)))
    used.update(
        name.number
        for statement in shown
        for term in statement.witness_terms.values()
        for name in _names_in(term.top)
    )
    number_proofs = bool(shown) and all(
        statement.rule in ("numbers", "cases") for statement in shown
    )

    def remember(name: _Name, unused: bool = False) -> None:
        role = "state" if name.number in moving else name.role
        found[name.number] = UnknownEvidence(
            name.text, role, name.description, name.text in fixed, unused
        )

    def visit(target: FunctionType, seen: set[FunctionType]) -> None:
        if target in seen:
            return
        seen.add(target)
        scope = target.__globals__.copy()
        if target.__closure__:
            scope.update(
                (name, cell.cell_contents)
                for name, cell in zip(target.__code__.co_freevars, target.__closure__, strict=True)
            )
        for word in (*target.__code__.co_names, *target.__code__.co_freevars):
            value = scope.get(word)
            if isinstance(value, FunctionType) and not (value.__module__ or "").startswith(
                "totum."
            ):
                visit(value, seen)
            if not isinstance(value, Unknown):
                continue
            if value._declaration is not None:
                derived[id(value)] = value._declaration
            for name in _all_names_in(value.top, *(key.base for key in value.below)):
                if _is_unknown(name):
                    remember(name)

    visit(function, set())
    for number in moving:
        remember(_names[number])
    for value in declarations:
        if isinstance(value, Unknown):
            if value._declaration is not None:
                derived[id(value)] = value._declaration
            else:
                name = _alone(value)
                if name is not None:
                    remember(name, number_proofs and name.number not in used)
    return [*derived.values(), *(found[number] for number in sorted(found))]


def unknown(
    name: str,
    unit: str = "",
    above: object = None,
    below: object = None,
    between: tuple[object, object] | None = None,
    whole: bool = False,
    role: str = "parameter",
    description: str = "",
    definition: Unknown | None = None,
) -> Unknown:
    """A number that nobody has chosen, so that what is shown with it holds for every one.

    `above` and `below` are strict bounds. `between` is a closed pair of bounds. A plain bound is
    taken in `unit`, so `unknown("x", "m", below=3)` is below 3 m. `whole=True` makes a unitless,
    unbounded unknown a whole number:

        m = unknown("m", "kg", above=0)
        assert m + 1 / m * quantity("1 kg^2") >= quantity("2 kg")

        x = unknown("x", "m", between=(1, 3))
        assert x >= quantity("1 m") and x <= quantity("3 m")
    """
    if type(whole) is not bool:
        raise ChemError("'whole' has to be True or False")
    if role not in {"state", "parameter", "constant", "tolerance", "derived"}:
        raise ChemError("'role' has to be state, parameter, constant, tolerance, or derived")
    if (role == "derived") != (definition is not None):
        raise ChemError(
            "a derived unknown needs definition=formula, and other roles cannot have one"
        )
    if not isinstance(description, str):
        raise ChemError("'description' has to be text")
    size = parse_unit(unit)

    def bound(value: object, word: str) -> Fraction | None:
        if value is None:
            return None
        found = as_quantity(value)
        if found is None or found.ball is not None:
            raise ChemError(f"'{word}' has to be an exact number, not {value!r}")
        if found.dimension == _PLAIN:
            found = found * size
        if found.dimension != size.dimension:
            raise ChemError(f"'{word}' has another unit than {name}, which is in '{unit}'")
        return found.value

    lower, upper = bound(above, "above"), bound(below, "below")
    interval = None
    if between is not None:
        if not isinstance(between, tuple) or len(between) != 2:
            raise ChemError("'between' has to be a pair of exact numbers")
        first, last = bound(between[0], "between"), bound(between[1], "between")
        assert first is not None and last is not None
        interval = (first, last)
    lower_edges = [one for one in (lower, interval[0] if interval else None) if one is not None]
    upper_edges = [one for one in (upper, interval[1] if interval else None) if one is not None]
    if lower_edges and upper_edges:
        low, high = max(lower_edges), min(upper_edges)
        closed_low = interval is not None and interval[0] == low and lower != low
        closed_high = interval is not None and interval[1] == high and upper != high
        if low > high or (low == high and not (closed_low and closed_high)):
            raise ChemError("the range of an unknown is empty")
    if whole and (size.dimension != _PLAIN or lower is not None or upper is not None or interval):
        raise ChemError("a whole unknown has no unit or range")
    _plain_name_or_refuse(name, 'give an unknown a name to print, as in unknown("x", "m")')
    if definition is not None:
        if definition.dimension != size.dimension:
            raise ChemError(f"the definition of {name} has another unit than '{unit}'")
        derived = copy(definition)
        derived._declaration = UnknownEvidence(name, role, " ".join(description.split()))
        keep_declaration(derived)
        return derived
    cases = _now.cases
    made = cases.name(name, size.dimension, lower) if cases else _named(name, size.dimension, lower)
    made.above, made.below, made.between = lower, upper, interval
    made.whole = whole
    made.role, made.description = role, " ".join(description.split())
    declared = Unknown({((made.number, 1),): Fraction(1)}, {}, size.dimension)
    keep_declaration(declared)
    return declared


def measured_unknown(name: str, value: Quantity) -> Unknown:
    """An unknown that lies in a measured quantity's closed bounds, keeping its unit.

    The measured value's whole ball is given to the proof. Neither endpoint is rounded or
    treated as strict: both ends of the interval are possible values.
    """
    if not isinstance(value, Quantity) or not value.measured:
        raise ChemError("a measured unknown needs a Quantity made by `measured`")
    note(measured=True)
    found = unknown(
        name,
        "" if value.dimension == _PLAIN else _unit_name(value.dimension),
        between=(value.least, value.most),
        role="constant",
        description="measured constant",
    )
    measured_name = _names[min(found.top)[0][0]]
    measured_name.measured = True
    measured_name.sources = value.sources
    measured_name.contexts = value.contexts
    return found

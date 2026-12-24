"""What an atom is: an unknown, or a number made from earlier atoms, as the checker knows it.

`Atom` is one entry of a table of atoms: an unknown, a root, a quotient, `e` to a power, a log, an
integral, a least of finitely many, a wave, and so on. `Jet` is a field and its derivatives. These
are data and what can be said of them; reading them from JSON is `atom_reader`, and what they
mean in a proof is `formulas` and `steps`. A pass over the atoms of a formula (`_atoms_in`,
`_in_order`) is charged to the current budget before it is made, as `work._pass_work` counts it.

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

from collections.abc import Iterator
from dataclasses import dataclass, field
from fractions import Fraction

from .core import Interval, Polynomial
from .work import _current, _pass_work, _spend


def _atoms_in(a: Polynomial) -> set[int]:
    """The atoms of a formula, each once: a pass over it, spent if a budget is open."""
    budget = _current()
    if budget is not None:
        budget.spend(_pass_work(a))
    return {atom for monomial in a for atom, _ in monomial}


def _in_order(a: Polynomial) -> Iterator[int]:
    """The atoms of a formula as it is read: term by term, and in each term as it is written. An
    atom in two terms comes twice. The pass is charged once it is begun."""
    _spend(_pass_work(a))
    for monomial in a:
        for atom, _ in monomial:
            yield atom


@dataclass(frozen=True)
class _CheckedBox:
    """The equations and bounds of a system whose Krawczyk witness passed."""

    equations: tuple[Polynomial, ...]
    bounds: tuple[Interval, ...]


@dataclass(frozen=True)
class Atom:
    """An unknown, a whole unknown, a floor, a root, one over, e to a power, a log, an integral, or
    a least.

    `of` is what it is of. A whole unknown (`whole`) is one of ..., -1, 0, 1, ...; it has no bound
    and never moves. A floor is the greatest whole number not above `of`, and has a value where
    `of` does. A `log` atom has a value only where `of` is above zero. Like a root, it is only used
    where that was shown, or where a theorem takes it for true with a value.


    A least is the least of `members`, finitely many polynomials in unknowns, at least one. In each
    state it is one of them and not above any. Nothing else is known of it, so for a proof it is a
    number like an unknown, with the facts that its `least` step adds. It has no rate.

    An integral is `of` integrated by the parameter `by` from the value `at_from[by]` to
    `at_to[by]`. Only the parameter's end values are kept. `value` is what the fundamental theorem
    makes it: its antiderivative at the end less its antiderivative at the start, with any sin(by)
    and cos(by) rebuilt at those ends. The rest is kept so that a reader can check that.

    An integral with a log, a root, or one over something in it is `between`. It has that value
    only where each of those has a value at every point between its ends, which its `integral`
    step asks a proof of. Until then it is a number of which nothing is known.
    """

    kind: str
    name: str = ""
    above: Fraction | None = None
    below: Fraction | None = None
    of: Polynomial = field(default_factory=dict)
    value: Polynomial = field(default_factory=dict)
    by: int | None = None
    antiderivative: Polynomial = field(default_factory=dict)
    rates: dict[int, Polynomial] = field(default_factory=dict)
    at_from: dict[int, Polynomial] = field(default_factory=dict)
    at_to: dict[int, Polynomial] = field(default_factory=dict)
    against: int | None = None
    """For an integral that closes an open one: the open integral that its value takes away."""
    wave: str = ""
    """For an integral of `factor * |wave|`: "sin" or "cos". Empty for an ordinary integral."""
    factor: Polynomial = field(default_factory=dict)
    opaque: bool = False
    """A window: an integral with no antiderivative, so no value. Only `window` gives it facts."""
    between: bool = False
    """An integral that has its value only by a proof for each point between its ends."""
    members: tuple[Polynomial, ...] = ()
    range: tuple[Fraction, Fraction] | None = None
    box_root: _CheckedBox | None = None
    coordinate: int = 0
    side: int = 0
    abel: bool = False
    jet: Jet | None = None
    follow: Follow | None = None
    """For a number that a motion defines (ADR 119): which definition, unknown and derivative."""


_ANALYTIC = ("atan", "erf_integral", "gamma", "gamma_prime")


_GAMMA = ("gamma", "gamma_prime")


_COMPLEX_COMPONENTS = ("gamma_re", "gamma_im")


_GAMMA_INTEGRALS = ("gamma_integral_re", "gamma_integral_im")


_COMPLEX_GAMMA = (*_COMPLEX_COMPONENTS, *_GAMMA_INTEGRALS, "gamma_axis_norm")


_FUNCTION_WORDS = frozenset(
    (
        "sin",
        "cos",
        "exp",
        "log",
        "pi",
        "sqrt",
        "floor",
        "least",
        "whole_turn",
        "integral",
        "open_integral",
        "partial",
        "first_order",
        *_ANALYTIC,
        *_COMPLEX_GAMMA,
    )
)
"""The words that `_formula_in_words` and the partial rows print for an operation or function.

A field is printed as its name and its arguments, `F(x)`. If its name were one of these words, its
application would read as that operation, so a field may not have one, nor a name for a formula
(ADR 124). A test reads the strings of those functions, and of `_atom_in_words`, which prints each
atom for them, and holds this set to every word that they print before a bracket.
"""


@dataclass(frozen=True)
class Jet:
    """A field declaration and the derivative index of one of its applications."""

    coordinates: tuple[tuple[int, tuple[int, ...]], ...]
    dimension: tuple[int, ...]
    order: int
    index: tuple[int, ...]
    result_dimension: tuple[int, ...]


@dataclass(frozen=True)
class Follow:
    """A number that a motion of the statement defines, at the arguments in `members` (ADR 119).

    `definition` is its place in the statement's list of definitions, and `unknown` the place of
    the unknown in that definition: the number is what the unknown is at the moment at which the
    motion from the start at the arguments ends. With `by`, it is the derivative of that number
    in the argument at that place, with the moment moving too. `by_name` is the name of that
    argument, for the words.
    """

    definition: int
    unknown: int
    by: int | None = None
    by_name: str = ""
    key: tuple[object, ...] = ()
    """The whole of the definition, as written (`follows._key`), once it is checked. Two such
    numbers of two statements are one only if their keys, unknowns, `by` and arguments are."""


def _jet_dependencies(atom: Atom) -> set[int]:
    return {part for argument in atom.members for part in _atoms_in(argument)}


_FIELD_NAME_TAKEN = "a field has the name of an unknown or a box root"

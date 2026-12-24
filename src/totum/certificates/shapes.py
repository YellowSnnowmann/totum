"""What an atom or a formula is, as one value that is compared at once: a `Shape`.

Two checks ask what an atom is made of, all the way down. `steps` asks whether an atom here is
the atom that another statement has there (`_Keys`: what `Placed`, `goes` and `tells` compare),
and `follows` whether a motion that one statement defines is the one of another, as written
(`_AsWritten`: what `follows._key` and the steps about such numbers compare).

The atoms of a statement are a DAG: each is made of earlier ones, and many may share a part.
Written out as nested tuples, what an atom is grows with the number of ways down to its parts,
which doubles at each level of a chain such as c_j = 1 / (1 + c + c^2), and comparing, hashing,
sorting or printing such tuples goes down each way. Here each atom and each formula is one
`Shape` instead: the shape of a flat tuple, its content, of what it says itself and the shapes of
what it is made of, in an order that the content alone decides. `_Keys` and `_AsWritten` work out
each atom of a list once, from its parts up, with a list of their own and no call in a call, so no
depth of atoms reaches Python's limit on nested calls.

**One shape for one content.** `_interned` makes a shape for a content only when no shape that is
alive has it, and keeps the content for as long as the shape is alive. So a shape never stands for
another content, and while it is alive, each content equal to its own gets it: two shapes are one
exactly when their contents are equal, and so, from the first atoms up, exactly when the nested
tuples that they stand for are. A shape is compared and hashed as the object that it is, and
sorted by the number that it was made with, from a counter, never by where it lies in memory
(`id`). A shape that nothing holds goes, with its content: the table holds only what can still
be compared, so no check needs a table of its own, and no two tables can meet.

**Work** (ADR 129). Each atom that a walk works out is charged `work._TERM` before it is, and each
formula a pass over its terms for each level of their sort, and its numbers' words: whatever the
table already holds, so a statement's charges depend on it alone, and not on what was compared
before it. The numbers of two terms that are one as written are added by `work._add_numbers`.

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

import threading
import weakref
from collections.abc import Callable, Container, Generator, Mapping, Sequence
from fractions import Fraction
from itertools import count

from .atoms import _COMPLEX_GAMMA, Atom, _in_order
from .core import Polynomial, _ask
from .work import _TERM, _add_numbers, _pass_work, _spend, _words


class Shape:
    """What an atom or a formula is, as one value: equal only to itself (see the module).

    Only `_interned` makes one. A copy of a shape is the shape itself. It is not written down: its
    number gives its place in the order of this process alone, so another works it out again. So
    it prints without its number, the same in every process, and as short for the deepest atom:
    the `repr` of an atom whose follow key holds shapes, or the text of an error that shows one,
    is then the same whatever the process made before.
    """

    __slots__ = ("__weakref__", "serial")

    def __init__(self, serial: int) -> None:
        """The shape with this number of the counter."""
        self.serial = serial

    def __lt__(self, other: Shape) -> bool:
        return self.serial < other.serial

    def __repr__(self) -> str:
        return "Shape(...)"

    def __copy__(self) -> Shape:
        return self

    def __deepcopy__(self, memo: object) -> Shape:
        return self

    def __reduce__(self) -> str:
        raise TypeError("a shape is the same only in the process that made it: work it out again")


_TABLE: weakref.WeakValueDictionary[tuple[object, ...], Shape] = weakref.WeakValueDictionary()
"""Each content, with the shape that is alive for it. An entry goes when its shape does."""

_SERIALS = count()

_LOCK = threading.Lock()
"""So that two threads never make two shapes of one content."""


def _interned(content: tuple[object, ...]) -> Shape:
    """The shape of a content: the one that is alive for it, or a new one."""
    with _LOCK:
        found = _TABLE.get(content)
        if found is None:
            found = _TABLE[content] = Shape(next(_SERIALS))
        return found


_Step = Generator[int, Polynomial, Polynomial]
"""A step of a walk over atoms that makes a formula: it asks for an atom (`yield`) and goes on with
what that atom is made into."""


def _sorted_work(a: Polynomial) -> int:
    """The work of making the shape of a formula: a pass over its terms for each level of their
    sort, in which two terms are told apart by their numbers first, each comparison of two of
    them the square of the words of the largest."""
    if not a:
        return _pass_work(a)
    words = max(map(_words, a.values()))
    return _pass_work(a) * len(a).bit_length() + len(a) * len(a).bit_length() * words * words


def _waited[T](first: Generator[int, T, T], asked: Callable[[int], Generator[int, T, T]]) -> T:
    """What a walk over atoms makes, with no call in a call: a formula, or a number.

    Each step asks for an atom, `asked` makes the step that works that atom out, and the step that
    asked waits on a list, the last to ask on top, and goes on with the answer exactly where a call
    would have returned to it. So the work is done, and refused, in the order of the calls that it
    replaces, and no depth of atoms reaches Python's limit on nested calls.
    """
    waiting = [first]
    answer: T | None = None
    while True:
        top = waiting[-1]
        try:
            wanted = next(top) if answer is None else top.send(answer)
        except StopIteration as done:
            waiting.pop()
            if not waiting:
                made: T = done.value
                return made
            answer = done.value
        else:
            waiting.append(asked(wanted))
            answer = None


class _Walk:
    """The shape of each atom of one list, each worked out once, from the atoms it is made of up.

    `_parts` gives the atoms that one is made of, in the order in which its shape reads them, and
    first asks what has to be so of the atom itself: so a refusal comes at the atom at which it
    would if each shape called for those of its parts. `_made` makes the shape of an atom once
    each of those has one.
    """

    def __init__(self, atoms: Sequence[Atom], known: dict[int, Shape] | None = None) -> None:
        """No atom worked out yet, but those in `known`, a record of the same list."""
        self.atoms = atoms
        self.known: dict[int, Shape] = {} if known is None else known

    def atom(self, number: int) -> Shape:
        """The shape of one atom, with each that it is made of worked out first."""
        known = self.known
        if number in known:
            return known[number]
        _spend(_TERM)
        waiting = [(number, iter(self._parts(number)))]
        on_the_way = {number}
        while waiting:
            atom, parts = waiting[-1]
            for part in parts:
                if part not in known:
                    _ask(part not in on_the_way, "an atom is made of itself")
                    on_the_way.add(part)
                    _spend(_TERM)
                    waiting.append((part, iter(self._parts(part))))
                    break
            else:
                waiting.pop()
                on_the_way.discard(atom)
                known[atom] = self._made(atom)
        return known[number]

    def _parts(self, atom: int) -> list[int]:
        raise NotImplementedError

    def _made(self, atom: int) -> Shape:
        raise NotImplementedError


class _Keys(_Walk):
    """What each atom of one list is, in a form that says whether another statement has the same
    one: its kind, and what it says and is made of, all the way down.

    An unknown and a whole number are their name. A jet is its field, order, index, coordinates and
    arguments. A number that a motion defines is the whole definition, as written (`Follow.key`,
    ADR 119), its unknown, its derivative and its arguments. An integral is all that it holds, as
    two of one integrand may differ in their ends, and so is an open one. A formula is its terms:
    each number with the keys and powers of its atoms, the terms in the order of what they are,
    and not of their atoms' numbers, which may be others in another statement.
    """

    def formula(self, a: Polynomial) -> Shape:
        """A formula in a form that says whether another statement has the same one."""
        for atom in _in_order(a):
            self.atom(atom)
        return self._formula(a)

    def _formula(self, a: Polynomial) -> Shape:
        _spend(_sorted_work(a))
        known = self.known
        terms = (
            (number, tuple(sorted((known[atom], power) for atom, power in monomial)))
            for monomial, number in a.items()
        )
        return _interned(("formula", tuple(sorted(terms))))

    def _parts(self, atom: int) -> list[int]:
        one = self.atoms[atom]
        if one.kind in ("unknown", "whole"):
            return []
        if one.jet is not None:
            axes = [axis for axis, _ in one.jet.coordinates]
            return axes + [n for argument in one.members for n in _in_order(argument)]
        if one.follow is not None:
            _ask(bool(one.follow.key), "a number that a motion defines has no definition yet")
            return [n for argument in one.members for n in _in_order(argument)]
        if one.kind in ("integral", "open"):
            assert one.by is not None
            parts = [*_in_order(one.of)]
            if one.kind == "integral":
                parts += [*_in_order(one.value), one.by, *_in_order(one.antiderivative)]
            else:
                parts.append(one.by)
            for ends in (one.rates, one.at_from, one.at_to):
                for n, f in ends.items():
                    parts += [n, *_in_order(f)]
            if one.kind == "integral":
                parts += [] if one.against is None else [one.against]
                parts += _in_order(one.factor)
            return parts
        if one.box_root is not None:
            return []
        if one.kind in _COMPLEX_GAMMA or one.kind == "least":
            return [n for member in one.members for n in _in_order(member)]
        return [*_in_order(one.of)]

    def _made(self, atom: int) -> Shape:
        one, known, formula = self.atoms[atom], self.known, self._formula
        found: tuple[object, ...]
        if one.kind in ("unknown", "whole"):
            found = (one.kind, one.name)
        elif one.jet is not None:
            jet = one.jet
            axes = tuple((known[axis], unit) for axis, unit in jet.coordinates)
            members = tuple(formula(argument) for argument in one.members)
            found = (one.kind, one.name, jet.dimension, jet.order, jet.index, axes, members)
        elif one.follow is not None:
            follow = one.follow
            members = tuple(formula(argument) for argument in one.members)
            found = (one.kind, follow.key, follow.unknown, follow.by, members)
        elif one.kind in ("integral", "open"):
            assert one.by is not None
            ends = tuple(
                tuple(sorted((known[n], formula(f)) for n, f in part.items()))
                for part in (one.rates, one.at_from, one.at_to)
            )
            if one.kind == "integral":
                against = () if one.against is None else known[one.against]
                of, value, by = formula(one.of), formula(one.value), known[one.by]
                antiderivative, factor = formula(one.antiderivative), formula(one.factor)
                found = (one.kind, of, value, by, antiderivative, *ends, against, one.wave)
                found += (factor, one.opaque)
            else:
                found = (one.kind, formula(one.of), known[one.by], *ends)
        elif one.box_root is not None:
            root = one.box_root
            equations = tuple(tuple(sorted(poly.items())) for poly in root.equations)
            found = (one.kind, root.bounds, equations, one.coordinate)
        elif one.kind in _COMPLEX_GAMMA:
            members = tuple(formula(member) for member in one.members)
            found = (one.kind, one.side, one.abel, members)
        elif one.kind == "least":
            found = (one.kind, tuple(formula(member) for member in one.members))
        else:
            found = (one.kind, formula(one.of))
        return _interned(("atom", *found))


class _AsWritten(_Walk):
    """Each formula of one list as written, with each unknown named by `names`, pi as itself, and
    each other atom by its kind and what it is of: so two formulas of two statements have one
    shape exactly when they are the same as written (`follows._shape`).

    The atoms of a term that have one shape are one factor, with their powers added, and the terms
    of one shape are one, with their numbers added; a term whose number is then 0 is left out. An
    unknown that `names` does not name, or an atom of a kind outside `kinds`, is refused.
    """

    def __init__(
        self, atoms: Sequence[Atom], names: Mapping[int, object], kinds: Container[str]
    ) -> None:
        """The atoms, what each unknown is called, and the kinds that may be in them."""
        super().__init__(atoms)
        self.names, self.kinds = names, kinds

    def formula(self, a: Polynomial) -> Shape:
        """The shape of a formula, as it is written."""
        for atom in _in_order(a):
            self.atom(atom)
        return self._formula(a)

    def _formula(self, a: Polynomial) -> Shape:
        _spend(_sorted_work(a))
        terms: dict[tuple[tuple[Shape, int], ...], Fraction] = {}
        for monomial, number in a.items():
            powers: dict[Shape, int] = {}
            for atom, power in monomial:
                shape = self.known[atom]
                powers[shape] = powers.get(shape, 0) + power
            term = tuple(sorted(powers.items()))
            terms[term] = _add_numbers(terms.get(term, Fraction(0)), number)
        return _interned(("as written", tuple(sorted((t, n) for t, n in terms.items() if n))))

    def _parts(self, atom: int) -> list[int]:
        one = self.atoms[atom]
        if one.kind == "unknown":
            _ask(atom in self.names, "it speaks of an unknown that is not of the motion")
            return []
        if one.kind == "pi":
            return []
        _ask(one.kind in self.kinds, "it speaks of an atom of a kind that the motion does not take")
        return [*_in_order(one.of)]

    def _made(self, atom: int) -> Shape:
        one = self.atoms[atom]
        if one.kind == "unknown":
            return _interned(("named", self.names[atom]))
        if one.kind == "pi":
            return _interned(("pi",))
        return _interned(("made of", one.kind, self._formula(one.of)))

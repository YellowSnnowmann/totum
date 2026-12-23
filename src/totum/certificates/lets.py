"""Names for formulas in the words of a statement (`let`, ADR 124): how they are read, and refused.

A statement may carry `let`, a list of names, each with a formula in atoms and earlier names. No
rule reads a name: every rule, and every proof, sees the statement as it is without them. Only the
words print them (`words._Names`): a line `A stands for ...` for each name that is used, and the
name wherever its formula is found. So a name cannot make a proof pass, and the question is only
whether the words still say what was checked. Each refusal here is one way in which they might not:

- A name is one plain word, `[A-Za-z][A-Za-z0-9_]*`, and is no atom's, field's, definition's or
  other name's, no word of a formula (`_FUNCTION_WORDS`), and no word that the lines are made of.
  So within one text a name is one thing, and no line can be taken for a line of a name but those.
- A name stands for more than a number or one unknown, and for no formula that another name
  stands for. Its formula refers only to atoms and to earlier names, and is worked out within a cap
  on its terms, so a file cannot make the reader build a huge polynomial.
- A name's formula reaches no unknown that a part of the statement binds: the parameter of an
  integral and what changes along one by parts, the numbers that an ending says there are and those
  it is said for each of, the numbers of "same_for_all" and its fields, the points of a premise, the
  root of "root", the values of "there_is_by", what each step has anew, what may be other for each
  n, the coordinates of a field, and the unknowns and arguments of a motion that defines numbers.
  The line `A stands for ...` comes before the words that bind such an unknown, and a reader who
  takes it as a number fixed there would read another claim, so it is refused (the review's B-1).
  `_ask_names_bind_nothing` asks it once the statement is checked.
- A rule whose words are made while it is checked, or by itself, takes no name: those words would
  print without them, or from atoms of another statement (`_NO_NAMES`).

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

import re
from collections.abc import Iterable
from fractions import Fraction

from .atoms import _FUNCTION_WORDS, Atom, _atoms_in
from .core import Json, Polynomial, _ask
from .polynomials import _add, _atom, _number, _times
from .statements import Let, Statement
from .words import _fields_named, _free

_NAME = re.compile(r"[A-Za-z][A-Za-z0-9_]*")


_LINE_WORDS = frozenset(
    (
        *("a", "after", "all", "an", "and", "answer", "are", "as", "assumed", "at", "by", "each"),
        *("every", "field", "for", "from", "given", "if", "in", "is", "it", "let", "matrix"),
        *("motion", "no", "not", "of", "on", "open", "or", "positive", "infinity", "rank", "so"),
        *("stands", "that", "the", "then", "there", "this", "to", "unless", "until", "where"),
        *("which", "whole", "with", "witness", "yes", "jet", "abel", "True", "False"),
    )
)
"""Words that the lines of a statement are made of, which a name may not be, so that a name never
reads as a part of a sentence. `stands` and `for` are among them, so no name makes a line read as
the line of another name."""


_TERMS = 20_000
"""The most terms that the formula of a name may have while it is worked out."""


_MOST = 256
"""The most names of one statement, so that a file cannot make the words slow to print."""


_NO_NAMES = {
    "partials": "its words are made while its residuals are checked",
    "handover": "its words print the rates of each stage in that stage's own atoms",
}
"""Rules that take no name, beside those that write their own words, and why."""


def _read_lets(data: Json, s: Statement, explicit: Iterable[str]) -> tuple[Let, ...]:
    """The names of a statement, in order, each with its formula worked out in atoms alone.

    `s` is the statement as it was read without them, and `explicit` the rules that write their
    own words. Whatever is not right is refused, with what to change.
    """
    _ask(isinstance(data, list) and bool(data), "names are a list of at least one name")
    _ask(len(data) <= _MOST, f"a statement has at most {_MOST} names")
    _ask(s.rule not in explicit, f"the rule {s.rule!r} writes its own words, so it takes no name")
    _ask(s.rule not in _NO_NAMES, f"the rule {s.rule!r} takes no name: {_NO_NAMES.get(s.rule)}")
    atoms = s.atoms
    taken = {atom.name for atom in atoms if atom.name} | {one.name for one in s.follows}
    for atom in atoms:
        _ask(
            "stands" not in atom.name.split(),
            "with names, an atom's name has no word 'stands', as a line of a name opens with it",
        )
    lets: list[Let] = []
    for entry in data:
        _ask(
            isinstance(entry, list) and len(entry) == 2 and isinstance(entry[1], list),
            "a name is written with its formula",
        )
        name, formula = entry
        _ask(
            type(name) is str and _NAME.fullmatch(name) is not None,
            "a name is one word of ASCII letters, digits and _, that begins with a letter",
        )
        _ask(
            name not in _FUNCTION_WORDS and name not in _LINE_WORDS,
            f"the name {name!r} is a word of the printed text; choose another",
        )
        _ask(name not in taken, f"the name {name!r} is taken by an atom, a field or a motion")
        _ask(all(one.name != name for one in lets), f"the name {name!r} is given twice")
        expansion = _expanded(formula, atoms, lets)
        _ask_stands_for_enough(atoms, name, expansion)
        _ask(
            all(one.expansion != expansion for one in lets),
            f"the name {name!r} stands for a formula that another name stands for",
        )
        lets.append(Let(name, expansion))
    return tuple(lets)


def _ask_names_bind_nothing(s: Statement) -> None:
    """Refuse a name whose formula reaches an unknown that a part of the words binds (B-1).

    It is asked once the statement is checked, as some of what it binds, such as what each step
    of "repeats" has anew, is known only then. The driver asks it of every statement, shown or
    open, before its words are printed.
    """
    if not s.lets:
        return
    bound = _bound(s)
    for one in s.lets:
        reached = _free(s.atoms, one.expansion) & bound
        _ask(
            not reached,
            f"the name {one.name!r} stands for a formula of "
            + ", ".join(s.atoms[n].name for n in sorted(reached))
            + ", which the words bind after its line; write it out where it is bound",
        )
        fields = _fields_named(s.atoms, one.expansion) & s.fields_chosen.keys()
        _ask(
            not fields,
            f"the name {one.name!r} stands for a formula of the field "
            + ", ".join(sorted(fields))
            + ", which the words say there is after its line",
        )


def _expanded(data: Json, atoms: list[Atom], lets: list[Let]) -> Polynomial:
    """The formula of a name in atoms alone: each earlier name put in for its formula.

    A factor is an atom, by its number, or an earlier name, by its name. The terms are counted as
    the products are made, and a formula that passes `_TERMS` is refused before it grows further.
    """
    _ask(bool(data), "a name stands for a formula, and this one is empty")
    earlier = {one.name: one.expansion for one in lets}
    total: Polynomial = {}
    for term in data:
        _ask(
            isinstance(term, list) and len(term) == 2 and isinstance(term[1], list),
            "a term of a name's formula is a number with its factors",
        )
        number, factors = term
        _ask(isinstance(number, str | int) and not isinstance(number, bool), "a number is inexact")
        part = _number(_fraction(number))
        _ask(bool(part), "a term of a name's formula is 0")
        for factor in factors:
            _ask(
                isinstance(factor, list) and len(factor) == 2,
                "a factor of a name's formula is an atom or a name, with its power",
            )
            what, power = factor
            _ask(type(power) is int and power > 0, "a power is not a whole number above zero")
            if type(what) is int:
                _ask(0 <= what < len(atoms), "a name's formula has an atom that is not there")
                value = _atom(what)
            else:
                _ask(
                    type(what) is str and what in earlier,
                    "a name's formula has a factor that is no atom and no earlier name",
                )
                value = earlier[what]
            for _ in range(power):
                part = _times(part, value)
                _ask(len(part) <= _TERMS, _TOO_LARGE)
        total = _add(total, part)
        _ask(len(total) <= _TERMS, _TOO_LARGE)
    return total


_TOO_LARGE = f"a name's formula passes {_TERMS} terms when it is worked out; name smaller parts"


def _fraction(number: str | int) -> Fraction:
    """An exact number of a file: a whole number or a fraction, in a text or as a whole number."""
    try:
        return Fraction(number)
    except ValueError, ZeroDivisionError:
        _ask(False, "a number of a name's formula is not exact")
        raise


def _ask_stands_for_enough(atoms: list[Atom], name: str, expansion: Polynomial) -> None:
    """A name stands for more than a number, one unknown, a whole number, pi, or a box root.

    Each of those already prints as one word, and a name for it would only give it a second.
    """
    _ask(bool(_atoms_in(expansion)), f"the name {name!r} stands for a number; write the number")
    alone = [atom for atom in _atoms_in(expansion) if expansion == _atom(atom)]
    _ask(
        not any(atoms[atom].kind in ("unknown", "whole", "pi", "box_root") for atom in alone),
        f"the name {name!r} stands for one unknown, or pi, which prints as one word already",
    )


def _bound(s: Statement) -> set[int]:
    """Every unknown that some part of the words binds, after the lines of the names.

    For "same_for_all" it is what the statement inside binds, and its numbers too.
    """
    found: set[int] = set()
    for one in (s, *([s.inner] if s.inner is not None else [])):
        for ending in (*one.endings, *one.assumed):
            found |= ending.some
            for part in ending.says:
                found |= part.each
        found |= one.chosen.keys()
        for premise in one.everywhere:
            found |= set(premise.at)
        if one.root_at >= 0:
            found.add(one.root_at)
        found |= one.witness_terms.keys()
        found |= one.fresh | one.varies | ({one.grows} if one.grows is not None else set())
        for definition in one.follows:
            found |= {*definition.unknowns, *definition.arguments}
    for atom in s.atoms:
        if atom.jet is not None:
            found |= {axis for axis, _ in atom.jet.coordinates}
        if atom.kind in ("integral", "open"):
            assert atom.by is not None
            found.add(atom.by)
            if atom.kind == "open" or atom.against is not None:
                found |= atom.rates.keys() | {n for r in atom.rates.values() for n in _atoms_in(r)}
    return found

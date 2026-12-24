"""Keys and shapes of atoms: each atom worked out once and flat, with the old answers.

`shapes` gives each atom and each formula one `Shape`, and `follows._key` works each definition
out once. Each is held here to what the code before it gave, copied below as `then_...`, on random
lists of atoms that share parts and hold the same atom twice. Then the hostile files that took
minutes, and chains of atoms nested deeper than Python nests calls.
"""

import copy
import json
import pickle
import random
import subprocess
import sys
import threading
import time
from collections.abc import Callable, Iterator, Mapping, Sequence
from contextlib import contextmanager
from dataclasses import replace
from fractions import Fraction
from pathlib import Path
from typing import Any

import pytest
from conftest import add_normalized_construction

from totum import certificates
from totum.certificates import follows, shapes
from totum.certificates.atom_reader import _read_atoms
from totum.certificates.atoms import _COMPLEX_GAMMA, Atom, Follow, Jet, _atoms_in, _CheckedBox
from totum.certificates.core import Claim, Polynomial, Refused, _ask
from totum.certificates.follows import _OWN, _key, _places, _read_definitions
from totum.certificates.polynomials import _add
from totum.certificates.rules_methods import _claim_keys
from totum.certificates.shapes import Shape, _interned, _Keys
from totum.certificates.statements import Definition
from totum.certificates.steps import _atom_key, _formula_key

Data = dict[str, Any]
OldKey = tuple[object, ...]


# --- The code before, as it was: nested tuples, and a call in a call for each part. ---


def then_atom_key(
    atoms: Sequence[Atom], atom: int, known: dict[int, OldKey] | None = None
) -> OldKey:
    known = {} if known is None else known
    if atom in known:
        return known[atom]
    one = atoms[atom]
    if one.kind in ("unknown", "whole"):
        found: OldKey = (one.kind, one.name)
    elif one.jet is not None:
        jet = one.jet
        found = (
            one.kind,
            one.name,
            jet.dimension,
            jet.order,
            jet.index,
            tuple((then_atom_key(atoms, axis, known), unit) for axis, unit in jet.coordinates),
            tuple(then_formula_key(atoms, arg, known) for arg in one.members),
        )
    elif one.follow is not None:
        follow = one.follow
        _ask(bool(follow.key), "a number that a motion defines has no definition yet")
        found = (
            one.kind,
            follow.key,
            follow.unknown,
            follow.by,
            tuple(then_formula_key(atoms, arg, known) for arg in one.members),
        )
    elif one.kind == "integral":
        assert one.by is not None
        parts: list[object] = [
            then_formula_key(atoms, one.of, known),
            then_formula_key(atoms, one.value, known),
            then_atom_key(atoms, one.by, known),
            then_formula_key(atoms, one.antiderivative, known),
        ]
        for ends in (one.rates, one.at_from, one.at_to):
            parts.append(
                tuple(
                    sorted(
                        (then_atom_key(atoms, n, known), then_formula_key(atoms, f, known))
                        for n, f in ends.items()
                    )
                )
            )
        parts.append(() if one.against is None else then_atom_key(atoms, one.against, known))
        parts += [one.wave, then_formula_key(atoms, one.factor, known), repr(one.opaque)]
        found = (one.kind, *parts)
    elif one.kind == "open":
        assert one.by is not None
        parts = [then_formula_key(atoms, one.of, known), then_atom_key(atoms, one.by, known)]
        for ends in (one.rates, one.at_from, one.at_to):
            parts.append(
                tuple(
                    sorted(
                        (then_atom_key(atoms, n, known), then_formula_key(atoms, f, known))
                        for n, f in ends.items()
                    )
                )
            )
        found = (one.kind, *parts)
    elif one.box_root is not None:
        root = one.box_root
        equations = tuple(tuple(sorted(poly.items())) for poly in root.equations)
        found = (one.kind, root.bounds, equations, one.coordinate)
    elif one.kind in _COMPLEX_GAMMA:
        found = (
            one.kind,
            one.side,
            one.abel,
            tuple(then_formula_key(atoms, m, known) for m in one.members),
        )
    elif one.kind == "least":
        found = (one.kind, tuple(then_formula_key(atoms, m, known) for m in one.members))
    else:
        found = (one.kind, then_formula_key(atoms, one.of, known))
    known[atom] = found
    return found


def then_formula_key(
    atoms: Sequence[Atom], a: Polynomial, known: dict[int, OldKey] | None = None
) -> OldKey:
    known = {} if known is None else known
    terms = []
    for monomial, number in a.items():
        powers = tuple(
            sorted((then_atom_key(atoms, atom, known), power) for atom, power in monomial)
        )
        terms.append((str(number), powers))
    return tuple(sorted(terms))


def then_shape(atoms: Sequence[Atom], a: Polynomial, names: Mapping[int, object]) -> OldKey:
    terms: dict[tuple[object, ...], Fraction] = {}
    for monomial, number in a.items():
        powers: dict[object, int] = {}
        for atom, power in monomial:
            key = then_atom_shape(atoms, atom, names)
            powers[key] = powers.get(key, 0) + power
        term = tuple(sorted(powers.items(), key=repr))
        terms[term] = terms.get(term, Fraction(0)) + number
    return tuple(sorted(((term, n) for term, n in terms.items() if n), key=repr))


def then_atom_shape(atoms: Sequence[Atom], atom: int, names: Mapping[int, object]) -> object:
    one = atoms[atom]
    if one.kind == "unknown":
        _ask(atom in names, "it speaks of an unknown that is not of the motion")
        return names[atom]
    if one.kind == "pi":
        return ("pi",)
    _ask(one.kind in _OWN, "it speaks of an atom of a kind that the motion does not take")
    return (one.kind, then_shape(atoms, one.of, names))


def then_key(atoms: Sequence[Atom], d: Definition) -> OldKey:
    named = _places(d)
    places = {x: k for k, x in enumerate(d.unknowns)}
    return (
        d.name,
        len(d.unknowns),
        len(d.arguments),
        tuple(then_shape(atoms, rate, named) for rate in d.rates),
        tuple(then_shape(atoms, at, named) for at in d.start),
        places[d.clock],
        then_shape(atoms, d.until, named),
        d.timed,
        tuple(sorted((places[x], i, places[w]) for x, i, w in d.tangents)),
    )


# --- Random lists of atoms, and what to compare. ---


def poly(
    numbers: random.Random, atoms: Sequence[int], terms: int = 2, degree: int = 2
) -> Polynomial:
    """Up to `terms` terms, each a whole number times atoms of the list, of degree `degree` at
    most."""
    found: Polynomial = {}
    for _ in range(numbers.randint(1, terms)):
        powers: dict[int, int] = {}
        for _ in range(numbers.randint(0, degree) if atoms else 0):
            one = numbers.choice(atoms)
            powers[one] = powers.get(one, 0) + 1
        term = {tuple(sorted(powers.items())): Fraction(numbers.choice((-3, -1, 1, 2, 5)))}
        found = _add(found, term)
    return found


def near(numbers: random.Random, n: int) -> list[int]:
    """A few atoms just before the n-th, and one anywhere before it: so that atoms share parts."""
    return [*range(max(0, n - 3), n), numbers.randrange(n)]


def one_atom(atom: int) -> Polynomial:
    """The formula that is one atom, with the number 1 and the power 1."""
    return {((atom, 1),): Fraction(1)}


def moved(where: Sequence[int], p: Polynomial) -> Polynomial:
    """A formula of one list in another, where each atom n is atom `where[n]`."""
    return {tuple(sorted((where[a], k) for a, k in m)): c for m, c in p.items()}


_DEFINED = (("rise", 2), ("rise", 3), ("fall", 2))
"""Keys of definitions, as `Follow.key` holds them: two print alike, as numbers of `rise`."""

_MADE = ("sin", "cos", "exp", "log", "root", "inverse", "atan", "erf_integral", "floor", "pi")


def random_keyed(numbers: random.Random, size: int) -> list[Atom]:
    """A list of atoms of each kind that a key reads, many made of the ones just before them, some
    the same as one before at another place, and some that print alike and are not alike."""
    atoms = [Atom("unknown", name="x"), Atom("unknown", name="y")]
    while len(atoms) < size:
        n = len(atoms)
        parts = near(numbers, n)
        unknowns = [k for k, one in enumerate(atoms) if one.kind == "unknown"]
        roll = numbers.random()
        if roll < 0.1:
            atoms.append(atoms[numbers.randrange(n)])
        elif roll < 0.18:
            atoms.append(Atom(numbers.choice(("unknown", "whole")), numbers.choice("xyz")))
        elif roll < 0.55:
            atoms.append(Atom(numbers.choice(_MADE), of=poly(numbers, parts)))
        elif roll < 0.6:
            members = tuple(poly(numbers, parts) for _ in range(numbers.randint(1, 2)))
            atoms.append(Atom("least", members=members))
        elif roll < 0.66:
            kind, side, abel = numbers.choice(_COMPLEX_GAMMA), numbers.randint(0, 1), roll < 0.63
            members = (poly(numbers, parts),)
            atoms.append(Atom(kind, side=side, abel=abel, members=members))
        elif roll < 0.74:
            jet = Jet(((numbers.choice(unknowns), (1,)),), (0,), numbers.randint(0, 1), (0,), (0,))
            members = (poly(numbers, parts),)
            atoms.append(Atom("jet", numbers.choice("FG"), members=members, jet=jet))
        elif roll < 0.82:
            follow = Follow(0, numbers.randint(0, 1), None, "", numbers.choice(_DEFINED))
            members = (poly(numbers, parts),)
            atoms.append(Atom("follow", "rise.x", members=members, follow=follow))
        elif roll < 0.92:
            atoms.append(random_integral(numbers, atoms, parts, unknowns))
        else:
            end = Fraction(numbers.randint(1, 2))
            box = _CheckedBox(({((0, 2),): Fraction(1), (): -end},), ((Fraction(0), end),))
            atoms.append(Atom("box_root", box_root=box))
    return atoms


def random_integral(
    numbers: random.Random, atoms: Sequence[Atom], parts: Sequence[int], unknowns: Sequence[int]
) -> Atom:
    """An integral or an open one, with all that a key holds of each."""
    by = numbers.choice(unknowns)
    opens = [k for k, one in enumerate(atoms) if one.kind == "open"]
    at_from, at_to = {by: poly(numbers, parts)}, {by: poly(numbers, parts)}
    rates = {numbers.choice(unknowns): poly(numbers, parts)}
    if numbers.random() < 0.4:
        of = poly(numbers, parts)
        return Atom("open", of=of, by=by, rates=rates, at_from=at_from, at_to=at_to)
    return Atom(
        "integral",
        of=poly(numbers, parts),
        value=poly(numbers, parts),
        by=by,
        antiderivative=poly(numbers, parts),
        rates=rates,
        against=numbers.choice(opens) if opens else None,
        wave=numbers.choice(("", "sin")),
        factor=poly(numbers, parts),
        opaque=numbers.random() < 0.3,
        at_from=at_from,
        at_to=at_to,
    )


def parts_of(one: Atom) -> set[int]:
    """Every atom that an atom names, in any field."""
    found = set().union(
        *(_atoms_in(f) for f in (one.of, one.value, one.antiderivative, one.factor, *one.members))
    )
    for ends in (one.rates, one.at_from, one.at_to):
        found |= set(ends) | {n for f in ends.values() for n in _atoms_in(f)}
    found |= {n for n in (one.by, one.against) if n is not None}
    if one.jet is not None:
        found |= {axis for axis, _ in one.jet.coordinates}
    return found


def renumbered(numbers: random.Random, atoms: Sequence[Atom]) -> tuple[list[Atom], list[int]]:
    """The same atoms in another order, each still after its parts, with the terms of each formula
    in another order too; and where each atom went."""
    order: list[int] = []
    ready = [n for n, one in enumerate(atoms) if not parts_of(one)]
    while ready:
        order.append(ready.pop(numbers.randrange(len(ready))))
        done = set(order)
        ready += [
            n
            for n, one in enumerate(atoms)
            if n not in done and n not in ready and parts_of(one) <= done
        ]
    where = {old: new for new, old in enumerate(order)}
    places = [where[n] for n in range(len(atoms))]

    def shuffled(p: Polynomial) -> Polynomial:
        terms = list(moved(places, p).items())
        numbers.shuffle(terms)
        return dict(terms)

    def ends(found: dict[int, Polynomial]) -> dict[int, Polynomial]:
        return {where[n]: shuffled(f) for n, f in found.items()}

    table = []
    for old in order:
        one = atoms[old]
        jet = one.jet
        if jet is not None:
            jet = replace(jet, coordinates=tuple((where[a], u) for a, u in jet.coordinates))
        table.append(
            replace(
                one,
                of=shuffled(one.of),
                value=shuffled(one.value),
                antiderivative=shuffled(one.antiderivative),
                factor=shuffled(one.factor),
                members=tuple(shuffled(m) for m in one.members),
                rates=ends(one.rates),
                at_from=ends(one.at_from),
                at_to=ends(one.at_to),
                by=None if one.by is None else where[one.by],
                against=None if one.against is None else where[one.against],
                jet=jet,
            )
        )
    return table, places


class Refusal(str):
    """The words of a refusal, as `outcome` gives them."""


def outcome(work: Callable[..., object], *arguments: object) -> object:
    """What a piece of work gives, a polynomial as its terms in their order, or the words with
    which it is refused."""
    try:
        found = work(*arguments)
    except Refused as error:
        return Refusal(error)
    return list(found.items()) if isinstance(found, dict) else found


def same_pairs(then: Sequence[object], now: Sequence[object]) -> None:
    """Two values of the old code are equal exactly when the two of the new code are, and each
    refusal has the same words."""
    for a, x in zip(then, now, strict=True):
        assert isinstance(a, Refusal) == isinstance(x, Refusal)
        assert not isinstance(a, Refusal) or a == x
    for i, (a, x) in enumerate(zip(then, now, strict=True)):
        for b, y in zip(then[i:], now[i:], strict=True):
            assert (a == b) == (x == y)


# --- Keys: what `Placed`, `goes` and `tells` compare. ---


@pytest.mark.parametrize("seed", range(4))
def test_keys_tell_atoms_apart_exactly_as_the_nested_tuples_did(seed: int) -> None:
    """Of two lists, one the other in another order, with atoms that print alike, the same atom
    twice and terms in another order: two keys are one exactly when the nested tuples were one,
    and each atom keeps its key in the other order, as terms are sorted by what they are."""
    numbers = random.Random(seed)
    for _ in range(40):
        atoms = random_keyed(numbers, 18)
        other, where = renumbered(numbers, atoms)
        then = [then_atom_key(atoms, n) for n in range(len(atoms))]
        then += [then_atom_key(other, n) for n in range(len(other))]
        here, there = _Keys(atoms), _Keys(other)
        now = [here.atom(n) for n in range(len(atoms))]
        now += [there.atom(n) for n in range(len(other))]
        same_pairs(then, now)
        assert all(now[n] == now[len(atoms) + where[n]] for n in range(len(atoms)))
        formulas = [poly(numbers, range(len(atoms)), 3) for _ in range(8)]
        shifted = [moved(where, f) for f in formulas]
        then_formulas = [then_formula_key(atoms, f) for f in formulas]
        then_formulas += [then_formula_key(other, f) for f in shifted]
        now_formulas = [_formula_key(atoms, f) for f in formulas]
        now_formulas += [_formula_key(other, f) for f in shifted]
        same_pairs(then_formulas, now_formulas)
        assert now_formulas[:8] == now_formulas[8:]
        # One record of a list for many questions, in any order, gives the same keys.
        known: dict[int, Shape] = {}
        places = list(range(len(atoms)))
        numbers.shuffle(places)
        assert [_atom_key(atoms, n, known) for n in places] == [now[n] for n in places]


def test_a_number_with_no_definition_yet_has_no_key_as_before() -> None:
    follow = Follow(0, 0, None, "", ())
    a: Polynomial = {((0, 1),): Fraction(1)}
    atoms = [Atom("unknown", name="a"), Atom("follow", "rise.x", members=(a,), follow=follow)]
    atoms.append(Atom("sin", of={((1, 1),): Fraction(1)}))
    then = outcome(then_atom_key, atoms, 2)
    assert then == "a number that a motion defines has no definition yet"
    assert isinstance(then, Refusal) and outcome(_atom_key, atoms, 2) == then


def test_a_sine_of_one_defined_number_is_not_the_sine_of_another_that_prints_alike() -> None:
    """Two numbers `rise.x(a)`, of two definitions with one name and other rates, print alike; so
    do their sines. Their keys differ, as each holds its whole definition; with the same
    definition, read again, they are one."""
    atoms = [Atom("unknown", name=n) for n in ("a", "x", "s", "x1")]

    def defined(rate: Fraction) -> Definition:
        rates: tuple[Polynomial, ...] = ({((1, 1),): rate}, {(): Fraction(1)})
        until: Polynomial = {((2, 1),): Fraction(1), ((3, 1),): Fraction(-1)}
        start: tuple[Polynomial, ...] = ({((3, 1),): Fraction(1)}, {})
        return Definition("rise", (1, 2), (3,), rates, start, 2, until, True)

    one, again, other = defined(Fraction(1)), defined(Fraction(1)), defined(Fraction(2))
    for d in (one, again, other):
        follow = Follow(0, 0, None, "", _key(atoms, d))
        atoms.append(Atom("follow", "rise.x", members=({((0, 1),): Fraction(1)},), follow=follow))
        atoms.append(Atom("sin", of={((len(atoms) - 1, 1),): Fraction(1)}))
    sines = [_atom_key(atoms, n) for n in (5, 7, 9)]
    assert sines[0] == sines[1] != sines[2]
    old = [then_key(atoms, d) for d in (one, again, other)]
    assert old[0] == old[1] != old[2]


def test_claims_over_waves_that_share_their_angles_are_compared_at_once() -> None:
    """What `goes` and `tells` compare of two statements: claims, by their keys, in sets. Hashing
    the nested tuples of 60 levels of waves that share their angles went down every path."""
    atoms, other = _read_atoms(waves_that_share(60)), _read_atoms(waves_that_share(60))
    claims: list[Claim] = [(">=", {((n, 1),): Fraction(1)}) for n in range(len(atoms))]
    with in_cpu_seconds(1):
        assert set(_claim_keys(_Keys(atoms), claims)) == set(_claim_keys(_Keys(other), claims))


# --- Shapes: what `follows` compares, as written. ---

_SHAPED = ("sin", "cos", "root", "inverse", "exp", "log", "atan", "erf_integral", "pi")


def random_written(numbers: random.Random, size: int) -> list[Atom]:
    """Atoms of the kinds that a motion takes, and now and then one that it does not, an unknown
    that it does not name, or the same atom again at another place."""
    atoms = [Atom("unknown", name=n) for n in ("u", "v", "w")]
    while len(atoms) < size:
        n = len(atoms)
        roll = numbers.random()
        if roll < 0.15:
            atoms.append(atoms[numbers.randrange(n)])
        elif roll < 0.2:
            atoms.append(Atom(numbers.choice(("floor", "least", "unknown")), name="q"))
        else:
            atoms.append(Atom(numbers.choice(_SHAPED), of=poly(numbers, near(numbers, n))))
    return atoms


@pytest.mark.parametrize("seed", range(4))
def test_shapes_tell_formulas_apart_exactly_as_the_nested_tuples_did(seed: int) -> None:
    """Two shapes are one exactly when the old ones were: also where two atoms of one shape make
    one factor of a term, as x_a x_b and x_a^2 do when x_a and x_b are the same atom, and where
    terms add up to nothing. A formula that the old code refused, the new one refuses with the
    same words: an unknown that is not of the motion, or a kind that it does not take."""
    numbers = random.Random(seed)
    for _ in range(60):
        atoms = random_written(numbers, 12)
        other, where = renumbered(numbers, atoms)
        names: dict[int, object] = {0: ("u", 0), 1: ("a", 0)}
        if numbers.random() < 0.7:
            names[2] = ("u", 1)
        formulas = [poly(numbers, range(len(atoms)), 3) for _ in range(6)]
        twins = [(a, b) for a in range(len(atoms)) for b in range(a) if atoms[a] == atoms[b]]
        for a, b in twins[:2]:
            formulas += [{((b, 1), (a, 1)): Fraction(1)}, {((b, 2),): Fraction(1)}]
            formulas += [{((a, 1),): Fraction(1), ((b, 1),): Fraction(-1)}]
        then = [outcome(then_shape, atoms, f, names) for f in formulas]
        now = [outcome(follows._shape, atoms, f, names) for f in formulas]
        same_pairs(then, now)
        # In the other order a formula has the same shape, or is refused too: maybe at another
        # atom first, as the atoms of a term are read in the order of their numbers.
        written = follows._written(other, {where[n]: name for n, name in names.items()})
        for f, n in zip(formulas, now, strict=True):
            found = outcome(written.formula, moved(where, f))
            assert isinstance(found, Refusal) == isinstance(n, Refusal)
            assert isinstance(n, Refusal) or found == n


@pytest.mark.parametrize("seed", range(3))
def test_a_definition_has_the_key_of_another_exactly_when_it_had(seed: int) -> None:
    """Keys of definitions over two lists, one the other in another order: one exactly when the old
    keys were, and the last part is still the derivatives in arguments, as `_change` reads it."""
    numbers = random.Random(seed)
    for _ in range(40):
        atoms = random_written(numbers, 10)
        other, where = renumbered(numbers, atoms)
        pool = [n for n, one in enumerate(atoms) if one.kind != "unknown" or n < 3]
        definitions = []
        for _ in range(4):
            rates = (poly(numbers, pool, 2, 1), poly(numbers, pool, 2, 1))
            d = Definition("go", (0, 1), (2,), rates, ({}, {}), 1, poly(numbers, pool, 2, 1))
            definitions += [d, replace(d, tangents=((0, 0, 1),))]
        then = [outcome(then_key, atoms, d) for d in definitions]
        now = [outcome(_key, atoms, d) for d in definitions]
        same_pairs(then, now)
        for t, n, d in zip(then, now, definitions, strict=True):
            if isinstance(n, tuple) and isinstance(t, tuple):
                assert n[-1] == t[-1] == tuple(sorted(d.tangents))
                there = Definition(
                    d.name,
                    tuple(where[x] for x in d.unknowns),
                    tuple(where[x] for x in d.arguments),
                    tuple(moved(where, rate) for rate in d.rates),
                    tuple(moved(where, at) for at in d.start),
                    where[d.clock],
                    moved(where, d.until),
                    d.timed,
                    tuple((where[x], i, where[w]) for x, i, w in d.tangents),
                )
                assert _key(other, there) == n


# --- Shapes themselves. ---


def test_a_shape_is_one_exactly_when_its_content_is() -> None:
    """One content, one shape, for as long as it is alive; when nothing holds it, it goes, and the
    same content gets a new number; a copy of a shape is the shape; it cannot be written down."""
    one, again, other = _interned(("t", 1)), _interned(("t", 1)), _interned(("t", 2))
    assert one is again and one != other
    serial, held = one.serial, len(shapes._TABLE)
    del one, again
    assert len(shapes._TABLE) == held - 1
    assert _interned(("t", 1)).serial > serial
    assert _interned(("t", 2)) is other
    assert copy.copy(other) is other and copy.deepcopy([other]) == [other]
    with pytest.raises(TypeError):
        pickle.dumps(other)


def test_two_threads_make_one_shape_of_each_content() -> None:
    made: list[list[Shape]] = [[], [], [], []]

    def work(found: list[Shape]) -> None:
        for n in range(3000):
            found.append(_interned(("threads", n % 300)))

    threads = [threading.Thread(target=work, args=(found,)) for found in made]
    for thread in threads:
        thread.start()
    for thread in threads:
        thread.join()
    assert all(a is b for found in made[1:] for a, b in zip(made[0], found, strict=True))


def test_shapes_are_made_in_the_same_order_under_any_hash_seed() -> None:
    """Contents hold names, whose hashes change with the seed of each process: the order in which
    shapes are made, and so how the terms of a formula are sorted, does not."""
    program = """
import random, sys
sys.path.insert(0, sys.argv[1])
from test_keys_and_walks import random_keyed, random_written
from totum.certificates import follows
from totum.certificates.core import Refused
from totum.certificates.shapes import _Keys
numbers = random.Random(7)
atoms, written = random_keyed(numbers, 60), random_written(numbers, 30)
keys = _Keys(atoms)
found = [keys.atom(n).serial for n in range(len(atoms))]
shaped = follows._written(written, {0: ("u", 0), 1: ("u", 1), 2: ("a", 0)})
for n in range(len(written)):
    try:
        found.append(shaped.formula({((n, 1),): 1}).serial)
    except Refused as error:
        found.append(str(error))
print(found)
"""
    found = []
    for seed in ("0", "1"):
        run = [sys.executable, "-c", program, str(Path(__file__).parent)]
        environment = {"PYTHONHASHSEED": seed, "PATH": "/usr/bin:/bin"}
        done = subprocess.run(run, capture_output=True, text=True, check=True, env=environment)
        found.append(done.stdout)
    assert found[0] == found[1] and found[0].startswith("[")


# --- Hostile files: what took minutes. ---


@contextmanager
def in_cpu_seconds(most: float) -> Iterator[None]:
    began = time.process_time()
    yield
    assert time.process_time() - began < most


def chain_of_sines(depth: int) -> list[Atom]:
    """sin(a + a^2) of the one before, `depth` times: each names the last in two terms."""
    atoms = [Atom("unknown", name="x")]
    for _ in range(depth):
        last = len(atoms) - 1
        atoms.append(Atom("sin", of={((last, 1),): Fraction(1), ((last, 2),): Fraction(1)}))
    return atoms


def test_the_shape_of_a_chain_that_doubles_its_paths_is_worked_out_at_once() -> None:
    """With nothing kept and each part sorted by its text, 20 such atoms took 122 s, twice as long
    for each more; 2,000 now take a moment."""
    with in_cpu_seconds(2):
        for depth in (20, 2000):
            atoms, top = chain_of_sines(depth), one_atom(depth)
            first, second = (follows._shape(atoms, top, {0: ("u", k)}) for k in (0, 1))
            assert first == follows._shape(chain_of_sines(depth), top, {0: ("u", 0)}) != second


DEFINED: Data = {
    "rule": "numbers",
    "proofs": [[]],
    "given": [[">=", [["-1", []], ["1", [[0, 1]]]]]],
    "always": [["==", [["-1", [[0, 2]]], ["1", [[5, 2]]], ["-2", [[6, 1]]]]]],
    "witness": [[0, "10"]],
    "follows": [
        {
            "name": "rise",
            "unknowns": [1, 2],
            "of": [3],
            "rates": [[["1", [[4, 1]]]], [["1", []]]],
            "start": [[["1", [[3, 1]]]], []],
            "clock": 2,
            "until": [["1", [[2, 1]]], ["-1", [[3, 1]]]],
            "timed": True,
        }
    ],
    "atoms": [
        {"name": "a"},
        {"name": "x"},
        {"name": "s"},
        {"name": "x1"},
        {"inverse": [["1", [[1, 1]]]]},
        {"follow": [0, 0, [[["1", [[0, 1]]]]], None]},
        {"follow": [0, 1, [[["1", [[0, 1]]]]], None]},
    ],
}
"""A number that the motion `rise` defines, with x' = 1/x, read and then refused for its empty
proof: what the review of definitions whose rates divide made its hostile file from."""


def defined_by_a_chain(depth: int, where: str = "rates", padding: int = 0) -> Data:
    """`DEFINED` with the rate of x, or its start, c_depth: c_0 is x, or the argument x1 in the
    start, and c_j is 1 / (1 + c + c^2) of the one before, so each names the last in two terms.
    `padding` unknowns that nothing uses, with names of 990 letters, add 1 KB each."""
    statement = copy.deepcopy(DEFINED)
    atoms = statement["atoms"]
    last = 1 if where == "rates" else 3
    for _ in range(depth):
        atoms.append({"inverse": [["1", []], ["1", [[last, 1]]], ["1", [[last, 2]]]]})
        last = len(atoms) - 1
    statement["follows"][0][where][0] = [["1", [[last, 1]]]]
    atoms += [{"name": f"p{n}" + "q" * 990} for n in range(padding)]
    theorem = {"name": "t", "file": "", "shows": [0]}
    data = {"format": 2, "theorems": [theorem], "statements": [statement]}
    return add_normalized_construction(json.loads(json.dumps(data)))


def read_definition(data: Data) -> tuple[list[Atom], Definition]:
    statement = data["statements"][0]
    atoms = _read_atoms(statement["atoms"])
    return atoms, _read_definitions(statement["follows"], atoms)[0]


def test_the_key_of_a_definition_made_of_a_chain_is_worked_out_at_once() -> None:
    """A rate c_17 took 25 s and 603 MB to read, most of it its key; padded with 30 unused names of
    1 KB, a budget sized by the statement would allow it 47 s. Its key, padded or not, and one of a
    chain of 400, now take a moment. (The rest of that file's time is the derivatives of its rates,
    which a budget bounds, and not the key.)"""
    with in_cpu_seconds(2):
        for depth, padding in ((17, 0), (17, 30), (400, 0)):
            atoms, d = read_definition(defined_by_a_chain(depth, padding=padding))
            assert _key(atoms, d) == _key(read_definition(defined_by_a_chain(depth))[0], d)


def test_the_work_of_the_key_of_a_chain_grows_by_the_same_for_each_level(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Each level of the chain adds the same shapes to the key, two: the atom and what it is of,
    at 17 levels as at 400, padded or not. The nested tuples doubled with each level."""
    made: list[tuple[object, ...]] = []
    interned = shapes._interned

    def counted(content: tuple[object, ...]) -> Shape:
        made.append(content)
        return interned(content)

    monkeypatch.setattr(shapes, "_interned", counted)
    work = {}
    for depth in (17, 18, 34, 35, 400, 401):
        for padding in (0, 30):
            atoms, d = read_definition(defined_by_a_chain(depth, padding=padding))
            made.clear()
            _key(atoms, d)
            work[depth, padding] = len(made)
    assert all(work[depth, 0] == work[depth, 30] for depth, _ in work)
    assert {work[depth + 1, 0] - work[depth, 0] for depth in (17, 34, 400)} == {2}


def test_a_definition_whose_start_is_a_chain_is_read_and_checked_at_once() -> None:
    """The same chain in the start, which no derivative goes through: the whole file, padded, is
    read and refused for its empty proof at once. It took 3.8 s with 14 levels."""
    with in_cpu_seconds(2):
        checked = certificates.check(defined_by_a_chain(60, "start", padding=30))
    assert checked.problems == ["t: a proof has no steps"]


def test_each_definition_has_its_key_worked_out_once(monkeypatch: pytest.MonkeyPatch) -> None:
    """60 numbers of one definition, each at other arguments: one key."""
    data = defined_by_a_chain(3)
    atoms = data["statements"][0]["atoms"]
    atoms += [{"follow": [0, n % 2, [[[str(n + 2), [[0, 1]]]]], None]} for n in range(60)]
    made = []
    key = follows._key

    def counted(atoms: Sequence[Atom], d: Definition) -> tuple[object, ...]:
        made.append(d)
        return key(atoms, d)

    monkeypatch.setattr(follows, "_key", counted)
    assert certificates.check(data).problems == ["t: a proof has no steps"]
    assert len(made) == 1


def waves_that_share(depth: int) -> list[Data]:
    """sin of the sum of the two before, `depth` times over x: a DAG whose paths grow as Fibonacci's
    numbers. As JSON atoms."""
    atoms: list[Data] = [{"name": "x"}, {"sin": [["1", [[0, 1]]]]}]
    for _ in range(depth - 1):
        n = len(atoms)
        atoms.append({"sin": [["1", [[n - 2, 1]]], ["1", [[n - 1, 1]]]]})
    return atoms


def test_waves_that_share_their_angles_stand_for_themselves_at_once() -> None:
    """A wave may stand only for itself in what another statement shows (`Placed`): with 40 levels,
    comparing the nested tuples of two such keys took days. Now the file is checked at once."""
    atoms = waves_that_share(40)
    entries = [[["1", [[n, 1]]]] for n in range(len(atoms))]
    shown = {"rule": "numbers", "atoms": atoms, "always": [[">=", []]]}
    statements = [
        {**shown, "proofs": [[["sum", ">=", [], []]]]},
        {**shown, "proofs": [[["use", 0, 0, entries, [], []]]]},
    ]
    theorems = [
        {"name": name, "file": "", "shows": [n]} for n, name in enumerate(("shown", "used"))
    ]
    data = add_normalized_construction(
        {"format": 2, "theorems": theorems, "statements": statements}
    )
    with in_cpu_seconds(2):
        checked = certificates.check(copy.deepcopy(data))
    assert not checked.problems
    entries[5] = [["1", [[6, 1]]]]
    assert certificates.check(data).problems == ["used: a sine may stand only for itself"]


# --- Atoms nested deeper than Python nests calls. ---

_DEEP = 4096
"""As deep as atoms of a file may nest."""


@contextmanager
def few_calls(more: int = 300) -> Iterator[None]:
    """At most `more` calls deeper than this one, while the work is done."""
    frame, depth = sys._getframe(), 0
    while frame.f_back is not None:
        frame, depth = frame.f_back, depth + 1
    limit = sys.getrecursionlimit()
    sys.setrecursionlimit(depth + more)
    try:
        yield
    finally:
        sys.setrecursionlimit(limit)


def chain(kind: str, depth: int = _DEEP) -> list[Atom]:
    """Each atom of the kind, of the one before, `depth` times over x."""
    atoms = [Atom("unknown", name="x")]
    for n in range(depth):
        atoms.append(Atom(kind, of={((n, 1),): Fraction(1)}))
    return atoms


def test_keys_and_shapes_of_atoms_nested_deep_need_no_call_in_a_call() -> None:
    atoms, again = chain("sin"), chain("sin")
    top: Polynomial = {((_DEEP, 1),): Fraction(1)}
    d = Definition("deep", (0,), (), (top,), ({},), 0, one_atom(0))
    with few_calls():
        assert _atom_key(atoms, _DEEP) != _atom_key(atoms, _DEEP - 1)
        assert _formula_key(atoms, top) == _formula_key(again, top)
        assert follows._shape(atoms, top, {0: ("u", 0)}) != follows._shape(atoms, top, {0: 1})
        assert _key(atoms, d) == _key(again, d)


def test_a_file_whose_atoms_nest_as_deep_as_a_file_may_is_checked_through_use() -> None:
    """A sine of a sine, 4,096 deep, whose square is not below zero, and a statement that uses it
    with each atom standing for itself: each key is worked out with no call in a call. With a call
    for each part of a key, the use was refused at Python's limit on nested calls."""
    atoms: list[Data] = [{"name": "x"}, *({"sin": [["1", [[n, 1]]]]} for n in range(_DEEP))]
    square = [["1", [[_DEEP, 2]]]]
    shown = {"rule": "numbers", "atoms": atoms, "always": [[">=", square]]}
    proof = ["sum", ">=", square, [["1", [], [[["1", [[_DEEP, 1]]]]]]]]
    entries = [[["1", [[n, 1]]]] for n in range(len(atoms))]
    statements = [
        {**shown, "proofs": [[proof]]},
        {**shown, "proofs": [[["use", 0, 0, entries, [], []]]]},
    ]
    theorems = [
        {"name": name, "file": "", "shows": [n]} for n, name in enumerate(("shown", "used"))
    ]
    data = add_normalized_construction(
        {"format": 2, "theorems": theorems, "statements": statements}
    )
    with few_calls():
        checked = certificates.check(data)
    assert not checked.problems and [name for name, _ in checked.theorems] == ["shown", "used"]

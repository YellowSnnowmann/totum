"""A premise at a point: what holds at every point, with formulas put in for its points.

`_instance` puts formulas in for the points of a premise, all at once, and finds each jet that it
then speaks of among the atoms of the statement. The steps `at_point` and `differentiated` of
`steps.py` take what that gives for true. `_ask_inherited` asks that a statement which builds on
another takes each premise of that one too (ADR 113). Each look through the atoms for a jet, and
through the premises for one that is the same, is charged `work._TERM` for each that it may meet
before it is made (ADR 129).

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

from collections.abc import Callable, Sequence
from typing import TYPE_CHECKING

from .atoms import Atom, _atoms_in
from .core import Claim, Json, Polynomial, _ask
from .formulas import _change
from .polynomials import _atom, _number, _put_atoms
from .shapes import _Step, _waited
from .statements import Premise
from .work import _TERM, _spend

if TYPE_CHECKING:
    from .steps import Run


def _instance(
    atoms: Sequence[Atom],
    formula: Polynomial,
    put: dict[int, Polynomial],
    same: Callable[[Polynomial, Polynomial], bool],
) -> Polynomial:
    """A formula of a premise with formulas in for its points, all at once.

    A jet of it is the same field's jet at the arguments with the formulas in, and has to be an
    atom of the statement: none is made here. Its arguments are put in first, so `F(G(y))` at
    `y := x` is `F` at the atom `G(x)`. Each point is put in at once with the others, and not one
    after another: then `(y, z) := (z, y)` swaps them, and does not make both of them `y`.

    Each jet is found once. One whose arguments need another jet asks for it (`yield`) and waits
    on a list while it is found, not in a call (`shapes._waited`): so jets are found, and refused,
    in the same order, and no depth of jets in jets reaches Python's limit on nested calls.
    """
    known: dict[int, Polynomial] = {}
    on_the_way: set[int] = set()

    def ready(number: int) -> Polynomial | None:
        """What an atom is with the points put in, if that needs no jet to be found."""
        if number in put:
            return put[number]
        if number in known:
            return known[number]
        return _atom(number) if atoms[number].jet is None else None

    def put_in(a: Polynomial) -> _Step:
        """A formula with the points put in, each jet in it found first."""
        values: dict[int, Polynomial] = {}
        for n in _atoms_in(a):
            found = ready(n)
            values[n] = (yield n) if found is None else found
        return _put_atoms(a, values, keep=True)

    def value(number: int) -> _Step:
        """The jet here that a jet of the premise is at the points put in."""
        one = atoms[number]
        _ask(number not in on_the_way, "an atom is made of itself")
        on_the_way.add(number)
        arguments = []
        for argument in one.members:
            arguments.append((yield from put_in(argument)))
        on_the_way.discard(number)
        _spend(_TERM * len(atoms))
        found = next(
            (
                n
                for n, atom in enumerate(atoms)
                if atom.name == one.name
                and atom.jet == one.jet
                and all(same(a, b) for a, b in zip(atom.members, arguments, strict=True))
            ),
            None,
        )
        _ask(found is not None, "a premise at that point needs a jet that is not an atom here")
        assert found is not None
        known[number] = _atom(found)
        return known[number]

    return _waited(put_in(formula), value)


def _ask_inherited(
    there: Sequence[Premise],
    here: Sequence[Premise],
    put: Callable[[Polynomial], Polynomial],
    same: Callable[[Polynomial, Polynomial], bool],
) -> None:
    """Each premise of a statement that this one builds on is one of this one's, put in here.

    A statement is true of the fields that meet its premises. If this one did not take each, it
    would say of every field what is shown only of those: with `F_y >= 0` there, a claim that
    `F(x) - F(x0) >= 0` would be passed on for every F. Its points stand for points of one premise
    here, in order, and its claims, with all put in, are that premise's, in order.
    """
    for premise in there:
        _spend(_TERM * len(here))
        _ask(
            any(_is_one(premise, mine, put, same) for mine in here),
            "a premise at every point there is not one here",
        )


def _is_one(
    premise: Premise,
    mine: Premise,
    put: Callable[[Polynomial], Polynomial],
    same: Callable[[Polynomial, Polynomial], bool],
) -> bool:
    if len(premise.at) != len(mine.at) or any(
        put(_atom(there)) != _atom(here) for there, here in zip(premise.at, mine.at, strict=True)
    ):
        return False
    for theirs, ours in ((premise.where, mine.where), (premise.claims, mine.claims)):
        if len(theirs) != len(ours) or not all(
            a[0] == b[0] and same(put(a[1]), b[1]) for a, b in zip(theirs, ours, strict=True)
        ):
            return False
    return True


def _at_point(run: Run, premise: Json, which: Json, values: Json, whys: Json) -> Claim:
    """A claim of a premise at a point: each of its points is a formula here, all at once.

    `values` has a formula for each point of the premise, in order, and `whys` a fact for each
    claim of its `where` there. The premise is true at each point that meets `where`, and each
    atom of it has a value there, as a jet has one wherever its arguments have. So the claim is
    true there. It is a fact only once each atom of it has a value in the run.
    """
    one = _premise(run, premise)
    _ask(type(which) is int and 0 <= which < len(one.claims), "a premise says no such thing")
    kind, of = one.claims[which]
    return kind, _instance_here(run, of, _point(run, one, values, whys))


def _differentiated(
    run: Run, premise: Json, which: Json, axes: Json, values: Json, whys: Json
) -> Claim:
    """An equation of a premise, differentiated by some of its points, and then at a point.

    Both sides of the equation are equal at every point of `where`, which is open: each claim of
    it is `>` or `!=`, and its formulas are polynomials in unknowns and jets, which are
    continuous (`_check_premises`). So near each such point they are equal too, and so are their
    partial derivatives, which `_change` works out by the chain rule. A jet has one more
    derivative only within its field's order, as `_change` asks. A set that is not open would not
    do: `-y^2 >= 0` holds only at 0, where `G(y) = y` and `G(y) = 0` agree, and their slopes do
    not. Then the derivative is taken at the point, as by `_at_point`.
    """
    one = _premise(run, premise)
    _ask(type(which) is int and 0 <= which < len(one.claims), "a premise says no such thing")
    kind, of = one.claims[which]
    _ask(kind == "==", "only an equation of a premise is differentiated")
    _ask(
        all(kind in (">", "!=") for kind, _ in one.where),
        "an equation is differentiated only where it holds on an open set: each claim of "
        "`where` is > or !=",
    )
    _ask(
        isinstance(axes, list) and bool(axes) and all(axis in one.at for axis in axes),
        "an equation is differentiated by points of its premise",
    )
    put = _point(run, one, values, whys)
    for axis in axes:
        of = _change(run.atoms, of, {axis: _number(1)}, set())
    return "==", _instance_here(run, of, put)


def _premise(run: Run, premise: Json) -> Premise:
    _ask(
        type(premise) is int and 0 <= premise < len(run.premises),
        "there is no such premise at every point",
    )
    return run.premises[premise]


def _point(run: Run, one: Premise, values: Json, whys: Json) -> dict[int, Polynomial]:
    """The formulas for the points of a premise, once `where` is shown true there."""
    _ask(
        isinstance(values, list) and len(values) == len(one.at),
        "a premise needs a formula for each of its points",
    )
    put = dict(zip(one.at, (run.read(value) for value in values), strict=True))
    _ask(
        isinstance(whys, list) and len(whys) == len(one.where),
        "each claim of where a premise holds has to be shown",
    )
    for (kind, of), why in zip(one.where, whys, strict=True):
        known, here = run.fact(why)
        good = known == kind or (known, kind) in ((">", ">="), ("==", ">="), (">", "!="))
        _ask(
            good and run.same(_instance(run.atoms, of, put, run.same), here),
            "the point is not shown to be where the premise holds",
        )
    return put


def _premise_formulas(premise: Premise) -> list[Polynomial]:
    """The formulas of `where` and of `claims` of a premise."""
    return [of for _, of in (*premise.where, *premise.claims)]


def _instance_here(run: Run, of: Polynomial, put: dict[int, Polynomial]) -> Polynomial:
    found = _instance(run.atoms, of, put, run.same)
    # A second guard: the formulas were read with a value, and a jet has one where its arguments
    # have one, so `_waves_follow` gives it one. Nothing is known to reach the refusal below.
    run._waves_follow()
    _ask(_atoms_in(found) <= run.exist, "a premise at that point may have no value here")
    return found

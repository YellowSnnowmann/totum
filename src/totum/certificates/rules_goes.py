"""The rule `goes`: what each motion from a start does for the rest of its life, one of some ways.

A way is shown as an answer of `tells` is, by a `joined` from the start for each thing that it
says, without a method. Or the motions are split in two, by a comparison of the fixed numbers or by
the whole life of one claim, and each side is an earlier "goes".

The rates may hold a number that a motion defines, by its value (ADR 137). Here the rates are
read only to give them to a way's `joined` (`rules_methods._Method._say`), which takes them as
ADR 120 does; to key them, with each such number by its whole definition, so that a side of a
split is about the same motion (`_side`); and for which unknowns move and that the clock's rate is
1 (`_sides`).

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

from collections import Counter
from collections.abc import Sequence

from .atoms import _atoms_in
from .core import _KINDS, Claim, Json, _ask, _only
from .follows import _ask_none_defined
from .formulas import _has_a_value, _reachable, _unknowns_and_wholes
from .polynomials import _add, _atom, _number, _polynomial
from .rules_cases import _other_side
from .rules_methods import _claim_keys, _ending_key, _Method, _moves_alike
from .shapes import _Keys
from .statements import Ending, Premise, Says, Statement
from .steps import Key, Run
from .witnesses import _allow, _run
from .work import _TERM, _spend

_FORMS = ("always", "bounded", "for_good")
"""How `either` splits the motions by the whole life of one claim. See `_sides`."""


def _check_goes(s: Statement, data: Json, before: Sequence[Statement]) -> None:
    """Each motion from the start, of which the assumptions are true, goes one of the ways.

    `by` is one of three things.

    1. `way`: one way is true of every such motion. Its numbers in `some` are formulas of what is
       fixed and of the numbers that the assumptions say there are, so each is one number for the
       motion, there before any number of `for_each` is chosen. Each thing that it says is shown by
       a `joined` from the start, with what is given, what holds at every moment, and that each
       number is the formula chosen for it, as `_check_tells` shows an answer. That joined may also
       take an assumption for true (`_check_joined`), and nothing of the past (ADR 141): so the
       way is true of every motion from the start that meets the assumptions, whatever its past.
    2. `either_fixed`: a comparison of the fixed numbers, which has a value wherever what is given
       is true. Where it is true, an earlier "goes" with it among what is given shows it, and where
       it is not, another with the other side. Each has the same rates, start, and claims at every
       moment, the same assumptions and the same past (ADR 141), each list matched word for word
       and apart from the other, and only ways that are among those here.
    3. `either`: the motions are split by the whole life of one claim, in one of the forms of
       `_sides`. Each side is an earlier "goes" as in 2, with all of what is given here, these
       assumptions, and one more, which is the side, and the same past.

    A bound that a side used is a bound here too, of the same unknown.
    """
    # A "goes" that is not open has no other field to show it by, and is refused by name.
    by = data.get("by")
    _ask(isinstance(by, dict), "nothing shows how it goes")
    if "way" in by:
        # Not the numbers of the past (ADR 141): no link gives one a fact, and a way's number
        # made of one would join the past to the future, which nothing does yet.
        known = s.fixed | {atom for one in s.assumed for atom in one.some}
        method = _Method(s, before, known, [], {})
        method._say(by, s.given, "way", s.throughout, s.assumed)
    elif "either_fixed" in by:
        _check_either_fixed(s, by, before)
    elif "either" in by:
        # Its sides would need an argument of their own across the jumps (ADR 143).
        _ask(
            not s.events, "a motion with an event is not split by the whole life of a claim, so far"
        )
        _check_either(s, by, before)
    else:
        _ask(False, "it shows one way, or splits the motions in two")
    _ask(s.bounds <= s.fixed, "a bound is used of what is not fixed")


def _claim(s: Statement, data: Json) -> Claim:
    kind, of = data
    _ask(kind in _KINDS, "a claim is of no known kind")
    return kind, _polynomial(of, len(s.atoms))


def _check_either_fixed(s: Statement, by: Json, before: Sequence[Statement]) -> None:
    """Two earlier "goes", one where a comparison of the fixed numbers is true, one where it is not.

    The comparison has a value wherever what is given is true, so one of the two sides is so
    (`_other_side`). There, the side's own given is true, as each claim of it is one here or the
    side. So what the side says is true, and each of its ways is one here.
    """
    _only(by, ("either_fixed", "value", "sides"), "a split has a field that is not read")
    claim = _claim(s, by["either_fixed"])
    # Its proof `value` has no motion at hand, and its sides are given it whole (ADR 126).
    _ask_none_defined(
        s.atoms,
        "a split on fixed numbers is about no number that a motion defines, so far",
        claim[1],
    )
    # Nor a field at fixed numbers, which `_unknowns_and_wholes` does not see: `F(0) >= 0` would
    # split each field, and not the fixed numbers (ADR 122).
    _ask(
        _unknowns_and_wholes(s.atoms, claim[1]) <= s.fixed
        and all(s.atoms[atom].jet is None for atom in _reachable(s.atoms, claim[1])),
        "a split on fixed numbers is about them alone",
    )
    run = Run(s.atoms, before)
    run.go(by["value"])
    _allow(run, s.given)
    s.bounds |= run.bounds
    _ask(_atoms_in(claim[1]) <= run.exist, "what a split asks may have no value")
    sides = by["sides"]
    _ask(isinstance(sides, list) and len(sides) == 2, "a split has two sides")
    ours = _Keys(s.atoms)
    for number, taken in zip(sides, (claim, _other_side(claim)), strict=True):
        other, theirs = _side(s, before, number, [taken], ours)
        _ask(
            Counter(_assumed_keys(other, theirs)) == Counter(_assumed_keys(s, ours)),
            "a side assumes something else",
        )


def _check_either(s: Statement, by: Json, before: Sequence[Statement]) -> None:
    """Two earlier "goes", one for each side of the whole life of one claim. See `_sides`.

    The claim has a value at every moment of every motion spoken of here, for each number of the
    form: it is made of plain unknowns, or `value` shows it from what is given and what holds at
    every moment, which are true at every moment. Then where it is not so, its other side is
    (`_other_side`), and so the two sides are all the motions.
    """
    fields = ("either", "form", "number", "clock", "after", "value", "sides")
    _only(by, fields, "a split has a field that is not read")
    claim = _claim(s, by["either"])
    made = _sides(s, by, claim)
    plain = all(s.atoms[atom].kind == "unknown" for atom in _atoms_in(claim[1]))
    if not plain:
        run = _run(s, by["value"], before)
        _allow(run, [*s.given, *s.throughout])
        _ask(
            all(
                atom in run.exist or _has_a_value(s.atoms, atom, s.values)
                for atom in _atoms_in(claim[1])
            ),
            "the claim may have no value at some moment",
        )
    else:
        _ask(by["value"] == [], "a proof is about nothing")
    sides = by["sides"]
    _ask(isinstance(sides, list) and len(sides) == 2, "a split has two sides")
    ours = _Keys(s.atoms)
    here = _assumed_keys(s, ours)
    for number, side in zip(sides, made, strict=True):
        other, theirs = _side(s, before, number, [], ours)
        wanted = Counter([*here, _ending_key(ours, side)])
        _ask(Counter(_assumed_keys(other, theirs)) == wanted, "a side assumes something else")


def _sides(s: Statement, by: Json, claim: Claim) -> tuple[Ending, Ending]:
    """What each side of `either` assumes of the motion, made here from the claim P alone.

    With `not P` its other side, each pair is the whole of what may be true, for P that has a value
    at every moment. A motion that ends meets a side that says only what comes, unless it ends
    first: so it is on the second side, at least.

    - "always": P at every moment, or `not P` at some moment.
    - "bounded": there is R with P(R) at every moment, or for each R `not P(R)` at some moment.
    - "for_good": for each N, from some moment on P(N) at every moment; or there is N such that for
      each T there is a moment at which `not P(N)` and the clock t is past T. The clock changes at
      the rate 1, so it is past every T again and again: `not P(N)` comes back for ever.
    """
    form, number, clock, after = by["form"], by["number"], by["clock"], by["after"]
    _ask(form in _FORMS, "a split is of no known form")
    moving, fixed = s.rates.keys(), s.fixed
    # And of the past (ADR 141): its numbers are its own, as `_ask_how_it_goes` asks of a file,
    # and a split here does not lean on that.
    ends = [*s.endings, *s.assumed, *s.past]
    taken = {atom for one in ends for atom in one.some}
    taken |= {atom for one in ends for part in one.says for atom in part.each}
    # Nor a point of a premise at every point (ADR 122), which a side would speak of as a number
    # that there is, or that is any.
    taken |= {point for premise in s.everywhere for point in premise.at}

    def fresh(atom: Json) -> int:
        _ask(type(atom) is int and 0 <= atom < len(s.atoms), "there is no such unknown")
        _ask(s.atoms[atom].kind == "unknown", "only an unknown changes or is fixed by itself")
        _ask(atom not in moving | fixed | taken, "the number of a split is spoken of here")
        one = s.atoms[atom]
        _ask(
            one.above is None and one.below is None and one.range is None,
            "a number of an ending has a bound",
        )
        return int(atom)

    other = _other_side(claim)
    inside = _unknowns_and_wholes(s.atoms, claim[1])
    if form == "always":
        _ask(number is None and clock is None and after is None, "a split is of another form")
        _ask(inside <= moving | fixed, "the claim of a split has a free unknown")
        return (
            Ending("", set(), [Says(set(), [], [claim])]),
            Ending("", set(), [Says(set(), [other], [])]),
        )
    one = fresh(number)
    _ask(
        inside <= moving | fixed | {one} and one in inside,
        "the claim of a split has a free unknown",
    )
    if form == "bounded":
        _ask(clock is None and after is None, "a split is of another form")
        return (
            Ending("", {one}, [Says(set(), [], [claim])]),
            Ending("", set(), [Says({one}, [other], [])]),
        )
    _ask(clock in moving and s.rates[clock] == _number(1), "a clock changes at the rate 1")
    time = fresh(after)
    _ask(time != one, "the number of a split is spoken of here")
    past = (">", _add(_atom(clock), _atom(time), -1))
    return (
        Ending("", set(), [Says({one}, [claim], [claim])]),
        Ending("", {one}, [Says({time}, [other, past], [])]),
    )


def _premise_key(keys: _Keys, premise: Premise) -> Key:
    """A premise at every point by the names in it: its points in order, where it holds, and what
    holds there. A key (`shapes._Keys`) keeps a jet's field, order, index, coordinates and
    arguments."""
    return (
        tuple(keys.atom(point) for point in premise.at),
        tuple(_claim_keys(keys, premise.where)),
        tuple(_claim_keys(keys, premise.claims)),
    )


def _assumed_keys(s: Statement, keys: _Keys) -> list[Key]:
    return [_ending_key(keys, one) for one in s.assumed]


def _past_keys(s: Statement, keys: _Keys) -> Counter[Key]:
    """What a "goes" says of the past (ADR 141), by the keys of its parts, in any order. It is a
    list of its own, kept apart from what is assumed from the start on: a part of the past and one
    of the future with the same text have the same key, and a side that moved one from a list to
    the other would speak of other motions."""
    return Counter(_ending_key(keys, one) for one in s.past)


def _side(
    s: Statement, before: Sequence[Statement], number: Json, taken: list[Claim], ours: _Keys
) -> tuple[Statement, _Keys]:
    """An earlier "goes" about this motion, which may take `taken` for given beside what is here.

    Its rates and start are these, and so is what holds at every moment, by the names in them, and
    what it says of the past, as a list of its own. What it is given is given here, or `taken`.
    Each of its ways is one here, word for word, and so is each premise at every point that it
    takes for true. It speaks only of fractions for what is
    fixed if this does. A bound that it used is a bound here, of an unknown of the same name, and
    is used here then. `ours` holds the keys of the atoms here, and the side comes with the keys
    of its own.
    """
    _ask(type(number) is int and 0 <= number < len(before), "no such statement yet")
    other = before[number]
    _ask(other.rule == "goes", "only how a motion goes can be one side of a split")
    theirs = _Keys(other.atoms)
    _ask(_moves_alike(other, theirs) == _moves_alike(s, ours), "a side is about another motion")
    _ask(
        set(_claim_keys(theirs, other.throughout)) == set(_claim_keys(ours, s.throughout)),
        "a side is about another motion",
    )
    given = set(_claim_keys(ours, [*s.given, *taken]))
    _ask(set(_claim_keys(theirs, other.given)) <= given, "a side is given something else")
    # The same past, word for word (ADR 141). A side that says more of the past speaks of fewer
    # motions than this, and is no proof of it. One that says less, or nothing, would be sound,
    # and is refused too, as each list of assumptions is matched exactly: so the match is loosened
    # only with every reader that compares one.
    _spend(_TERM * (len(s.past) + len(other.past)))
    _ask(_past_keys(other, theirs) == _past_keys(s, ours), "a side says something else of the past")
    _ask(not other.exact or s.exact, "a side speaks only of fractions")
    here = [_ending_key(ours, way) for way in s.endings]
    _spend(_TERM * len(here) * len(other.endings))
    _ask(
        all(_ending_key(theirs, way) in here for way in other.endings),
        "a side goes a way that is not one here",
    )
    # A side is true of every field that meets its premises. Each is one here, word for word, so
    # it is true of each field here (ADR 122). More would leave out the fields here that miss one.
    premises = [_premise_key(ours, premise) for premise in s.everywhere]
    _spend(_TERM * len(premises) * len(other.everywhere))
    _ask(
        all(_premise_key(theirs, premise) in premises for premise in other.everywhere),
        "a side takes for true at every point what is not taken here",
    )
    names = {ours.atom(n): n for n, atom in enumerate(s.atoms) if atom.kind == "unknown"}
    for atom in other.bounds:
        mine = names.get(theirs.atom(atom))
        _ask(
            mine is not None and s.atoms[mine] == other.atoms[atom],
            "a bound was used there, and is not one here",
        )
        assert mine is not None
        s.bounds.add(mine)
    return other, theirs

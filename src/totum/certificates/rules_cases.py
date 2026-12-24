"""The rules that give a point, take cases, or go by induction.

They are `there_is`, `there_is_by`, `refutes`, `cases`, and `each_n`.

`there_is` and `refutes` show or refute a claim at an exact point, each number of it with at most
`intervals._MOST_BITS` bits a part (ADR 128), each product and sum charged before it is made
(ADR 129). `cases` shows one claim twice, where a comparison is true and where it is not. `each_n`
shows a claim from what is true for each n and an n that is large enough.

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

from collections.abc import Sequence
from fractions import Fraction

from .atoms import _atoms_in
from .core import _KINDS, _UNIVERSAL_NUMBERS, Claim, Json, Polynomial, _ask
from .formulas import _unknowns, _unknowns_and_wholes
from .intervals import _exact, _exact_power
from .polynomials import _add, _atom, _by_power, _polynomial, _put_atoms
from .statements import Statement, _Cited
from .witnesses import _allow, _in_declared_bounds, _run, _shows
from .words import _witness_bound_claims
from .work import _add_numbers, _multiply_numbers


def _check_witness_terms(s: Statement, data: Json, before: Sequence[Statement]) -> None:
    """Rebuild the substituted comparisons and check their proofs."""
    _ask(
        not any((s.start, s.throughout, s.goal, s.rates, s.fixed)),
        "a witness term is only about numbers",
    )
    _ask(len(s.always) == 1, "a witness term shows one claim")
    terms = s.witness_terms
    bound = terms.keys()
    used = {atom for _, of in [*s.given, *s.always] for atom in _atoms_in(of)}
    inputs = {atom for of in terms.values() for atom in _atoms_in(of)}
    _ask(bound <= used, "a witness binds an unknown outside the givens and claim")
    _ask(not bound & inputs, "a witness term depends on a bound unknown")
    _ask(
        all(s.atoms[n].kind in ("unknown", "whole") for n in used | inputs),
        "a witness term needs plain polynomial comparisons and terms",
    )

    def substituted(claim: Claim) -> Claim:
        kind, of = claim
        return kind, _put_atoms(of, terms, keep=True)

    assumptions, obligations = [], []
    for claim in s.given:
        if bound & set(_atoms_in(claim[1])):
            obligations.append(substituted(claim))
        else:
            assumptions.append(claim)
    for n, term in terms.items():
        atom = s.atoms[n]
        _ask(
            atom.kind != "whole"
            or (set(term) <= {()} and term.get((), Fraction(0)).denominator == 1),
            "a whole unknown needs a whole constant as its witness",
        )
        obligations.extend(_witness_bound_claims(atom, term))
    obligations.append(substituted(s.always[0]))
    _ask(len(data["proofs"]) == len(obligations), "each witness obligation needs a proof")
    for (kind, of), steps in zip(obligations, data["proofs"], strict=True):
        run = _run(s, steps, before)
        _ask(all(step[0] != "moving" for step in steps), "nothing moves here")
        _allow(run, assumptions)
        _shows(run, kind, of)


def _check_point(s: Statement, data: Json, before: Sequence[Statement]) -> None:
    """Check an existential point or a refutation by exact rational evaluation."""
    if s.rule == "refutes":
        _ask(
            s.refuted is not None and 0 <= s.refuted < len(before),
            "a refutation names an earlier statement",
        )
        assert s.refuted is not None
        earlier = before.statement(s.refuted) if isinstance(before, _Cited) else before[s.refuted]
        _ask(
            earlier.rule in _UNIVERSAL_NUMBERS
            and earlier.given == s.given
            and earlier.always == s.always
            and all(
                0 <= atom < min(len(s.atoms), len(earlier.atoms))
                and s.atoms[atom] == earlier.atoms[atom]
                for atom in s.point_witness
            ),
            "a refutation names a different statement",
        )
    else:
        _ask(s.refuted is None, "only a refutation names another statement")
    _ask(
        not s.start and not s.throughout and not s.goal and not s.rates,
        "a point witness is only about numbers",
    )
    _ask(len(s.always) == 1, "a point witness says one claim")
    _ask(
        all(atom.kind in ("unknown", "whole") for atom in s.atoms),
        "a point witness uses an atom that is not rational",
    )
    used = {atom for kind, of in [*s.given, *s.always] for atom in _atoms_in(of)}
    _ask(set(s.point_witness) == used, "the witness gives each unknown a value, and no others")
    for number, case_value in s.point_witness.items():
        atom = s.atoms[number]
        _ask(_in_declared_bounds(atom, case_value), "the witness is outside a declared bound")
        _ask(
            atom.kind != "whole" or case_value.denominator == 1,
            "the witness must give a whole number",
        )

    def evaluate(of: Polynomial) -> Fraction:
        """The polynomial at the witness, exactly. A power is asked by its size before it is
        made, and each product and sum after, so that one too large is refused, not made."""
        total = Fraction(0)
        for monomial, coefficient in of.items():
            term = coefficient
            for atom, power in monomial:
                term = _exact(_multiply_numbers(term, _exact_power(s.point_witness[atom], power)))
            total = _exact(_add_numbers(total, term))
        return total

    def holds(claim: Claim) -> bool:
        kind, of = claim
        number = evaluate(of)
        return {">": number > 0, ">=": number >= 0, "==": number == 0, "!=": number != 0}[kind]

    _ask(all(holds(claim) for claim in s.given), "the witness does not meet every given")
    actual = holds(s.always[0])
    _ask(actual is (s.rule == "there_is"), "the witness does not meet the claim")


def _other_side(claim: Claim) -> Claim:
    """What is true exactly where a claim is not, if all in it has a value."""
    kind, of = claim
    if kind in ("==", "!="):
        return ("!=" if kind == "==" else "==", of)
    return (">=" if kind == ">" else ">", _add({}, of, -1))


def _check_cases(s: Statement, data: Json, before: Sequence[Statement]) -> None:
    """One claim, shown twice: where the comparison `on` is true, and where it is not.

    Wherever what is given is true, one of the two is so, as long as the comparison has a value
    there. So a proof may take its side for true only once all in it was shown to have a value,
    from what is given. A proof that does not use its side shows the claim without it.
    """
    motion = (s.rates, s.fixed, s.start, s.throughout, s.goal)
    _ask(not any(motion), "what is said of numbers is not about a motion")
    _ask(len(s.always) == 1 and len(data["proofs"]) == 2, "one claim is shown on two sides")
    kind, of = data["on"]
    _ask(kind in _KINDS, "a claim is of no known kind")
    side = (kind, _polynomial(of, len(s.atoms)))
    for taken, steps in zip((side, _other_side(side)), data["proofs"], strict=True):
        run = _run(s, steps, before)
        _ask("moving" not in {step[0] for step in steps}, "nothing moves here")
        _allow(run, s.given, [taken])
        _shows(run, *s.always[0])


def _check_each_n(s: Statement, data: Json, before: Sequence[Statement]) -> None:
    """A claim from what is true for each n, with an n that is large enough.

    Let the unknowns outside `varies` meet `given`. Suppose that for each n there are numbers for
    those in `varies`, with `grows` at least as large as you like, that meet `each`. Each claim of
    `large` is `grows * a + b >= 0`, with `a` above 0 by `given` and `a` and `b` of unknowns that
    do not change with n. So `grows >= -b / a` is enough for it, and there are numbers with
    `grows` that large. These meet all of `given`, `each`, and `large`. Then the proofs, which
    take for true no more than that, show each claim of `always`, which is about no unknown that
    changes with n.

    Nothing here relies on how `grows` is made large: only that it is, for as large as you like.
    The same proofs give an implication at one set of values: `given`, `each`, and `large`
    together imply `always`. A "use" step can apply that implication directly.
    """
    motion = (s.rates, s.fixed, s.start, s.throughout, s.goal)
    _ask(not any(motion), "what is said of numbers is not about a motion")
    assert s.grows is not None
    changing = _unknowns(s.atoms, *(_atom(n) for n in s.varies))
    _ask(changing == s.varies, "an atom changes with n, and is not an unknown")
    _ask(
        not _unknowns(s.atoms, *(of for _, of in [*s.given, *s.always])) & s.varies,
        "what is given or shown is about a number that changes with n",
    )
    for kind, of in s.large:
        _ask(kind in (">", ">="), "`large` takes claims with > or >=")
        parts = _by_power(of, s.grows)
        _ask(set(parts) <= {0, 1}, "a claim of `large` is not of the first degree")
        slope, rest = parts.get(1, {}), parts.get(0, {})
        used = _atoms_in(slope) | _atoms_in(rest)
        _ask(
            all(s.atoms[a].kind == "unknown" for a in used) and not used & s.varies,
            "what a claim of `large` is about changes with n, apart from the one that grows",
        )
        _ask(
            (set(slope) <= {()} and slope.get((), Fraction(0)) > 0)
            or (bool(slope) and (">", slope) in s.given),
            "a number that grows needs to multiply what is given above zero",
        )
    _ask(len(data["proofs"]) == len(s.always), "each claim needs a proof")
    for (kind, goal), steps in zip(s.always, data["proofs"], strict=True):
        run = _run(s, steps, before)
        _ask("moving" not in {step[0] for step in steps}, "nothing moves here")
        _allow(run, [*s.given, *s.each, *s.large])
        _shows(run, kind, goal)


def _check_fixed(s: Statement, *followed: Polynomial) -> None:
    """In a formula whose change was worked out, what has no rate counted as fixed, so it has to be.

    So it has to be in the share of what lasts in proportion to itself, as that is added up over
    time: one that may be any number at each moment may grow without bound.

    Any other unknown without a rate was only used at one moment at a time. What is given, and each
    bound, is said of every moment. Neither may be about what moves, as a reader of `given` would
    take it to be about the start.

    A whole number is counted too. It never has a rate, so `_change` takes it for one that does not
    change, as it does a plain one, and it is held to that in the same way.
    """
    held = _unknowns(s.atoms, *(of for _, of in s.given)) | s.bounds
    _ask(not held & s.rates.keys(), "what is given is about something that moves")
    still = _unknowns_and_wholes(s.atoms, *followed) - s.rates.keys()
    _ask(still <= s.fixed, "an unknown has no rate, and is not said to be fixed")

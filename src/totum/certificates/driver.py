"""`check`: go through every statement of a proof file in order, and report what it shows.

`_check` sends each statement to the module of its rule, `check` reads the statements, the
theorems that show them, and the laws, and returns a `Checked` with what is wrong and what each
theorem says. The table of rules is here, so that the modules of the rules do not import each
other.

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

from collections.abc import Callable, Sequence
from dataclasses import dataclass, field
from functools import partial

from .core import FORMAT, Json, Refused, _ask, _only
from .emerges import _check_emerges
from .encloses import _check_encloses
from .finite_states import _check_finite_statement
from .gene_reaction import _check_gene_reaction_statement
from .laws import _check_laws
from .linear_programs import _check_linear_statement
from .lyapunov import _check_hopf_statement
from .names import _theorem_name
from .network_production import _check_production_statement
from .premises import _check_premises
from .questions import _ask_question, _check_whether
from .rounds import _check_comes_back, _check_handover
from .rules_cases import _check_cases, _check_each_n, _check_point, _check_witness_terms
from .rules_goes import _check_goes
from .rules_methods import _check_tells
from .rules_motion import (
    _check_eventually,
    _check_happens,
    _check_hits,
    _check_joined,
    _check_lasts,
    _check_no_closed_orbit,
    _check_repeats,
    _check_returns,
    _check_root,
    _check_settles,
    _check_settles_at,
)
from .rules_numbers import _check_numbers, _check_partials
from .same_for_all import _check_open_same_for_all, _check_same_for_all
from .spectral_certificates import _check_spectrum_statement
from .statement_reader import _CLAIM_FIELDS, _EXPLICIT_WORDS, _read_construction, _read_statement
from .statements import Statement, _Cited, _pi_twice
from .stretches import _check_lasts_for
from .tubes import _check_periodic_orbit, _check_reaches
from .witnesses import _check_open, _check_witness
from .words import _ask_names_bind_nothing, in_words


def _check(statement: Statement, data: Json, before: Sequence[Statement]) -> None:
    """Check one statement with its proofs, and note which bounds it used."""
    rules: dict[str, Callable[[Statement, Json, Sequence[Statement]], None]] = {
        "finite_states": _check_finite_statement,
        "gene_reaction": _check_gene_reaction_statement,
        "linear_program": _check_linear_statement,
        "finite_spectrum": _check_spectrum_statement,
        "hopf": _check_hopf_statement,
        "network_production": _check_production_statement,
        "numbers": _check_numbers,
        "partials": _check_partials,
        "cases": _check_cases,
        "each_n": _check_each_n,
        "lasts": _check_lasts,
        "lasts_for": _check_lasts_for,
        "eventually": _check_eventually,
        "happens": _check_happens,
        "returns": _check_returns,
        "hits": _check_hits,
        "settles": _check_settles,
        "settles_at": _check_settles_at,
        "root": _check_root,
        "repeats": _check_repeats,
        "joined": _check_joined,
        "reaches": _check_reaches,
        "periodic_orbit": _check_periodic_orbit,
        "encloses": _check_encloses,
        "emerges": _check_emerges,
        "comes_back": _check_comes_back,
        "handover": _check_handover,
        "tells": _check_tells,
        "goes": _check_goes,
        "no_closed_orbit": _check_no_closed_orbit,
        "there_is": _check_point,
        "there_is_by": _check_witness_terms,
        "refutes": _check_point,
        "whether": _check_whether,
    }
    # It checks the statement inside it by that one's rule, from this table.
    rules["same_for_all"] = partial(_check_same_for_all, rules=rules)
    _ask(statement.rule in rules, f"there is no rule {statement.rule!r}")
    if statement.rule not in ("there_is", "refutes") and (statement.given or statement.witness):
        _check_witness(statement.atoms, statement.given, statement.witness)
    if statement.everywhere:
        _check_premises(statement, data, before)
    rules[statement.rule](statement, data, before)
    _ask(
        bool(statement.explicit_words) == (statement.rule in _EXPLICIT_WORDS),
        "only the rules that name every premise write their own words, and each of them does",
    )
    # The least that a statement says: a claim, or, for "encloses", that the motion goes on, or, for
    # a rule that writes its own words, those words. Numbers the same for all say what the
    # statement inside them says, which `_check_same_for_all` asks.
    _ask(
        bool(statement.always or statement.goal or statement.endings)
        or statement.rule == "encloses"
        or bool(statement.explicit_words)
        or statement.section is not None
        or statement.inner is not None,
        "it says nothing",
    )


def _printed(theorem: str, statement: Statement) -> list[str]:
    """The words of a statement that a theorem shows, or why they cannot be printed, with its name.

    Printing may refuse a statement whose names ask too much work (ADR 124).
    """
    try:
        return in_words(statement)
    except Refused as error:
        raise Refused(f"{theorem}: {error}") from error


@dataclass
class Checked:
    """What came of checking a file."""

    problems: list[str] = field(default_factory=list)
    """What is wrong. All of it holds if there is nothing here."""
    theorems: list[tuple[str, list[list[str]]]] = field(default_factory=list)
    """Each theorem by its name, with what it shows, in words. Each rests on no open statement:
    all that it says is shown, for every case."""
    resting: list[tuple[str, list[list[str]], list[tuple[str, str, list[str]]]]] = field(
        default_factory=list
    )
    """Each theorem that rests on an open statement, by its name, with what it says, in words, and
    each open statement that it rests on: the theorem that states it ("" if none does), what is
    still to be shown, and the statement in words. What it says holds if every one of those does.
    It is not among `theorems`."""
    rests: list[bool] = field(default_factory=list)
    laws: list[tuple[str, str]] = field(default_factory=list)
    law_words: list[tuple[str, list[str]]] = field(default_factory=list)
    """Each derived law and the checked words of its premises and conclusion."""
    """For each theorem of the file, in its order, whether it rests on an open statement: so the
    file's theorems that are in `theorems`, and those in `resting`, are known one by one."""
    reused: bool = False


def check(data: Json) -> Checked:
    """Check all statements of a file, in order."""
    checked = Checked()
    problems = checked.problems
    try:
        _only(
            data,
            ("format", "theorems", "statements", "laws"),
            "the file has a field that is not read",
        )
        _ask(data["format"] == FORMAT, "this is written in another format")
        statements: list[Statement] = []
        # A name is printed, also in what is wrong, so it is read before anything is printed.
        for one in data["theorems"]:
            _ask(isinstance(one, dict), "a theorem is not written as its fields")
            _only(one, ("name", "file", "shows"), "a theorem has a field that is not read")
            name = one["name"]
            _ask(
                _theorem_name(name),
                "the name of a theorem is not one plain name, as Python writes it",
            )
            _ask(isinstance(one.get("file", ""), str), "the file of a theorem is not a text")
        names = {n: one["name"] for one in data["theorems"] for n in one["shows"]}
        # The open statements that each statement rests on, by their numbers: itself, if it is
        # open; otherwise those that each statement which its proof read rests on.
        rests: list[frozenset[int]] = []
        for number, one in enumerate(data["statements"]):
            rest: frozenset[int] = frozenset()
            try:
                statement = _read_statement(one)
                if statement.open:
                    rest = frozenset({number})
                    if statement.inner is not None:
                        # What the statement inside takes for true at every point is checked
                        # with its example, as for one that is shown (ADR 121).
                        cited = _Cited(statements)
                        _check_open_same_for_all(statement, one["inner"], cited)
                        rest = rest.union(*(rests[n] for n in cited.read))
                    else:
                        _check_open(statement)
                    if statement.rule == "whether":
                        _ask_question(statement)
                    if statement.everywhere:
                        # What it takes for true at every point is checked as for one that is
                        # shown, with its example: so it can be met, though the rest is open.
                        cited = _Cited(statements)
                        _check_premises(statement, one, cited)
                        rest = rest.union(*(rests[n] for n in cited.read))
                else:
                    cited = _Cited(statements)
                    _check(statement, one, cited)
                    rest = frozenset().union(*(rests[n] for n in cited.read))
                # Once it is checked, as some of what its words bind is known only then (ADR 124).
                _ask_names_bind_nothing(statement)
                claims = {field: getattr(statement, field) for field in _CLAIM_FIELDS}
                if statement.rule == "each_n":
                    claims.update(each=statement.each, large=statement.large)
                _ask("construction" in one, "a claim is missing its construction")
                statement.bounds |= _read_construction(
                    statement.atoms,
                    one["construction"],
                    claims,
                    variable_inverses=statement.rule in ("numbers", "partials"),
                )
            except Exception as error:  # A file that cannot be read is refused, whatever is wrong.
                why = error if isinstance(error, Refused) else f"it cannot be read: {error!r}"
                problems.append(f"{names.get(number, 'a step')}: {why}")
                # Others may build on it.
                statement = Statement("refused", [], [], [], [], [], [], {}, set())
            statements.append(statement)
            rests.append(rest)
        _ask(
            not _pi_twice(statement.atoms for statement in statements),
            "an unknown is named pi, and so is the angle",
        )
        for one in data["theorems"]:
            known = all(type(n) is int and 0 <= n < len(statements) for n in one["shows"])
            _ask(known and bool(one["shows"]), f"{one['name']} shows nothing")
            if not problems:
                shown = [_printed(one["name"], statements[n]) for n in one["shows"]]
                rest = frozenset().union(*(rests[n] for n in one["shows"]))
                checked.rests.append(bool(rest))
                if rest:
                    opened = [
                        (names.get(n, ""), statements[n].open, _printed(one["name"], statements[n]))
                        for n in sorted(rest)
                    ]
                    checked.resting.append((one["name"], shown, opened))
                else:
                    checked.theorems.append((one["name"], shown))
        if "laws" in data and not problems:
            checked.laws = _check_laws(
                data["laws"], data["theorems"], statements, rests, checked.law_words
            )
    except Exception as error:
        why = error if isinstance(error, Refused) else f"the file cannot be read: {error!r}"
        problems.append(str(why))
    return checked

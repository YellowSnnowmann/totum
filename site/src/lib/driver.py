"""Checks one program for the website, as the `totum` command would, and reports as JSON."""

import json
import sys
from contextlib import redirect_stderr, redirect_stdout
from dataclasses import fields
from io import StringIO
from pathlib import PurePath

sys.path.insert(0, "/totum/src")

from totum import certificates
from totum.certificates.gene_reaction import _check_gene_reaction
from totum.certificates.work import unbounded
from totum.checking import checker
from totum.checking.evidence import Evidence
from totum.prover.motion import Shown
from totum.prover.witness.book import Book

FILENAME = "/programs/program.totum.py"
# The paths of a claim that took cases are how it was shown, and nothing that it rests on.
MARKS = [
    field.name
    for field in fields(Evidence)
    if field.name
    not in (
        "claim",
        "paths",
        "unknowns",
        "fixed_unknowns",
        "outside_modules",
        "sources",
        "contexts",
        # The side a question was answered by is what was shown, and nothing that it rests on.
        "answers",
        # The rates of derivatives in the start: what was worked out, not what it rests on.
        "derivatives",
    )
]


def _claim(kind, name, about="", evidence=None):
    rests = [mark for mark in MARKS if evidence is not None and getattr(evidence, mark)]
    found = {"kind": kind, "name": name, "about": about, "rests": rests}
    if evidence is not None and evidence.paths:
        found["paths"] = len(evidence.paths)
    if evidence is not None and evidence.unknowns:
        found["unknowns"] = [
            {
                "name": one.name,
                "role": one.role,
                "description": one.description,
                "fixed": one.fixed,
                "unused": one.unused,
            }
            for one in evidence.unknowns
        ]
    if evidence is not None and evidence.outside_modules:
        found["outside_modules"] = sorted(evidence.outside_modules)
    if evidence is not None and evidence.sources:
        found["sources"] = sorted({str(source) for source in evidence.sources})
    if evidence is not None and evidence.contexts:
        found["contexts"] = sorted({str(context) for context in evidence.contexts})
    return found


def _theorem(theorem):
    """Describe a theorem, its production reasons, and any exhibited assignments."""
    claim = _claim("theorem", theorem.name, theorem.statement, theorem.evidence)
    witnesses = [
        ", ".join(assignments)
        for statement in theorem.shown
        if isinstance(statement, Shown) and (assignments := statement.witness_assignments())
    ]
    for statement in theorem.shown:
        if isinstance(statement, Shown) and statement.gene_reaction is not None:
            cited, steps = _check_gene_reaction(statement.gene_reaction)
            claim.setdefault("proof_steps", []).extend([*cited, *steps])
    if witnesses:
        claim["witnesses"] = list(dict.fromkeys(witnesses))
    book = Book()
    shown = [
        book.number(statement)
        for statement in theorem.shown
        if isinstance(statement, Shown)
        and not statement.open
        and (
            statement.rule in ("periodic_orbit", "hopf", "network_production")
            or (statement.rule == "comes_back" and statement.back and statement.back.section)
        )
    ]
    if shown:
        book.theorems.append({"name": theorem.name, "file": "", "shows": shown})
        checked = certificates.check(book.data())
        if checked.theorems:
            claim["proved"] = ["\n".join(words) for words in checked.theorems[0][1]]
    return claim


@unbounded()
def check_program(source):
    """Library programs stay checked between runs, so only the first use of one is slow.

    The page lives across runs, so the prover's own calls of the second checker spend no budget:
    one that every run spent from would weaken its proofs as a session goes on. A check of the
    written proofs has a budget for each statement, as anywhere.
    """
    output = StringIO()
    with redirect_stdout(output), redirect_stderr(output):
        try:
            result = checker.check(source, FILENAME)
            problems = result.problems or checker.run(result)
        except BaseException as error:  # A program may call `exit()`, which must not end the page.
            result = checker.Result()
            problems = [checker.Problem(1, f"{type(error).__name__}: {error}")]
    claims = [
        *(_claim("assert", e.claim.removeprefix("assert "), "", e) for e in result.assertions),
        *(_claim("law", law.name) for law in result.laws),
        *(
            {
                **_claim("reduction", reduction.name),
                "proved": [
                    "Error bound proved against the exact model."
                    if reduction.proof is not None
                    else "Error bound checked in the cases tried."
                ],
            }
            for reduction in result.reductions
        ),
        *(_claim("question", q.name, q.statement, q.evidence) for q in result.questions),
        *(_theorem(t) for t in result.theorems),
    ]
    return json.dumps(
        {
            "problems": [{"line": p.line, "message": p.message} for p in problems],
            "claims": claims,
            "unproved": [
                {
                    "line": gap.line,
                    "claim": gap.claim,
                    "why": gap.why,
                    "file": "" if gap.file == FILENAME else PurePath(gap.file).name,
                }
                for gap in result.unproved
            ],
            "output": output.getvalue(),
        }
    )

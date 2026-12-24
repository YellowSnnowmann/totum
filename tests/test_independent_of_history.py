"""A check and a proof are the same whatever the process checked or proved before.

The second checker compares atoms, and the motions that define numbers, by shapes
(`certificates.shapes`). Each shape is interned in one table of the whole process and numbered by a
counter as it is made, so the numbers that shapes have depend on what the process made before.
Nothing that a check decides, refuses or prints, and nothing that the prover writes, may depend on
them. A program of `goes`, and one of `follow` whose statements define numbers, are each proved in
a fresh process and again after the other in one process; and each file, with one that is refused,
is checked in a fresh process and again among the others, in two orders. A shape prints without
its number.
"""

import json
import subprocess
import sys
from pathlib import Path
from typing import Any

import pytest
from test_goes import SLIDE
from test_numbers_a_motion_defines import BALL

pytestmark = pytest.mark.xdist_group("independent_of_history")

_PROVE = """
import sys
from totum.cli import main
for proofs, program in zip(sys.argv[1::2], sys.argv[2::2]):
    assert main(["--no-cache", "--proofs", proofs, program]) == 0, program
"""
"""Prove each program given, in this order, in one process, and write each its proof file."""

_CHECK = """
import json, sys
from totum import certificates
for path in sys.argv[1:]:
    with open(path, encoding="utf-8") as source:
        checked = certificates.check(json.load(source))
    said = [checked.problems, checked.theorems, checked.resting, checked.laws, checked.law_words]
    print(json.dumps([path, said]))
"""
"""Check each file given, in this order, in one process, and say all that came of each."""


_PRINT = """
import json, sys
from fractions import Fraction
from totum import certificates
from totum.certificates.atoms import Atom, Follow
from totum.certificates.steps import _atom_key
for path in sys.argv[1:]:
    with open(path, encoding="utf-8") as source:
        certificates.check(json.load(source))
atoms = [Atom("unknown", name="x"), Atom("sin", of={((0, 1),): Fraction(1)})]
shape = _atom_key(atoms, 1)
print(repr(shape))
print(repr(Atom("follow", members=(), follow=Follow(0, 0, key=(shape, _atom_key(atoms, 0))))))
"""
"""Check each file given, then print a shape, and an atom whose follow key holds shapes."""


def _run(script: str, *arguments: Path) -> str:
    done = subprocess.run(
        [sys.executable, "-c", script, *map(str, arguments)],
        capture_output=True,
        text=True,
        check=True,
        timeout=600,
    )
    return done.stdout


def _checked(*files: Path) -> dict[str, Any]:
    """What came of checking each file, in one process, in this order."""
    return {path: said for path, said in map(json.loads, _run(_CHECK, *files).splitlines())}


@pytest.fixture(scope="module")
def programs(tmp_path_factory: pytest.TempPathFactory) -> dict[str, Path]:
    folder = tmp_path_factory.mktemp("programs")
    found = {"goes": folder / "slide.totum.py", "follow": folder / "ball.totum.py"}
    found["goes"].write_text(SLIDE, encoding="utf-8")
    found["follow"].write_text(BALL, encoding="utf-8")
    return found


@pytest.fixture(scope="module")
def alone(programs: dict[str, Path], tmp_path_factory: pytest.TempPathFactory) -> dict[str, Path]:
    """The proof file of each program, proved in a process of its own."""
    folder = tmp_path_factory.mktemp("alone")
    proofs = {name: folder / f"{name}.json" for name in programs}
    for name, program in programs.items():
        _run(_PROVE, proofs[name], program)
    return proofs


def test_a_proof_is_written_the_same_after_other_proofs(
    programs: dict[str, Path], alone: dict[str, Path], tmp_path: Path
) -> None:
    """`goes`, then `follow`, then `goes` again, in one process: each is written as it is alone."""
    order = [("goes", 1), ("follow", 2), ("goes", 3)]
    proofs = [tmp_path / f"{name}_{n}.json" for name, n in order]
    arguments: list[Path] = []
    for (name, _), written in zip(order, proofs, strict=True):
        arguments += [written, programs[name]]
    _run(_PROVE, *arguments)
    for (name, _), written in zip(order, proofs, strict=True):
        assert written.read_bytes() == alone[name].read_bytes(), name
    definitions = json.loads(alone["follow"].read_text(encoding="utf-8"))["statements"]
    assert any("follows" in statement for statement in definitions)


def test_a_file_is_checked_the_same_after_other_files(
    alone: dict[str, Path], tmp_path: Path
) -> None:
    """Each file, and one that is refused, alone and among the others, in two orders."""
    data = json.loads(alone["follow"].read_text(encoding="utf-8"))
    witnessed = next(one for one in data["statements"] if one.get("witness"))
    witnessed["witness"][0][1] = "-7"
    refused = tmp_path / "refused.json"
    refused.write_text(json.dumps(data), encoding="utf-8")
    files = [alone["goes"], alone["follow"], refused]
    each: dict[str, Any] = {}
    for path in files:
        each.update(_checked(path))
    assert each[str(refused)][0], "the copy is refused"
    assert all(each[str(path)][1] for path in files[:2]), "the proofs are taken"
    for order in (files, files[::-1]):
        assert _checked(*order) == each


def test_a_shape_prints_the_same_whatever_came_before(alone: dict[str, Path]) -> None:
    """A shape's number depends on what the process made before, so it prints without it, also
    in the words of an atom whose follow key holds shapes."""
    fresh = _run(_PRINT)
    assert fresh.splitlines()[0] == "Shape(...)"
    assert "key=(Shape(...), Shape(...))" in fresh.splitlines()[1]
    assert _run(_PRINT, alone["goes"], alone["follow"]) == fresh

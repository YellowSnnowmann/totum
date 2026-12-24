"""Checking a proof file: from bytes, with an optional cache of verdicts on disk.

The cache keys on every input to replay: the exact bytes, the format, the source of every module
of the checker, the Python implementation and version, and the most work allowed for the whole
file, if any. Only a successful replay is stored. What a gzip file unpacks to is held to 1,000
times its size and 256 MiB, unless the whole file has a budget (`most_work`, ADR 129), which then
pays for each character read.

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

import hashlib
import io
import json
import os
import sys
import tempfile
from contextlib import ExitStack, suppress
from pathlib import Path
from typing import Any
from zlib import ZLIB_RUNTIME_VERSION, ZLIB_VERSION
from zlib import error as ZlibError

from .core import FORMAT, Refused
from .driver import Checked, _checked_file, _most_work
from .stream import _JsonStream, _unpacking
from .work import _Budget, _current, _file_too_much, _opened


def _check_stream(raw: Any, most_work: int | None = None) -> Checked:
    """Check a proof stream, spooling motion steps so a long path need not fit in memory.

    With `most_work`, reading it and checking it spend from one budget of that many units for the
    whole file, and the check stops at the first statement that is refused; without it, what a gzip
    file unpacks to is held to 1,000 times its size and 256 MiB.
    """
    try:
        with ExitStack() as stack:
            if most_work is not None:
                most = _most_work(most_work)
                stack.enter_context(_opened(_Budget(most, _file_too_much(most), parent=_current())))
            spool = stack.enter_context(
                tempfile.SpooledTemporaryFile(max_size=1_048_576, mode="w+t", encoding="utf-8")
            )
            compressed = raw.read(2) == b"\x1f\x8b"
            size = raw.seek(0, io.SEEK_END)
            raw.seek(0)
            source = stack.enter_context(
                io.TextIOWrapper(
                    _unpacking(raw, size, most_work is None) if compressed else raw,
                    encoding="utf-8",
                )
            )
            data = _JsonStream(source, spool).read()
            return _checked_file(data, stop=most_work is not None)
    except (EOFError, OSError, RecursionError, ValueError, ZlibError) as error:
        return Checked(problems=[f"cannot read proof file: {error}"])
    except Refused as error:
        # The file asked for more work than it may, as it was read.
        return Checked(problems=[str(error)])


def _cache_identity() -> str:
    """Name every implementation detail that can change replay of a certificate."""
    # Every module of the checker, by name and bytes, in a fixed order: a change to any of them
    # is a change to the checker, so it must not reuse a verdict that an older one gave.
    source = hashlib.sha256()
    for module in sorted(Path(__file__).parent.glob("*.py")):
        code = module.read_bytes()
        source.update(f"{module.name}\0{len(code)}\0".encode())
        source.update(code)
    checker = source.hexdigest()
    identity = {
        "format": FORMAT,
        "checker": checker,
        "python": [sys.implementation.name, sys.version, sys.platform],
        "python_limits": [sys.get_int_max_str_digits(), sys.getrecursionlimit()],
        "zlib": [ZLIB_VERSION, ZLIB_RUNTIME_VERSION],
    }
    return hashlib.sha256(json.dumps(identity, sort_keys=True).encode()).hexdigest()


def _cached_report(path: Path) -> Checked | None:
    """Read a successful report, refusing every cache shape not written below."""
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
        if not isinstance(data, dict) or set(data) != {
            "format",
            "theorems",
            "resting",
            "rests",
            "laws",
            "law_words",
        }:
            return None
        if data["format"] != 1:
            return None
        theorems = data["theorems"]
        resting = data["resting"]
        rests = data["rests"]
        laws, law_words = data["laws"], data["law_words"]
        if not isinstance(theorems, list) or not isinstance(resting, list):
            return None
        if not isinstance(rests, list) or not all(type(one) is bool for one in rests):
            return None
        if not isinstance(laws, list) or not isinstance(law_words, list):
            return None
        report = Checked(
            theorems=[(name, [list(lines) for lines in shown]) for name, shown in theorems],
            resting=[
                (name, list(shown), [tuple(entry) for entry in openings])
                for name, shown, openings in resting
            ],
            rests=rests,
            laws=[tuple(law) for law in laws],
            law_words=[(name, list(lines)) for name, lines in law_words],
            reused=True,
        )
        if any(
            type(name) is not str or not all(type(line) is str for lines in shown for line in lines)
            for name, shown in report.theorems
        ):
            return None
        if any(type(name) is not str for name, _ in report.laws):
            return None
        if any(
            type(name) is not str or not all(type(line) is str for line in lines)
            for name, lines in report.law_words
        ):
            return None
        return report
    except OSError, ValueError, TypeError, KeyError, IndexError:
        return None


def _write_cached_report(path: Path, report: Checked) -> None:
    """Atomically write a passing report; concurrent checkers may race safely."""
    path.parent.mkdir(parents=True, exist_ok=True)
    payload = {
        "format": 1,
        "theorems": report.theorems,
        "resting": report.resting,
        "rests": report.rests,
        "laws": report.laws,
        "law_words": report.law_words,
    }
    temporary: str | None = None
    try:
        with tempfile.NamedTemporaryFile(
            mode="w", encoding="utf-8", dir=path.parent, prefix=".totum-verdict-", delete=False
        ) as target:
            temporary = target.name
            json.dump(payload, target, separators=(",", ":"))
            target.write("\n")
        os.replace(temporary, path)
    except OSError:
        if temporary is not None:
            with suppress(OSError):
                os.unlink(temporary)


def check_file(
    path: str | Path, *, cache_dir: str | Path | None = None, most_work: int | None = None
) -> Checked:
    """Check a proof file, optionally reusing its exact, successful certificate verdict.

    Each statement may spend as `check` allows; with `most_work`, the whole file at most that many
    units of work, every character read, statement and law of it together, and the check stops at
    the first statement that is refused (ADR 129).

    The opt-in disk cache keys on every input to standalone replay: the exact compressed or plain
    bytes, proof format, the source of every module of this checker, the Python implementation
    and version, and `most_work`. Only a successful replay is stored. A miss is checked from the
    same byte snapshot that was hashed.
    """
    try:
        if most_work is not None:
            _most_work(most_work)
        if cache_dir is None:
            with Path(path).open("rb") as source:
                return _check_stream(source, most_work)
        with tempfile.SpooledTemporaryFile(max_size=1_048_576, mode="w+b") as snapshot:
            digest = hashlib.sha256()
            with Path(path).open("rb") as source:
                while chunk := source.read(1_048_576):
                    digest.update(chunk)
                    snapshot.write(chunk)
            identity = f"{_cache_identity()}:{most_work}:{digest.hexdigest()}"
            key = hashlib.sha256(identity.encode()).hexdigest()
            cache_path = Path(cache_dir) / f"{key}.json"
            cached = _cached_report(cache_path)
            if cached is not None:
                return cached
            snapshot.seek(0)
            report = _check_stream(snapshot, most_work)
            if not report.problems:
                with suppress(OSError):
                    _write_cached_report(cache_path, report)
            return report
    except OSError as error:
        return Checked(problems=[f"cannot read proof file: {error}"])

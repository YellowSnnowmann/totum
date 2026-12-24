"""Reading a proof file: plain or gzip JSON, in a stream that spools motion steps to disk.

A long path need not fit in memory: `_JsonStream` reads the JSON text once, and keeps the steps of
a motion in a spool until a rule asks for them, with the size that they have in the statement
(ADR 129). `read` loads a whole file. Each part of what is read is checked where a rule reads it,
not here, but how deep it nests: the stream reads a level by a call, so it reads no file deeper
than a statement may nest (ADR 127). A statement that nests deeper is read past, and kept as
`_TooDeep`, which the driver refuses in the words that `check` refuses it with.

What a gzip file unpacks to is held to 1,000 times its size and 256 MiB (`_unpacking`), unless the
check has a budget for the whole file (`most_work`), which each character read is spent from.

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

import gzip
import io
import json
import re
from collections.abc import Iterable
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from .core import _DEEPEST, Json, Refused
from .names import _JSON_NUMBER
from .work import _part_bytes, _spend, _Spooled, bounded

_DEEPEST_FILE = _DEEPEST + 2
"""The most levels of lists and objects in a file: a statement is the third, in the list
`statements` of the file, and nests at most `_DEEPEST` levels itself."""


_FILE_TOO_DEEP = f"a proof file nests at most {_DEEPEST_FILE} levels deep"


_BLANKS = re.compile(r"[ \t\r\n]*")


_READ_WORK = 4
"""The units of work of each character of a file that the stream reads, about 0.35 µs each, spent
from the budget of the whole file when the check has one (`most_work`)."""


_UNPACKED_TIMES = 1_000
"""How many times its own size a gzip file may unpack to, when no budget bounds what is read."""


_MOST_UNPACKED = 2**28
"""The most bytes that a gzip file may unpack to, when no budget bounds what is read, 256 MiB: the
largest honest proof file, of a layer of the library, has 67 MB, and `json.load` holds about 24
bytes for each byte that it reads, so `read` holds no more than about 6 GB."""


def _too_unpacked(most: int) -> str:
    """The words of a refusal of a gzip file that unpacks to more than `most` bytes."""
    return (
        f"a compressed proof file unpacks to at most {_UNPACKED_TIMES:,} times its size, and at "
        f"most {_MOST_UNPACKED:,} bytes; this one unpacks to more than {most:,}"
    )


class _Unpacked(io.RawIOBase):
    """The bytes that a gzip file unpacks to, refused past `most` of them."""

    def __init__(self, source: Any, most: int) -> None:
        """Read from `source`, a `gzip.GzipFile`."""
        self.source, self.most, self.count = source, most, 0

    def readable(self) -> bool:
        """It is read."""
        return True

    def readinto(self, buffer: Any) -> int:
        """Unpack into `buffer`, or refuse once more than `most` bytes are unpacked."""
        data = self.source.read(len(buffer))
        self.count += len(data)
        if self.count > self.most:
            raise ValueError(_too_unpacked(self.most))
        buffer[: len(data)] = data
        return len(data)


def _unpacking(raw: Any, size: int, held: bool) -> Any:
    """The bytes that a gzip file of `size` bytes, read from `raw`, unpacks to: with `held`, at most
    `_UNPACKED_TIMES` times its size and `_MOST_UNPACKED`, as 20 MB of blanks fit in 19.5 KB."""
    unpacked = gzip.GzipFile(fileobj=raw, mode="rb")
    if not held:
        return unpacked
    return io.BufferedReader(_Unpacked(unpacked, min(_UNPACKED_TIMES * size, _MOST_UNPACKED)))


class _TooDeep:
    """What the stream keeps of a statement that nests deeper than a statement may: nothing. The
    driver refuses it in the words with which `core._ask_shallow` refuses it in `check`."""


class _Deeper(Exception):
    """A list or an object at `level` of the file, inside a statement, deeper than one may nest."""

    def __init__(self, level: int) -> None:
        """At this level."""
        super().__init__(level)
        self.level = level


@dataclass
class _StreamSteps(_Spooled):
    """A statement's motion steps, stored one JSON object per line outside memory, with the bytes
    that the list of them has in the statement (`size`, as `work._part_bytes` counts each)."""

    source: Any
    start: int
    count: int
    size: int

    def __iter__(self) -> Iterable[Json]:
        self.source.seek(self.start)
        for _ in range(self.count):
            line = self.source.readline()
            if not line:
                raise Refused("a streamed step is missing")
            yield json.loads(line)

    def __bool__(self) -> bool:
        return self.count > 0

    def __len__(self) -> int:
        return self.count


class _JsonStream:
    """Read JSON recursively, spooling each statement's motion-step array."""

    def __init__(self, source: Any, spool: Any) -> None:
        self.source = source
        self.spool = spool
        self.buffer = ""
        self.position = 0

    def _fill(self) -> bool:
        if self.position:
            self.buffer = self.buffer[self.position :]
            self.position = 0
        chunk = self.source.read(65536)
        _spend(_READ_WORK * len(chunk))
        self.buffer += chunk
        return bool(chunk)

    def _peek(self) -> str:
        while self.position >= len(self.buffer):
            if not self._fill():
                return ""
        return self.buffer[self.position]

    def _take(self) -> str:
        char = self._peek()
        if char:
            self.position += 1
        return char

    def _space(self) -> None:
        """Read on past blanks, a run of them at a time."""
        while True:
            found = _BLANKS.match(self.buffer, self.position)
            assert found is not None
            self.position = found.end()
            if self.position < len(self.buffer) or not self._fill():
                return

    def _value(
        self,
        *,
        statement: bool = False,
        statement_list: bool = False,
        steps: bool = False,
        level: int = 1,
        inside: bool = False,
    ) -> Json:
        """One value, at `level` of the file, the file itself being the first. `inside` says
        whether it is part of a statement, for the words of a refusal."""
        self._space()
        char = self._peek()
        if char in ("{", "[") and level > _DEEPEST_FILE:
            if inside:
                raise _Deeper(level)
            raise ValueError(_FILE_TOO_DEEP)
        if char == "{":
            self._take()
            found: dict[str, Json] = {}
            self._space()
            if self._peek() == "}":
                self._take()
                return found
            while True:
                self._space()
                key = self._scalar()
                if type(key) is not str:
                    raise ValueError("object key is not text")
                if key in found:
                    raise ValueError(f"object key repeated: {key!r}")
                self._space()
                if self._take() != ":":
                    raise ValueError("expected ':'")
                value = self._value(
                    statement=key == "statements" and not statement,
                    statement_list=key == "statements" and not statement,
                    steps=statement and key == "steps",
                    level=level + 1,
                    inside=inside or statement,
                )
                found[key] = value
                self._space()
                separator = self._take()
                if separator == "}":
                    return found
                if separator != ",":
                    raise ValueError("expected ',' or '}'")
        if char == "[":
            self._take()
            self._space()
            if steps:
                start = self.spool.tell()
                count = 0
                size = 1
                if self._peek() != "]":
                    while True:
                        item = self._value(statement=statement_list, level=level + 1, inside=inside)
                        self.spool.write(json.dumps(item, separators=(",", ":")) + "\n")
                        count += 1
                        size += _part_bytes(item) + 1
                        self._space()
                        separator = self._take()
                        if separator == "]":
                            break
                        if separator != ",":
                            raise ValueError("expected ',' or ']'")
                else:
                    self._take()
                return _StreamSteps(self.spool, start, count, max(size, 2))
            found_list: list[Json] = []
            if self._peek() == "]":
                self._take()
                return found_list
            while True:
                if statement_list:
                    try:
                        found_list.append(
                            self._value(statement=True, level=level + 1, inside=inside)
                        )
                    except _Deeper as deeper:
                        # The rest of it is read past, and the driver refuses it.
                        self._skip(deeper.level - (level + 1))
                        found_list.append(_TooDeep())
                else:
                    found_list.append(self._value(level=level + 1, inside=inside))
                self._space()
                separator = self._take()
                if separator == "]":
                    return found_list
                if separator != ",":
                    raise ValueError("expected ',' or ']'")
        return self._scalar()

    def _skip(self, open_: int) -> None:
        """Read on past the ends of `open_` lists and objects that are open, keeping nothing."""
        while open_:
            char = self._take()
            if not char:
                raise ValueError("unterminated JSON")
            if char == '"':
                while (char := self._take()) != '"':
                    if not char:
                        raise ValueError("unterminated JSON string")
                    if char == "\\":
                        self._take()
            elif char in "[{":
                open_ += 1
            elif char in "]}":
                open_ -= 1

    def _scalar(self) -> Json:
        self._space()
        char = self._peek()
        if char == '"':
            return self._string()
        if char and char in "tfn":
            literals = {"t": "true", "f": "false", "n": "null"}
            literal = literals[char]
            for expected in literal:
                if self._take() != expected:
                    raise ValueError("invalid JSON literal")
            self._delimiter()
            return {"true": True, "false": False, "null": None}[literal]
        if char != "-" and not char.isdigit():
            raise ValueError("expected a JSON value")
        token = []
        while (char := self._peek()) and char in "-+0123456789.eE":
            token.append(self._take())
        text = "".join(token)
        if _JSON_NUMBER.fullmatch(text) is None:
            raise ValueError("invalid JSON number")
        self._delimiter()
        return json.loads(text)

    def _string(self) -> str:
        """Read one quoted JSON string without buffering the rest of the document."""
        raw = [self._take()]
        while True:
            char = self._take()
            if not char:
                raise ValueError("unterminated JSON string")
            raw.append(char)
            if char == '"':
                value = json.loads("".join(raw))
                assert type(value) is str
                return value
            if ord(char) < 0x20:
                raise ValueError("a JSON string has an unescaped control character")
            if char == "\\":
                escaped = self._take()
                if escaped not in '"\\/bfnrtu':
                    raise ValueError("invalid JSON string escape")
                raw.append(escaped)
                if escaped == "u":
                    for _ in range(4):
                        digit = self._take()
                        if not digit or digit not in "0123456789abcdefABCDEF":
                            raise ValueError("invalid JSON unicode escape")
                        raw.append(digit)

    def _delimiter(self) -> None:
        """Require a token boundary before accepting a primitive value."""
        char = self._peek()
        if char and char not in " \t\r\n,]}":
            raise ValueError("invalid character after a JSON value")

    def read(self) -> Json:
        value = self._value()
        self._space()
        if self._peek():
            raise ValueError("extra data after JSON value")
        return value


@bounded
def read(path: str | Path) -> Json:
    """Read a proof file, whether it is plain JSON or gzip-compressed JSON.

    Gzip keeps the proof's JSON representation unchanged. The magic bytes distinguish it from
    plain JSON proof files. The decoded JSON is loaded in memory in both cases, and so a gzip file
    may unpack to at most 1,000 times its size and 256 MiB (`_unpacking`).
    """
    with Path(path).open("rb") as source:
        compressed = source.read(2) == b"\x1f\x8b"
        if compressed:
            size = source.seek(0, io.SEEK_END)
            source.seek(0)
            with io.TextIOWrapper(_unpacking(source, size, True), encoding="utf-8") as text:
                return json.load(text)
    with Path(path).open("rt", encoding="utf-8") as source:
        return json.load(source)

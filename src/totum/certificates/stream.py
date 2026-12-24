"""Reading a proof file: plain or gzip JSON, in a stream that spools motion steps to disk.

A long path need not fit in memory: `_JsonStream` reads the JSON text once, and keeps the steps of
a motion in a spool until a rule asks for them. `read` loads a whole file. Each part of what is
read is checked where a rule reads it, not here, but how deep it nests: the stream reads a level
by a call, so it reads no file deeper than a statement may nest (ADR 127).

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

import gzip
import json
from collections.abc import Iterable
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from .core import _DEEPEST, _TOO_DEEP, Json, Refused
from .names import _JSON_NUMBER

_DEEPEST_FILE = _DEEPEST + 2
"""The most levels of lists and objects in a file: a statement is the third, in the list
`statements` of the file, and nests at most `_DEEPEST` levels itself."""


_FILE_TOO_DEEP = f"a proof file nests at most {_DEEPEST_FILE} levels deep"


@dataclass
class _StreamSteps:
    """A statement's motion steps, stored one JSON object per line outside memory."""

    source: Any
    start: int
    count: int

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
        while self._peek() and self._peek() in " \t\r\n":
            self.position += 1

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
            raise ValueError(_TOO_DEEP if inside else _FILE_TOO_DEEP)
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
                if self._peek() != "]":
                    while True:
                        item = self._value(statement=statement_list, level=level + 1, inside=inside)
                        self.spool.write(json.dumps(item, separators=(",", ":")) + "\n")
                        count += 1
                        self._space()
                        separator = self._take()
                        if separator == "]":
                            break
                        if separator != ",":
                            raise ValueError("expected ',' or ']'")
                else:
                    self._take()
                return _StreamSteps(self.spool, start, count)
            found_list: list[Json] = []
            if self._peek() == "]":
                self._take()
                return found_list
            while True:
                found_list.append(
                    self._value(statement=statement_list, level=level + 1, inside=inside)
                )
                self._space()
                separator = self._take()
                if separator == "]":
                    return found_list
                if separator != ",":
                    raise ValueError("expected ',' or ']'")
        return self._scalar()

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


def read(path: str | Path) -> Json:
    """Read a proof file, whether it is plain JSON or gzip-compressed JSON.

    Gzip keeps the proof's JSON representation unchanged. The magic bytes distinguish it from
    plain JSON proof files. The decoded JSON is loaded in memory in both cases.
    """
    with Path(path).open("rb") as source:
        compressed = source.read(2) == b"\x1f\x8b"
    if compressed:
        with gzip.open(path, "rt", encoding="utf-8") as source:
            return json.load(source)
    with Path(path).open("rt", encoding="utf-8") as source:
        return json.load(source)

"""What every other part of the checker shares: the types of a formula, the format, and the error.

A polynomial is a dict from monomials to exact `Fraction`s, in atoms that are numbered. `Refused` is
raised for a proof that does not show what it says, or that cannot be read, and `_ask` raises it.
Interval is a closed range of exact fractions. `_read_number` reads a number of the file, and
`_ask_shallow` asks how deep a statement nests, both within caps at read time (ADR 127). Nothing
here checks a proof.

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

import re
from collections.abc import Iterable
from fractions import Fraction
from typing import Any

Monomial = tuple[tuple[int, int], ...]


Polynomial = dict[Monomial, Fraction]


Claim = tuple[str, Polynomial]


Json = Any
"""What `json` gives. Each part is checked where it is read, and whatever else fails is refused."""


FORMAT = 2


_KINDS = (">", ">=", "==", "!=")


_UNIVERSAL_NUMBERS = ("numbers", "cases", "partials")


_NUMBERS = (*_UNIVERSAL_NUMBERS, "there_is", "there_is_by", "refutes", "whether")


_FIELDS_IN_MOTION = ("lasts", "happens", "hits", "eventually", "joined", "tells", "goes")
"""The rules about a motion that take a field in their rates and claims (ADR 112), and what holds
of a field at every point (ADR 113); "goes" since ADR 122.

Each argues for every motion of its rates, and a field in them is one function at every point, so
the argument holds for every field of its declaration. Every other rule refuses a field until it
has an argument of its own."""


_OPPOSITE = {">": ">=", ">=": ">"}


_MOTIONS = ("lasts", "happens", "hits", "settles", "settles_at", "joined", "reaches", "eventually")


_SAME_FOR_ALL = (
    "numbers",
    "cases",
    "lasts",
    "happens",
    "hits",
    "eventually",
    "settles",
    "joined",
    "tells",
    "goes",
)
"""The rules of what "same_for_all" may say there are numbers for: see `_check_same_for_all`."""


class Refused(Exception):
    """A proof that does not show what it says, or that cannot be read."""


def _ask(true: bool, why: str) -> None:
    if not true:
        raise Refused(why)


def _only(data: Json, fields: Iterable[str], why: str) -> None:
    """Refuse a field that nothing reads: a reader would take it to have been checked."""
    _ask(not isinstance(data, dict) or set(data) <= set(fields), why)


_MOST_POWER = 64


Interval = tuple[Fraction, Fraction]


_MOST_DIGITS = 4300
"""The most digits in each part of a number of the file: a whole number, or the top and the bottom
of a fraction. It is Python's own default, which a program may raise or lift, so the reader asks it
of itself, whatever the interpreter allows. The largest number of the library has 96 (ADR 127)."""


_TOO_MANY_DIGITS = 10**_MOST_DIGITS
"""The least whole number with more than `_MOST_DIGITS` digits."""


_WHAT_A_NUMBER_IS = (
    f"a number is a whole number or a fraction a/b, with at most {_MOST_DIGITS:,} digits in each"
)


_NUMBER_TEXT = re.compile(r"-?([0-9]+)(?:/([0-9]+))?")


def _read_number(data: Json, why: str = _WHAT_A_NUMBER_IS, *, integers: bool = False) -> Fraction:
    """A number of the file, exactly: text `-?[0-9]+(/[0-9]+)?`, and with `integers` a JSON whole
    number too, each part with at most 4,300 digits.

    Every reader of a number in the file reads it here. `Fraction` itself reads more: an exponent,
    so that `"1e5000000"` is ten to the power five million, which takes seconds to make; a point;
    `_` between digits; spaces; and digits of other scripts. The prover writes none of them, so
    each is refused, with `why`, as is a fraction over 0. A part with more digits is refused with
    words of its own, before it is made into a number.
    """
    if integers and type(data) is int:
        _ask(-_TOO_MANY_DIGITS < data < _TOO_MANY_DIGITS, _WHAT_A_NUMBER_IS)
        return Fraction(data)
    found = _NUMBER_TEXT.fullmatch(data) if isinstance(data, str) else None
    _ask(found is not None, why)
    assert found is not None
    top, bottom = found.groups()
    _ask(len(top) <= _MOST_DIGITS and len(bottom or "") <= _MOST_DIGITS, _WHAT_A_NUMBER_IS)
    whole = int(top)
    over = 1 if bottom is None else int(bottom)
    _ask(over != 0, why)
    return Fraction(-whole if data.startswith("-") else whole, over)


_DEEPEST = 200
"""The most levels of lists and objects in one statement of the file, the statement itself being
the first. The deepest of the library has 18 (ADR 127)."""


_TOO_DEEP = f"a statement nests at most {_DEEPEST} levels deep"


def _ask_shallow(data: Json) -> None:
    """Refuse a statement whose lists and objects nest more than `_DEEPEST` levels.

    A text or a number adds no level. The walk goes down one level at a time, with a list of its
    own for each, and makes no call for a level, so that a statement nested deeper than Python
    nests calls is refused, and no walk that later follows its nesting by calls, as the steps of a
    proof inside a step do, goes deep.
    """
    level = [data] if isinstance(data, dict | list) else []
    depth = 0
    while level:
        depth += 1
        _ask(depth <= _DEEPEST, _TOO_DEEP)
        level = [
            value
            for item in level
            for value in (item.values() if isinstance(item, dict) else item)
            if isinstance(value, (dict, list))
        ]

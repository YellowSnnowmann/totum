"""What every other part of the checker shares: the types of a formula, the format, and the error.

A polynomial is a dict from monomials to exact `Fraction`s, in atoms that are numbered. `Refused` is
raised for a proof that does not show what it says, or that cannot be read, and `_ask` raises it.
Interval is a closed range of exact fractions. Nothing here checks anything.

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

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

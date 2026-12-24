"""Ask of a motion that defines numbers what the second checker asks, as `follow` makes it.

`_ask_definition` writes the definition as a file would, reads it as the second checker does, and
runs the checker's own `_check_definition` on it. So `follow` refuses what the checker refuses of a
definition by itself, in the checker's words, and there is no second copy of that rule that could
come to differ from it (ADR 134).
"""

from typing import Any

from totum.certificates.core import Refused
from totum.certificates.follows import _NO_DERIVATIVE, _check_definition
from totum.certificates.work import _budget_for, _opened
from totum.errors import ChemError
from totum.prover.witness.table import _definition_of, _Table

_WRITE_IT_IN = (
    "; write it into the motion's rates, as (1 + x**2) / sqrt(1 + x**2) for sqrt(1 + x**2)"
)
"""What to do about it, which the prover adds to the second checker's words."""


def _ask_definition(definition: Any) -> None:
    """Refuse a definition that the second checker refuses, with its words.

    The work is held to what the bytes of the definition allow, as a file of it alone would be
    (ADR 129). A statement that names one of its numbers has more bytes, and so may do a little
    more, but `follow` does not know that statement: a definition that runs out here is refused
    with the budget's words, as such a file would be.
    """
    table = _Table()
    record = table.follows()[table.definition(definition)]
    try:
        with _opened(_budget_for({"atoms": table.data(), "follows": [record]})):
            written = _definition_of(record, len(table.atoms))
            _check_definition(tuple(table.atoms), written, set(), set(), {})
    except Refused as refused:
        more = _WRITE_IT_IN if str(refused) == _NO_DERIVATIVE else ""
        raise ChemError(f"{refused}{more}") from None

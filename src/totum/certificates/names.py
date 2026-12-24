"""Which names the checker accepts for theorems and unknowns, and the text it refuses.

A name is printed, also in what is wrong, so it is held to one plain Python name in one alphabet,
with nothing that hides in text (zero-width and blank-looking characters), and to at most 1,000
characters (`_ask_short`). `_quoted` writes a name back safely.

Trusts: the standard library, and the other modules of this folder. Nothing of the prover.
"""

import re
import unicodedata

from .core import _ask

_NAME = re.compile(r"(?=[^A-Za-z]*[A-Za-z])[A-Za-z0-9_'^|#]+(?: [A-Za-z0-9_'^|#]+)*")


_JSON_NUMBER = re.compile(r"-?(?:0|[1-9][0-9]*)(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?")


_LONGEST_NAME = 1000
"""The most characters in a name: of an atom, a field, a motion that defines numbers, a theorem, or
a law. A name is printed wherever its atom or its theorem is, so a long one makes long words and
long messages from a short file. The longest name of the library has 88 (ADR 127)."""


_TOO_LONG = f"a name has at most {_LONGEST_NAME:,} characters"


def _ask_short(name: object) -> None:
    """Refuse a name longer than `_LONGEST_NAME`, with words of its own. Anything else passes."""
    _ask(not isinstance(name, str) or len(name) <= _LONGEST_NAME, _TOO_LONG)


def _plain_name(name: object) -> bool:
    """Whether an unknown's name is a plain word that cannot pass for anything else when printed.

    It is a `str` of its own (not a subclass that prints another way), of ASCII letters, digits,
    and a few marks, with single spaces inside and at least one letter. So it has no line break, no
    sign or comparison that a reader could take for part of a claim, and no look-alike letters. A
    name longer than `_LONGEST_NAME` is refused here, with `_ask_short`'s words, before its letters
    are read.
    """
    _ask_short(name)
    return type(name) is str and _NAME.fullmatch(name) is not None


def _theorem_name(name: object) -> bool:
    """Whether a theorem's name is one name, as Python writes the name of a function.

    The name of a function may have letters of any alphabet, so this is not `_plain_name`. It is a
    `str` of its own that Python takes as a name, in the form that Python reads it in (NFKC), and
    it prints as it is. So it has no space, line break, or mark that is not seen, such as a joiner
    or one that turns the text right to left, and no sign or comparison. A letter of another
    alphabet that looks like a Latin one is still taken, as Python takes it. A name longer than
    `_LONGEST_NAME` is refused here, with `_ask_short`'s words.
    """
    _ask_short(name)
    return (
        type(name) is str
        and name.isidentifier()
        and name.isprintable()
        and unicodedata.normalize("NFKC", name) == name
    )


_BLANK_LOOKING = frozenset("\u034f\u115f\u1160\u17b4\u17b5\u2800\u3164\uffa0")
"""Printable characters that draw nothing: a mark joiner, fillers, and the blank braille cell."""


_BLANK_RANGES = ((0x180B, 0x180D), (0xFE00, 0xFE0F), (0xE0100, 0xE01EF))
"""The selectors that change a glyph, and are not seen when nothing precedes them."""


def _hides_in_text(text: str) -> bool:
    """Whether a character of this text draws nothing, though Python takes it as printable."""
    return any(
        letter in _BLANK_LOOKING or any(low <= ord(letter) <= high for low, high in _BLANK_RANGES)
        for letter in text
    )


def _mixes_alphabets(text: str) -> bool:
    """Whether one word has letters of two alphabets, such as a Latin word with a Cyrillic letter.

    A word ends at a space or a mark of ASCII, so a Greek letter, a hyphen, and a Latin name are
    three words, each of one alphabet. The alphabet of a letter is the first word of its Unicode
    name. This does not find a word that is entirely in another alphabet and looks like a Latin
    one: no table in the standard library says which letters look alike, and the text is only
    quoted and compared as it is.
    """
    alphabets: set[str] = set()
    for letter in text + " ":
        if letter.isascii() and not letter.isalnum():  # A space or a mark of ASCII ends a word.
            if len(alphabets) > 1:
                return True
            alphabets = set()
        elif unicodedata.category(letter).startswith("L"):
            alphabets.add(unicodedata.name(letter, "?").split()[0])
    return False


def _quoted(text: object, what: str) -> str:
    """Free text from the file, such as a name or a citation, as it goes into the words.

    It is written as Python writes a string, in quotes, so a name such as `a) or (b` cannot seem
    to be part of the sentence around it. Text with a line break, a control character, or a mark
    that is not seen, such as one that turns text right to left, is refused, as it could make the
    words seem to say something else. So is text of nothing but characters that draw nothing, or
    with one among its letters, text that NFKC writes another way, such as a full-width letter,
    and a word that mixes alphabets, as a Latin letter and a Cyrillic one that looks like it.
    """
    _ask(
        type(text) is str and bool(text.strip()) and text.isprintable(),
        f"give the {what} as printable text, with no line break or control character",
    )
    assert isinstance(text, str)
    _ask(not _hides_in_text(text), f"give the {what} with no blank or invisible character")
    _ask(
        unicodedata.normalize("NFKC", text) == text,
        f"give the {what} in the form NFKC, with no full-width or compatibility letters",
    )
    _ask(not _mixes_alphabets(text), f"give the {what} with one alphabet in each word")
    return repr(text)

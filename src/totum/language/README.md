# totum.language

The vocabulary of the language: the words that a `*.totum.py` program is written with. `totum`
(`src/totum/__init__.py`) imports each word from the module that defines it, and its `__all__` is
what every program is given. This package is also the index of that vocabulary: its `__init__.py`
names every word, including those defined in other packages, so `language.kept is totum.kept`.

A new word goes in a module here, in `totum/__init__.py`, in `prelude.pyi`, and in
`docs/specs/language.md`.

## Modules

| Module | Words |
| --- | --- |
| `chemistry.py` | `molecule`, `ion`, `formula`, `same_bonds`, `reaction`, `balanced`, `balance`, `mass`, `charge`, `count`, `amount`, `conserved`, `simulate`, `describe` |
| `values.py` | `exact`, `pulled_back` |
| `theorems.py` | `theorem`, `Theorem`, `sorry`, `stated`, `same_for_all`, `claimed_everywhere`, `let`, and the reading of a theorem's code for what it speaks of |
| `biology.py` | `show_gene_reaction` |
| `programs.py` | `main`, `Main` |
| `laws.py` | `law`, `Law`, `in_range` |
| `things.py` | `thing`, `Thing`, `sample` |

## Reading order

1. `chemistry.py`: the first words, built from atoms.
2. `theorems.py`, then `laws.py`: how a claim is stated and checked, and how a law has a range.
3. `things.py`, `programs.py`, `values.py`, `biology.py`: the rest.

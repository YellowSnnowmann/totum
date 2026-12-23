"""Writing down the proofs that the prover found, for `certificates/` to check.

The independent checker verifies a proof and replays the constructions that were recorded with it.
This package still supplies the statement and its connection to the program that ran. It is the
only place where the prover's formulas, which are one polynomial over a product of others, become
the polynomials in numbered atoms that the checker reads. Proofs found here are never trusted
because they were found: `certificates` checks each one again, with code of its own.

| Module | What it is |
| --- | --- |
| `table.py` | `_Table`: the atoms of one statement, and formulas written in them |
| `writer.py` | `_Writer` and `_Inside`: the steps of one proof, each fact before its use |
| `motions.py` | writers of statements about motions: `lasts`, `eventually`, `settles`, ... |
| `statements.py` | writers of statements about numbers: products, witnesses, cases, each n |
| `in_start.py` | `_ask_in_start`: the checker's check of derivatives in the start, as it is made |
| `paths.py` | writers of statements that follow a motion through boxes: orbits, enclosures |
| `book.py` | `Book`: the theorems of a program, and the writer for each kind of statement |

Each module imports the ones above it in this list. The writers take a `Book` only as a type.
"""

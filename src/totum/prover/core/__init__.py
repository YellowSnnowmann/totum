"""Claims about every case at once: unknown numbers, and proofs of what holds for all of them.

`unknown("x", "m")` is a length that nobody has chosen. The laws of the library take it like any
other quantity, and give back a formula. Comparing two formulas asks for a proof that covers every
case, and not for a test of some.

**What has to be trusted.** A proof of `N > 0` is a list of parts that add up to N, each a product
of things known to be above or at zero. A search finds the list, and `_adds_up` multiplies it out
and compares. So a fault in the search can lose a proof, but not make a false one. What is left to
trust is the arithmetic of formulas here and in `polynomials.py`, the rule for roots in `_shown`,
`Unknown.change`, `_replaced`, and the rules in `lasts`, `happens`, `settles`, `repeats`, and
`returns`.

**How it is split.** This package holds no code of its own. Each module imports only the ones
above it in this list, except where a function says that it imports one below it:

| Module | What it is |
| --- | --- |
| `state.py` | the names that were made, and what a thread takes for true |
| `arithmetic.py` | polynomials of names: products, powers, squares of roots, the circle |
| `unknowns.py` | `Unknown`, a formula in unknown numbers, how one is read, and `_let` (ADR 124) |
| `constructors.py` | `unknown`, `unknown_like`, `measured_unknown` |
| `waves.py` | sines, cosines, and the functions that are known by name |
| `cases.py` | single cases that meet what is given, to see that a claim can fail |
| `search.py` | the fact database and the search for proofs of `N > 0` |
| `substitution.py` | formulas put in for unknowns |
| `domains.py` | where a formula has a value |
| `claims.py` | `Claim`, the choices that its answers make, and their guard |
| `given.py` | `given`, examples, and the start of a motion |
| `fields.py` | `partial`, `first_order`, and fields with their jets |
| `placement.py` | theorems used in other places: `Usable`, `Placed` |
| `show.py` | `show`, `there_is`, `refutes`, `whether` |
| `repeats.py` | `repeats`, `for_each_n`: claims for each step and each n |

The words about motions are in `totum.prover.motions`, and the proofs are written down in
`totum.prover.witness`.
"""

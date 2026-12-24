# 127. Caps as a proof file is read

- **Status:** Accepted
- **Date:** 2026-12-24

## Context

The second checker (`src/totum/certificates/`) reads files that anyone may write by hand, and a
site runs it with limits on time and memory. A file that holds the checker past them gets a wrong
"not proved". Before this change, the checker did unbounded work on small files as it read them:

- `Fraction` reads more than whole numbers and fractions. `"1e5000000"` is ten to the power five
  million, which takes seconds to make, and `"0.5"`, `"1_000"` and `" 1"` were read too, though the
  prover writes none of them.
- A power is work: the change of `x^3000000` was 3,000,000 products, and `_vanishes` clears
  `(1 / (1 + x))^2000` by 2,000 products of a growing polynomial.
- An order of a field, a count of variables, the rows of a program and the size of a Hamiltonian
  were read as numbers that loops then ran through, with nothing to bound them.
- JSON nested deeper than Python nests calls ended in `RecursionError`, in the stream that reads a
  file and in the steps of a proof inside a step.
- A name is printed in every line that speaks of its atom, and a theorem's name before each problem
  of every statement it shows, so a name of 70,000 characters makes long words from a short file.

Measured with commit 4b658945 and with this change, each file alone in a process on CPython 3.14.2,
on a machine that was also running other work:

| File, written by hand | Size | Before | Now |
| --- | --- | --- | --- |
| a coefficient `"1e5000000"` | 412 B | 10.2 s | refused, 0.00 s |
| given `(1 / (1 + x))^2000 >= 0`, to show `1 >= 0` | 434 B | 12.7 s | refused, 0.00 s |
| `lasts` of `x^3000000 >= 0` | 502 B | 10.6 s | refused, 0.00 s |
| the witness of `x^(10^8) >= 0` at `x = 3` | 412 B | over 40 s | refused, 0.00 s |
| `sin(x)^40000 >= 0` given | 446 B | 27.4 s, taken | refused, 0.00 s |
| a construction `["^", 0, 10**9]` | 392 B | over 40 s | refused, 0.00 s |
| `linear_program`: 10^12 variables and no row | 294 B | over 40 s | refused, 0.00 s |
| `network_production`: 2,000 bounded reactions, a program with no row | 40 KB | 4.9 s, 460 MB | refused, 0.03 s |
| `finite_spectrum` of 100 rows | 43 KB | over 40 s | refused, 0.00 s |
| 4,097 atoms, each the sine of the one before | 110 KB | 3.9 s, taken | refused, 0.09 s |
| an unknown named with 70,000 characters | 70 KB | taken | refused, 0.00 s |
| a statement nested 2,002 levels, read by `check_file` | 4.4 KB | `RecursionError` | refused, 0.00 s |

## Decision

**Caps at read time.** Each is asked as the file is read, before any work that it would bound. Each
is at least 10 times the largest that the proofs of the library and the examples hold, but the
depth of atoms (below). The largest were measured on 283 proof files: those of the 58 examples and
the 18 layers of `src/lib`, written at two commits, and 131 of other programs, among them heavy
proofs of derivatives in the start.

| What is read | Cap | Largest written | Words of the refusal |
| --- | --- | --- | --- |
| A number | a whole number or a fraction a/b, as text `-?[0-9]+(/[0-9]+)?`, or a JSON whole number where one was read before | every number | a number is a whole number or a fraction a/b, with at most 4,300 digits in each |
| Digits in each part of a number | 4,300, asked by the reader itself, whatever Python allows | 96 | the same |
| A power of an atom in a formula, and `^` in a construction | 1,000 | 80; 9 in a construction | a power in a formula is at most 1,000 |
| The order of a field, and so each count of a jet | 32 | 3 | a field has order at most 32 |
| A chain of atoms, each made of the one before | 4,096 atoms | 5; a test prints 1,980 | atoms nest at most 4,096 deep |
| Lists and objects in one statement, the statement the first | 200 levels | 18 | a statement nests at most 200 levels deep |
| A name: of an unknown, a whole number, a box root, a field, a motion that defines numbers, a theorem, a law | 1,000 characters | 88 | a name has at most 1,000 characters |
| The rows of a Hamiltonian (`finite_spectrum`) | 32 | 3 | a Hamiltonian has at most 32 rows |

A name's formula (`let`, [ADR 124](0124-names-in-the-printed-words.md)) has its own reader and keeps
its own caps, with none on its powers: a power there is never multiplied out. Free text in quotes,
such as a citation, a coding sequence or a species, has no cap of length: the coding sequence of an
example has 1,047 letters.

**One reader of every number.** `core._read_number` reads every number of the files that this
change reads: the coefficients of a polynomial, the bounds of an unknown, witnesses, the numbers of
a construction, ends and times, and the numbers of the rows, programs and matrices of the rules that
write their own words. It takes the forms that the format of a proof file gave, a whole number or a
fraction a/b, so a witness is still text, and a coefficient may still be a JSON whole number. The
format never gave a decimal or an exponent, and the prover writes neither, but the coefficients of a
polynomial were read by `Fraction`, which took `"1.02"` and `"1e-3"`: the format is now enforced
there too, and such a file is refused. The refusal of a form keeps the words that each reader had,
so a file refused before is refused with the same words, now at once.

**Sizes asked before anything is built.** A rule whose data is a table is held to the rows that
the file writes:

- A `linear_program` gives its number of variables, which is the width of each row of its
  constraints. A Farkas ray with no row to weigh contradicts no bound, so it is refused at once
  with the words it would get after summing an empty column for each variable.
- A `network_production` has one row of its program for each balance of a species, each bound of a
  reaction and each exchange, and each such row has a number for every reaction and exchange. The
  count of the program's rows is asked before any row is rebuilt, with the words that the
  comparison of the rows gives. So the rows rebuilt are as many as the file writes.
- A Hamiltonian is asked its size before its matrices are read. The check works out a determinant
  for each row, of the matrix doubled for a complex one, so its work grows as the fourth power of
  the rows: 32 complex rows took 17 s here, and 32 real ones 0.7 s. The bound on the time is not
  this change's but the budget's that is to come; this cap keeps the size near what is written:
  the library's Hamiltonians have at most 3 rows, and those of the tests 2 complex ones.

**A power of one term at once.** `polynomials._power` raises a polynomial of one term by raising its
monomial and its number, which is what as many products gave, key and number alike (a test compares
the two on 2,000 random terms). A power of more terms is still made one product at a time, so its
terms come in the same order.

**How deep a statement nests is asked with no call for a level.** `core._ask_shallow` walks a
statement with a list of its own, first, when `_read_statement` reads it, so `check` refuses a
statement nested 100,000 levels without a `RecursionError`. The stream of `check_file` reads a level
by a call, so it reads no file deeper than the cap: a statement is the third level of the file, so
the stream stops at 202 levels, with the words of a statement inside one and with "a proof file
nests at most 202 levels deep" elsewhere.

**The walks that follow the nesting are still calls.** Measured with a hook that counts Python
frames, on statements that each walk goes all the way down:

| Walk | Frames for each level of the statement | At the cap |
| --- | --- | --- |
| The steps of a proof inside a step (`Run.go`, `_increases`, `_between`) | 1.5 | 300, for 96 increases one inside another (199 levels) |
| A method's questions (`_Method.go`), a question asked inside another 184 times | 1.0 | 204 by `check`, 211 by `check_file` |
| The stream of `check_file` | 1.0 | 209 |

So a statement at the cap takes about 300 frames of Python's 1,000. A test checks both statements at
the cap, by `check` and by `check_file`, from a caller 400 frames deep, as the prover's own check of
a statement runs on top of its own stack. Pyodide was not measured: none is installed here, and
nothing was downloaded. There the JavaScript stack may end before Python's limit does, and
`npm run check:pyodide`, which checks programs on Pyodide, is the place to measure it.

**The prover refuses first, in the checker's words.** It never writes a file that these caps
refuse:

- `unknown`, `field`, `integer`, a family's name, `follow`, `@theorem` and `@law` refuse a name of
  more than 1,000 characters, and `field` an order above 32. So does the table of atoms that a
  statement is written in, once the names that it makes unique are final.
- Every formula that a proof writes is asked its powers and the digits of its numbers, and a bound
  of an unknown and a witness their digits. A construction does not write a power above 1,000 as a
  step: the claim is then written as its polynomial, as for any formula with no construction. A
  name's formula is asked them too, though the checker reads it with no cap on its powers: so the
  prover alone refuses a name of a formula with a power above 1,000 that no other formula of the
  statement holds.
- Atoms nested deeper than 4,096 are refused as the statement's atoms are written.
- `ground_energy_polynomial` refuses a Hamiltonian of more than 32 rows before it works out its
  polynomial.

How deep a statement nests is not asked by the prover: it is known only of the whole statement,
which `Book.number` writes, and the second check of `--proofs` refuses it with the checker's words.
The deepest statement that the prover writes for the library and the examples has 18 levels.

## What changes for files

No proof that the prover writes changes. The proof files of the 58 examples and of the 18 layers of
`src/lib`, written at two commits, each print the same bytes by `python -I -S certificates` of
4b658945 and of this change, and each is taken by both. 52 programs that others wrote as goals,
proved with 4b658945 and with this change, write the same files and print the same words. Files
written by hand change where they pass a cap: a name of more than 1,000 characters, a chain of
more than 4,096 atoms, `sin(x)^40000`, and a coefficient written as a decimal or with an exponent
were taken before and are refused now. A test took a theorem's name of 5,000 characters to show
that a name of any length is taken; it takes one of 1,000 now, and another is refused at 1,001. A
test forged the start of a motion in tubes with `"1.02"`, to reach the check of its tubes; it writes
`"51/50"` now.

## Decided against

- **A cap on every text.** Free text is printed in quotes and is as long as the file, and an honest
  coding sequence has 1,047 letters. Only names are printed again and again.
- **Refusing a number by a scan of the file's text.** A point, an `e` or a space is also in a
  file name, a note and a name with spaces. The reader of each number knows that it reads a number.
- **A stream that reads any depth without calls.** The cap is needed anyway, for the steps and the
  methods that follow the nesting, and with it the stream's calls are bounded.
- **Caps nearer the largest written.** A cap is a guard that makes each later bound simple, and
  refuses no honest proof. The bound on the work itself is a budget for each statement, which is to
  come.

## What is not done

- **The work under the caps.** Given `(1 / (1 + x))^1000 >= 0`, under the cap, still takes 3 s, as
  before, and products of large numbers in a construction, such as a number squared again and
  again, are not bounded by any cap here. A budget for each statement is what is to bound them.
- **Readers in other files** are not changed yet: the numbers of `steps` (the parts of a sum,
  `steps._added`) and of a name's formula (`lets._fraction`) are read by their own readers, which
  `Fraction` still ends. Each is to read through `core._read_number`, as the numbers of boxes,
  enclosures, tubes and the exponential certificates (`intervals._fraction`) now do.
- **How deep a law nests** is asked by the stream of `check_file`, but not by `check(data)`, whose
  laws `laws.py` reads.
- **The work of a certificate under its size.** A Markov chain of 300 states, 452 KB, takes 6.4 s,
  as the states that reach a target are found by a pass over all rows for each state found. A
  Hamiltonian of 32 complex rows takes 17 s. Each is for the budget to bound.
- **A chain of atoms at the cap** is read, but walks over atoms such as the change of a formula are
  still calls, as before: past some hundred levels they still end in `RecursionError`, which the
  driver refuses. The cap of 4,096 is a safety net for when those walks keep lists of their own.

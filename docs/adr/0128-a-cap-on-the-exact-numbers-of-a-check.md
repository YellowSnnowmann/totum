# 128. A cap on the exact numbers of a check

- **Status:** Accepted
- **Date:** 2026-12-24

## Context

The second checker works many of its bounds out exactly, with fractions: a claim at a witness, a point witness,
boxes of a motion, what is left at a singular point, a Krawczyk image, the Hopf and stability checks, and tubes.
An exact bound only grows as it is worked out, and two ways in which it grows had no bound at all.

- **A power is made in full.** At a witness a power has no cap of its own, as `x^100 >= 0` is fine to say. So a
  file of 412 bytes, given `x^100000000 >= 0` at x = 3, held the checker for over a minute before it came to the
  proof: 3 to that power has 158 million bits. A cap on the powers that a file may write does not help: a power of
  1,000 at a witness of 4,300 digits took 8.6 s, and ten of them, in a file of 44 KB, 85 s.
- **Each step may double the size.** One over 1 plus a square has twice the digits of the number before it. Twenty
  such atoms in a row at x = 3, in a file of 1.1 KB, took 22 s, and twenty-four over five minutes.

A third case is not about numbers but was found with them. `reaches` asks where each unknown starts by going
through the atoms again and again until each is settled, and asked each unknown of every claim of the start each
time. A start of 400 unknowns, each written in the next, took 24 s.

## Decision

**No number that exact arithmetic of a check makes, to work with again, may have more than 131,072 bits in its top
or its bottom.** The check is refused, with the name of the theorem, in these words:

```text
an exact bound would need more than 131,072 bits; write smaller numbers, lower powers, or formulas that nest less deep
```

- **Each interval operation asks it of the ends it makes:** a sum, a product, a number times an interval, a power,
  and each term and partial sum of a formula over a box (`intervals.py`). So everything worked out with intervals
  is held to it: a claim and each atom it reaches at a witness, a box of `encloses`, the rates over a box of a
  singular point, a Krawczyk image, and what the stability and Hopf checks work out at their points.
- **A power is asked before it is made**, as [ADR 98](0098-refuse-oversized-exact-results.md) asks: a part of k
  bits is at least 2^(k - 1), so its power p has at least p (k - 1) + 1 bits. A power that this puts over the cap
  is refused before any of it is made. One that passes is made and asked again: it passes the cap by less than
  twice. A power of 0, 1 or -1 is taken at any size.
- **The checks that work with exact numbers outside intervals ask it too,** of what they keep: each power, product
  and sum of a point witness (`there_is`, `refutes`); the end of an emergence, how far a path may reach, and the
  sum that shows the map shrinks; the sum of the times of the steps in boxes and in tubes, whose bottom grows
  with each step that has a bottom of its own; the sums of a Krawczyk image; the numbers of the Hopf check and the
  matrix of the stability check; the powers of a matrix for Routh-Hurwitz; and each whole number of a product of
  tubes, and of its width, and the powers in the tube of e and of a log.
- **What is not asked:** a number made only to be compared once, which is at most a few times the size of what
  made it, and the series of e, logs, roots and waves, which round each term to their grid.
- **Pi is worked out once.** Its interval took 0.2 ms, and a witness with many angles paid it for each pi and for
  each wave of a large angle.
- **`reaches` finds the claims in which each unknown stands alone once,** in the order of the start, and asks each
  unknown only of those, as no other could say where it starts. It goes through the atoms as before, in the same
  order, so it settles the same atoms and refuses with the same words first.

## Why this number

- **The library is far below it.** No number that the proofs of the library and the examples make, at any of these
  places, has more than 3,564 bits in its top or its bottom, 36 times below the cap (measured below).
- **A number of the file is far below it.** Python reads at most 4,300 digits in a whole number by default, about
  14,300 bits, so no number that a file may write is refused for its size alone.
- **The cap bounds the cost of one operation,** whatever the machine: on the machine of the tables below, a
  product of two fractions with parts of 131,072 bits takes 54 ms, and a sum 41 ms, and with parts of 7,168 bits,
  twice the largest of the library, 0.4 ms and 0.2 ms. It does not bound how many operations a check makes: that
  is for a budget of work for each statement.
- **It is reached soon when a number grows:** as the size doubles at each step, the square at the seventeenth of
  twenty atoms of one over would have 242,032 bits, and is refused before it is made, after 0.16 s.

## Measured

CPU seconds of the checker alone, in a process of its own, on CPython 3.14.2, before this change and after. Each
file was written by hand.

| File | Size | Before | After |
| --- | --- | --- | --- |
| given `x^4000000 >= 0` at x = 3 | 406 B | 2.4 s, then refused for its proof | 0.00 s, refused |
| given `x^100000000 >= 0` at x = 3 | 412 B | over 60 s | 0.00 s, refused |
| given `x^1000 >= 0` at a witness of 4,300 digits | 4.7 KB | 8.6 s, taken | 0.00 s, refused |
| the same for ten unknowns | 44 KB | 85 s, taken | 0.00 s, refused |
| given c > 0 at x = 3, c one over 1 plus a square, 20 times | 1.1 KB | 22 s, then refused for its proof | 0.16 s, refused |
| the same, 24 times | 1.3 KB | over 300 s | 0.18 s, refused |
| a start of 400 unknowns, each written in the next | 58 KB | 24 s, taken | 0.67 s, taken |

The largest top or bottom of a number that the proofs of the library and the examples make, and 69 more proof
files of motions under gravity and of derivatives in the start, at each place that asks the cap (145 files, the
cosmos layer of the library alone checked for 21 to 26 minutes and printed 562 MB, the same before and after):

| Where | Largest | In |
| --- | --- | --- |
| a claim at a witness, and the power that ADR 98's estimate asks | 3,564 bits | the cosmos layer |
| a step in boxes (`encloses`) | 245 bits | the example of a small population that keeps falling |
| the return of a motion that goes round (`periodic_orbit`) | 163 bits | the chemistry layer |
| a product of tubes (`reaches`) | 76 bits | the example of following an orbit |
| the Hopf check | 4 bits | the chemistry layer |

No point witness, `emerges` or Krawczyk image is in these files. Their tests pass as before.

## Outcomes

- **No proof of the library or of an example changes,** nor any of the 69 others above: each prints the same bytes
  before and after this change.
- **A file whose check needs a larger number is refused, where it was taken,** as the 44 KB file above was. So is
  one that the prover writes: given `x**1000 > 0` with the case `x == 3**200`, whose power has 317,000 bits.
- **A refusal does not depend on the machine.** It comes from the bits of a number, never from time, so CPython and
  Pyodide, and the prover's check and a later one, refuse the same files.

## The prover

The prover finds the numbers of most proofs that are followed in boxes or tubes, at a singular point, at a Hopf
point, or in a box of roots, and then has the checker check what it found before it keeps it: `reaches`,
`periodic_orbit`, `encloses` and `emerges` check the statement as written, and `hopf_at`, `root_in` and the
stability words call the checker's own functions. So it refuses what the cap refuses, in the checker's words,
and writes nothing.

A witness is different. The prover finds a witness with its own exact quantities, which allow 2,000,000 bits
(ADR 98), and the checker works it out at the witness only when the file is checked. So the prover could write a
witness whose check passes the cap, as the case `x == 3**200` above. Since
[ADR 129](0129-bounded-work-for-every-check.md) it checks each statement as it writes it, and refuses such a
witness first, in the checker's words.

## Decided against

- **Rounding an exact bound outward when it grows,** to a grid, instead of refusing it. It keeps digits down,
  not size: 3 to the power 100,000,000 has no short bound as a fraction. And it would change what a check decides.
- **A cap on the power at a witness,** as a box has (64). It would refuse `x^100` at 3, which is small, and take
  `x^64` at a number of 4,300 digits, which is not: the size is what costs, and not the power.
- **A lower cap.** A whole number of a file may have 14,300 bits, and a few products of them more. The cap has to
  stand well above what a file may write, or it would refuse what is read.
- **Asking each number of every operation,** also those compared once: it would add a check to every comparison
  for no bound that the cap does not already give.

## What is not done

- **The number of operations is not bounded.** A check may still make many operations on numbers below the cap,
  each up to about 50 ms. A budget of work for each statement is to come.
- **The determinants and products of matrices** of the stability and Routh-Hurwitz checks ask nothing inside.
  Their entries are asked as they are made here, and a matrix has at most 6 rows, so what they make inside is
  bounded by the entries, though a determinant of fractions may pass the cap before its end.
- **A witness that the prover writes is not asked as it is written** (above).
- **Exact numbers of polynomials** (the coefficients of formulas) are not asked: they are for the budget of work.
- **A start of many links in `reaches`** is still gone through once for each link: 400 links take 0.67 s, and a
  start of thousands would take seconds.

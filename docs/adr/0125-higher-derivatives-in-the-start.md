# 125. Derivatives of any order in the start

- **Status:** Accepted
- **Date:** 2026-12-23

## Context

[ADR 116](0116-derivatives-in-the-start.md) gave `tangent`: the first derivative of a motion's state
at a time in its start, along one direction. Many questions need more. How curved is a pendulum's
angle at time 5 as a function of its starting angle? Is a projectile's height at a time concave in
its launch angle? How does the angle at time 5 change with the pendulum's length? A Taylor bound on
a map needs its derivatives up to some order. ADR 116 allowed a tangent of a tangent, but its words
said only that the outer pairs were first derivatives of the bigger state, and a parameter had to be
made an unknown with the rate 0.

The words were also large. They printed the rate of every derivative: for the twelve unknowns of
three masses in the plane, the first derivatives printed about 50 KB more than the motion alone.
The site takes a goal of at most 24 KiB.

## Decision

**A word, the same `tangent`, with more orders, more moves, and moved numbers.**

```python
moved = tangent(rates, along=[(x, dx), (v, dv)], direction=[1, 0])  # ADR 116
curve = tangent(rates, along=[(q, u1, u2), (w, z1, z2)], direction=[1, 0])  # orders 1 and 2
long = tangent(rates, along=[(q, a), (w, b)], moving=L)  # in a number
inner = tangent(rates, along=[(q, a), (w, b)], direction=[1, 0])
mixed = tangent(inner, along=[(q, c), (w, e), (a, f), (b, g)], direction=[0, 1, 0, 0])
```

- A tuple `(x, w1, ..., wk)` gives the derivatives of orders 1 to k along one move, up to order 12.
- `moving=L` moves an unknown that never changes, by h, wherever it is: in the rates, and in the
  start. `start` then says the start of each tracked unknown once, as `x == S`.
- A tangent of a tangent moves the start again and gives the mixed derivatives. It pairs every
  unknown of the inner one, each tracked unknown and each derivative, with 0 in the direction for
  the derivatives. A tangent of a tangent that pairs only some of them, as ADR 116 allowed, is
  refused by the prover; a file written so is still read (below).
- The prover works out each rate by its own `change`, and the start of each derivative: the
  direction for the first order along it, 0 for a higher order along a direction or a mixed one
  with a direction, and the derivative of `S` in the moved numbers for a block of those alone.

**The file** writes `in_start` for "joined", "tells" and "goes":

```json
"in_start": {
  "moves": [{"along": [[0, d0], [1, d1]]}, {"unknown": 7}],
  "blocks": [[[1, 0], [[0, 4], [1, 5]]], [[0, 1], [[0, 8], [1, 9]]], [[1, 1], [[0, 10], [1, 11]]]]
}
```

A move is a direction, a formula for each tracked unknown, or a moved unknown. A block is a
multi-index, a whole number for each move, and the derivative of each tracked unknown, in one order
in every block. The field `tangent` of ADR 116, `[[x, vx, d], ...]`, is still read, as one direction
with the block (1); a file may not have both.

**The words.** A pendulum, its second derivative in the starting angle:

```text
q changes at the rate w
w changes at the rate -sin(q)
t changes at the rate 1
u1, z1, u2, z2 change at the rates that make them the derivatives that the line after the start says (the checker works them out from the rates above)
at first: u1 - 1 == 0 and z1 == 0 and u2 == 0 and z2 == 0 and t == 0
so, at each moment, these are derivatives at h = 0 of q, w at the same time after a start moved by h times (1, 0) from where it is, with all else as it was: u1, z1 once in h; u2, z2 twice in h
so, from then on: u2**2 + z2**2 >= 0
```

With two moves the line names h1 and h2 and says, for instance, `f, g once in h1 and once in h2`.
With a moved number it prints the start that is moved, outright: `after a start q = q0, w = 0 with L
moved by h, in the rates and in that start, with all else as it was`. If an atom, a field, a motion
that defines numbers or a name of the words (ADR 124) is named h, or h with digits, the letter is
hh, and so on; inside `same_for_all` that counts the motions of the statement inside, which print
first. ADR 116's line is replaced by the first form with one block: nothing released had it, and no
goal on the site uses it.


**The rates of the derivatives are not printed.** The checker shows that the written rate of each
derivative is the one that the derivative must have, and that the motion with its derivatives goes
on exactly as long as the motion alone. So the motions that the statement speaks of are fixed by the
rates of the motion and the line after the start, and the written rates add nothing a reader needs:
a motion obeys the written rates from the start exactly when it is a motion of the unknowns whose
blocks are the derivatives. The cost is that a reader can no longer audit them in the words. They
stay in the proof file, and `totum --evidence` prints each for the program's own run, as
`derivative in the start: z2 changes at the rate u1^2 sin(q) - u2 cos(q)`: these are the prover's
forms of the rates that its proof file holds, which the prover has asked the second checker's
check of (below). A file that is checked alone, as on the site, prints no evidence; its rates are
read from it, and nothing prints them. Two files whose derivative rates differ by a term that
vanishes print one text, as they mean one thing ([ADR 71](0071-one-statement-prints-one-text.md)).

## How the second checker checks it

`_check_in_start` (`certificates/tangents.py`) runs when a statement is read, so an open goal is
checked too. With T the unknowns of the blocks, B the other unknowns that move, X the tracked ones,
O the rest of B, P the moved numbers, and K the largest order, it asks:

1. **Shape.** X and T are named once each and have rates; the multi-indices are apart, of order at
   most 12, hold the first order of each move, and are closed downwards. A moved number is a plain
   unknown that is fixed, not a limit, not bound by a claim (a number of a way, of what is assumed,
   a point of a premise), and moved once.
2. No rate of B has an unknown of T in it, at any depth; every unknown in them moves or is fixed.
3. Every rate is made of atoms that `_change` differentiates where they have a value, or of whole
   numbers.
4. No rate of O has an unknown of X or of P in it. A direction is made of fixed unknowns that are
   not limits, and holds no moved number.
5. With P, each x of X has exactly one claim at first that names it, and it is `x - S == 0`, with S
   made of such unknowns, smooth atoms and whole numbers. A claim at first that holds a moved number
   is one of those, or the start of a block. A claim that is taken for true, in `given`,
   `throughout`, what `goes` assumes, or at every point, and that holds a moved number, names
   nothing but moved numbers: `L > 0` and `L - 1/2 == 0` are taken, and `c - L == 0`,
   `x0 - L == 0` and `x - L - c t == 0` are refused. A start is read as `x - S == 0` also when the
   prover writes it over a denominator, as `L x (1 / L) - (1 / L) == 0`: the factor of x is 1 wherever
   it has a value, and it has one at the start, where the claim holds.
6. **The starts.** A block of the first order along a direction starts at it, as written: the
   claim is `w - d == 0`, or the same over a denominator, as the prover writes `w == 1 / a`
   (`L w (1 / L) - (1 / L) == 0`, whose factor of w is 1 wherever it has a value), with d itself and
   not a formula equal to it. ADR 116 asked the first form only, so the prover wrote a direction
   `1 / a` that the second checker refused; asking the prover's check (below) showed it. One with two or more units of directions, or one of a direction and one of P, starts
   at 0. A block of P alone starts at a formula V of fixed unknowns, `w - V == 0`, and V less that
   derivative of S in P vanishes.
7. **The rates.** For each move i, Delta_i is `_change` with the slopes w_(e_i) for each x, w_(b +
   e_i) for each w_b whose block has one above it along i, and 1 for the moved number. From the
   lowest order up, each block's rate is Delta_i of the computed rate of the block below it, with i
   the last move of its index; the computed form is differentiated, not the written rate. The
   written rate less it vanishes.
8. **C^K where the motion goes.** Each atom that the derivatives through order K of the atoms of
   the rates of B need, along B and P, and each that step 7 needed, is in the rates of B or has a
   value whatever is true; so is each atom of the rates of T, whose unknowns move or are fixed.
9. **The start is C^K in P.** Each atom that the derivatives through order K of the atoms of each S
   need, along P, and each that step 6 needed, is in the claims at first or has a value whatever is
   true.

All that it works out, in `_change` and in `_vanishes`, comes from one budget of 500,000 products
of terms, each asked before it is made (below).

**Why it cannot let a false claim through.** Let U be the states of B, with P near its value, at
which every atom of the rates of B has a value. As in ADR 116, each atom is smooth on an open set
where it and what its derivative asks for have a value: one over a root asked for has a value only
where the root is not 0, so what it is of is above 0, and a log only where its argument is. By 8,
every partial derivative through order K of every rate of B, in B and P, is a polynomial in atoms
that have a value on U, so the rates are C^K there, and U is open. A motion that the statement speaks
of obeys its rates, so it stays in U. By the theorem on higher order differentiability of solutions
in their initial values and parameters (Hartman, *Ordinary Differential Equations*, chapter V,
section 4, "Higher Order Differentiability"), the flow Phi(t; h) from the moved start
xi(h) = S(p + h_P) + sum h_i d_i, with the rates at p + h_P, is C^K in h near 0 at each moment of the
motion, and d/dt commutes with the derivatives in h.

xi is C^K near 0 by step 9. This is safe because `_change` refuses to differentiate what it cannot:
a floor, a least, an open integral, a window, complex Gamma, an atom of an unknown kind (a box root),
a jet past its order, and Gamma' itself. A number that a motion defines it differentiates by the
chain rule through the derivative atoms of its definition, since
[ADR 126](0126-numbers-a-motion-defines-in-claims.md), but none reaches this check: steps 3 and 5 take
only the kinds of atom that `_change` differentiates by themselves, and a direction holds none, as
the reader asks. Step 5 asks S to be made of the atoms that `_change` does differentiate, so a start
that is not smooth in P cannot get through.

Let W_a be the derivative of Phi in h with multi-index a, at h = 0, the moves taken lowest first.
The chain rule along the curve in h, with dPhi/dh_i = W_(e_i), d(W_b)/dh_i = W_(b+e_i) and
dp_i/dh_i = 1, gives W_a' = Delta^a f, which is what `_change` with those slopes works out where the
atoms it needs have a value: on U, by step 8. Holding O fixed is right: by 4 its rates lean on
neither X nor P, and its start does not move, so its motion is the same for every h. Holding the
other fixed numbers is "with all else as it was". At the start W_a is the derivative of xi, which
step 6 asks the block to start at. By step 7, the written rates are those wherever the atoms of both
have a value, which by step 8 is at each moment of the motion. The system is triangular: the rate of
w_a is Df w_a plus a polynomial in the blocks below a, with coefficients that are continuous along
the motion. By induction on the order, each block is the one solution of a linear equation from its
start, so it is W_a at every moment, and it goes on as long as the motion of B.

**Whole numbers in the rates.** ADR 116 refused them and left the argument open. A whole number of
a motion is fixed ([ADR 108](0108-whole-numbers-in-motions.md)): `_ask_wholes_fixed` asks it of every
whole number that the words name, the moves included. `_change` gives it no rate, and it has a value
whatever is true. So for each value it takes, the rates are the rates of a motion with one more fixed
number, and the argument above holds for each. The check takes them in its own list of kinds; the
shared `_is_smooth`, which other rules read, is unchanged.

**What is held where.**

- What is taken for true may not tie a moved number to anything else. At every moment
  `x - L - c t == 0` says, at the start, that x starts at L: a second start, which moves with L,
  beside the start x = x0 that the words print. `given: x0 - L == 0` does the same, and
  `given: c - L == 0` reads as moving the c of the rates with L, which the derivative holds. A
  direction (c, 0) with c == L given would read as a direction that moves with L. So with a moved
  number, every claim of `given`, `throughout`, what `goes` assumes, and the premises at every point
  that holds one names nothing but moved numbers. Each claim that names a moved number and anything
  else is then the start of a tracked unknown or of a block, and both are printed outright.
- A moved number may not be a number of `same_for_all`, nor in the list of one or of a field there
  (`_check_same_for_all`): with c made of L, "L moved, with all else as it was" would hold c fixed,
  and a reader might take c to move with L. The check is there, and not in the reader, because the
  statement inside is read before its numbers are. A number whose formula holds the moved number
  is refused before that, as its formula is given; this check refuses one that is only listed.
- A direction holds no moved number: with the direction (L, 0) and L moved, a reader could take the
  direction at L as it was, and the mixed block would start at another number. A direction that
  changes with L can be written as a block in L instead.
- With a moved number, no other claim at first may name a tracked unknown, and the moved start is
  printed outright. Otherwise `q - L == 0` and `2 q - 4 L + 2 == 0`, which both hold at L = 1, would
  name two starts as L moves.
- The moves are in `_said`, for every rule, so a whole number or a fixed unknown in a direction is
  asked to be fixed and is listed among what never changes.
- Joined links, `Placed`, `use`, `goes` with `by`, and `comes_back` read rates, fixed, start,
  given, always and goal only. Those claims are true of every motion that obeys the rates, with or
  without the meaning, so nothing is passed on and nothing is lost. `use` reads a statement again
  with `_read_statement`, which checks it again. No checker path rebuilds a statement and keeps the
  field. `lasts` and the other motion rules refuse it (`_FIELDS`), and `handed_over` takes no
  `joined`. Each of these is tested: a link and one put in with `.where`, a statement used from
  another program and changed there, a `comes_back` that prints every rate, and `same_for_all`
  around `joined`, `tells` and `goes`, with a direction that holds its number.

**The budget.** A file could ask for a high order of a large motion, or write a rate with a high
power of a root, and hold the checker for minutes. So `_change` and `_vanishes` take a budget, which
only this check gives them. Before each product of two polynomials they spend the product of their
sizes; before each sum, the terms that it copies; for each pass over a polynomial, its terms; and a
power is made one product at a time. Reading a claim at first as a start spends the same, for the
claim and for asking whether its factor is 1. Past 500,000 the check is refused with "derivatives in
the start too large to check". The budget also holds an index of the statement's atoms, by kind and
what each is made of, so that a change finds the other wave of an angle and one over a root or a
log without a pass over all the atoms. Step 8 differentiates each atom only along the unknowns that
it is made of: along any other it does not change, and asks nothing new. A take-down of a squared
sine is built in place.

`_change` works out the change of each atom once in a call, as atoms may share parts. A change of 0
spends nothing, so a DAG of roots or waves was walked once for each way down to each atom, outside
the budget. Step 8 asks whether an atom has a value whatever is true once for the statement (ADR
126), and spends from the budget the work of reading a root as a square. In the rates of
`q' = w, w' = -sin(q + D)`, with D the top of 18 levels of `sqrt((D + E)^2)` and
`sqrt((D - E)^2)`, a 3.7 KB file held the check for 25 s; 24 levels now take 0.01 s.

Measured on CPython 3.14 with a scratch program for three equal masses in the plane (12 unknowns,
three roots), along one direction, as a stated `goes`:

| Order | Work | Checker | Proof file | Words, one copy |
|---|---|---|---|---|
| none | | | | 6,171 B |
| 1 | 17,399 | 0.04 s | 16.6 KB | 6,862 B |
| 2 | 386,969 | 0.7 s | 92.5 KB | 7,185 B |
| 3 | 5,557,495 without the budget, 7.3 s; refused at 500,000, in 0.9 s | | 455 KB | 7,510 B |

Files changed by hand to ask for much work, each timed alone on the same machine. The
first column is commit 662e88d8, which had the budget in `_change` and `_vanishes` but not the rest:

| File | Size | Before | After |
|---|---|---|---|
| a claim at first `r^120 u == 0`, r the root of 21 terms | 1.85 KB | 69.6 s, taken | 0.8 s, refused by the budget |
| the same with `r^160` | 1.85 KB | 161.8 s, taken | 0.9 s, refused by the budget |
| a chain of 3,000 unknowns, one direction | 144 KB | 13.6 s, taken | 0.09 s, taken |
| a chain of 4,500 unknowns, one direction | 218 KB | 32.1 s, taken | 0.13 s, taken |
| 420 nested waves behind 8,000 unknowns that nothing names | 182 KB | 25.9 s, taken | 4.0 s, refused by the budget |
| 900 nested waves behind 8,000 such unknowns | 217 KB | 37.4 s, refused by the budget | 5.1 s, refused by the budget |
| a written rate with 6,000 more terms and 10 squared sines | 210 KB | 17.5 s, refused | 0.11 s, refused, as before |

The 420 waves are refused now because each pass over a polynomial is spent: they ask 535,092.
The chains without derivatives take 0.04 and 0.06 s.

**What the budget does not bound.** It counts terms, not the atoms in each term. A product of two
terms that hold hundreds of atoms, as the derivatives of waves nested hundreds deep do, takes
hundreds of steps for one unit: such a file is refused after about 5 s, as above. The reader bounds
the depth: 2,000 nested waves cannot be read. The walks over what each claim holds, to find the
unknowns it names, are not counted either. They are linear in the claims times the depth of their
atoms, as in every rule, and the 512 KB of a file on the site bounds them. Other rules give
`_change` and `_vanishes` no budget, and still look through the atoms; that is older than this
change. So the budget holds this check to about a second for what is not nested deep, and to about
5 s on CPython for what is; the site runs on Pyodide, which is slower. A pendulum and a spring pass
at order 12 in under a second; the planar pull of one body by the inverse square passes at order 9
and is refused from order 10 (below). The order cap of 12 is the design's.

**The margins of honest work.** Measured on commit 930edbb6, as the share of the
cap that the prover's check and the second checker spend:

| Probe | Share of the cap |
|---|---|
| 3D three-body, order 2, one direction | 86.5% (72.1% before the passes were spent) |
| 3D three-body, order 2, moving the mass m2 | 89.7% |
| 3D three-body, mixed (a direction, then m2) | refused as too large, by the prover and the checker in the same words |
| Planar pull by the inverse square, order 9 | 66.7% |
| Planar pull by the inverse square, orders 10 to 12 | refused |
| Pendulum and spring, order 12 | 0% to 1.6% |

So the mixed second derivatives of a full three-body flow are out of reach at this cap. Raising the
cap would only let more files through: it changes the meaning of nothing that is taken. Its cost is
the time of the worst file, as waves nested deep take about 5 s on CPython at 500,000, and Pyodide
is slower. The cap is kept at 500,000; the choice is the maintainer's.

**The prover asks what the checker asks.** `joined`, `tells` and `goes` write the statement that
they make with derivatives in the start, as a file would, read it with the checker's readers, and
run `_check_in_start` on it (`prover/witness/in_start.py`), and `same_for_all` asks the prover's
side of `_check_same_for_all`. So a program never checks locally and is then refused by the second
checker for its derivatives: not for a start or a premise that ties a moved number to what is held,
and not for more work than the checker may do. The prover also stops at 20,000 terms of its own
forms of the rates, so as not to spend its time before the check refuses.

## Decided against

- **A line of words per nested level** (ADR 116's path): order k along one direction would need
  2^k - 1 blocks instead of k, and the lines compose badly.
- **A rule of its own for second derivatives.** The derivative motion is a motion, and `joined`,
  `tells` and `goes` already prove claims about it.
- **Printing the derivatives' rates.** They are most of the size of a large goal, and add nothing a
  reader needs, as argued above.
- **A fixpoint in place of K levels in step 8.** It would refuse what is fine to the order asked.
- **Comparing the start of a block of the first order by `_vanishes`.** The direction in it is
  compared as written, as in ADR 116; only a start that the checker works out is compared by
  `_vanishes`.

## What is not done

- **Moments that move with the start** (a return, the range of a projectile). Since
  [ADR 126](0126-numbers-a-motion-defines-in-claims.md) `_change` gives a number that a motion
  defines a rate, but this check takes none in the rates or in the start, so their derivatives are
  still to come.
- **Fields in the rates of derivatives.** They could be taken to the order they are declared through
  less the order asked; that needs its own review.
- **Over-refusals, not holes.** Step 8 differentiates along O to order K, though O's motion does not
  move with h. An atom of P alone, such as one over sqrt(L), has to be in the rates of B, though one
  in `given` would do. Gamma of what moves is refused at any order: its derivative needs Gamma' in
  the rates, and Gamma' has no known derivative. So the messages say "Gamma of what never changes".
- **Evidence from a file.** `--evidence` prints the rates of the program's own run; nothing prints
  the rates of a file that is checked alone.
- **A cheaper check for high orders**, such as unknowns for the jets of each atom. **`encloses`**
  (a derivative at one time by boxes) and **`lasts`** (no exact start) keep refusing the field.
- **A tangent of a tangent that pairs only some unknowns**, which ADR 116 took, is refused by the
  prover; its files are read, with the inner derivatives as unknowns of the motion.

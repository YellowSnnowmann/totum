# 154. The least of several formulas over a window

- **Status:** Accepted
- **Date:** 2026-12-28

## Context

[ADR 148](0148-the-least-or-greatest-over-a-window.md) names the least or greatest of one formula f over a window of a
motion, and lists "a least of several" as not done. Physics asks for one often: the closest approach of any two of
three balls, the lower of a ball and a shelf. The less of two formulas is a formula, min(a, b) = (a + b - |a - b|)/2,
and `abs` writes |a - b| as the root of (a - b)^2, which has a value whatever is true. Three limits of the prover
still stopped it, with the second checker ready to take each file:

1. `over_window` and `in_window` refused the claim f >= 0 of a f that holds such a root. f - f is 0, but the prover
   also read the root that cancelled, which holds the unknowns of the motion. The checker reads f - P as written.
2. The search did not show (g1 - g2)^2 >= 0 where g1 and g2 are sums of two squares or more, as squared distances in
   the plane are: ten terms or more. So in the plane or in space the root of the less of two squared distances had no
   proof of its value, and `over_window` could not put the start into the formula.
3. A stated claim with |a - b| of two numbers that a motion defines could not meet its example. Putting the example in
   asks (a - b)^2 >= 0 by a proof, and a and b have no value in that check.

## Decision

The second checker is not changed. The prover:

1. Asks c = f + sign P as written in `over_window` and `in_window`: the names in its top, as the checker asks
   (`extremes._other_side`). A root that cancelled is not read. f has a value at every moment of the window, and P at
   every moment that the cited theorem speaks of, so c is the number that c as written is there.
2. Shows a goal `>= 0` that is written as q * q by one square, q^2, where the search finds nothing else. It reads the
   square as the checker does (`polynomials._square_root`), and the checker checks the sum as any other. It is not
   asked where the search finds a proof, so each goal that the search showed keeps its proof, and a goal `> 0` is
   never shown so (q may be 0). Strategies that run after a failed search (a split form where a given divides,
   `term_by_term`) now meet the square first for a goal written as a square; no program here was proved by them so.
3. Puts an example's numbers into a claim (`given._met_by_theorems`) with nothing asked of a root of what is written as
   a square (`_replaced`, `squares`), where the asking would stop for a number that a motion defines with no value:
   with the numbers in, it is the square of q with them in, which is not below 0 wherever that has a value. Where the
   asking can go on, it is asked as before, and it notes what it speaks of (the trig circle, measurements) first in
   both ways, so a claim rests on the same things. Every other root, divisor and log is asked as before. The check
   only compares what comes out with what a theorem of `meets` shows, which shows that the root has a value there.

So the least of several formulas is written as the least of groups of one or two, each named with `least=`, and the
claim takes the less of them: an inf of a min is the min of the infs.

```python
near = (g1 + g2 - abs(g1 - g2)) / 2
roll = follow(..., least={"near": near, "far": g3})
gap = (n + f - abs(n - f)) / 2  # n, f: roll.bound("near")(...), roll.bound("far")(...)
```

## What was decided against

- **A root's square kept as written, inside a root.** Then min(min(a, b), c) would be one formula of a least. Done in
  the prover's `_root` it changes the words of each program that takes `abs` of what holds a root, as
  `abs(sqrt(y) - 1)`, which ADR 71 forbids. Done for a least's formula alone, the `lasts` that `over_window` cites
  holds the other root, written out, and f - P keeps both, so the checker refuses it; only a new word could give the
  kept formula back. The prover does not show `x - min(min(x, y), z) >= 0` either.
- **`least={"m": [f1, f2, f3]}`, a least of a list**, read as the least of their leasts. It needs a new rule with its
  checker part, for what the leasts of groups already say.

## What is not done

- min of three or more in one formula of a least: still refused, as the inner root's square is written out.
- A claim with the less of three leasts or more, as nested `abs` of numbers that a motion defines: its example is
  asked a value of the outer root, which is of no square as written, and the prover shows little of nested mins.

## Also changed

- The prover asked the fixed numbers of what `over_window`, `in_window`, `ends`, `goes` and `at_end` cite only to be
  among the arguments, and the checker asks them to be every argument that is in the cited theorem. So a `lasts` or
  `joined` that speaks of an argument and does not hold it fixed (one that nothing given or followed speaks of, which
  may be any number at each moment) was written and then refused by the checker. The prover now asks, in the
  checker's words, that the arguments in the formulas it reads (rates, given, always, start, throughout, goal, a
  `lasts_for`'s time, a `joined`'s first moment) be held fixed; that is part of what the checker asks, so the prover
  refuses only what the checker refuses, in those words: "what `ends` cites holds other numbers fixed than the arguments of the motion"
  (`follows._ask_held_fixed`).
- A `lasts_for` holds fixed every unknown in its time and its rates (`stretch.py` follows both), so its time never
  holds an argument that it does not hold fixed, and no program shows the time's part of that check alone. Nor the
  first moment's of a `joined`: it has to be ahead at the start by what is given, which holds what it speaks of.

## Consequences

- `prover/motions/extremes._other_side` reads c's top; `prover/core/search._as_a_square` is tried last in `_shown`;
  `prover/core/substitution._replaced` and its parts take `squares`, which `given._met_by_theorems` alone sets.
- No word, rule, atom or field is new, and no printed text of a program that was taken before changes.
- `tests/test_least_of_several.py` holds the examples (three balls on a table, a ball beside a shelf, a stated claim
  with its example) and the refusals of changed files.

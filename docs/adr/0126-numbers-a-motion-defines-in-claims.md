# 126. Numbers that a motion defines, in what a motion says

- **Status:** Accepted
- **Date:** 2026-12-23

## Context

[ADR 119](0119-numbers-a-motion-defines.md) gave claims about numbers the numbers that a motion defines, such as
`top.y(y1, v1)`, the height that a ball thrown up from (y1, v1) with no air reaches.
[ADR 120](0120-numbers-a-motion-defines-in-rates.md) put them in the rates of five rules, by their value. Everywhere
else they were refused: in what a motion says (its start, its claims, what holds at every moment), in `goes`,
`tells` and `same_for_all`. Two things were missing: how such a number changes along a motion, and an exact start
at which a claim with one holds. Physics says such things all the time: "the top that the ball would reach with no
air, from where it is now, never rises along its flight with air".

This record builds Decisions 1, 2b, 3, 4 and 5 of the design note `design-M4-defined-numbers-in-claims.md`, with
every fix of its review (`reviews/M4-design-review.md`, Majors M1 to M4 and minors m1 to m8). The host decided:
rule 2a (the motion's own future, rate 0) is later and not built; Decision 6 (fields inside a definition) is a
later, separate change; the endings of `tells` are as designed; the example theorem of `meets=` is accepted.

## Decision 1: where these numbers may be

One row for each rule. A part that is not named holds none (`follows._held`, `_ask_where_they_are`):

| Rule | May hold one | Refused |
| --- | --- | --- |
| `numbers` (`show`) | its claims | `given` |
| `lasts` | rates (by value); `start`, which is the start of `always`; the rest of `always`; `throughout` | `given`; `start` and `throughout` of a motion with events; events; `when`; a share; the level of an event |
| `happens`, `hits`, `eventually` | rates (by value); `throughout` | `given`; what counts down; the goal of `happens` and `eventually`; the start and goal of `hits` (its level and rise) |
| `joined` | rates (by value); `start`, `throughout`, `always`, `once` | `given`; `first`; `by`; a limit |
| `goes` | `start`, `throughout`, what each way and each assumption says | `given`; the rates; a way's `by` and `first`; a number of `some` or `for_each`; `either_fixed` |
| `tells` | what each ending says | `given`, `start`, the rates, an ending's `by` and `first`; all of the method |
| `same_for_all` | the statement inside, by its rule | a number's formula, a claimed given, a list |
| every other rule | nothing | everything |

Also refused everywhere: the direction of a derivative in the start (`tangent`), and a derivative (`[jet ...]`) in a
rate. Three more rules ride with the table:

1. **Nothing given speaks of one** (as before). The exact witness of what is given cannot work one out.
2. **In `same_for_all`, what is taken for true of the motion keeps a value whatever is chosen.** Its rates (a
   motion obeys them only where they have a value), `start`, `throughout` and what `goes` assumes (in `lasts` the
   claims that last are its start) are hypotheses about every motion. No atom of them that may have no value (a
   number that a motion defines, a root, one over something, a log) is made of a chosen number or a chosen field,
   at any depth
   (`same_for_all._ask_hypotheses_keep_a_value`). Else a goal "there is C with which every motion from a start with
   `x + climb.s(C) > 5` ..." is shown by choosing a C at which `climb.s` has no value: no start meets it, and any
   claim follows. In a rate the same holds of `z' = top.s(w, C)` at C = -1, and of `sqrt(C - 2)`, `1 / C` or
   `log(C - 2)` at C = 0, which ADR 110 took too (code review J1). A claim that is shown may read one. A moving
   unknown pinned to C by what holds at every moment (`y - C == 0` with y of rate 0), or a polynomial that a choice
   makes false, is not caught: that is ADR 110's known limit for any formula.

   **A root written as a square** (re-check R1). `abs(q)` is written as the root of `q**2`, which has a value
   wherever q has one, for every choice: the window "until the moment of C", `max(1 - g, t - C) >= 0`, is written
   with it. So `_has_a_value` takes the root of what is written, exactly, as the square of a polynomial in atoms
   (`polynomials._square_root`: each term of q from the first term of what is left, as a root of a number is
   worked out digit by digit; no factoring and no search), wherever the atoms of q have a value. Its work is bounded
   by what is written (re-check 2, N1): what is left is kept from step to step; the first and last terms must be
   squares, and so must the values where every atom is 1, -1 or 2; no term of q is below the root of the last term;
   a root of more terms than the radicand, plus one, is not looked for; and q times q is asked again at the end. A
   forged root of 52 terms cost the checker 23.9 s before this and costs it 0.05 s now. What it refuses for these
   bounds is no square, or a square with a longer root: the safe side. This is in
   `_has_a_value`, and not only in this check, as each of its callers means "has a value whatever is true" and
   asks for what a derivative needs apart: the J1 check; `either`'s claim and the strict claims of `lasts`, which
   need a value at every moment; the level of an event that has to happen, whose change asks for one over the root
   apart; `_check_motion`, `_check_tangents` and ADR 116's `_check_tangent`, which ask the same of one over the root,
   which has no value where q is 0; `lasts_for`'s box, which asks a root to be of what is above zero apart; and the
   prover's writer, which mirrors those. None of them reads it as "the root is smooth". A root of what is a square
   only otherwise, such as `sqrt(1 + C^2)`, or `1 / (1 + C^2)`, has a value for every C too, and is still refused:
   that is a limit (`docs/specs/language/limits.md`); later, such an atom could have a `value` proof from what is
   given of the lists alone.

   **The prover asks the same.** It writes what it takes for true of the motion into a table, as the file will be
   written, and asks the second checker's own predicate (`same_for_all._losing_a_value`) of it, with the atoms of the
   numbers and the names of the fields that it chose. So the two refuse the same atoms of every kind: an integral,
   a complex Gamma, a root, one over something or a log of a chosen number in a rate (re-check r1).
3. **What has no motion at hand holds none, by name.** A method works out exact fractions, and its proofs take what
   they read whole (`rules_methods._Method.about`, a step's `fits`, `same_for_all._about_the_lists`, the proof of
   `either_fixed`). None of these runs has the definitions, but that alone would be an accident (review M3): each
   refuses such a number by name in `starts`, `keeps`, `ask`, `go_on`, `move_on` and its time, `count`, `place`,
   `so_far`, the `some` of an ending or a way, the `for_each` of an assumption, `either_fixed`, and a `stays` or
   `arrives` that a step cites. A test pins that those runs have no definitions.

The joined that `_say` builds for each answer of `tells` and each way of `goes` now has `follows`, so `ends` can run
in its proofs (review M3). An answer `later` takes `place` whole at its start; `place` holds none (attack A1).

## Decision 2b: how such a number changes along a motion

`_change` gives F at arguments a_1 .. a_n the rate `sum_i J_i * (change of a_i)` over the slots whose formula moves,
where J_i is the number of the same definition, the same unknown, with `by = i`, at the same argument formulas as
polynomials (`formulas._follow_change`). F and each J_i used are in `needed`, so a proof that uses the rate gives
them a value, by `ends` and `jet` at the state. Refused, each with its own words (review m4):

- a derivative (`by` set) whose arguments move: "the change of a derivative of a number that a motion defines is a
  second derivative, and a definition has order 1, so far";
- a number of a tangent unknown whose arguments move: "a number of a derivative of a motion that defines numbers
  changes by a second derivative, and a definition has order 1, so far";
- no tangents along a moving slot: "... needs its derivative in each argument that moves: give the definition its
  derivatives along it";
- tangents, but no such atom at the same arguments: "... needs its derivative in each argument that moves, at the
  same arguments, among the atoms".

The jet is matched by its definition, key, unknown, `by` and arguments, as polynomials: `p (p - 1) / (p - 1)` is
not `p` (attack A5). Rule 2a, the rate 0 of F of the motion's own future, is not built: such an F needs its
derivatives like any other.

## Decision 3: starts and times with roots, one over, waves and logs

The start and the time of `at_time` may be made of `_OWN` atoms of the arguments. `ends` then has a twelfth part,
`values`: one fact for each atom of `follows._values_needed`, in atom order (inner ones first). That list is read
from what is written (review M1): each root, one over something and log at any depth of every unknown's start,
tangents too, and of the time; and of what their derivatives in each argument with tangents need. Each fact is
compared with what the atom is of, with the arguments put in, as written: a root or a log needs `>`, one over
something `>` or `!=`; `_exists`'s table, which takes `>=` and `==` for a root, is not used. So a tangent that starts
at `(a - 1)/(a - 1)` needs `a - 1 != 0`, and a root of an exact 0 needs `0 > 0`. On main a start that is not a
polynomial was refused whole; this closes the same hole for the starts that are now read. A start and a time with
none keep ten parts. The words add, before the rest of the value line: "each root and log in the start (and the
time) (, and in their derivatives in the arguments with tangents,) is of what is above 0, each one over something
there of what is not 0".

**The time.** With `timed`, `until` is the clock less the time as written, but the clock may be times what is 1
wherever the time has a value, and is made of nothing else: the prover writes a time with a division, such as
`k1 / (1 + k1^2)` or `erf(k1) + 2` (which is `2/sqrt(pi)` times erf's integral), as one fraction, so the clock comes
times `(1 + k1^2) / (1 + k1^2)`. The time is then the rest of `until`, less, and its words print it as written; the
rate of `until` along the motion is that factor, which is 1 at the arguments (`values`), so the moment is a crossing.
The time is printed as it is written: with erf, `2 * erf_integral(k1) * (1 / (sqrt(pi))) + 2 * sqrt(pi) * (1 /
(sqrt(pi)))`. It is not tidied, as the words say what is written, and a tidier text could be one of two keys
(re-check r2).
The time, and that factor, are made of the arguments alone, which are fixed along the motion. At A, `values` makes
each root and log they are made of strict, and each one over something not zero; then each atom that a derivative
of the time asks for (one over a root or over what a log is of, one over 1 + p^2, e to the -p^2, the other wave)
has a value at A as well, the time is smooth near A, t*(A) is C^1, and all of these atoms have a value at every
moment of the motion from A. So they are not asked to be in the rates, also where the derivative of a rate asks
for one, as `sqrt(k1) x` does with the time `sqrt(k1)` (code review m4).

In the prover, a start or a time with such a formula is built where it has a value:
`follow(..., start=lambda: [...], at_time=lambda: sqrt(k1), where=[k1 > 0])`. Nothing rests on `where`; each
`ends` shows `values` at its own arguments. The writer puts in every atom that the checker's derivatives of the
rates, of `until` and (with tangents) of the starts ask for, with or without tangents (code review J2), and gives
each number the key that the reader gives it.

## Decision 4: means, changes over one turn, the value at the first maximum

No new atom: each is a formula of numbers of one definition at the same arguments (a quadrature J and the clock s
for a mean J/s, an angle unknown for one turn, `until = -R' >= 0` for the first maximum), and the words print the
formula. "Mean" in a header is a rule for reviewers of the site's headers, not one that a checker can ask (m6).

## Decision 5: `same_for_all`, `goes` and `tells`

- `same_for_all` reads the definitions once, in the statement inside, gated on the rule inside (m2), and prints
  them first. Freshness covers the lists and the numbers (m3). The book writes `follows` into `inner`.
- A way of `goes` and an ending of `tells` say what a `joined` says. `answers(..., using=[ends(...)])` gives each
  of their proofs what `ends` says at the state; `joined(..., using=[ends(...)])` does too.
- `either`'s claim with such a number needs its `value` proof, which runs with the definitions.

## The prover's guard: `meets`

A claim of `start`, `throughout` or an assumption with such a number has no exact case that the prover can work
out. So `lasts`, `joined` and `goes` take `example=` and `meets=[thm]`, where `thm` is a shown theorem about
numbers, with nothing given, whose claims are exactly those claims with the example's numbers put in;
`@theorem(example=..., meets=...)` takes it for a stated theorem. It is a guard against a theorem about no
motion, not a check of truth, and the second checker reads `thm` like any theorem.

## Why it cannot let a false claim through

Every way into `run.exist` implies that A is in D, the open set where the numbers have a value: `ends` shows it
(now with `values`), `use` reads a claim shown to have a value wherever its given holds, `moving` gives what the
rates have, and a claim is taken whole only at a moment at which it is so. The proofs whose conclusion is about
exact numbers alone read no claim with such a number (rule 3). Each motion rule argues from one moment to the next,
and near a moment at which F has a value it is C^1 in time (D open, F C^1, the state C^1), so a claim with F behaves
as one with a root of what is above zero. 2b is the chain rule: d/dt F(a(t)) = sum_i dF/da_i (a(t)) a_i'(t), and
ADR 119's `jet` facts are dF/da_i with the end moving (Hartman V.3.1 and the implicit function theorem); J_i has a
value wherever F does. A follow atom is read across statements only by its key, also in a way's links and its sides.

## What is not done

- **Rule 2a** (the motion's own future, rate 0, with n^2 fewer tangents) and **Decision 6** (fields inside a
  definition), as the host decided; derivatives of order 2; such numbers in a premise at every point.
- These numbers in a `lasts` with events, in `first`, `by`, counts, levels, rises, shares, `when`, the goal of
  `happens`, `whether`, `either_fixed`, `given`, and a number's formula. The goal of `happens` is sound by the
  review, and waits for a prover path.
- In the prover: a root of an argument with no sign at module level needs `where=`, for a start or a time (not
  for a rate); the strict claims of `lasts` with such a number have no `ends` in their search yet (a written proof
  checks); the prover's mirror of ADR 116's tangent check still refuses a root written as a square in a tangent
  rate that the motion's rates lack, which the second checker now takes (the safe side); `either` with such a
  claim has no prover path, so it is tested only by its refusal; `go_on`,
  `move_on` and a cited `stays` or `arrives` are refused by name with no test of their own, as forging a method
  that moves on is not cheap.

## What it unblocks

Counted against the TRIAGE rows with rule 2a deferred; none is proved by this. With M4 alone: c-9ded277cbac5
(a mean over the Kepler motion through the state, constants in `same_for_all`). With one reading: c-bd8d67de89d8
(the first maximum, its first jets from a start with roots). In part: c-15b0e2c16194, now only by 2b with n^2
tangents for the ascent, as 2a waits. Once M1 is built: seven rows of changes over one circuit or means in the
endings of `tells` (c-0ae7d5869c4b, c-5f61ceb9109c, c-61462b51572c, c-959c1a32e5be, c-acb20950785d,
c-4835d9efb1ad, c-c6844143d189). Still blocked: c-6dde167a810e (Decision 6), c-707d1dcc96fa, c-7f524adad437,
c-e8f45ddbb6dc (a number in a premise), and the six rows of fixed points and return maps. So: 1 statable, 1 with a
reading, 1 in part, 7 after M1, 10 not unblocked.

## Consequences

- `goes` and `tells` statements have `follows`; `ends` has an optional twelfth part, `values`.
- The prover's `follow` takes `where=` and a start or a time as a function; `lasts`, `joined`, `goes` and `theorem`
  take `meets=`; `joined` and `answers` take `ends(...)` in `using`.
- Every statement without these prints as before.

# 135. Bounds on the exact pi in a proof

- **Status:** Accepted
- **Date:** 2026-12-24

## Context

`pi_angle` is the exact angle pi ([ADR 34](0034-exact-waves-at-a-symbolic-angle.md)). A proof could say two things of
it: the waves at its multiples, and that it is above zero. It could not say that pi is below 4. So a claim that
compares a whole turn with a number, such as "a length past 7 is past one whole turn", had no proof.

This matters most for the numbers that a motion defines ([ADR 119](0119-numbers-a-motion-defines.md)). A mean over
one period of an oscillator ends at the time 2 pi. Such a number has a value only where the motion goes on for longer
than that, and a time that a `lasts_for` reaches is a polynomial in fixed unknowns: a number such as 7. So the proof
has to show that `7 - 2 * pi_angle > 0`.

## Decision

One proof step, `["pi_between", atom, side]`. With the side `lower` it gives `pi - L > 0`, and with the side `upper`
it gives `U - pi > 0`. The step names no number. The second checker works L and U out itself, once.

**Where the bounds come from.** `intervals._witness_pi` encloses pi by Machin's formula,
pi / 4 = 4 atan(1/5) - atan(1/239), with 24 terms of each series. `_pi_bounds` rounds its two ends away from pi to
multiples of 2^-128, so their numbers have about 40 digits. They are less than 2^-113 apart. All of it is exact
arithmetic with fractions.

**The prover asks for them last.** It looks for a proof without the bounds first, in every way that it knows, and
offers them only when that finds nothing. So a proof that was found before is found the same way, and its file is the
same, byte for byte.

**A question never uses them.** `holds(...)`, `if claim:`, the domain of a root, and the other questions that may
pick how a formula is written are answered as before. Else an old formula could be written another way, and its words
would change.

No statement and no printed word changes: a proof step is never printed.

## Why it is sound

- **Machin's formula.** (5 + i)^4 (239 - i) = 114244 (1 + i), and 114244 is a positive number. So
  4 atan(1/5) - atan(1/239) and pi / 4 are both an angle of 1 + i. Both lie between -pi and pi, so they are equal.
- **The series.** For 0 < x < 1 the terms of atan(x) = x - x^3 / 3 + x^5 / 5 - ... fall strictly and change sign. So
  the arctangent is strictly between a partial sum and the next one. `_atan_bounds` reads which of the two is the
  lower end from the sign of the first term left out, so it is right for any number of terms, even or odd.
- **The rounding** is by floor and ceiling of exact fractions, so it only moves the ends away from pi.
- **The step** asks for the atom of the kind pi, the one that the waves read, and for one of two words. A file can
  name no bound, so it can name no wrong one.
- **What rests on it is new.** Before, the enclosure was used only to check that an example meets what is given. Now a
  wrong end would prove anything. So the code asks that the lower end is below the upper one and that the rounding
  went outward, and the tests hold both ends against written digits of pi and against the mean of Gauss and
  Legendre, which uses no arctangent.

## Work

The two bounds are worked out once in a process, in about 0.2 ms. A step then checks one atom and adds one fact of
two terms. What later steps do with the fact is spent from the budget of the statement
([ADR 129](0129-bounded-work-for-every-check.md)), as for any fact.

| File, written by hand | Size | Now |
| --- | --- | --- |
| 20,000 steps `pi_between` in one proof | 500 KB | taken, 0.08 s, 45 MB |
| a sum with a product of 2,000 bounds | 8 KB | refused by the budget's words, 0.15 s, 34 MB |

## Decided against

- **A step that names its bound**, as `log_enclosure` does. The checker would have to ask it against its own bound
  anyway, and nothing is lost at a width of 2^-113.
- **The exact ends, not rounded.** Their numbers have 167 digits, in every product that a proof makes of them.
- **Offering the bounds in the first search.** Old proof files would change for nothing.

## What is not done

- **The prover does not use the bounds to answer a question**, as above. So `sqrt(4 - pi_angle)` is refused, as
  before, as its domain is not shown. A claim with `!=` needs its side by name:
  `show(pi_angle != 3, using=[pi_angle - 3 > 0])`.
- **A time or a box of `lasts_for` with pi in it.** Both are polynomials in fixed unknowns, and pi is not one. Take a
  time of 7 and show that `7 - 2 * pi_angle > 0`.
- **Bounds on other constants**, such as e. The log of a rational has `log_enclosure`.
- **A file with this step needs a checker that knows it.** An older checker refuses it as an unknown step.

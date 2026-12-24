---
description: How the checker reads e, logs, least, increases, and boxes in a proof file, and what each one has to show.
---

# Functions, increases, and boxes in a proof file

This page is part of [the proof file](../certificates.md). Read it if you check proofs that use e, logs, a least,
the mean value theorem, or boxes. It covers the atoms and steps for e and logs, for the least of
some numbers, for the mean value theorem, and for boxes.

## E and log

An `exp` or `log` atom is a name that `_vanishes` does not look inside: two formulas that have them are the same
only if they are the same with each as a name. The steps in [the table of steps](format.md) say what they are, and
each asks what its law needs.

- A log has a value only by `exists` with a fact `>` of what it is the log of, by being taken for true with a value
  in a theorem, or by being in the rates of a motion, as a root does.
- The change of `exp P` is `exp P` times the change of `P`. The change of `log P` is the change of `P` times one
  over `P`, which has to be an atom of the statement.
- An `exp` or `log` atom is put in for another value by `use`, an event, `repeats`, and a link of `joined`, by
  one rule ([ADR 72](../../adr/0072-put-e-and-log-in-for-other-formulas.md)). Its entry is exactly one atom here,
  with the number 1 and the power 1, of the same kind, whose power (for a log, what it is the log of) is the one
  there with the formulas put in. It has a value here, as for any entry, and a log has one in only the three ways
  above: `exists` with a fact `>`, being taken for true with a value, or being in the rates of a motion. Anything
  else is refused: another power, a plain unknown, a number, 2 times it, its square, it plus one, a log for an
  `exp`, a root, or one over something. The prover writes it for `where` and `joined`. For `repeats` and an event it
  still refuses, so only a file written by hand has one. `reaches` has no tube for one, and an integral, a least,
  and a floor are still refused.
- A proof may have atoms that its claim does not have, such as `{"exp": []}` for e to the power 0, or the log of e
  to a power. The prover makes them where a law needs a name
  ([ADR 55](../../adr/0055-names-that-the-laws-of-e-and-log-need.md)). The checker treats them as any other atom,
  and each still gets its value from a step.

See [exp and log](../exp-log.md).

## The least of some numbers

A `least` atom is a number like an unknown for every identity: `_vanishes` takes it for one that nobody has chosen.
It has a value in each state. It is one of its members and not above any of them. Its members are polynomials in
unknowns, at least one. It has no rate, so a statement with one is refused unless its rule is `numbers` or `cases`,
and it cannot be put in for another atom or used by another theorem. See [finite sets](../finite-sets.md).

## An increase

The step `increases` is the mean value theorem for a polynomial, a wave, a root, a quotient, e to a power, or a log.
The checker works out the change of P by the unknown, and asks the proof inside for a run of its own. The run starts
with two facts: the unknown is not below `start` and not above `end`.

The step records whether the result is strict. In that case the checker requires `start < end` and a strictly
positive rate throughout, then adds `P(end) - P(start) > 0`. Otherwise it retains the nonstrict conclusion.

- It may take, with `import`, only the facts around it that say nothing of the unknown, also inside a root, below a
  line, or in the value of an integral.
- It may not use `given`, and the unknown may have no bound. A fact about the unknown itself could be true only at
  its one value, and the proof is for each value between the ends.

See [intervals](../intervals.md).

For waves, roots, quotients, e to a power, and logs the checker asks more. Every atom of P and of its change, and
every atom that it is made of, has to have a value in the proof inside, where the unknown is any number between the
ends. For one over something, that is a step `exists` with the fact that it is not zero. For a root of something it
is the same for one over the root, so that what is under the root is above zero. Then each of them is
differentiable at each point between the ends, and `_change` gives its rate by the chain rule.

Then the checker writes P at the two ends itself. Each atom that is about the unknown becomes the atom of the same
kind and of the same formula at the end. That atom has to be in the list of atoms, or be the exact value of a wave
at a known angle, the inverse of a number, 1 for e to the power 0, or 0 for the log of 1. The checker asks that
every atom of what it adds has a value outside.

e to a power and a log are taken in the same way
([ADR 58](../../adr/0058-one-step-for-every-function-with-a-rate.md)). e to a power has a value wherever its power
has, by the step `exp`. A log has one only by `exists` with a fact `>`, so the proof inside shows that what it is the
log of is above zero at each point between the ends. Its change is over that, so one over it has to be an atom of
the statement.

A wave whose angle at the end has no atom of its own is made from waves that are in the list, by three laws
(`_wave_by_laws`):

- The opposite angle turns the sine and keeps the cosine.
- The sum of two angles has the sine `sin a cos b + cos a sin b` and the cosine `cos a cos b - sin a sin b`.
- A whole multiple of an angle is that angle added up.

So at the end `2 a + b` the sine of the unknown is made from the four waves of `a` and `b`, and at `3 a / 2` from
the two waves of `a / 2`. Each law holds for every angle, so the wave that is made is the wave of the end, however
the prover wrote it, and the two are the same up to the circle. Every wave that a law needs has to be in the list,
or the step is refused
([ADR 57](../../adr/0057-a-wave-of-a-multiple-is-made-of-the-waves-of-the-angle.md)). A floor, a whole number, a
whole turn, a least, and an integral are refused. A wave of more than 1,000 times an angle of the list is refused
too: give it an atom of its own ([ADR 129](../../adr/0129-bounded-work-for-every-check.md#the-formulas)).

## Boxes

An `encloses` statement has `rates`, `fixed`, `start` (one `==` for each unknown), `goal`, `always`, a `time`, and
`steps`. Each step has a `time`, a `box`, and an `end`, as lists of `[low, high]` for the unknowns that have a rate,
in the order of their atoms. All numbers are strings that hold a whole number or a fraction.

The checker works out the interval of every rate over the box. It asks that the box holds the start and is mapped
into itself, that `time` times the size of the slopes is below 1, and that the `end` holds what a step of the first
and of the second order gives. Then it shows each claim from intervals. See [boxes](../flows.md).

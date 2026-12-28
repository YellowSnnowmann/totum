# 150. Premises at every point around a claim about numbers

- **Status:** Accepted
- **Date:** 2026-12-28

## Context

A premise at every point ([ADR 113](0113-what-holds-at-every-point.md)) was taken by the motion rules alone. A claim
at points under premises had to be written as a host `goes` with rates of zero
([ADR 146](0146-fields-inside-a-definition.md)'s own example), and a bound on partial derivatives
([ADR 147](0147-a-bound-on-every-partial-at-once.md)) is refused in a way of `goes`. Claims about smooth fields say
"if D and its partials through order r are at most K at every point, then this bound holds at these points": a claim
about numbers under a premise. `show` refused it, in the prover ("what holds at every point is for a motion of ...")
and in the second checker ("only a motion with a field takes what holds at every point"). Lifting the two gates alone
was not enough: a premise had to be "about what never changes", and a claim about numbers has no `fixed`.

## Decision

No new word, file field, atom kind or step. `with everywhere(...)` may stand around a claim about numbers that `show`
makes, shown or stated, at the top, inside a `same_for_all` of numbers alone, or as a claim under one choice. It says:
for every value of its numbers that meets what is given, and every field that meets each premise at every point, the
claim holds. A proof reads a premise only by `at_point` and `differentiated`, as in a motion.

```python
x, v, y, eps = unknown("x"), unknown("v"), unknown("y"), unknown("eps")
F = field("F", "1", of=[y], order=1)
SMALL = everywhere([F(y) ** 2 <= eps**2], at=[y], example=[(F, 0)])


@theorem
def the_power_of_a_small_push_is_small():
    with given(eps > 0):
        with SMALL:
            return show(eps**2 * v**2 - (F(x) * v) ** 2 >= 0)
```

```text
field F of (y) through order 1, defined at every point
at every point y: eps**2 - F(y)**2 >= 0
given: eps > 0
so: eps**2 * v**2 - v**2 * F(x)**2 >= 0
```

- **The gates.** `core._PREMISES_IN = ("numbers", *_FIELDS_IN_MOTION)`, asked of the statement's own rule where the
  file is read and where the premises are checked: "only a motion with a field, or a claim about numbers that `show`
  makes, takes what holds at every point". So the statement inside `same_for_all`, and each claim under one choice,
  take premises; the statement around, `partials`, `cases`, `each_n`, `there_is`, `refutes`, `whether` and `repeats`
  do not. The prover asks the same (`motion.PREMISES_IN`): "what holds at every point is for a claim about numbers that
  `show` makes, and for a motion of lasts, happens, hits, eventually, joined, tells, goes, and not for the rule
  '{rule}'". A claim with `partial(...)` in its words is of the rule "partials", known only as it is written, so the
  book refuses it there in those words, for 'partials'. `_FIELDS_IN_MOTION` keeps its other meanings (a chosen field,
  a bound's motion).
- **Steady numbers in place of `fixed`.** `premises._steady(s)` is what a premise may name beside its points: for a
  motion `s.fixed` itself, and nothing new runs. For a claim about numbers it is worked out from the atoms and the
  premises alone, and never reads `s.fixed`: the premises are checked before the rule refuses a `fixed`, so a forged
  one must not widen the set first. It is every unknown and whole number but (a) the points of each premise, (b) each
  coordinate of each field, (c) each unknown and argument of each motion that defines numbers, and (d, e) each name
  that an atom binds or changes (`_binders`): the slots of a bound on partial derivatives, the parameter of an
  integral, and, of one by parts, each unknown that changes along it and the rate of each. `_binders` names the kinds
  that bind, gives nothing for each other kind of `atoms._KINDS_READ`, and refuses a kind it does not know.
- **Its words.** For a claim about numbers, a premise naming a coordinate beside its points gives "a premise at every
  point around a claim about numbers names no coordinate of a field but at its points: name it apart"; one naming a
  name that is bound gives "a premise at every point names a number that the claim binds, or that changes inside an
  integral: name it apart"; any other name that is not steady, "a premise at every point is about what never changes".
  `_ask_shape` (with e to a power and logs) and the example check (`_check_examples`: "an example is a polynomial in
  the field's coordinates and in what never changes") read the steady set. In `_check_examples` the test "a coordinate
  of a field with an example is not fixed too" still reads `s.fixed`: for a claim about numbers no coordinate is
  steady, so it guards motions alone. What a point may not be in (`elsewhere`) still reads `s.fixed`, empty for `show`.
- **A point is no name that the claim binds.** Around a claim about numbers, a point that an atom binds or changes
  (the variable of an integral, what changes along one by parts and its rate, a slot) is refused before the other
  tests of points: "a point of a premise is no name that the claim binds, as the variable of an integral: name it
  apart". It would be sound, as a point stands for any number, but the words would bind t twice: "at every point t"
  and "... dt". For the same reason a point is no unknown or argument of a motion that defines numbers, which its
  words bind ("motion top of (y1, v1)", "low.m of (u2, t2) is the greatest number that z is not below"): "a point of
  a premise is no unknown or argument of a motion that defines numbers: name it apart", asked next, of `own` in
  `_Steady`. That covers a plain definition and a least or greatest over a window, with the clock; ADR 146 refuses one
  that holds a field as the file is read. A motion still takes a point that is the variable of a plain integral, or a
  name of a plain definition, as before this record: its words bind the name twice too, and changing that is outside
  this record. For a claim about numbers the prover
  says a point that the claim names in the checker's words, "a point of a premise is in no other part of the
  statement", and not those of a motion claim.
- **Numbers the same for all.** `_ask_numbers` asks a list member to be fixed only in a motion. Around a claim about
  numbers with a premise, each number and each member of its lists is steady in the claim inside: "a number that
  same_for_all is made of is one number of the claim inside: not a point of a premise, a coordinate, or a name that
  the claim binds". Else "there is a number C, made of k alone" could stand above "at every point k". A member that
  is the rate of what changes along an integral by parts is such a name: the checker drops it from the steady set,
  and the prover asks it too, after "a number, or what it is made of, runs inside an integral" for the parameter
  and what changes.
- **Readers of a claim about numbers.** `use` (and so `each_n` and `repeats`, which go through it) refuses one with a
  premise: "a claim that takes a premise at every point is used by no other statement, so far". `Placed` lets a jet of
  a claim about numbers stand for any formula, so `F(x) := u` would give `eps^2 - u^2 >= 0` for every u. A refutation
  ("a refutation names a claim that takes a premise at every point: an exact point gives no field") and a side of a
  question ("a side of a question takes no premise at every point, so far") refuse one too. These two are defence
  alone: a refutation's atoms are plain and a question holds no jet, each compares claims term for term, so the claim
  names no field, and the example check makes "for every F that meets P, Q" the same as Q there. They keep a later
  change of those rules from opening a hole, and cost nothing.
- **The field line.** It says ", defined at every point" for a claim about numbers that takes a premise, and under
  one choice when any claim takes one: F is one function on every point. Without a premise a jet in a claim about
  numbers is a free number at its arguments (ADR 146), and the line is as before. No statement taken before prints
  otherwise ([ADR 71](0071-one-statement-prints-one-text.md)).
- **The instance of a stated claim.** A stated `show` under premises keeps the prover's checked instance. Each jet of
  a goal is worked out from the examples of the premises: the example of its field differentiated by its index, at its
  arguments at the instance, exactly; a bound is the conjunction of its partials there. The example must meet what is
  given exactly, as before. It is the only check that what is given can be met, as the second checker never
  witnesses the given of an open statement. A goal with a number of a motion that defines numbers and holds a field
  keeps the refusal of [ADR 126](0126-numbers-a-motion-defines-in-claims.md): no case works such a number out.
  Part 2 of [ADR 153](0153-the-prover-writes-higher-orders-of-defined-numbers.md), proposed, changes this: the example
  still meets what is given exactly, and such a goal is not worked out there.
- **The prover asks what the checker asks.** `prover.core.premises._ask_steady` asks (a) to (e), in the checker's
  words, which it imports, for a claim about numbers, and `_ask_one_number_inside` the list members of
  `same_for_all`. One table of cases in the tests runs each through both and asks for one refusal in one text.

## Why it cannot let a false claim be checked

The claim is: for every value of its steady numbers that meets what is given, and every field of the declared order
that meets every premise at every point with those values, each claim holds with each jet the field's derivative at
its arguments.

1. **One proof, one field.** Fix such values and such fields. A proof may use what is given (true here), the steps of
   arithmetic, and `at_point` and `differentiated`: a premise at a point that the proof names, once each claim of
   `where` is shown there, and differentiated only where `where` is open (ADR 114). Jets at two arguments that differ
   are independent, which only asks for more. So the claim holds. ADR 113's argument ran this at each moment of a
   motion; here there is one moment.
2. **The invariant of ADR 113, "Found later".** A step that holds for every value of its atoms that meets the facts
   it uses is true of a premise only where each of its numbers but its points is the one value that the statement
   speaks of. Inside `increases` over eps, or between the ends of an integral over eps, eps runs, and `F(y)^2 <=
   eps^2` read there would be said of every eps of an interval with F fixed, which is false. `points._premise` refuses
   it: "a premise at every point is about one value of each of its numbers: it is not read where one of them runs".
   No set of steady numbers could do that, as the runner of `increases` is any plain unknown that the proof picks.
   The points may run.
3. **"One number" is honest.** A steady number is not a point, so "at every point" ranges over the points alone; not a
   coordinate, so an example "polynomial in its coordinates and steady numbers" is not ambiguous; not a definition's
   own unknown or a slot, each bound in its own atom; not a name that an integral binds, which would mean nothing
   outside it. Each is universally quantified outside the field.
4. **The premises can be met.** The example check is as before, and asks nothing of the rule: one polynomial field
   meets every premise for every value that meets what is given, by proofs that read no definition and nothing that
   moves. What is given names no field. On the shown path the exact witness of what is given is one case of it; on
   the stated path that is the prover's instance.
5. **No reader loses the premises.** `use` refuses them, so `Placed` never puts a formula in for a jet of such a
   claim. Links, methods, sides of `goes` and cited statements read motion rules alone.
6. **Definitions that hold the field** (ADR 146). A premise holds no defined number, is at none of a definition's
   unknowns (ADR 146 rule 3, and for a plain definition the test of points), names none (the steady set), and its
   example proofs read no definition.
7. **Inside `same_for_all`**, ADR 122's argument as written, with 1 to 6 for the statement inside, and each list
   member one steady number of it.

New trust: none beyond ADR 113's, with its guard of runs.

## Work

Every new charge runs only with premises: `_steady` spends 10 for each atom, once for the premises and once for the
list members of `same_for_all` around a claim about numbers that takes one; the member test 10 for each member. The
refusals of `use`, `refutes` and a side test an empty list and spend nothing; the field line is a boolean. A program
that uses no premise around a claim about numbers spends what it spent: the tests pin a `show`, a `lasts` with a
premise, a `same_for_all` around a `lasts` with a premise, and an `increases` with no premise, and the 167 programs of
wave 6 give the same words and the same work as before. What the feature itself charges is pinned too: 4,806 units
for the small push's power, and 9,428 for one constant for every small push, where `_steady` runs twice and the
member test once.

## Kinds

No atom kind, `Statement` field, file field or step is added. `_binders` is a new walk over kinds: it names
`integral`, `open` and `partials`, gives nothing for every other kind of `_KINDS_READ`, and refuses a kind it does
not know, as ADR 147 asks. A least or greatest over a window, which comes later, has to be named there when it
merges: until then it is refused, so nothing is missed in silence.

## What is not done

- **The instance of a goal with a number of a motion that defines numbers and holds a field.** Here it stays refused
  by `meets`. With order K for such definitions, the example could still meet each given exactly while only those
  goals are not worked out at the instance; never by skipping the instance under a premise. Part 2 of
  [ADR 153](0153-the-prover-writes-higher-orders-of-defined-numbers.md) proposes that, and needs the maintainer's yes.
- **Using such a claim elsewhere**, even with the same premises: that needs premises matched word for word, as
  `_ask_inherited` does, and `Placed` held to the same jet for every field the premises name.
- **A field chosen around a `show`**: ADR 121's argument with a witness premise in a claim about numbers, later.
- **Premises around `partials` (residual words), `cases`, `each_n`, a question**, and a `given` about a field beside
  a premise (ADR 113, kept). The prover searches for no `at_point` inside a proof of a bound (ADR 147): a shown bound
  at points needs a written proof.

## Decided against

- **Skipping the instance** of a stated claim under a premise that the prover cannot check: it removes the only check
  that what is given can be met, so a posted claim could rest on a given that nothing meets. A numeric instance would
  trust a numeric method that the prover does not have. Part 2 of
  [ADR 153](0153-the-prover-writes-higher-orders-of-defined-numbers.md) reverses half of this: the example is still
  asked and checked against what is given, and only the goals that no case can work out are not worked out.
- **A `fixed` list for `show` in the file.** `_check_numbers` refuses one, and the words would say "x never changes".
- **Every unknown steady.** A coordinate would make the example ambiguous; a definition's own unknown or a slot would
  be read as a free number.
- **The steady set as the guard of runs.** The runner of `increases` is chosen by the proof, not bound by the
  statement, so no set worked out from the statement rules it out.
- **The rate of a by-parts integral as steady.** It was proposed that a steady number in such a rate, as eps in
  `eps * t`, stay steady. The reader takes no such rate: each unknown that changes along an integral by parts changes
  at one other unknown, which is any continuous function there (`atom_reader._check_motion`), and so bound, as
  `frees._Frees._made` counts it.
- **A bound in a way of `goes` first.** Every reader of ways would have to learn it, and these bounds are at points.

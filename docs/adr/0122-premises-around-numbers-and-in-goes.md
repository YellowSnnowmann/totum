# 122. Premises around numbers the same for all, and in how a motion goes

- **Status:** Accepted
- **Date:** 2026-12-23

## Context

A claim common in physics joins "there is a number" with "for every push":

> There is a number C, made of the stiffness k alone, such that for every push F with |F| <= eps at every point, each
> motion of x' = -k x + F(x) that starts in C x^2 < 4 eps^2 stays there.

[ADR 110](0110-numbers-the-same-for-all.md) says "there is a number C, made of k alone". [ADR
113](0113-what-holds-at-every-point.md) says "for every field F with these properties". [ADR
121](0121-fields-known-to-exist.md) joined them when the word chooses a field. With numbers alone the claim could not
be said: the prover put the premises around a numbers-only `same_for_all` on the statement around it and refused them
there, and the reader refused premises in the statement inside unless a field was chosen. That refusal guarded a real
hole. The driver checks the premises only of the statement that the file gives it, which is the one around, and
`_check_same_for_all` checked those inside only when a field was chosen. A premise inside that nobody checks could be
`F(y)^2 + 1 <= 0`, which no field meets, and then anything follows.

Separately, `goes` ([ADR 111](0111-what-a-motion-does-for-the-rest-of-its-life.md)) took no field and no premise, only
because it was built beside fields. So a claim "for every push with these properties, each motion goes one of these
ways" was a `tells`: exact starts only, and no assumption about the whole future.

## Decision

### Premises around numbers the same for all

A `with everywhere(...)` block may stand around a `same_for_all` that chooses numbers alone. A decay with any push of
size eps stays in one band, with C made of k alone:

```python totum
x, k, eps, C, y = (unknown(n) for n in ("x", "k", "eps", "C", "y"))
F = field("F", "1", of=[y], order=1)
SMALL = everywhere([F(y) ** 2 <= eps**2], at=[y], example=[(F, 0)])


@theorem
def one_band_for_every_small_push():
    with given(k > 0, eps > 0, C > 0), SMALL:
        return same_for_all(
            [(C, k**2)],
            of=[k],
            show=lambda: lasts([(x, -k * x + F(x))], [4 * eps**2 - C * x**2 > 0]),
        )
```

The checker says:

```text
k never changes
given: k > 0
there is a number C, made of k alone, with which C > 0, and all that follows is so
field F of (y) through order 1, defined at every point
at every point y: eps**2 - F(y)**2 >= 0
x changes at the rate -x * k + F(x)
eps never changes
given: eps > 0
at first: -x**2 * C + 4 * eps**2 > 0
so, from then on: -x**2 * C + 4 * eps**2 > 0
```

It is so: for p = 4 eps^2 - C x^2 with C = k^2, p' + k p = k (k x - F)^2 + k (4 eps^2 - F^2) >= 3 k eps^2 > 0.

- **Where the premises live.** In the statement inside, as ADR 121 puts them. The statement around takes nothing at
  every point, shown or stated: its rule is not a motion's, and the proofs that use a premise (`at_point`,
  `differentiated`) are proofs of the statement inside. The prover now writes `everywhere=()` on the statement around
  always.
- **Which premise is what.** ADR 121's split is kept as it is. A premise that names a chosen field or a chosen number
  is claimed; any other is taken for true and needs its example. With numbers alone nothing may be claimed at every
  point: a premise that names a chosen number is refused, with "say what is claimed of the numbers in `given`". So
  is one that names a chosen number and a field, as `F(y)^2 <= C eps^2`, or C only inside an argument, as
  `F(C y)`: that would be a premise about C, which neither ADR 121 nor this one takes. The same bound is said through
  one more fixed number, below. A premise that names a list member and a field, as `F(y)^2 <= k`, is taken for true:
  it prints after the "there is" line, and C reads k, not F.
- **The example proofs take what is given but the formulas.** They take what is given of the lists, what is claimed
  of the numbers, and the rest, and the `where` of the premise, and not `C - k^2 == 0`, with numbers alone and with a
  field chosen. So a stated goal and its proof pass one check, and the check says what the words say: the premises
  can be met for every value of the numbers that meets what is claimed of them. An example may name a chosen number,
  as any fixed unknown: `example=[(F, C)]` meets `F(y) >= 0` by the claimed `C > 0`.
- **The words.** As ADR 121: what is given of the lists, the "there is" line, then the rest of the statement inside,
  which starts with its fields and premises. No line of a statement without premises changes ([ADR
  71](0071-one-statement-prints-one-text.md)), and no new phrase is needed.
- **The prover** refuses what the checker refuses: a premise around the word that names a chosen number with numbers
  alone (its own message), and the same of a block opened inside `show`, which it asks of the statement inside after
  `show` ran. It asks each example again from what is given but the formulas, as a block opened inside `show` was
  checked while the formulas were given, and says so when the example fails there ("... from what is given but the
  formulas of the numbers ..."). It writes the example proofs without them.

**The epsilon-delta form.** "For every eps > 0 there is delta > 0, made of eps alone, such that every push with
F^2 <= delta keeps the motion within eps" names delta in a premise, which is refused. It is said through one more
fixed number d, with the premise `F(y)^2 <= d` and the given `delta - d >= 0`:

```python totum
x, eps, delta, d, y = (unknown(n) for n in ("x", "eps", "delta", "d", "y"))
F = field("F", "1", of=[y], order=1)
PUSH = everywhere([F(y) ** 2 <= d], at=[y], example=[(F, 0)])


@theorem
def epsilon_delta_through_one_more_number():
    with given(eps > 0, delta > 0, d >= 0, delta - d >= 0), PUSH:
        return same_for_all(
            [(delta, eps**2 / 4)],
            of=[eps],
            show=lambda: lasts([(x, -x + F(x))], [4 * d - x**2 > 0]),
        )
```

```text
eps never changes
given: eps > 0
there is a number delta, made of eps alone, with which delta > 0, and all that follows is so
field F of (y) through order 1, defined at every point
at every point y: d - F(y)**2 >= 0
x changes at the rate -x + F(x)
d never changes
given: d >= 0 and delta - d >= 0
at first: -x**2 + 4 * d > 0
so, from then on: -x**2 + 4 * d > 0
```

It reads: for every eps > 0 there is delta, made of eps alone, such that for every d <= delta and every push with
F^2 <= d, a motion that starts in the band stays there; with d = delta that is the form above. It is sound:
`delta - d >= 0` names delta and d, which is not in the list, so it is a given of the rest, taken for true and printed
after the "there is" line, as ADR 110 takes every such hypothesis. The premise names d, a fixed number of the rest;
its example meets it from `d >= 0`, and the witness meets every given. With x' = -x + F(x) and p = 4 d - x^2,
p' + p = (x - F)^2 + 4 d - F^2 >= 3 d >= 0.

### Fields and premises in `goes`

`goes` joins the motion rules that take a field. Its rates and ways may have jets, it may sit in `everywhere` blocks,
and it takes their premises, with an example, as `tells` does. The pushed decay, from every start:

```python totum
x, x0, eps, y = (unknown(n) for n in ("x", "x0", "eps", "y"))
F = field("F", "1", of=[y], order=1)
SMALL = everywhere([F(y) ** 2 <= eps**2], at=[y], example=[(F, 0)])
rates = [(x, -x + F(x))]
inside = ending("it stays in the band", says(always=[4 * eps**2 - x**2 > 0]))
far = ending("it starts far out", says(always=[x0**2 - 4 * eps**2 >= 0]))


@theorem
def decays():
    with given(eps > 0), SMALL:
        return lasts(rates, [4 * eps**2 - x**2 > 0])


@theorem
def far_out():
    with given(eps > 0), SMALL:
        return lasts(rates, [], never_falls=[x0**2 - 4 * eps**2 >= 0])


@theorem
def from_inside():
    with given(eps > 0, 4 * eps**2 - x0**2 > 0), SMALL:
        return goes(rates, [x == x0], [inside], by=answers(inside, [decays]))


@theorem
def from_far():
    with given(eps > 0, x0**2 - 4 * eps**2 >= 0), SMALL:
        return goes(rates, [x == x0], [far], by=answers(far, [far_out]))


@theorem
def every_pushed_decay_stays_in_the_band_or_starts_far_out():
    with given(eps > 0), SMALL:
        return goes(
            rates,
            [x == x0],
            [inside, far],
            by=either_fixed(4 * eps**2 - x0**2 > 0, from_inside, from_far),
        )
```

The checker says, of the last:

```text
field F of (y) through order 1, defined at every point
at every point y: eps**2 - F(y)**2 >= 0
x changes at the rate -x + F(x)
x0, eps never change
given: eps > 0
at first: x - x0 == 0
for each motion from such a start, it goes one of these ways, which is then true of it:
the way 'it stays in the band' says that all of this is so
from the start on: -x**2 + 4 * eps**2 > 0
the way 'it starts far out' says that all of this is so
from the start on: x0**2 - 4 * eps**2 >= 0
```

- **Why it is sound, part by part of ADR 111.** Each way is shown by `joined` parts, which `_say` already hands the
  premises and the examples: a `joined` with a field argues for every motion of every field that meets its premises
  (ADR 112, 113). A split of the fixed numbers is the excluded middle of one comparison, for each field. A split by
  the whole life of a claim P is the excluded middle along each motion of each field, and P with a jet has a value at
  every moment, as a jet at arguments with a value has one. An assumed `always` or `once` is a fact about each motion
  of each field that meets it. None of it reads that a start has one motion, and the order rule of ADR 112 (a field
  in a rate has one order more than its derivatives there) holds for `goes` as for every motion rule.
- **Rule 1: the numbers of a way and of an assumption.** `_check_premises` reads what each assumption says, and puts
  the `some` and `for_each` numbers of each way and assumption among what a point may not be. A premise names no
  such number, as it is not fixed: "for every F with |F| <= d", with d a number that each motion has, would be
  another premise for each motion.
- **Rule 2: a side takes no premise that is not here.** Each premise of a side of `either` or `either_fixed` is one
  here, word for word: its points by name, its `where` and its claims by the names in them, and each jet by its field,
  order, index, coordinates and arguments. A side is true of every field that meets its premises; with more, or
  others, it would say nothing of the fields here that miss one. A side with fewer premises, or none, is taken.
- **Rule 3: the numbers of a split are not points.** The number of `bounded` or `for_good`, and `after`, is not a
  point of a premise: a side's assumption would speak of a name that the premise says is any number.
- **A split on fixed numbers names no field.** `either_fixed(F(0) >= 0, ...)` would split each field, and not the
  fixed numbers, as the words say. Refused, in the prover and the checker.
- **A limit of a way's proof is not a point** of a premise, which is in no other part of the statement (ADR 113). This
  holds for `tells` too.
- **`same_for_all` may choose a field around `goes`.** ADR 121 refused it only as `goes` took no premise. The witness
  premise is one more premise of the `goes`.
- **The prover** asks what the checker asks: `goes` takes a field; a premise names no number of an ending, a way, or
  an assumption ("what holds at every point names a number of an ending, a way, or an assumption ..."), and no point
  of one is in them; a side's premises are taken here, by the same `everywhere` block, as for `goes_by`; the number
  of a split is no point; `either_fixed` is not split by a field.

Numbers alone around a `goes` with a premise, stated, in the form of a goal: a damped oscillator under any push of
size eps, for each motion that stays where x >= -1, keeps its energy under one constant made of k alone.

```text
k never changes
given: k > 0
there is a number C, made of k alone, with which C > 0, and all that follows is so
field F of (y) through order 1, defined at every point
at every point y: eps**2 - F(y)**2 >= 0
x changes at the rate v
v changes at the rate -x * k - v + F(x)
x0, eps, v0 never change
given: eps > 0
at first: x - x0 == 0 and v - v0 == 0
for each motion from such a start that goes as follows:
assumed: all of this is so
from the start on: x + 1 >= 0
each such motion goes one of these ways, which is then true of it:
the way 'its energy stays under' says that all of this is so
from the start on: -x**2 * k - v**2 + k * x0**2 * C + eps**2 * C + C * v0**2 >= 0
```

## The file

No new field. The statement inside `same_for_all` may now hold `everywhere`, `examples`, and `examples_shown` with
no `chosen_fields`; then `field_choice` and `field_claimed` are absent, as before. The statement around holds none of
them. A `goes` may hold `everywhere`, `examples`, and `examples_shown`, and jets in its atoms. Every file that a
released version wrote means what it meant, and one that was refused may now be taken. A file of ADR 121 whose example
proof took the formula of a number is now refused; ADR 121 is in no release yet (it is not in v0.11.0), so no
released file is, and `FORMAT` stays.

## What the second checker asks

Around numbers, in `_check_same_for_all` and `_check_open_same_for_all`:

1. The numbers and formulas, as before.
2. `_ask_numbers`, on both paths: with no field chosen, no premise of the statement inside is claimed.
3. `defined` and `claimed` as before, in a run that has no premise, so an `at_point` step there is refused, and that
   may take only what is given of the lists.
4. If the statement inside has premises, `_check_premises` of it, for numbers alone as for fields, with the example
   proofs taking what is given but the formulas.
5. The statement inside by its own rule, then the exact witness, as before.

In `goes`: rules 1 to 3 above, in `_check_premises`, `_side` and `_sides`; the jets of `either_fixed`; the limits of
`_say`. `_check_goes` itself is unchanged.

## Why it cannot let a false claim be checked

Take values of the lists that meet what is given of them. Each formula has a value there, by `defined`, which uses no
premise; let each number be it. It reads its list alone, as a formula takes only unknowns, whole numbers and one-overs
of its list, and no jet; a list member is fixed, so it is never a point of a premise nor an axis; and what is given is
about no field when there are premises. So C is one number for every field and every value of the rest. What is
claimed of the numbers is true there, by `claimed`, which uses no premise and none of the rest of what is given. Now
take any fields that meet the premises, and any values of the rest that meet the rest of what is given. All that the
statement inside is given holds, the formulas too, and so do all its premises. It is true of every field that meets
its premises (ADR 112, 113, and for `goes` the parts above), so it is true here. That is what the words say. The
exact witness meets every given, the formulas too, so it meets the givens less the formulas, and there the example
meets every premise: the statement is not true for want of a field or a case. No statement reads it.

The breaks that the review of the design listed are each a test that tampers with a written file, with its message:
in `tests/test_premises_around_numbers.py`, a premise that no field meets inside (its proofs forged, dropped, or one
too many; numbers alone, stated, and with a field chosen); a premise that names C and its list, C and a field, or C
inside an argument, on both paths, with `examples_shown: [[]]` given on purpose; a claimed or defined proof with an
`at_point` step, or that takes the rest of what is given; an example proof that takes the formula; premises on the
statement around; a list given that names a jet; a list member or a number as a point; what is taken for true of C and
a jet alone; and a link placed so that its premise names C; the epsilon-delta form through d is taken. In
`tests/test_goes_with_fields.py`: a premise point that is an assumption's `some` or `for_each`; a premise that names a
number of a way or an assumption; an example that names a way's number; a side with a stronger premise, a premise at
a point of another name, or a field of another order, for `either` and `either_fixed`; a split number or `after` that
is a point; a split on a jet; a limit that is a point; an assumption that names a chosen field and nothing that moves;
a field in a rate without its order; a field in the rates of a `tangent`; a `goes` as a link or as the method of
`goes_by`; and sides that take the witness premise of a chosen field by hand, taken with the same witness and refused
with another.

It does not guard against a goal that says little through a hypothesis, as ADR 110 and 121 do not. Nor against an
assumption, or a `throughout`, that names a field and nothing that moves, as `F(0) - 2 >= 0` beside `F(y)^2 <= 1`:
it leaves no field, so the statement says nothing, which is true. That is the class of an assumption that no motion
meets, which ADR 111 accepts and prints, and of `lasts` with such a `throughout` today. For a chosen field it is
refused (ADR 121).

## What was decided against

- **Premises on the statement around, checked by the driver.** The proofs that use them are proofs of the statement
  inside, and ADR 121 already put them there. Two homes would need two rules for which one a proof may read.
- **A premise that names a chosen number** (the epsilon-delta form written directly: "there is delta, made of eps
  alone, such that every push with |F| <= delta keeps the motion within eps"). It would change ADR 121's split, by
  which such a premise is claimed, and it is refused with the message above. The same bound is said through one more
  fixed number d, as shown under the decision: a given of the rest that names delta is a hypothesis, as ADR 110 has
  always taken one. Refusing such a given beside a premise would refuse ADR 110's hypotheses too, and soundness does
  not need it.
- **Letting a formula read a field.** Then C could stand for F(0), and "there is C, made of k alone, for every F" would
  print what is not so. "For every F there is C" is another claim, with C in a way's `some`, and is already sayable.
- **Taking the formulas in the example proofs.** Sound, but a stated goal and its proof would pass different checks.
- **A side of a split matched by what its premises imply.** A side with a weaker premise (|F| <= 2 where here
  |F| <= 1) would be sound, but word for word is the strictest form that ADR 113 has, and the prover matches by the
  block.
- **`goes` with premises but no field in its rates.** Half the use is a push in the rates.

## What is not done

- **A claim about the numbers alone at every point** with no field chosen, as "at every y, C y^2 - k y + 1 >= 0". It
  would need `field_claimed` without a field. It is refused with a message that says to put it in `given`.
- **A premise that names a chosen field and something outside its list,** and one that names a chosen number and a
  field: refused, as in ADR 121.
- **A whole power or a whole number in a premise,** as |R| <= C p^N. [ADR
  123](0123-whole-numbers-in-premises.md) takes them.
- **A premise about a way's or an assumption's number,** which differs from motion to motion.
- **`lasts`, `happens`, `hits`, `joined` cannot be stated** (`stated` takes `show`, `tells`, `goes`), so a goal of this
  form is a `tells` or a `goes`.
- **A field in the rates of a `tangent`:** refused, as a tangent needs smooth rates with no field (ADR 116). A `goes`
  with a tangent and a premise, with no field in its rates, is taken.
- **A side that takes the witness premise of a chosen field.** The prover writes a split of a `goes` around which a
  field is chosen when each side takes no premise, or a block that is opened around the word. It cannot write a side
  that takes the witness premise: that premise is made afresh inside `show`, and a side is matched by the same block.
  The checker takes such a side written by hand, word for word, as a `goes` for the one field W, and refuses one with
  another witness.
- **A stated statement has no witness check,** so a given that cannot be met makes its example proofs vacuous. That is
  so of every stated statement with premises (ADR 113), and a stated goal rests until it is shown, and then gets one.
- **The site** does not show premises around numbers alone, nor in `goes`, differently from others.

## Consequences

- `certificates/same_for_all.py` checks the premises of the statement inside with numbers alone, and refuses claimed
  ones there; `premises.py` takes the givens that the example proofs may use, and reads what `goes` assumes;
  `rules_goes.py` matches a side's premises and keeps split numbers off the points; `core.py` lists `goes` among the
  rules that take a field; `statement_reader.py` drops its refusal.
- In the prover, `language/theorems.py` asks the premises inside, `prover/motion.py` takes a field in `goes` and asks
  its premises, `motions/goes.py` asks a side's premises, and the writer leaves the formulas out of the example proofs.
- The messages that list the rules that take a field now end in `tells, goes`.
- The tests are in `tests/test_premises_around_numbers.py` and `tests/test_goes_with_fields.py`.

# 110. Numbers that are the same for all

- **Status:** Accepted
- **Date:** 2026-12-22

## Context

A statement says something for every value of its unknowns. So it could not say "there is a number C, made of k
alone, such that every motion of the spring `x' = v, v' = -k x` keeps `x^2` below `C (x0^2 + v0^2)`". Two claims came
close, and each said another thing:

- with the formula written in, as `x^2 <= (1 + 1/k) (x0^2 + v0^2)`, it names one C, and says more;
- with `some=[R]` in an ending of `tells`, R may be another number for another start, and it says less.

`there_is_by` says that there are values, but only of one comparison, and its words print the witness (`witness:
y = x + 1`). Two proofs with two witnesses print two statements, so a goal could not be stated before it is shown
([ADR 71](0071-one-statement-prints-one-text.md), [ADR 74](0074-state-a-piece-so-a-plan-is-checked.md)).

Claims of this form are common wherever a bound holds for a family of motions: one constant for every start, a
threshold, epsilon and delta for two motions that start close ("for every eps there is delta, made of eps alone,
such that two motions that start within delta stay within eps"), and a start that exists ("for every delta there is
a start within delta of a rest point whose motion leaves").

## Decision

**A word `same_for_all(numbers, of=..., show=...)`.** There are values of `numbers`, each made of the unknowns of
its own list alone, with which what `show` says is so.

```python
@theorem
def one_bound_for_every_start():
    return same_for_all(
        [(C, 1 + 1 / k)],
        of=[k],
        show=lambda: joined(
            [it_keeps_its_energy],
            spring,
            start=[x == x0, v == v0],
            always=[C * (x0**2 + v0**2) - x**2 >= 0],
        ),
    )
```

- `numbers` pairs each number with its formula. Inside `stated` they are the numbers alone, and `show` states its
  claim, so a goal can be stated first and shown later in the same words.
- `of` is one list for all of them, or a pair of each number with its own list, as `[(delta, [eps, T]), (zeta,
  [eps, eta])]`.
- `show` is a function that says one claim with `show`, `lasts`, `happens`, `hits`, `eventually`, `settles`,
  `joined`, or `tells`. It runs with `number == formula` given for each number. The word takes the one statement
  that it made, and keeps a new statement in its place, so the one with the formulas is never printed.

**Its own rule, with the statement inside.** The statement `same_for_all` has the statement that `show` made in
`inner`, with the same atoms, and each number with its list in `chosen`. Its proof has `choice` (each formula, and
the place of its given in `inner`), `defined` (a proof that each formula has a value) and `claimed` (a proof of
each claim about the numbers). These names keep clear of the `witness` of a statement and the `values` of `lasts`.
The rule table of `driver.py` hands the rules to `_check_same_for_all`, which checks `inner` by its own rule.

**What is given, split three ways.**

- A given that names no number, and nothing but what the lists hold, is *given of the lists*: `k > 0`. So are the
  declared bounds of what the lists hold.
- A given that names numbers, and nothing outside their lists, is *claimed*: `C > 0`, or `x0^2 + v0^2 <= delta^2`
  for a start that is said to exist. So is the declared bound of a number. Each is shown with the formulas put in.
- Any other given is taken for true with the rest: `(x0 - y0)^2 < delta^2`.
- What is taken for true of a motion outside `given` (`throughout`, `start`, the `when` of an event) and names a
  number has to name something that moves. Otherwise it is said of the numbers alone: with C = 0,
  `throughout=[C k - 1 > 0]` would make the statement say nothing. So does the comparison of `first`
  ([ADR 109](0109-moments-by-a-deadline-and-the-first-one.md)), as the moment is taken to be one at which it is so:
  with c = -1 hidden, `first=c >= 0` names a moment that never comes.
  The check reads only which names a formula has, and not whether the number is in it in the end. So a factor
  that cancels gets past it: `first=c * (x**2 + 1) / (x**2 + 1) >= 0` names x, and is taken. The statement is
  then empty for a bad choice of c, but it is still true, as every statement of this word is: the check is
  against a goal that says nothing by mistake, not against one that is false.

**The words.** First what the lists hold, and what is given of them; then the numbers, with what is claimed of them;
then the rest, as the statement inside says it, without the formulas:

```text
k never changes
given: k > 0
there is a number C, made of k alone, with which all that follows is so
x changes at the rate v
v changes at the rate -x * k
x0, v0 never change
at first: x - x0 == 0 and v - v0 == 0
so, from then on: -x**2 + x0**2 * C + v0**2 * C >= 0
```

With claims: "there is a number delta, made of eps alone, with which delta > 0, and all that follows is so". With
lists of their own: "there are numbers delta, made of eps, T alone, and zeta, made of eps, eta alone, with which
...". With an empty list: "there is a number B, the same for all of this, with which ...". The bounds of what the
lists hold are said as given, and those of a number as claimed, whether or not a proof used them.
In `tells` what the lists hold is said to be fractions, and the numbers are not: each is one, as it is made of
fractions by sums, products, and divisions, so the words say less than is so, and nothing false.

**What the second checker asks.**

1. A number, and each unknown of a list, is a plain unknown that is one number for all of the statement: fixed in
   the motion if there is one, not where something settles, not a name that runs inside an integral or an axis of a
   field. A list holds no number. Each number is named by more than its formula.
2. A formula is made of the unknowns of its list alone, by sums, products, and divisions. Every atom that it is
   made of, all the way down, is asked of, and not only its unknowns. The given at its place in `inner`, less the
   number less the formula, vanishes: it is the formula wherever all of its atoms have a value.
3. Each formula, and each atom of its given, has a value wherever what is given of the lists holds: `defined` has a
   proof from that alone. So the given may be written in any form whose difference vanishes and whose atoms have a
   value there, as `(C k - k - 1) / k` for `C == 1 + 1/k`. It may not say more: `(C - 1) k / k == 0` would let the
   proof inside take `k != 0` for true, and print a claim that is false at `k = 0`.
4. Each claimed given, with the formulas put in, and the bound of each number, is shown from what is given of the
   lists alone: `claimed` has a proof of each, the bounds first. Each number is a plain factor of such a claim.
5. The statement inside is checked by its own rule, with the formulas among what it is given. Nothing is added.
6. Its exact witness gives a value to all but the numbers. The checker works each number out from its formula
   there, and asks every given to hold at that point.

**No statement reads one.** `use`, `joined`, `goes_by`, `refutes`, `handed_over`, `comes_back`, laws, and the
prover's `using`, `where`, and reductions refuse a theorem that shows numbers the same for all, shown or stated.
Read as the statement inside, a number would stand for any formula: the stated piece "there is C, made of k, with
`C k - 1 >= 0` where `k > 0`", used with `C := 0`, gives `-1 >= 0`. In the second checker each rule that reads
another names the rules that it reads, and none names this one.

**Stated.** `stated` takes `same_for_all` around a `show` or a `tells` that is stated. An unproved goal's
`@theorem(example=...)` gives the numbers values too, and is checked against the statement inside.

## Why it cannot let a false claim be checked

Take values of what the lists hold that meet what is given of the lists. By 3 each formula has a value there; let
each number be it. A formula reads its own list alone, so two cases that agree on that list give it one value: the
number is the same for all, as the words say. By 4 what is claimed of the numbers is true there, and so are their
bounds. Now take any values of the rest that meet the rest of what is given. Then all that the statement inside is
given holds, the formulas too: by 3 each given has a value there, and by 2 it then says the number is its formula.
So it is true by 5. Its proof knew nothing of a number but that given, and could take it for true whole, as 3 gives
each of its atoms a value wherever what it rests on holds. What is given of the
lists is printed before the numbers, and the words claim the numbers only where it holds. In `tells` a formula
adds, subtracts, multiplies, and divides fractions, so each number is a fraction, as the words of a method say of
what it reads. By 6 what is given can be met, so the statement is not true for want of a case. No other statement
reads it.

It does not guard against a goal that says little through a hypothesis: "there is C such that for every S with
`C S >= 1` ..." is true with C = 0. Its words print that hypothesis as given.

## What was decided against

- **Changing `there_is_by`.** It is about comparisons, and its words print the witness. Taking that out would change
  the text of every statement that uses it.
- **Quantifiers in a row.** Lists say more: what each number may not be made of, also when two numbers lean on two
  lists that cross. That is harmless with the formulas given.
- **Finding the numbers by search.** Not finding one proves nothing, and the second checker searches for nothing.
- **A number defined as "the least with ..." or as a limit.** A number of this word has a formula.
- **`some=` on each word.** In an ending of `tells`, `some` already means a number for each start.
- **Reading the statement inside, as other rules read statements.** That is the break above.

## What is not done

- **A formula is made of sums, products, and divisions alone, so far.** No root, pi, `exp`, `log`, wave, field,
  floor, least, or integral, which are refused with a message, and no whole number that is not in its list. A whole
  number may be in a list (added later, with [ADR 108](0108-whole-numbers-in-motions.md)): it is one of what the list
  holds, a fraction, and fixed in a motion. The number itself is a plain unknown. Then the line that says which unknowns are whole
  numbers is printed first, before what the numbers are made of. Where no list holds one, it stays inside, where
  it was. Each number is then exact at an exact
  point, and the checker works it out exactly at the witness, and so does the prover in each case that it tries.
  For a root or `exp`, a point that met `C == exp(L T)` would need e to a rational power to be rational: the checker
  would have to enclose each formula at the point and check the other givens against the enclosures, and the
  prover's search of cases would have to do the same. In `tells` the rule stays as it is whatever is added, as a
  method reads its numbers as fractions.
- **A list holds no number, so far.** A number cannot be made of an earlier one: write out what that is made of.
- **What is claimed of the numbers is shown from what is given of the lists alone,** and not from what was claimed
  before it. Each number in it is a plain factor, outside a root, a division, or another atom, so that its formula
  can be put in for it.
- **What is given of all the lists is taken together.** A formula's value, and each claim, may rest on what is given
  of any of the lists. That is sound, as all of it is printed before the numbers. A proof that rests on less passes.
- **No statement builds on one.** A later change may let a number stand only for itself, inside a reader that is
  itself numbers the same for all, with lists at least as large.
- **Only `show`, `tells`, and `goes` can be stated,** as for `stated` without this word. So a goal about a motion
  can be stated only as a `tells`, for exact starts, or as a `goes`, and a goal of `lasts`, `happens`, or `joined`
  cannot be stated yet.
- **Around `goes`** ([ADR 111](0111-what-a-motion-does-for-the-rest-of-its-life.md)), added later. The argument is
  the same: `goes` speaks of motions in which the fixed numbers never change, so a number made of the lists is one
  number for every motion. What is assumed of each motion and names a number names what moves too, as `throughout`
  does: `always C <= 0` with a hidden C = 1 would leave no motion. With `exact`, a formula is held as in `tells`. A
  side of `either` or `either_fixed` stays a plain `goes`, with the formula among what it is given: it prints the
  formula, but it is a step on the way.
- **Premises at every point,** added later ([ADR 122](0122-premises-around-numbers-and-in-goes.md)), stand around
  the word and are in the statement inside, which checks them with their example. None names a number. A bound that
  a number puts on a field is said through one more fixed number d, with `delta - d >= 0` given: a given of the rest
  that names a number, which this rule takes as a hypothesis, printed after the "there is" line.
- **No cases are taken inside `show`,** and a comparison that a program asks there says a claim of its own, which
  is refused as a second one. A choice that rests on a formula, as a root written by its sign, is asked again
  without the formulas, and refused if it does not hold then. Take cases, and ask comparisons, around the word.

## Consequences

- The three examples above are theorems: one bound for every start of a spring, epsilon and delta for two copies of
  a motion that shrinks, and a start within delta of an unstable rest point whose motion gets away. Each is checked
  by the second checker, and its tests in `tests/test_same_for_all.py` print it line by line.
- The second checker has one more rule, which checks the statement inside with the rules that it has. The rule names
  `same_for_all` nowhere else, so no reader can take one by mistake.
- The messages that say what can be stated, and what can be open, name `same_for_all`.
- `Statement` and `Shown` have `inner` and `chosen`, and a shown one has the formulas, with their proofs.

# 151. Orders of definitions that hold fields or others' numbers

- **Status:** Accepted
- **Date:** 2026-12-28

## Context

A motion that defines numbers may have an order K from 2 to 12, and a claim may then speak of the derivatives of its
numbers through K ([ADR 149](0149-derivatives-of-any-order-of-numbers-a-motion-defines.md)). ADR 149 refused that
order to a motion whose rates hold another definition's numbers
([ADR 145](0145-definitions-whose-rates-hold-another-definitions-numbers.md)) or a field
([ADR 146](0146-fields-inside-a-definition.md)): a field of order r is C^r and no more, and an inner number is as
smooth as its own definition. Claims about how a number gathered from a field, or from another motion, bends in its
arguments need such an order, and a bound on its partials
([ADR 147](0147-a-bound-on-every-partial-at-once.md)) needs it too. The design note
(`design-W6-K2-jets-of-nested-and-field-holding-definitions.md`) and its review (BUILD WITH FIXES, no blocker, four
majors) worked out the exact counts, asked of each atom as written.

## Decision

**The argument.** Fix one function for each field of the statement. A definition d of order K whose base rates
f(x, a), `until` g(x, a) and base start xi(a) are C^K has a flow Phi that is C^K jointly, t included (Hartman,
*Ordinary Differential Equations*, Corollary V.4.1), and, at a crossing where the rate of g is above 0, a first moment
t*(a) that is C^K by the implicit function theorem; with `at_time` it is the time itself. So each number of the
motion itself, Phi(t*(a); xi(a), a), is C^K on the open set where it has a value. A tangent w = d_a Phi is only
C^(K - 1), and so is its value at the end. Definition k holds numbers of earlier ones alone, so this goes by
induction on the list. A composite is as smooth as the least of its atoms as written, so each rule below is asked of
each atom reached, at any depth, and no simpler formula is read.

**What a motion of order K >= 2 may hold** (`follows._ask_smooth`, step 6 of `_check_definitions`):

- **A derivative F^(i) of a field of order r** in the base rates, `until` or the base's start: |i| + K <= r. With
  `(m, F(x1))`, x1 an argument, and `at_time=1`, m at the end is F(x1), C^r and no more: the count is sharp. Refused:
  "in a motion that defines numbers through order 4, field F is needed through order 5 here: declare it so".
- **One only in a tangent's rate or start**: |i| + K - 1 <= r. The tangents are pinned to the derivatives of the base
  by step 4, and the base numbers do not depend on them, so this rule is a guard: no argument rests on it, and a
  genuine tangent jet F^(i + e) of a base F^(i) always meets it. A jet only in a tangent's rate is also at no
  coordinate of the definition's own unknowns and arguments (`_COORDINATE`); unlike the rest (ADR 146), it is not
  asked against the other definitions' unknowns, as no rule of the base reads it.
- **A number of another definition, or its first jet in a tangent's rate**: of a definition of order K or more, read
  from `Follow.order`, which the checker puts in from that definition and no file writes at a number. Refused: "a
  motion that defines numbers through order 3 holds numbers of motions of order 3 or more: declare top with
  order=3". The declared order is asked and not the true class: an inner of `_OWN` alone is C^infinity, but its class
  would need a walk down the list.
- **Any other kind** outside `_OF_EVERY_ORDER` is refused by its kind's name, as in ADR 149; a number of another that
  is not held is refused so too.

ADR 146's rule for fields, |i| + 1 <= r over the base rates, `until` and every start, is kept as it is at every K, so
`Definition.fields` and every reader of it see one set. For K >= 2 it is implied by the rules above, but it is asked
first, so where both refuse its words come first: G(x1) of order 1 in a start with `along`, at K = 2, is refused with
"a field needs one order more than its derivatives there". At K = 1 nothing changes: a field in a start with `along`
still needs one order more than its derivative there.

**The words.** A motion of order K >= 2 that holds a field or another's numbers, with tangents, says that their numbers
are one order short:

```text
drift.p, drift.w, drift.z, drift.c, drift.dp, drift.dw, drift.dz of (p1, w1) are p, w, z, c, dp, dw, dz at that moment; each has a value only where 1 is above 0, and the motion goes on until that moment; drift.p, drift.w, drift.z, drift.c have derivatives in their arguments through order 3 wherever they have a value, and drift.dp, drift.dw, drift.dz through order 2
```

Every other motion prints as ADR 149 prints it, and no line of a statement that holds no such motion changes.

**A bound** (`bounded_partials._ask_template`). A number of such a motion of order K_d is itself (no derivative), of
order b <= K_d, as ADR 149 asks; a tangent's number needs 1 + b <= K_d: "a bound on partial derivatives of order 3 of
drift.dz, a derivative of a motion of order 3 in an argument, needs a motion of order 4: declare it so". This takes
the place of ADR 149's "of a number of the motion itself" for these motions, as their words say the tangents' order.
A plain motion keeps ADR 149's rule. A motion of order 1 that holds a field or another's numbers is still in no
template ("... holds no number of another motion and no field, so far"): the order rule there would allow b = 1 on a
C^0 tangent's number, and no text needs it. Around `same_for_all` the statement around holds no definitions and asks
no order rule; the one inside asks them all, of the same atoms (ADR 149).

**The prover** asks the same of `partials_at_most` (`prover/core/bounds.py`), with the checker's words imported, and
writes `follow(..., order=K)` with fields and inner numbers through the checker's own `_check_definition`.

## Why it cannot let a false claim be checked

- Each count is asked of every atom reached from the rates, `until` and start as written, before any proof is read;
  `Follow.order` is the checker's, so an inner's order cannot be forged at a number, only in its definition, which is
  asked again.
- No step gives a value or a fact to a derivative of order 2 or more of any number (ADR 149), nor `ends` to a number of
  such a definition (ADR 145, 146): every such claim is open, and the words and templates say only what holds.
- The steps `partial` and `all_partials` stop at order 1 through any number a motion defines: of order 1 the jet has no
  value, which no step but the `use` of an open claim gives such a number (and then what follows rests on that claim,
  with ADR 145's chain rule of order 1), and of order 2 the chain rule refuses the change of a jet.
- Where its statement is used, a field that its definitions hold stands only for itself (ADR 146, found later), also
  around `same_for_all`; so a bound on such a number used elsewhere cannot have the field's jets put in as others.
- A key holds `("order", K)`, and an outer's key holds each inner's, so two definitions alike but for an order are two.

## Considered and not done

- **|i| + K + 1 <= r**, the first plan's count: one more than the argument needs.
- **The inner's true class by a walk**: it would read each inner definition again; its declared order is one compare.
- **Lifting the K_d = 1 refusal of a bound**: it would let a C^0 tangent's number be bounded at b = 1.
- **A chain rule above order 1**, which ADR 149 left out.

## What is not done

- A derivative or a tangent's value of an inner number by its value in the base rates (it would need K_j >= K + |alpha|).
- Inner numbers in a start or a time, or at arguments that are not plain unknowns; a field in `at_time`.
- Any fact, value or chain rule of a derivative of order 2 or more; `ends` of these definitions.
- A least or greatest over a window in any of it: refused by its own checks, which run first.
- Relaxing K = 1's rule of one order more in a start with tangents.
- A stated `show` whose bound holds such a number is written by the prover only of order 1 and with no example
  (ADR 152 asks no instance of it, except under a premise at every point): it takes a bound apart into its partials one
  order at a time, and no step gives a derivative of order 2 or more. The tests of higher orders write those goals as
  files by hand, checked by the second checker alone, and change the prover's file of order 1 to each count. Done
  later by [ADR 153](0153-the-prover-writes-higher-orders-of-defined-numbers.md).

## Consequences

- `follows._ask_smooth` takes what `_check_motion` gives back; `bounded_partials._ask_template` asks the tangent rule;
  `words._block_in_words` prints the tangents' order; `prover/core/bounds.py` asks the same as the checker.
- A program with no motion of order 2 or more that holds a field or another's numbers reads, prints and spends as
  before: the 167 programs of the wave-6 compare give the same words and work units.
- `tests/test_orders_of_nested_and_field_definitions.py` holds every count at its boundary and each refusal.

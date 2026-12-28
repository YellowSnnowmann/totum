# 153. The prover writes stated claims of higher derivatives of numbers that a motion defines

- **Status:** Accepted, but part 2 ("Under premises ..."), which is proposed: it needs the maintainer's yes
- **Date:** 2026-12-28

## Context

The second checker reads a stated `show` of a bound on partial derivatives of order b of a number of a motion of
order K, b <= K ([ADR 147](0147-a-bound-on-every-partial-at-once.md),
[ADR 149](0149-derivatives-of-any-order-of-numbers-a-motion-defines.md),
[ADR 151](0151-orders-of-definitions-that-hold-fields-or-others-numbers.md)), and of a jet of such a number of order
2 or more. The prover could write neither. Before an unproved theorem is taken, the prover asks it for a checked
instance, unless no theorem of `meets` can serve it ([ADR 152](0152-examples-that-name-a-fields-value.md),
Decision 3). To see that, it took each bound apart into its partials, with its chain rule, which stops at order 1:

```text
top.y(y1_slot, v1_slot) [jet v1=1]: the change of a derivative of a number that a motion defines is a derivative of one order more, which no step gives a value yet, so far
```

A jet of order 2 of a plain definition, one that holds no field and no other's numbers, was refused too: it needs an
instance, an example meets it only through a theorem of `meets`, and none can be: no step gives such a jet a value,
and one stated at exact numbers asks for an instance of its own. So such goals were files written by hand, and a
program could not state them.

## Decision

No new word, rule, step, atom kind or file field, and nothing in `src/totum/certificates/` changes.

1. **A claim that no theorem of `meets` can serve** (`prover/core/given._beyond_meets`). It holds a number that a
   motion defines with a derivative of order 2 or more, written with `by=[...]`; or it is a bound whose template
   holds such a number at arguments that hold a slot of `of`, at any depth, as written, of order b >= 2 for a number
   of the motion itself, or b >= 1 for a tangent's number (`bounds._partials_no_step_gives`). Each partial of such a
   bound in range then holds a derivative that no step gives a value. The numbers that a bound differentiates are
   found as the second checker finds them (`bounded_partials._ask_template`). A bound that holds a least or greatest
   over a window is never one: it is refused up front, at every order, in the checker's words
   ([ADR 148](0148-the-least-or-greatest-over-a-window.md)): "a bound on partial derivatives is of no least or
   greatest over a window: it need not be differentiable, nor continuous" (Decision 3).
2. **Such a claim joins ADR 152's Decision 3.** A stated `show` of one needs no checked instance, unless it takes
   premises at every point ([ADR 150](0150-premises-around-a-claim-about-numbers.md)), as before. Every other bound
   is still taken apart first, so whatever refused it there refuses it still, in the same words. Such a bound is not
   taken apart. An example that is given is checked all the same, and is refused:

   ```text
   theorem 'bounded' fails at its example: the example a = 1, b = 1, C = 1, as no theorem of `meets` shows it there
   ```

3. **The prover asks of a template what the checker asks**, in the checker's words, imported: of each number that a
   motion defines at arguments that hold a slot of `of`. Of a definition of order 1, the number itself through order
   1 (`_ONE_ORDER`). Of order K >= 2, never a derivative (`_ITSELF`); a tangent's number of a definition that holds a
   field or another's numbers through K - 1 (`_tangent_past`); any other through K (`_base_past`); and a plain
   definition's tangent's number through order 1 (`_OF_THE_MOTION`). These were asked only of definitions that hold
   a field or another's numbers, and the rest fell to the chain rule's refusal, which a bound of Decision 1 no longer
   meets. For the same reason the order of each field's derivative there is asked up front, as the checker asks
   it: "a bound on partial derivatives of order 2 of field G needs it of order 2: declare it so". Taking the bound
   apart refused it in other words ("field G has declared order 1; need order 2"), and one held beside a number of
   Decision 1 was taken until the prover checked its own file again. So, first of all, is what the template is made
   of: no whole number ("the formulas of a bound on partial derivatives are made of its slots alone"), and each atom
   of a kind that the checker takes ("a bound on partial derivatives is of sums, products, roots, one over, waves,
   e, logs, atan, erf, fields and numbers that a motion defines, of its slots"), as the writer would write it, and
   no least or greatest over a window, at any order (`bounds._ask_kinds`). A field may stand inside the arguments
   of such a number, as the stiffness `1 + K(b)**2` of a spring's quarter swing: the template holds the jet in the
   number's members, which the checker reads and asks the field's order of, as of any jet that a slot reaches. The
   prover put the slots into such arguments without the field's jets and refused ("cannot substitute into field
   applications"); it puts them in as it puts them into the rest of the template now
   (`substitution._one_put_in`).

4. **A definition's own names are in no other part of the statement**, as the second checker asks of every
   statement (`follows._check_definitions`, its rule 5): "an unknown or an argument of a motion that defines numbers
   is in another part of the statement". The prover asked it only of the motions of the numbers a claim names, in its
   own words ("... are its own: speak of its numbers at other formulas"), which it keeps. Now it asks it too of the
   motion of a number inside a bound, and of each motion whose numbers another's rates hold, in the checker's words
   (`motion._ask_fresh`). Before, such a statement was refused only when the prover checked its own file again
   ("the proof of ...: ..."), and a program that wrote no file took it.

A spring let go from rest at a1 with the stiffness k1, of order 3, and the time of a quarter swing:

```python
@theorem
def bounded():
    with given(b > 0):
        with stated("the quarter swing and its slopes in the stiffness are at most C"):
            return show(partials_at_most(quarter.end(s)(a, b), of=[b], orders=(0, 2), bound=C))
```

```text
so: quarter.s(a, b) and each of its partial derivatives in b through order 2 has a value, not above C and not below -C
```

## Why it cannot let a false claim be checked

The second checker is unchanged, and it reads these files as it read them by hand: each is open, printed as open, and
each statement that rests on one says so ([ADR 74](0074-state-a-piece-so-a-plan-is-checked.md)). It asks the order
rules of each template again, and gives no step a value of a derivative of order 2 or more, so no proof closes such a
goal: a forged `all_partials` of one is refused where it needs the change of a first derivative. The instance is a
guard of the prover, which the checker never reads (ADR 152). Dropped for these claims, it drops a catch that could
never be met. What is given is still met: `given` refuses a block in which it finds no exact case. The new refusals
of Decision 3 only refuse, in the checker's words.

## What it costs

As ADR 152 says of its Decision 3: a false stated claim of this kind is stated, printed, and stays open. The catch
hangs on the claims as written: a statement with one such claim beside others asks no instance of any of them.

## Work

No charge of the second checker changes, so every program spends what it spent: the 212 programs of the wave-7 compare
give the same words and the same units. The prover walks each claim's names once more where it asks for an instance.

## What is not done

- **The instance under premises at every point** with no example: still asked (ADR 150). Part 2, below, takes an
  example there and does not work such goals out at it.
- **A chain rule of order 2 or more**, in the prover or the checker, and any value or fact of such a derivative
  (ADR 149). An example of such a bound is refused, and not worked out.
- An example of a bound is still checked by its partials only up to 10,000 of them.

## Decided against

- **A chain rule of order 2 in the prover alone, to take such a bound apart.** It would only work out formulas that
  no theorem of `meets` can meet, and it cannot reach a tangent's number, whose derivative has no atom. Reading the
  template, as the checker does, needs neither, and no cap on the count of partials.
- **No instance for every stated claim of a defined number**: ADR 152 keeps it where a theorem of `meets` can be
  shown, as of order 1 of a plain definition.

## Part 2 (proposed): under premises, the example is checked, and such goals are not worked out there

**This part reverses half of a decision of ADR 150** ("Decided against: skipping the instance", which review M1 of
its design asked for), and **needs the maintainer's yes**. It is apart from the rest, so that it can be dropped alone.

**What it does.** Under premises at every point a stated `show` still needs an example, and the example still has to
meet each given exactly, with each field value it names held to the premises' examples (ADR 152). A goal that no
theorem of `meets` can serve (`_no_example_can_meet` of that goal alone: a number of a definition that holds a field
or another's numbers, one beside a field's derivative, or a claim of Decision 1) is not worked out there. Every other
goal is worked out as before, with each jet from the example fields (ADR 150). This is of a stated claim alone: a
shown one under premises has its example asked as before (`_instance_counterexample(..., stated=...)`, from
`theorems.py`). So ADR 150's "What is not done" is
done as it said it could be: "the example could still meet each given exactly while only those goals are not worked
out at the instance".

```python
SMALL = everywhere(
    [partials_at_most(G(qq), of=[qq], orders=(0, 5), bound=eps)], at=[qq], example=[(G, 0)]
)


@theorem(example=[b == 1, C == 1, eps == 1])
def pushed():
    with given(b > 0, eps > 0):
        with SMALL:
            with stated("the pushed spring and its slopes in the start are at most C"):
                return show(partials_at_most(push.end(x)(b), of=[b], orders=(0, 3), bound=C))
```

```text
so: push.x(b) and each of its partial derivatives in b through order 3 has a value, not above C and not below -C
```

**Why it is sound.** The second checker is unchanged, and the statement is open. ADR 150 kept the instance as "the
only check that what is given can be met". That check is kept: the example meets each given exactly, and `given`
itself refuses a block in which it finds no exact case. The premises can be met too, and the checker shows it on the
open path: it checks the premises of an open statement with its example (`driver._checked`), by a proof that the
example field meets each premise from what is given (`premises._check_examples`). So "for every value that meets what
is given, and every field that meets the premises, the claim holds" is about values and fields that exist. What is
dropped is only the check of such a goal at the example, which no case could ever make: it refused each such goal,
true or false. A file changed by hand is refused as before: closed with no step ("a proof has no steps"), closed by
taking the claim for true ("a proof assumes what it may not"), with no proof that the example meets the premise, or
with another example ("a proof shows something else"). `use` of such a claim is refused (ADR 150).

**What it costs.** A false stated claim of this kind under premises is stated, printed and open, as Decision 2's are
without premises. A goal that a case can work out is still checked at the example.

## Consequences

- `prover/motion.py` (`_ask_fresh`); `prover/core/given.py` (`_beyond_meets`, `_with_each_partial`,
  `_no_example_can_meet`, and `_instance_counterexample`, which part 2 alone changes under premises); and
  `prover/core/bounds.py` (`_partials_no_step_gives`, `_ask_kinds`, `_ask_orders_of_definitions`,
  `_ask_orders_of_fields`).
- `tests/test_stated_orders_of_defined_numbers.py` holds the programs, from the prover through
  `python -m totum.certificates`, the refusals in both checkers, and the forged files.

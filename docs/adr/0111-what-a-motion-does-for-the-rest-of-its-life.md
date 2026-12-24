# 111. What a motion does for the rest of its life: assumed, and one of several ways

**Status:** Implemented as `goes`, `either_fixed`, and `either`, without a way's number as a limit (see What is not
done).

A `tells` ending says what a motion does for the rest of its life ([ADR 73](0073-one-method-for-every-start.md)):
"from some moment on x > N, for each N", "there is R with r <= R from the start on". Outside `tells` three things could
not be said:

1. **A hypothesis about all of the future.** "For each motion that never comes within d." `throughout=[X]` is the
   nearest word, and it says more: it cuts the motion where X first fails, so "as long as X, Y" also speaks of a motion
   in which X fails later.
2. **One of several ways, with no method.** "Every motion turns back again and again, or leaves for good." `tells`
   says this only with a method that tells the ways apart, a stronger claim.
3. **A number for each motion that no method works out**, such as a bound that may depend on the motion.

## Decided

- A word `goes(rates, start, ways, assuming=[...], throughout=[...], by=..., exact=False)`: for each motion that obeys
  the rates, begins as `start` says (cut where a claim of `throughout` first fails), and goes as each of `assuming`
  says, one of `ways` is true of it. Ways are `ending`s, printed as `tells` prints them. An assumption is a `says`, or
  an `ending` for one with `some` numbers, with no name. The words say:

  ```text
  for each motion from such a start that goes as follows:
  assumed: there is a number R with which all of this is so
  from the start on: -x + R >= 0
  each such motion goes one of these ways, which is then true of it:
  the way 'it stays behind a mark' says that there is a number B with which all of this is so
  from the start on: -x + B >= 0
  ```

  Without assumptions the second and fourth lines are one: "for each motion from such a start, it goes one of these
  ways, which is then true of it:". Every statement of another rule prints as before ([ADR 71](0071-one-statement-prints-one-text.md)).
- **One way** (`by=answers(...)`): each thing that it says is shown by a `joined` from the start, as an answer of
  `tells` is (`_say`, shared by both). A number in `some` is a formula of the fixed numbers and of the `some` numbers
  of the assumptions, checked to have a value and named in the proof.
- **A split of the fixed numbers** (`either_fixed(claim, yes, no)`): two earlier `goes`, with the same rates, start,
  `throughout`, and assumptions, and ways among these, given nothing that is not given here but the claim, or its other
  side (`_other_side`). The claim is about the fixed numbers alone and has a value where `given` is true. An `if` does
  not do this: `_joined_by_cases` joins only statements about numbers.
- **Assumptions with only `always`.** In the joined that shows a part of a way, a link of a new kind,
  `{"assumed": [i, j], "each": [...], "value": [...]}`, takes part `j` of assumption `i` for true, with a formula of
  what never changes (fixed numbers, the way's numbers, the assumptions' `some` numbers, limits shown by then) for each
  number of its `for_each`, and steps that give each a value. Its claims join what is known from the moment reached
  on, taken for true where all in them has a value, as any link's are. Only that joined has `assumed`: one of a file,
  or of an answer of `tells`, is refused.

  **This changes the words, not what can be proved.** Every fact that a joined can use is true of each part of a
  motion, so anything shown with `assuming=[says(always=[X])]` is also true with `throughout=[X]`. Its use is that a
  text states its hypotheses so, and with `throughout` a goal says more than its text.
- **A split by the whole life of one claim P** (`either`). The checker makes the two sides itself, by two dualities
  that hold for one comparison P with a value at every moment, with `not P` its other side:

  | Form | First side | Second side |
  | --- | --- | --- |
  | `always` | P at every moment | `not P` at some moment |
  | `bounded`, R | there is R with P(R) at every moment | for each R, `not P(R)` at some moment |
  | `for_good`, N, clock t, T | for each N, from some moment on P(N) at every moment | there is N such that for each T, `not P(N)` at a moment with t > T |

  P is made of plain unknowns, or `value` shows from `given` and `throughout` that it has a value at every moment. The
  clock changes at the rate exactly 1. R, N, and T are unknowns spoken of nowhere else here, with no bound. Each side is
  an earlier `goes` with the same rates, start, and `throughout`, given nothing that is not given here, with these
  assumptions and the side, in any order, and ways among these.
- **Assumptions with `once`**: "for each motion that, unless it ends first, has a moment at which `once` holds and from
  which `always` holds". It restricts only motions that go on for ever. An assumed link with `once` waits for that
  moment only while nothing has advanced, as an enclosure must start at the start. After the joined has waited for
  another moment, it waits to the later of the two: it gives its `always` from then on and not its `once`, and what
  was so only at the moment reached is forgotten.
- **`exact=True`** says that it speaks only of fractions for the fixed numbers, and prints as `tells` does. A side that
  says it is only for a `goes` that does too.
- `goes` can be stated (`stated`), as `tells` can, without `by`.
- **Fields and premises** ([ADR 122](0122-premises-around-numbers-and-in-goes.md)). Its rates and ways may have jets,
  and it takes the premises at every point around it, with an example, which each way's `joined` takes too. A
  premise names no number of a way or of an assumption, nor is one of them a point of it; each premise of a side of a
  split is one here, word for word; and the number of a split is no point. An assumption that names a field and
  nothing that moves, as `F(0) - 2 >= 0` beside `F(y)^2 <= 1`, may leave no field: the statement then says nothing,
  which is true, as for an assumption that no motion meets.
- Nothing reads a `goes` but `either` and `either_fixed`: it is not in `_MOTIONS`, so no `joined`, `comes_back`, or
  `goes_by` takes it, as its ways hold only of the motions that meet its assumptions.

## Why it cannot let a false claim be checked

- One way is `_say` without a method, on every start of a set: the joined shows it of every motion from the start.
- A split of fixed numbers is the excluded middle of one comparison that has a value. Where the claim is so, the
  first side's given is so, and what it says is so, with ways among these.
- An assumed `always` adds a fact true at every moment of every motion that is spoken of.
- An assumed `once` adds a moment that comes for a motion that goes on for ever. Before anything has advanced, the
  joined is at the start, so that moment is at the start or later, and what was known from the start on still holds
  there. Later, the later of the two moments is reached: what was known from the moment reached on, and the `always`,
  hold there. For a motion that ends first, nothing that it adds is used: a joined that waits has a goal, which says
  what comes unless the motion ends first, and so is met by the motion ending first; a joined with no goal cannot wait
  (`waits == later` in `_check_joined`).
- `either` is the excluded middle for one claim with a value at every moment, in the forms above. A motion that ends
  is on the second side of each, as what only comes unless it ends first says nothing of it. So each motion spoken of
  here is on a side, and meets its assumptions, and goes one of its ways.

The breaks that the review of the design found are each a test in `tests/test_goes.py` that tampers with a written
file: an assumed `once` after a link has waited (`t <= 1` and then `t >= 5`), a `for_each` of an assumption put in
as what moves, a way's number chosen from what moves, an assumption and a way that share a number, an `assumed` link in
a joined of a file and in another way's joined, a `goes` as a link, a side whose assumption is not the checker's, a
clock of a rate other than 1, sides with another given, start, or `throughout`, a side way not among the ways, a claim
with a root and no `value`, and a once-assumption in a way that says only `always`.

## Decided against

- Putting an assumed claim among what is given or what holds `throughout`. Those are taken with a value and need no
  link, so nothing would mark where a `once` may wait, and a split's side could not tell them apart.
- One `goes` with the split of fixed numbers inside it, as a tree. Each side as a theorem of its own is what a program
  already writes for `goes_by`, and each is checked by itself.
- Letting a number of `for_each` of an assumption be put in inside another atom, as in `sqrt(x - M)`. The checker puts
  numbers in for plain atoms only, so it refuses that, and so does the prover.

## What is not done

- **A way's number as a limit** (part 2 of the design): "there is B, where f settles, with ...". It needs the limit given
  once for all parts of a way, with no number of the way's `for_each` in f. Left out: a way's number is a formula.
- **A rule that uses the whole life**: "if an assumed `always X` fails at a moment that a statement shows comes, no
  motion meets the assumption". A body thrown up with E < 0 needs it. It needs `sure` as a step of a proof, which
  totum keeps only as words ([ADR 68](0068-the-checker-prints-only-what-it-checked.md)). Its own ADR.
- The site does not show `goes` yet.

## Consequences

- `goes` is a word that proves; it is in `docs/specs/language/vocabulary.md`, `docs/specs/goes.md`, and the rules of a
  [proof file](../specs/certificates/rules.md#how-a-motion-goes).
- `stated` takes `show`, `tells`, and `goes`, and the refusals say so.

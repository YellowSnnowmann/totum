# 121. Fields that are known to exist

- **Status:** Accepted
- **Date:** 2026-12-23

## Context

Many claims say that a function with some properties exists, and then speak of it: "there is a function U, made of
k alone, with U' = k y + 4 y^3 on the band |y| < 1, with which the energy E - v^2/2 - U(x) never falls while the
motion stays there", or "there is a function V, made of c alone, that never rises along a damped spring".

Two words came close, and each said another thing:

- `same_for_all` ([ADR 110](0110-numbers-the-same-for-all.md)) says that there are *numbers*, each made of its list
  alone. A field is not a number.
- `everywhere` ([ADR 113](0113-what-holds-at-every-point.md)) says something *for every* field that meets some
  premises. It cannot say that such a field exists.

## Decision

**A field in `same_for_all`, with a witness that is a polynomial.** `numbers` may pair a field with its witness, a
polynomial in the field's coordinates and in the unknowns of its list, with exact numbers. `of` gives its list, as
for a number. Inside `show`, `claimed_everywhere(claims, at=[...], where=[...], show=...)` says what is claimed of
it at every point.

```python totum
x, v, E, k, q, y = (unknown(n) for n in ("x", "v", "E", "k", "q", "y"))
U = field("U", "1", of=[q], order=2)
spring = [(x, v), (v, -k * x - 4 * x**3)]


@theorem
def an_energy_is_kept_on_the_band():
    with given(k > 0):
        return same_for_all(
            [(U, k * q**2 / 2 + q**4)],
            of=[k],
            show=lambda: claimed_everywhere(
                [partial(U(y), y) - k * y - 4 * y**3 == 0],
                at=[y],
                where=[1 - y**2 > 0],
                show=lambda: lasts(
                    spring, [], throughout=[1 - x**2 > 0], never_falls=[E - v**2 / 2 - U(x) >= 0]
                ),
            ),
        )
```

The checker says:

```text
k never changes
given: k > 0
there is a field U of (q) through order 2, made of k alone besides (q), defined at every point, with which at every point y with -y**2 + 1 > 0: -k * y - 4 * y**3 + U(y) [jet q=1] == 0, and all that follows is so
x changes at the rate v
v changes at the rate -x * k - 4 * x**3
E never changes
at every moment: -x**2 + 1 > 0
at first: -(1/2) * v**2 + E - U(x) >= 0
so, from then on: -(1/2) * v**2 + E - U(x) >= 0
```

- **The witness is a polynomial,** in the coordinates and the list, and nothing else: no division, root, jet, or
  other atom, even of the list alone. Every atom reachable from it is asked of. So it has a value, and every
  derivative, at every point and for every value of the list: it is a field defined at every point, of any order. A
  witness that divides, as (b^2 + w^2 a^2)/(2 w), needs a rule that shows where it has a value, and is refused.
- **How the statement inside sees it.** While `show` runs, the field is its witness at every point: a premise
  `F(y) == W(y)` at fresh points, one for each coordinate in order, with no `where`. This is the *witness premise*.
  The proof inside knows the field only through it and the claimed premises, with `at_point` and `differentiated`
  as they are. The statement inside is not changed: no jet of the field is rewritten in it.
- **What is claimed.** A premise of the statement inside that names a chosen field or number is *claimed*: it is
  part of what the words say exists. It names no other field, and no unknown but its own points, the numbers that
  it names, and what the lists of the fields and numbers that it names hold. Each claim is shown with each jet of a
  chosen field put in as the witness differentiated as often as the jet says, at the jet's arguments, and each
  number put in as its formula, at every point where its `where` holds (with the same put in), from what is given
  of the lists alone: not from another premise, nor from what is taken for true of the motion. Since
  [ADR 162](0162-where-of-what-is-claimed-names-nothing-chosen.md) its `where` names no chosen number or field: a
  choice could else leave it no point, as C = -1 does for `C - y**2 > 0`, and the claim would say nothing.
- **Any other premise is taken for true,** as in ADR 113, around the word, with its example. It names no chosen
  field. A premise that names a chosen field and something outside its list would be a hypothesis about the field,
  and is refused. With numbers alone and no field, nothing is claimed at every point: a premise that names a chosen
  number is refused ([ADR 122](0122-premises-around-numbers-and-in-goes.md)), and the example proofs take what is
  given but the formulas, with a field chosen too.
- **What is taken for true of the motion** (`throughout`, `start`, an event's `when`, the moment of `first`) and
  names a chosen field also names something that moves, as for a number. Otherwise `throughout=[U(0) - 1 > 0]` with
  U = 0 would make the statement say nothing. This guards only the plain case, as ADR 110's rule for numbers does:
  `throughout=[U(x) - x**2 - 1 > 0]` with the witness 0 is still taken, and says nothing, which is true. So is a
  factor that cancels, as `U(0) * (x**2 + 1) / (x**2 + 1)`: the check reads only the names in a formula. The
  statement is then empty, but true.
- **The words.** First what is given of the lists alone, then the "there is" line, with what is claimed, then the
  rest, as ADR 110. The "there is a field" line takes the place of the plain line "field U of (q) through order 2,
  defined at every point", which is not printed beside it. The coordinates are always allowed; the list says what
  else the field may read. The witness premise is never printed. So two proofs with two witnesses print one text
  ([ADR 71](0071-one-statement-prints-one-text.md)), and so does a goal stated with the field alone: inside
  `stated`, `numbers` takes the field alone, as `[U]`, and what is claimed is open with the rest. With a number:
  "there are a number B, made of k alone, and a field U of (q) through order 2, ..., with which ...".
- **No statement reads it,** shown or stated, as ADR 110: in the second checker each rule that reads another names
  the rules that it reads, and none names `same_for_all`. Read as the statement inside, the field would stand for
  any field: a stated piece "there is V with V(0) - 1 >= 0" used with V := 0 gives -1 >= 0.
- **A link inside.** A theorem that the statement inside builds on may take a premise that is claimed here, word for
  word at the same points: the checker matches a link's premise word for word already (ADR 113), and the prover now
  takes such a claimed premise as the same block.

## The file

The statement has `chosen_fields`: a list of `[name, list]`, each a field of the statement inside, which is about a
motion of `lasts`, `happens`, `hits`, `eventually`, `joined`, `tells`, or, since [ADR
122](0122-premises-around-numbers-and-in-goes.md), `goes`. With a field, `chosen` may be empty, and
the statement inside may have `everywhere`. A shown one has `field_choice`, a `[witness, index]` for each field (the
witness as a polynomial, the place of its premise in the `everywhere` of `inner`), and `field_claimed`, for each
claimed premise in order, a proof of each of its claims. The example of a chosen field in `inner` is its witness.
An open one has neither. A claimed premise has no proofs in `examples_shown`, shown or open: in a shown one
`field_claimed` shows it, which asks more than an example proof.

## What the second checker asks

1. **Shape.** Each chosen field is a field of the statement inside, which is about a motion. Its list holds plain
   unknowns, each fixed in the motion, not a limit, not inside an integral, not an axis of a field, and no number.
   It is named by more than its witness premise.
2. **The witness.** Every atom reachable from it is a coordinate of the field or an unknown of its list.
3. **Its premise.** It is at the place that `field_choice` names, which no other field names. It has no `where` and
   one claim, at a point for each coordinate; the field at those points, in order, with no derivative, less the
   witness with them put in, is the claim, or the claim with its sign turned. The points are in no other part of the
   statement nor in another premise (ADR 113). The example of the field is the witness.
4. **What is claimed,** as above: its shape, and a proof of each claim, which may take for true what is given of the
   lists, the bounds of what they hold, and the `where` of its premise with the witnesses put in, and nothing else.
5. **The premises of the statement inside** are checked as ADR 113 checks them: each is a polynomial in unknowns and
   jets, and the examples meet every one but the claimed ones, which 4 shows from less.
6. **The statement inside** is checked by its own rule, and what it takes for true of the motion, if it names a
   chosen field, names what moves.

An open one has the checks that are not about a proof: 1, the shape of what is claimed, and 5, `_check_premises`
on every premise of the statement inside, the claimed ones too (each is a polynomial in unknowns and jets, at
points of its own, about what is fixed), which skips only the example proofs of the claimed ones: those are what is
still to be shown, and have none.

## Why it cannot let a false claim be checked

Take values of the lists that meet what is given of them. Let the field be its witness W. W is a polynomial in the
coordinates and the list, by 2, so it is defined, with every derivative, at every point: it is a field of the
declared order, defined at every point, as the words say, and two cases that agree on the list give one W, so it
is made of its list alone. W meets its premise, as F(y) - W(y) is 0 for F = W. W meets each claimed premise: by 4
each claim, with each jet read as W's derivative at the jet's arguments, holds at every point where its `where`
holds, for these values of the lists, and that is what the claim says of F = W, whatever the arguments are, as W
has a value everywhere. What a claimed premise names of a number is its formula, which ADR 110 shows has a value.

Now take any other fields that meet the premises that are taken for true, and any values of the rest that meet the
rest of what is given. All the premises of the statement inside hold, and by 6 it is true of every field that meets
its premises; so it is true with the chosen field W. That is what the words say: there is a field, made of its list
alone, with the claimed properties, with which the rest holds. A premise that no field meets is refused by its
example (5), with W for the chosen field. No statement reads the result, so the field never stands for another.

It does not guard against a goal that says little through a hypothesis, as ADR 110.

## What was decided against

- **A new word for fields beside `same_for_all`.** Its lists, its split of what is given, its words and the rule
  that nothing reads it would be copied, and could drift.
- **Putting the witness in for the field in the statement inside.** Each jet would be rewritten as a derivative of
  W inside formulas, and the statement inside would no longer be the one that `show` made. The witness premise
  reuses `at_point` and `differentiated` as they are.
- **Divisions by the list in the witness.** A one over a list unknown is refused by ADR 113 in a premise, and by its
  example rule. Lifting both is a change of its own, with the region rules below.
- **A hypothesis premise that names a chosen field.** It is sound with W as its example, but it says something of W
  and of the rest at once, and the words would print it after the "there is" line as a condition on what is chosen.
  Nothing needs it yet.

## What is not done

- **A witness with a root, a division, or another function, on a region** (Decision 2 of the design). It needs a
  closed-region proof that each atom of W, and of its derivatives through the field's order, has a value on the
  closure of an open region; a proof that every jet of the field that a premise reads is at arguments in the region;
  and a step that lets W's atoms exist at a point shown in the region. None of it is built, so a witness is a
  polynomial, and `where` of the witness premise is empty.
- **Witnesses made of numbers that a motion defines, or of roots of a formula** (Decision 3 of the design).
- **A list that holds a number or a field.** A field cannot be made of an earlier chosen number or of another
  field. A list held no whole number either, as the witness is the field's example, which ADR 113 made a polynomial
  in plain unknowns; [ADR 123](0123-whole-numbers-in-premises.md) takes one, with whole powers of exact numbers in
  the witness, so "for each N there is S(t), made of N, ..." can be said.
- **A whole power in a premise,** as |R| <= C p^n, was refused, as a premise took no whole number (ADR 113). ADR 123
  takes a whole power of a fixed number, and not yet one of a point.
- **Existence by an argument:** a fixed point by contraction, an implicit function in several dimensions, an
  invariant curve or manifold, a change of variables built by n steps for every n.
- **A field for a claim about numbers.** The witness premise is a premise at every point, which only a motion takes,
  so a field is chosen only for `lasts`, `happens`, `hits`, `eventually`, `joined`, or `tells`, and, since [ADR
  122](0122-premises-around-numbers-and-in-goes.md), `goes`.
- **Stated goals** inherit ADR 110's limit: `stated` takes `show`, `tells`, and `goes`, and `show` takes no premise,
  so a goal with a chosen field is stated as a `tells` or a `goes`.
- **Near a region.** The words say "defined at every point", with the claims on the set that `where` says. A text
  that asks a map only near a band says a little less; a goal written so says that in its header.

## Consequences

- `same_for_all` takes fields, and `claimed_everywhere` is a new word, in `language/theorems.py`.
- `certificates/fields_chosen.py` checks the witness, its premise, and what is claimed; `same_for_all.py` calls it,
  and checks the premises of the statement inside. `words.py` prints the "there is a field" line.
- The second checker reads three more fields of `same_for_all`. Every statement without them prints as before.
- The tests in `tests/test_maps_known_to_exist.py` show the examples and the refusals, each in a file changed by
  hand.

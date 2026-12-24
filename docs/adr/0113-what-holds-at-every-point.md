# 113. What holds of a field at every point

**Status:** Implemented as `everywhere`.

A premise at one point says nothing of the next point that a motion visits. To say "for every push F with
|F| <= eps", a statement has to take for true that a claim about F holds at every point.

```python totum
@theorem
def a_decay_with_any_small_push_stays_small():
    x, y, eps = unknown("x"), unknown("y"), unknown("eps")
    F = field("F", "1", of=[y], order=1)
    with given(eps > 0):
        with everywhere([F(y) ** 2 <= eps**2], at=[y], example=[(F, 0)]):
            return lasts([(x, -x + F(x))], [4 * eps**2 - x**2 > 0])
```

The checker says:

```text
field F of (y) through order 1, defined at every point
at every point y: eps**2 - F(y)**2 >= 0
x changes at the rate -x + F(x)
eps never changes
given: eps > 0
at first: -x**2 + 4 * eps**2 > 0
so, from then on: -x**2 + 4 * eps**2 > 0
```

The change of `p = 4 eps^2 - x^2`, plus `p/4`, is `(x - F)^2 + 3 x^2 / 4 + (eps^2 - F^2) >= 0`, with
`F(x)^2 <= eps^2` from the premise at `y := x`.

## Decided

- **The word.** `everywhere(claims, at=[y, ...], where=[...], example=[(F, polynomial), ...])` is a `with` block, as
  `given` is. It says: at every point (y, ...) at which all of `where` is true, all of `claims` is. It is taken by the
  rules that take a field in a motion ([ADR 112](0112-fields-in-motions.md)): `lasts`, `happens`, `hits`,
  `eventually`, `joined` and `tells`. A claim about numbers refuses it, as a numbers statement cannot carry it.
- **A polynomial in unknowns and fields.** Each claim, and each of `where`, is a polynomial in unknowns and in
  jets, with no division, root, floor, integral or other function. A jet has a value at every point, so the premise
  has one too, and "at every point" says nothing about where it has a value. It also makes `where` continuous, which
  [ADR 114](0114-differentiate-an-identity-on-an-open-set.md) needs.
- **Points.** They are distinct unknowns with no bound, in no other part of the statement (its events too), nor in
  another premise. The other unknowns of a premise are fixed in the motion (in `tells`, exact numbers of the start),
  and none of them is a limit, as nothing may be taken of a limit before a link shows that there is one.
- **At a point (`at_point`).** A proof step names a premise, one of its claims, a formula for each point, and a fact
  for each claim of `where` there. The formulas are put in all at once, and not one after another, so `(y, z) :=
  (z, y)` swaps them. A jet of the premise becomes the jet of the same field at the arguments with the formulas in,
  which has to be an atom of the statement. The claim is a fact once each of its atoms has a value. The prover puts
  each premise in at the arguments of each application of the same field in a claim that it proves, or in what is
  given: in a motion, that is most often the state.
- **It can be met.** From what can never be true, anything follows: `everywhere([F(y)**2 + 1 <= 0])` would let any
  claim be checked. So, as every statement with `given` has an exact witness, one with `everywhere` has an example:
  a polynomial for each field in its coordinates and in what is fixed. The checker works out each jet of the example
  exactly, and checks a proof of each claim of each premise at its points, with what is given and with `where`. A field
  that no premise speaks of gets 0. What is given may not speak of a field beside a premise, as the example says
  nothing of a value that is given.
- **Open statements.** An open statement (`stated`, or one written open in a file) of any rule that takes premises
  may take them. In practice that is a stated method, as only `show` and `tells` can be stated and `show` takes none;
  since [ADR 122](0122-premises-around-numbers-and-in-goes.md) also a stated `goes`, and the statement inside a
  stated `same_for_all`. Its example and the proofs that it meets them are checked as for a shown one, as they do not
  rest on the open statement: so the premises can be met, and only the claim is open. It reads as the shown one
  would. An open statement has no witness, so a given that cannot be met would make its example proofs say nothing;
  that is so of every open statement with premises, and it rests until it is shown, when its witness is checked.
- **Taken by every reader.** A statement that builds on another has each premise of the other among its own, with
  the formulas put in: a `joined` link, and `goes_by` of a method; the statements that `tells` makes for its answers
  take its premises. In `joined` what is put in is what the link means, as its rates and claims are put in by it too.
  A side of a split of `goes` takes each of its premises word for word as one here (ADR 122).
  `goes_by` runs the other method on these same numbers and compares by name, so there each unknown of the other's
  premises, its points too, stands for itself, and the premise is taken word for word: else `eps := 2 eps` would make
  the other's `F(y)^2 <= eps^2` out of `F(y)^2 <= 4 eps^2` here, which is false of the larger pushes. `comes_back` refuses to build on one with a premise; `use` and `refutes` read claims about
  numbers, which have none. Else a statement S1 with `F_y >= 0` everywhere could pass `F(x) - F(x0) >= 0` to an S2
  that has no premise, and S2 would say it of every F.

## Why it cannot let a false claim be checked

Take fields that meet every premise, and a motion of the rates with them in. At each moment the jets at the state are
some real numbers. A proof at one moment holds for every value of its unknowns and jets that meets the facts it uses.
Those are true of the fields: what is given, what `at_point` gives, which is a premise at a point shown to be in
`where`, and the chain rule. So each proof holds of this motion, and the rule's own argument goes through as for a
motion with no field. Jets at two arguments that differ are taken as independent, which only asks for more. A
statement used elsewhere brings its premises with it, and a jet goes only to the same jet (ADR 112), so nothing that
holds of one function is used of another. A premise that no field meets is refused by its example.

## Decided against

- **Taking the map from the statement that says it exists.** That ties two statements together, and the earlier
  one may be open. A premise says what the later one uses.
- **A premise that the checker uses at points it finds.** The checker never searches, so the proof names each point.
- **Shown at fresh points.** A statement that builds on one could show each premise of the other from its own, at
  fresh points. Here it has to take it word for word. That is enough for the claims of one `everywhere` block.

## What is not done

- A premise with a root, a division, or another function in it. [ADR 123](0123-whole-numbers-in-premises.md) takes
  whole numbers, and e to a power and logs of fixed numbers in a claim, as `p ** (2 * N)`, with a proof that each
  premise has a value where it holds.
- Integrating a premise about a derivative, so that `|F'| <= L` bounds `F(a) - F(b)`: `increases` takes no jet. A
  premise holds point by point, and is used only so.
- The prover puts a premise in only at the arguments of a jet that a claim speaks of, and only where `where` can be
  shown quickly there.
- A field is defined at every point. A map that a text defines only near a region is more than a field here: a goal
  says so in its words if it is written so.
- What is taken for true of a motion and names a field and nothing that moves, as `throughout=[F(0) - 2 > 0]` or an
  assumption of `goes` that says so beside `F(y)^2 <= 1`, is a hypothesis that the example does not see: no field
  may meet both, and then the claim says nothing, which is true. It is the class of an assumption that no motion
  meets ([ADR 111](0111-what-a-motion-does-for-the-rest-of-its-life.md)). A field that `same_for_all` chooses is
  refused so ([ADR 121](0121-fields-known-to-exist.md)).
- **With the other features of the integration branch.** `goes` took no field and no premise, and
  `same_for_all` no premise in the statement inside it: the driver checks the premises of the statement that the
  file gives it, and not of one inside, so a premise there would never be met by an example. [ADR
  122](0122-premises-around-numbers-and-in-goes.md) lifts both: `_check_same_for_all` checks the premises inside,
  and `goes` takes fields and premises, with a side of a split taking only premises that are here. A whole number in
  a premise was refused, as a premise was a polynomial in plain unknowns and fields; ADR 123 takes it. A whole number
  of a motion with a field is fixed, as in any motion. A `tangent` may take a premise: its rates have no field
  (`_is_smooth`), so the derivatives rest on what they did.

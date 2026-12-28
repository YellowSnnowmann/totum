# What holds at every point, around a claim about numbers

A `with everywhere(...)` block may stand around a claim about numbers that `show` makes, as it stands around a motion
claim. The claim then holds for every value of its numbers that meets what is given, and for every field that meets
each premise at every point. A proof reads a premise only at a point it names (`at_point`), or differentiated where
`where` is open (`differentiated`). See [ADR 150](../../adr/0150-premises-around-a-claim-about-numbers.md), and
[what holds at every point](claims.md#what-holds-at-every-point) for the block itself.

## A small push has a small power

A push F that is never more than eps in size, of any shape: its power `F(x) v` is at most `eps |v|`.

```python
from totum import *

x, v, y, eps = unknown("x"), unknown("v"), unknown("y"), unknown("eps")
F = field("F", "1", of=[y], order=1)
SMALL = everywhere([F(y) ** 2 <= eps**2], at=[y], example=[(F, 0)])


@theorem
def the_power_of_a_small_push_is_small():
    with given(eps > 0):
        with SMALL:
            return show(eps**2 * v**2 - (F(x) * v) ** 2 >= 0)
```

The prover finds the premise at `y := x`. The second checker prints (`python -m totum.certificates proofs.json`, a
real run):

```text
the_power_of_a_small_push_is_small
  field F of (y) through order 1, defined at every point
  at every point y: eps**2 - F(y)**2 >= 0
  given: eps > 0
  so: eps**2 * v**2 - v**2 * F(x)**2 >= 0
```

The field line says "defined at every point" when the claim takes a premise: F is one function on every point.
Without a premise a jet in a claim about numbers is a free number at its arguments, and the line says nothing more.

## A bound at points, stated

A planet in a potential V that is bounded with its slopes through order 3. The square of its slope is bounded with
two derivatives ([a bound on every partial](bounds.md)):

```python
from totum import *

z, w = unknown("z"), unknown("w")
V = field("V", "1", of=[w], order=4)
SMOOTH = everywhere(
    [partials_at_most(V(w), of=[w], orders=(0, 3), bound=1)], at=[w], example=[(V, 0)]
)


@theorem(example=[z == 1])
def the_squared_slope_is_bounded():
    with SMOOTH:
        with stated("the squared slope of a smooth potential is bounded with two derivatives"):
            return show(partials_at_most(partial(V(z), z) ** 2, of=[z], orders=(0, 2), bound=4))
```

```text
the_squared_slope_is_bounded, if what is open holds
  field V of (w) through order 4, defined at every point
  at every point w: V(w) and each of its partial derivatives in w through order 3 has a value, not above 1 and not below -1
  so: V(z) [jet w=1]**2 and each of its partial derivatives in z through order 2 has a value, not above 4 and not below -4
```

A stated claim still needs its checked instance. Each jet there is what it is for the example fields: the example,
differentiated by the jet's index, at the jet's arguments at the instance. Here V = 0, so V'(1)^2 and its partials
are 0, and the claim holds at z = 1. The example must meet what is given exactly, as for any stated claim: it is the
only check that what is given can be met, as the second checker never witnesses an open statement's given.

## Numbers the same for all around it

```python
from totum import *

x, v, y, eps, k, C = (unknown(n) for n in ("x", "v", "y", "eps", "k", "C"))
F = field("F", "1", of=[y], order=1)
SMALL = everywhere([F(y) ** 2 <= eps**2], at=[y], example=[(F, 0)])


@theorem
def one_constant_for_every_small_push():
    with given(k > 0, eps > 0), SMALL:
        return same_for_all(
            [(C, k**2)], of=[k], show=lambda: show(C * eps**2 * v**2 - C * (F(x) * v) ** 2 >= 0)
        )
```

```text
one_constant_for_every_small_push
  given: k > 0
  there is a number C, made of k alone, with which all that follows is so
  field F of (y) through order 1, defined at every point
  at every point y: eps**2 - F(y)**2 >= 0
  given: eps > 0
  so: eps**2 * v**2 * C - v**2 * C * F(x)**2 >= 0
```

Each claim under one choice may take premises too, and is checked with them, claim by claim.

## What a premise may name

A claim about numbers has no `fixed`. So the numbers that a premise may name beside its points, its steady numbers,
are worked out from the statement: every unknown and whole number but

- the points of each premise;
- each coordinate of each field: "a premise at every point around a claim about numbers names no coordinate of a
  field but at its points: name it apart";
- each unknown and argument of a motion that defines numbers;
- each name that an atom binds or changes: the slots of a bound, the parameter of an integral, and what changes along
  one by parts with the rate of each: "a premise at every point names a number that the claim binds, or that changes
  inside an integral: name it apart".

Any other name it reaches gives "a premise at every point is about what never changes". A number of
`same_for_all`, and each member of its lists, is one steady number of the claim inside it: "a number that
same_for_all is made of is one number of the claim inside: not a point of a premise, a coordinate, or a name that
the claim binds".

A point is no name that the claim binds either, as the variable of an integral: "a point of a premise is no name
that the claim binds, as the variable of an integral: name it apart". The words would bind it twice, "at every point
t" and "... dt". Nor is it an unknown, an argument or the clock of a motion that defines numbers, whose words bind
it too: "a point of a premise is no unknown or argument of a motion that defines numbers: name it apart". A point
that the claim names gives "a point of a premise is in no other part of the statement".

## What is refused, so far

- A premise around a claim with `partial(...)` in its words, which is of the rule "partials"; around `cases`,
  `each_n`, `there_is`, a question, or the statement around `same_for_all`.
- `use` of a claim that takes a premise: "a claim that takes a premise at every point is used by no other statement,
  so far". A refutation of one, and a side of a question with one, are refused too.
- A field that `same_for_all` chooses around a claim about numbers.
- A stated claim with no example. Under a premise it needs one, which has to meet what is given exactly. A goal that
  no theorem of `meets` can serve (a number of a motion that defines numbers and holds a field or another's numbers,
  one beside a field's derivative, or a derivative of order 2 or more of any such number) is not worked out there;
  every other goal is (part 2 of
  [ADR 153](../../adr/0153-the-prover-writes-higher-orders-of-defined-numbers.md), proposed: it needs the
  maintainer's yes).
- What is given names no field beside a premise, and the prover searches for no `at_point` inside a proof of a bound.

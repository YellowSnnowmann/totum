---
description: The least or greatest of a formula over a stretch of a motion, as a number of its start, with what shows its value.
---

# The least or greatest over a window

How low does a ball thrown up at the speed u get in its first t seconds? That is the least of its height over a
stretch of its motion, the window from the start to the moment t. `follow` names it beside the
[numbers that a motion defines](numbers-a-motion-defines.md) at its end, with `least=` or `greatest=`, and a claim
about numbers can speak of it at any formulas for the arguments. [ADR 148](../../adr/0148-the-least-or-greatest-over-a-window.md)
says why it is sound.

```python totum
z, w, c, u2, t2, u, t = (unknown(n) for n in ("z", "w", "c", "u2", "t2", "u", "t"))
low = follow(
    "low",
    [(z, w), (w, -1), (c, 1)],
    of=[u2, t2],
    start=[(z, 0), (w, u2), (c, 0)],
    clock=c,
    at_time=t2,
    least={"m": z},
)
kept = [c >= 0, w - u2 + c >= 0, u2 - c - w >= 0, z - u2 * c + c**2 / 2 >= 0]
kept += [u2 * c - c**2 / 2 - z >= 0]


@theorem
def it_stays_above_where_it_ends():
    with given(u2 >= 0, t2 - 2 * u2 >= 0):
        return lasts(
            low.motion,
            throughout=[t2 - c >= 0],
            always=[],
            never_falls=kept,
            so=[z - u2 * t2 + t2**2 / 2 >= 0],
        )


@theorem
def where_it_is_at_the_end():
    with given(u2 >= 0, t2 > 0):
        return lasts_for(
            t2,
            low.motion,
            clock=c,
            box=[(z, -(t2**2) - 1, u2 * t2 + 1), (w, u2 - t2 - 1, u2 + 1)],
            always=[],
            never_falls=kept,
            at_end=[u2 * t2 - t2**2 / 2 - z >= 0],
        )


@theorem
def its_lowest_point():
    with given(u >= 0, t - 2 * u >= 0, t > 0):
        return show(
            low.bound("m")(u, t) - u * t + t**2 / 2 == 0,
            using=[
                over_window(low, "m", at=[u, t], by=it_stays_above_where_it_ends),
                in_window(low, "m", at=[u, t], by=where_it_is_at_the_end),
            ],
        )
```

The second checker prints the lowest point so:

```text
motion low of (u2, t2): z changes at the rate w, w changes at the rate -1, c changes at the rate 1 (its clock); at first: z == 0 and w - u2 == 0 and c == 0; it ends at the moment c is t2
low.z, low.w, low.c of (u2, t2) are z, w, c at that moment; each has a value only where t2 is above 0, and the motion goes on until that moment
low.m of (u2, t2) is the greatest number that z is not below at any moment from the start to that moment, while the motion goes on; it has a value only where t2 is not below 0, and z is not below some number at all those moments
given: u >= 0 and -2 * u + t >= 0 and t > 0
so: -u * t + (1/2) * t**2 + low.m(u, t) == 0
```

## What the number is

At the arguments A, with s(A) the start there, there is one motion from s(A) (its rates are smooth where they have a
value), on its whole life [0, tau). The window is each moment t of it with t not past the time T(A) of `at_time`.
`low.bound("m")(A)` is the greatest number that the formula is not below at any moment of the window: its
greatest lower bound. A greatest is the least upper bound. It need not be reached: a window that ends where the motion
runs off, as w' = w^2 does at 1/w1, is open at that end. There a least has a value only if the formula has a lower
bound over the window, and a greatest only if it has an upper one, as the words say: "z is not below some number at
all those moments".

- The formula is made of the unknowns of the motion itself (the clock too, but not its derivatives in `along`) and
  the arguments, of the kinds that its rates are made of, each in its rates or with a value whatever is true.
- A definition with a least or greatest ends at `at_time`, and its rates, start and end hold no number of another
  definition and no field, so far.
- It has no rate as its arguments move, as the moment at which it is reached may jump: so it is only in what `show`
  claims, also inside `same_for_all` around `show`. Every rule of a motion refuses it, and so does each place that
  differentiates a number: the rates of another definition, a bound on partial derivatives, a jet.

## What gives it a value and facts

`over_window(d, "m", at=A, by=thm)` in `using` of `show` cites a `lasts` about the motion as written, which takes for
true at every moment nothing, or exactly the window (`t2 - c >= 0` here), with a claim P of which f - P (for a least,
f + P for a greatest) is a formula c of the arguments alone. Shown at A: what the `lasts` is given, its start at
s(A), that the time is not below 0, and that the start, the time and the rates have a value there. It gives the
number its value and two facts: m - c(A) >= 0, and f at s(A) less m is not below 0 (each the other way round for a
greatest). A strict P still gives `>=`: the least of numbers above c may be c.

`in_window(d, "m", at=A, by=thm)`, after it, cites a `lasts_for` with no event whose clock is the definition's, with a claim Q at its
end of which f + Q (f - Q for a greatest) is a formula c of the arguments, and its time not past T(A). It gives
c(A) - m >= 0 for a least and m - c(A) >= 0 for a greatest, or > 0 if Q is strict.

## The least of several formulas

The less of two formulas is one formula: min(a, b) = (a + b - |a - b|)/2, and `abs` writes |a - b| as the root of
(a - b)^2, which has a value whatever is true. The least of more is the less of the leasts of groups of one or two,
as the least of a min is the min of the leasts ([ADR 154](../../adr/0154-the-least-of-several-formulas.md)). For
three balls on a table, with g1, g2 and g3 the squared distances 1-2, 1-3 and 2-3:

```python
near = (g1 + g2 - abs(g1 - g2)) / 2
roll = follow(
    "roll", rates, of=args, start=start, clock=s, at_time=T, least={"near": near, "far": g3}
)


def gap(at):
    n, f = roll.bound("near")(*at), roll.bound("far")(*at)
    return (n + f - abs(n - f)) / 2
```

`over_window(roll, "near", ...)` cites a `lasts` with `so=[near >= 0]`, and `show(gap(A) >= 0, using=[...])` follows
from the two. A stated claim with |n - f| meets its example by a theorem of `meets`, as for one number. min of three in
one formula is refused: `abs` writes the inner root's square out, so the outer root is of no square as written. So is
the example of a claim with the less of three leasts or more. `tests/test_least_of_several.py` holds the whole
programs.

## Not done

- A window up to the first moment of an `until`, from a moment that is waited for, or between events; a window of
  the whole life of a motion (no end).
- The fact that the motion of a statement whose rates and start are the definition's at fixed arguments is on the
  right side of the number at each of its moments.
- A least in a rate, in what a motion says, in `given`, in `when`, or differentiated; the moment at which it is
  reached, as a number.

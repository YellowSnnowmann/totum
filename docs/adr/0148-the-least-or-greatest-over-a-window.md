# 148. The least or greatest of a formula over a window of a motion

- **Status:** Accepted
- **Date:** 2026-12-27

## Context

Physics names the least or greatest value of a quantity over a stretch of a motion as a number: the lowest point of a
ball thrown up at the speed u in its first t seconds, the greatest energy that a spring with friction has, the closest
approach of bodies up to a time T, as a function of their start. Inside one statement totum could say "f >= c at every
moment" (`lasts`) and "at some moment by T, f <= c" (`by`, [ADR 109](0109-moments-by-a-deadline-and-the-first-one.md)).
It could not name the number, so no claim could compare it at two starts, or say that it is continuous in the start.
ADR 109 listed this as not done.

The design note and its reviews (`design-W5-Q1-least-over-a-window.md`, `W5-Q1-design-review.md`,
`M7-M9-design-review.md`) are the source of this record. Its review found one blocker (B1, below) and four majors;
each is answered here. The design was written before ADRs 139 to 147, so each reader that they added was read again.

## Decision 1: the words

A definition of [ADR 119](0119-numbers-a-motion-defines.md) that ends at `at_time` may name extremes:

```python
low = follow(
    "low",
    [(z, w), (w, -1), (c, 1)],
    of=[u2, t2],
    start=[(z, 0), (w, u2), (c, 0)],
    clock=c,
    at_time=t2,
    least={"m": z},
)
m = low.bound("m")(u, t)
```

**What the number is.** Let A be the arguments and s(A) the start there. The rates are C^1 wherever they have a value
(ADR 119), so there is one motion x from s(A), on its largest stretch [0, tau(A)). The window is
W(A) = { t : 0 <= t < tau(A), t <= T(A) }, with T the time. `low.m(A)` is the greatest lower bound of f(x(t), A) over
W(A); a greatest is the least upper bound. It need not be reached: W(A) is open where x ends inside it. So a motion
that runs off inside the window cuts it there.

**When it has a value.** Exactly where s(A) has one, the rates have one at s(A) (so x begins), T(A) >= 0 (so W(A) is
not empty), and f is bounded on the right side over W(A). It need not be continuous in A, nor differentiable, nor
reached.

**The formula f** is made of the unknowns of the motion itself (the clock too, not the tangents of `along`) and the
arguments, each atom of the kinds of `follow_keys._OWN`, at any depth, and in the base rates or with a value whatever
is true (`follows._check_extremes`). So f has a value at every moment of x, and at s(A) where the rates do.

**Rules of the definition** (`_check_extremes`): it is `timed` (a window up to the first moment of another `until`
would need the moment before it); its rates, start and end hold no number of another definition and no field (the
motion that a step cites is then of `_OWN` alone); each extreme has a plain name, not a function word, not the name of one of its
unknowns or arguments, and not that of another extreme. The prover's `follow(..., least=, greatest=)` asks the same,
by the checker's own `_check_definition` (ADR 134).

## Decision 2: two steps give it a value and facts

sigma is 1 for a least and -1 for a greatest; c(A) is a formula of the arguments alone.

**`["over", d, k, at, cited, names, given, start, which, window, values, rates]`** (`over_window` in the prover)
gives the number at A a value and two facts, `sigma (m - c(A)) >= 0` and `sigma (f(s(A)) - m) >= 0`.

- `cited` is a shown `lasts` about the motion as written (`follow_steps._cited`: the rates by shape, unknown by
  unknown; the arguments its fixed numbers; nothing else in it), with no event, `when`, `must` or derivatives in its
  start. It takes for true at every moment nothing, or exactly `-until >= 0` as written: one claim, `>=` (not `>`).
- `which` names a claim P of its `always` of the kind `>=`, `>` or `==`. P is made again here (`_carried`, which
  makes `_OWN` alone), and c = f - sigma P must be made of the arguments alone; each atom of c(A) has a value already.
- Facts shown at A: `given`, each claim of the cited given; `start`, each claim of its start at s(A); `window`,
  T(A) >= 0; `values`, as for `ends` (ADR 126), null when the start and time have nothing to ask; `rates`, for each
  root, log and one over something of the base rates, inner first, what it is of at s(A): `>` for a root and a log,
  `>` or `!=` for one over (`extremes._rates_needed`).

**`["inside", d, k, at, cited, names, given, start, which, late]`** (`in_window`) needs the number to have its value
already, and adds `sigma (c(A) - m) >= 0`, or `> 0` when Q is strict.

- `cited` is a shown `lasts_for` about the motion as written, with no event, whose clock is the definition's. A
  `lasts_for` with an event ([ADR 144](0144-questions-with-events.md)) follows the motion with its jumps, and its
  `at_end` is of the state after them, which the definition's motion, with none, never reaches.
- `given` at A, `start` (but the clock) at s(A); `which` names a claim Q of its `at_end`, of the kind `>=`, `>` or
  `==` (a `!=` says nothing on one side), and c = f + sigma Q must be made of the arguments alone.
- `late`: T(A) - h(A) >= 0, with h the time of the `lasts_for`.

The kind of each fact is the checker's, never the file's. `ends`, `at_end` and `jet` never give such a number a value
or a fact: `_number_at` matches an int unknown, which it does not have, and `_jets` an int `by`.

## Decision 3: where it may be

Only in the claims of `numbers` (`show`), also inside `same_for_all` around `show`, and as an argument of another
number there. A definition with extremes in a statement of any other rule is refused
(`follows._EXTREME_ONLY`): "a least or greatest over a window is only for a claim about numbers that show makes, so
far". The design took it in the claims of motion rules too, at arguments that do not move; no row needs that, and it
is where the blocker B1 was. Each reader that differentiates a number refuses it by name, as the brief asks of every
reader that takes a number to be smooth:

| Reader | Refusal |
| --- | --- |
| `_change` (`formulas._follow_steps`), at arguments that move | "a least or greatest over a window has no rate as its arguments move: it need not be differentiable, nor continuous" (rate 0 where they are still) |
| `formulas._ask_held_still` (strict claims of `lasts`, ADR 66) | asks `_change` of each such atom: the review's B1 |
| a definition's rates or `until` (ADR 145, `follows._held_numbers`) | "a least or greatest over a window is in no rate and in no formula at which a motion ends: ..." |
| a template of `partials_at_most` (ADR 147) | "a bound on partial derivatives is of no least or greatest over a window: ..." |
| a jet (`jet`, ADR 119), a five-part atom with an unknown or a `by` | "a jet step is of a derivative in an argument"; the reader's words |
| the prover's chain rule (`core/unknowns._follow_change`) | the checker's words, after the number's name |

Every other reader takes a number that a motion defines by kind, and so refuses it as before: `given`, `when`,
methods, questions (whose statement is not `numbers`), `same_for_all`'s hypotheses at a chosen number
(`_losing_a_value`), its formulas and lists.

## The file

A definition may hold `"extremes": [["m", "least", f], ...]`; it is no part of `Follow.key`, so every end number keeps
its identity. A number is `{"follow": [d, null, [arguments], null, k]}`, five parts. Its identity is its definition's
key and `Follow.extreme_key`, (name, least, shape of f with the unknowns by place), not its place in the list: `use`
across two lists of the same extremes in two orders reads one number, and a least is never read as a greatest of the
same name and formula (`follow_keys._same_number`, `shapes._Keys`, `_Nested`, `bounded_partials._same_follow`). An
older checker refuses the five-part atom (length 4 only) and the field (`_only`), so it never misreads a new file.

## The words

A definition with extremes prints ADR 119's lines, then one line for each:

```text
low.m of (u2, t2) is the greatest number that z is not below at any moment from the start to that moment, while the motion goes on; it has a value only where t2 is not below 0, and z is not below some number at all those moments
```

A greatest reads "is the least number that ... is not above ...". ADR 126's prefix for roots and logs of the start
and the time comes first, and, if the rates have roots, logs or one over something, "each root and log in the rates
is of what is above 0 at the start, each one over something there of what is not 0, ". Every word is in
`lets._LINE_WORDS` or is a function word ("least"); "followed", "greatest", "have", "moments" and "while" were
reserved for it in wave 2. Every statement without extremes prints as before (ADR 71).

## Why it cannot let a false claim through

**`over`.** By `values` s(A) has a value; by `rates` each root and log of the rates is of what is above zero at s(A),
and each one over of what is not zero, so the rates have a value there and are C^1 near it (`_check_motion` puts
each atom that a derivative needs into the rates, or it always has one). So x exists on [0, tau) with tau > 0, and it
is the only motion from s(A) (Picard and Lindelof). By `window`, T(A) >= 0, so 0 is in W(A). The cited `lasts` has the
rates as written and the arguments as its fixed numbers, its given holds at A and its start at s(A), so it speaks of
x. With the window in `throughout` it speaks of x cut where T(A) - t >= 0 first fails, which is W(A) also when x ends
inside it (with `at_time` the clock is the time since the start, and its factor in `until` is 1 at A by `values`, as
`_check_motion` asks the clock's factor to be made of the time's atoms); without it, of all of x. So P holds at each
moment of W(A); f - c = sigma P as written, so sigma (f(x(t)) - c(A)) >= 0 there. f has a value at each moment, so
the bound over the non-empty W(A) is a number m with sigma (m - c(A)) >= 0, and as 0 is in W(A),
sigma (f(s(A)) - m) >= 0. A strict P gives `>=` alone: the greatest lower bound of numbers above c may be c. The
atoms of f(s(A)) get a value only after `rates` and `values` (review m4): each is in the rates or always has one.

**`inside`.** The `lasts_for` has no event, so it speaks of the motion that obeys the rates alone, as the definition's
does; one with an event speaks of the motion that jumps, and would read the state after a jump as x(h) (the code
review's B1, refused by name). It starts at s(A) (its start, but the clock, holds there; its clock is the definition's
and starts at 0). It shows that x goes on at least until the clock is h(A), and h(A) > 0 by its given, so h(A) < tau(A).
With `late`, h(A) <= T(A), so t = h(A) is in W(A). There sigma (c(A) - f(x(t))) = Q >= 0, strict if Q is, and
sigma (f(x(t)) - m) >= 0 by what m is. They add up to the fact.

**`use`.** A claim of `show` with such a number, used elsewhere, gives it a value at the arguments put in, as for
every number that a motion defines: its proof there showed one wherever its given holds. Nothing else gives one.

**The empty, the open and the cut window.** Empty: shut by `window`, `rates` and `values`; a cited statement that
speaks of nothing would need its given or start to fail at A, and the step shows both. Open: the only facts are "on
the right side of c at every moment", true of a bound that is not reached, and "beyond c at one moment that comes".
Cut: the facts speak only of moments before the end; nothing says that the window reaches T. A greatest of w with
w' = w^2 past 1/w1 has no value, and no step gives one.

**B1, the blocker of the review.** A strict claim of a `lasts` start is never differentiated by `_check_lasts`; ADR
66 needs it continuous in time, and a least at moving arguments may jump from 1 to -1. Here it cannot reach a `lasts`
at all (Decision 3). Behind that refusal, `_ask_held_still` lists such numbers among the atoms that may jump and asks
`_change` of each, which refuses one whose arguments move; it is the one guard on those strict claims, and a test
holds it. No other rule reads a strict claim's continuity without `_change`: `lasts_for` refuses every defined number,
and `in_proportion` differentiates.

**`happens` and `hits` with a cut that is not closed** (the review's section 2, m7). They read `throughout` only at
moments; their closing formulas (level, rise, count, deadline) hold no defined number (`_ask_in_rates_alone`);
stretches cut open at their right end exist already from strict claims; and `sure` is never set with a `throughout`.
None of them takes such a number now anyway.

**Other pieces** (review MA4). W5-N (ADR 145): a held number is asked `extreme is None` before its unknown is read,
which the W6-K2 note found would pass a number with no unknown. W5-J (ADR 147): a template refuses it, which its
"b <= 1" rule took. W5-K (jets of order K, built beside this): its builder refuses a jet of any atom that is not
smooth; a jet of such a number has no `by` here, and `_read_follow` refuses one. W5-Q2 refuses defined numbers in a
`goes` with events, and W5-Q3 cites rates -f, which no `over` matches as written.

**The kind tests** (wave 5's lesson 4). Each place that tests `kind == "follow"`, `.follow` or `.unknown` in
`certificates/` and in the prover's readers was read: those that refuse by kind refuse it; those that match an end
number (`_number_at`, `_jets`, `_derivative_of`, `_at_the_end`, the prover's `entries`, which keeps it apart) compare
an int unknown or `by`, which it lacks; those that key it compare `extreme_key`; those that differentiate refuse it.
`Follow.unknown` is `int | None`, so mypy listed every reader that indexes the unknowns with it, and each now asks.
A guard that is per word is not a kind test: `_cited` refuses a cited statement with events only for the `goes` of
`ends` (ADR 144), so `over` and `inside` each ask it of what they cite, and so do the prover's two words. The other
readers that cite a `lasts`, a `lasts_for` or a `goes` were read for it too: `ends` (its `goes`; its `first` is a
`joined`, which has no events), `at_end`, a method's `arrives` and `stays`, which refuse events, a question, which
takes one by ADR 144, and the links of `joined`, which refuse an event that has to happen.

**Work** ([ADR 129](0129-bounded-work-for-every-check.md)). Each new pass is spent as any: `_check_extremes` once per
definition, the step lookups by `_TERM` an atom, every made formula through `_carried`. A statement without extremes
enters none of the new paths (`_check_extremes`, the keys, the words, the window shapes in `_cited`): on the 167
programs of the wave-6 compare, the words and the work are those of the base, byte for byte.

## What was decided against

- **Taking it in the claims of motion rules** at arguments that do not move, as the design did: no row needs it, and
  each reader of those claims would have to be argued for a number with no rate. B1 was there.
- **A number of the statement's own motion** ("J is the greatest of f over this motion"): useless at another start.
- **A window that must be covered** (a value only where x goes on to T): a closest approach is defined across a
  collision, which ends the motion.
- **`m < c` from a strict P**, **derivatives of such a number** (the envelope theorem does not hold in general), and
  **one per definition**.
- **`unknown = 0` for such an atom**, instead of None: a reader that forgot `extreme` would read it as an end number.
- **Keying extremes inside the definition's key**: adding one would change every end number's identity.
- **The words `over` and `inside`** in programs: `over` is a name of the prover already, so they are `over_window` and
  `in_window`; the steps of the file keep the design's names.

## What is not done

- A window of the whole life (no end), up to the first moment of an `until`, from a moment that is waited for, or
  between events. The design's "no end" served one rewrite of a goal that its review advised against (MA1).
- Such a number in the claims of a motion rule, a way of `goes`, a question, `when`, a rate, `given`, a template, a
  formula of `same_for_all`, or differentiated.
- The own-motion fact: that a statement whose rates and start are the definition's at fixed A is on the right side of
  m(A) at each of its moments (the design's W5-Q1b).
- `over` citing a `joined`; f with fields, whole numbers, floors, integrals or tangents (a least of several is the
  leasts of groups, [ADR 154](0154-the-least-of-several-formulas.md)); the
  moment at which it is reached, as a number; a refusal of a let name like an extreme's (review B42): names of
  ADR 136 are not asked against extremes, so far.
- The prover does not look for `over_window` or `in_window` itself; they are given in `using`. It picks the first
  claim of the cited theorem that has a formula of the arguments on its other side. It takes no other side that
  divides (`1/(1 + w^2)` less itself), which the checker would take: that gives no false claim, but a file that the
  checker would take may not be written. (It asked the cited theorem's fixed numbers only to be among the
  arguments, where the checker asks them to be exactly the arguments that are in it; since
  [ADR 154](0154-the-least-of-several-formulas.md) it asks the same.)
- The site's reader of the five-part atom, `extremes` and the new line.

## Consequences

- `atoms.Follow` has `unknown: int | None`, `extreme` and `extreme_key`; `statements.Definition` has `extremes` of
  `Extreme`; `certificates/extremes.py` has the steps `over` and `inside`; `follow_steps._cited` takes `window`.
- The prover has `follow(..., least=, greatest=)`, `Follow.bound(name)`, `over_window` and `in_window`
  (`prover/motions/extremes.py`), and their records are written by the writer and made as the checker makes them
  (`witness/at_the_end.py`).
- `tests/test_least_over_a_window.py` holds the examples (a ball, a spring with friction, a motion that runs off, rates
  that divide, continuity in the start inside `same_for_all`) and every refusal, each of a written file changed.

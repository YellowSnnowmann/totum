# 123. Whole numbers and whole powers at every point, and in a chosen field's list

- **Status:** Accepted
- **Date:** 2026-12-23

## Context

Two refusals stood in the way of "for every whole N" in a statement about fields:

- **A premise at every point took no whole number.** ADR 113 made each claim of `everywhere` a polynomial in
  unknowns and jets. A whole unknown is an atom of its own kind (ADR 39), so even `F(y)^2 <= N eps^2` was refused,
  and a whole power `p^N`, which is `exp(N log p)` (ADR 61), twice over.
- **A chosen field could not be made of a whole number.** ADR 121 asked each member of a field's list to be a
  plain unknown, and its witness to reach plain unknowns only, as the witness is the field's example and ADR 113
  made an example a polynomial in plain unknowns. A number's list could hold a whole number already (ADR 110).

So these could not be said, though each is an ordinary claim: "for every whole N >= 1 and every push F with
|F| <= C p^N at every point, the motion stays below 2 C p"; "for each whole N there is a change S, made of N, whose
error is below C p^N"; "the N-th approximation errs by less than 2^-N".

## Decision

**No new atom.** For a whole N, `p ** N` is `exp(N * log(p))`, as ADR 61 makes it, and the language builds it only
where `p > 0` is shown. A proof uses the steps that are there: `exists` for the log, `exp_add`, `exp_log`,
`exp_mono`, `log_mono`, and `whole` for `N - 1 >= 0` from `N > 0`. A checked proof is one proof about free
symbols, so a proof with N free holds for every whole N at once, and for N below 0 too. No induction is added.

### A. Whole numbers and powers of fixed numbers in a premise

A premise of `everywhere` may hold, beside points, unknowns and jets:

1. **whole unknowns**, in its claims and its `where`, which are fixed in the motion, as every other unknown of a
   premise that is not a point;
2. **constant atoms**, in its claims alone: `exp` and `log` atoms made, all the way down, of fixed unknowns, fixed
   whole numbers and exact numbers alone. No point, no jet, and no other kind of atom (root, one over, wave, pi,
   floor, integral) is reachable from one.

`where` stays a polynomial in unknowns, whole numbers and jets, so ADR 114's open set for `differentiated` is as it
was: a whole number there is fixed, so `where` is still open in the points.

```python totum
x, y, C, p = (unknown(n) for n in ("x", "y", "C", "p"))
N = integer("N")
F = field("F", "1", of=[y], order=1)


@theorem
def a_push_below_a_whole_power_keeps_the_state_small():
    with given(C > 0, p > 0, 1 - p > 0, N > 0):
        with everywhere([F(y) ** 2 <= C**2 * p ** (2 * N)], at=[y], example=[(F, 0)]):
            return lasts(
                [(x, -x + F(x))],
                [4 * C**2 * p**2 - x**2 > 0],
                using=[
                    N - 1 >= 0,
                    log(p) < 0,
                    (2 * N - 2) * log(p) <= 0,
                    1 - p ** (2 * N - 2) >= 0,
                    p**2 == exp(2 * log(p)),
                    p ** (2 * N) == p ** (2 * N - 2) * p**2,
                    C**2 * p**2 - F(x) ** 2 >= 0,
                ],
            )
```

With `--proofs`, the second checker prints:

```text
field F of (y) through order 1, defined at every point
at every point y: C**2 * exp(2 * N * log(p)) - F(y)**2 >= 0
N is a whole number
x changes at the rate -x + F(x)
C, p, N never change
given: C > 0 and p > 0 and -p + 1 > 0 and N > 0
at first: -x**2 + 4 * C**2 * p**2 > 0
so, from then on: -x**2 + 4 * C**2 * p**2 > 0
```

It is false for a real N = 1/2: F = C sqrt(p) meets the premise, and from x = 0 the motion tends to C sqrt(p),
which is above 2 C p for p < 1/4. Only `whole` gives `N - 1 >= 0`, and with N a plain unknown the checker refuses
that step. The search finds the proof with the steps of p^(2N) <= p^2 named in `using`, and takes one to two minutes.

**Each premise has a value wherever it holds.** A new proof per premise, `everywhere_defined`, shows that each atom
of its claims has a value, at the premise's points as free numbers, from what is given and the premise's `where`,
with the jets as they are. So "at every point of `where`, the claim" means what it says, for every field: without
it, `F(y)^2 <= exp(2 N log(p))` with nothing given of p would be met by no field at p <= 0, and the statement would
say nothing there. For a premise that is a polynomial in unknowns, whole numbers and jets, the proof is empty.

**The example** may be a polynomial in the field's coordinates and in what is fixed, whole numbers too. The words
do not change: "N is a whole number" and "N never changes" are ADR 108's lines, and a power prints as ADR 61 prints
it, `exp(2 * N * log(p))`.

### C. A whole number in a chosen field's list

1. **The list.** A field's list in `same_for_all` may name whole numbers. Each is fixed in the motion, by ADR 121's
   check that what a list holds is fixed, which ADR 108 makes true of each whole number that a statement names.
2. **The witness** is a polynomial in the field's coordinates and its list, whole numbers of it included: for the
   mode N of a spring, `N**2 * q**2 / 2`.
3. **Whole powers of exact numbers in a witness.** A witness may also hold `exp(M_1 log(b_1) + ...)`, where each
   b_i is an exact number above 0 and each M_i is a polynomial with whole coefficients in the whole numbers of
   the list: `2 ** -N`, `3 ** (2 * N + 1)`. For each whole value it is a fraction, so the witness is a polynomial in
   its coordinates with exact coefficients, as ADR 121 asks. Its premise `F(y) == W(y)` then holds a constant atom,
   which Part A takes, and its `everywhere_defined` shows `log(b)` from `b > 0`.

**What a chosen field made of N can be.** One formula for all N whose shape in the coordinates is fixed: a
polynomial of fixed degree in the coordinates, with coefficients that are polynomials in N, in the other list
unknowns, and in whole powers of exact numbers. Not a witness whose degree grows with N, as `q^N`, nor one built
from the one for N - 1: there is no induction over a whole number whose step makes a field. A goal of that kind can
always be stated: inside `stated`, `numbers` takes the field alone.

### What is claimed of a chosen number at every point

ADR 110 asks a chosen number to be a plain factor of what is claimed of the numbers, as its formula is put in for
it at the top only. The same is now asked of what is claimed at every point (`_ask_premises_claimed`), with ADR
110's words: each atom of a claimed premise, all the way down, that is not an unknown, a whole number or a jet of a
chosen field reaches no chosen number. So `exp(2 N log(C))` with C chosen is refused, and so is a jet
`U(exp(C) * y)`. No false statement was found without this check: a chosen C left inside an atom is a free symbol
in a proof from what is given of the lists alone, which takes no given of C and no bound of it, so what it shows
holds for every C. The check keeps such a proof from showing something other than what the words mean, and will be
needed when a number's formula may hold b^N.

### F13: whole numbers of a motion are fixed

ADR 108's rule holds, and this leans on it. An event of `lasts` and a step of a method leave a whole number where
it is, so a statement cannot "take a better push at each event" by N -> N + 1. A point is never a whole number.
`goes_by` now holds each whole number of the other method's premises to itself: `premised` collected plain
unknowns only (`_unknowns`), so a whole N that was only in the other's premise could be put in as N - 1 by
`Placed`, which takes any whole formula for a whole atom. With `F(y)^2 <= p^(2N)` there, the premise here would be
`F(y)^2 <= p^(2N - 2)`, which lets F be larger for p < 1, and the endings, compared by name, would be said of those
pushes too. It is `_unknowns_and_wholes` now, as `given` beside it was. A link of `joined` may put in a whole
formula for N, as N + 1, with each `exp` there put in as the `exp` of the same power with that formula in: the
premise there, put in, is then one here.

## The file

- `everywhere_defined`: a list beside `examples_shown`, one entry per premise of `everywhere`, in order, the
  witness premises and the claimed ones too: the steps of a proof, empty where nothing needs a value. It is read
  with the other fields of `everywhere`, and asked of shown and open statements alike. A file without it is
  refused, so files written before are written again.
- No other field. A whole atom may now be named in a premise's claims and `where`, in `examples` and `field_choice`
  polynomials, and in `chosen_fields` lists. An `exp` or `log` atom may be in a premise's claims as Part A says, and
  in a witness as C.3 says.

## What the second checker asks

1. **Shape of a premise** (`_ask_shape`). Each atom reachable from `where` is an unknown, a whole number or a jet.
   Each atom reachable from a claim is one of those, or an `exp` or `log` atom. From an `exp` or `log` atom only
   unknowns, whole numbers and other `exp` and `log` atoms are reachable: no jet ("a premise with e to a power or a
   log of a field is not taken yet"), and no other kind. The unknowns and whole numbers that it reaches are in
   `fixed`, with the points of the premise counted, not taken away: a point there is refused with "a premise with a
   power of a point is not taken yet". Each unknown and whole number of the premise that is not a point is fixed,
   and none is a limit.
2. **Values** (`_check_defined`). The proof in `everywhere_defined` runs in a new `Run` with no premise at hand, so
   no `at_point`, and nothing moves. It may take for true what is given and the premise's `where`, and nothing
   else. For a premise claimed in `same_for_all` it may take for true only what is given of the lists, and their
   bounds, with `where`, as what is claimed is shown from that alone. Each atom of each claim then has a value.
   `exp` and `exists` give an atom a value only once what it is made of has one, so that is enough.
   - The `where` of a claimed premise is taken as it is, with its jets, and not with the witness put in, as
     ADR 121's proofs of what is claimed have it. That asks more, as it has to hold for every field, and it is the
     only choice for an open statement, which has no witness.
   - For a premise that is not claimed, in the statement inside `same_for_all`, "what is given" is what the
     statement inside is given but the formulas of the numbers, as for its example proofs
     ([ADR 122](0122-premises-around-numbers-and-in-goes.md)): what is given of the lists, what is claimed of the
     numbers, and the rest. So a stated goal and its proof pass one check. For a shown statement what is claimed
     is shown with the formulas; for an open one it rests on what is stated, as all else there does.
3. **Examples.** Each example reaches only the field's coordinates and what is fixed, plain or whole; the example
   of a chosen field, which is its witness, may have the powers of C.3. The example proofs are as ADR 113 has them.
4. **A chosen field's list and witness** (`_read_chosen_fields`, `_check_field_choice`). A list holds plain
   unknowns and whole numbers. Each atom at the top of a witness is an unknown, a whole number or an `exp` of the
   shape of C.3, asked term by term: one log in each term, to the first power, of an exact number above 0 with no
   atom in it, times whole numbers of the list with a whole coefficient. Refused: a term with no log
   (`exp(1 + N log 2)`, e times 2^N), a fraction (`N/2 log 2`, a root), a log squared, an `exp` inside, a log of an
   axis or of an unknown (of the list or not). Then the unknowns and whole numbers that the witness reaches are
   within its coordinates and its list.
5. **What is claimed** (`_ask_premises_claimed`): no chosen number inside an atom, as above.
6. **`goes_by`**: the whole numbers of the other's premises stand for themselves.

## Why it cannot let a false claim be checked

**Part A.** Take values of the fixed numbers, whole ones whole, that meet what is given. By check 2 each constant
atom has a value, the same at every point and every moment, as it reads neither. For a whole N, `exp(N log p)` is
p^N, and the facts that `whole` adds are true of N. Take fields that meet every premise, and a motion. At each
moment a proof holds for every value of its atoms that meets the facts it uses; `at_point` gives the premise at the
state, which is true, as a constant atom is the same number at every point and so is rightly left as it is by
`_instance`, which rebuilds only jets; and `at_point` is a fact only once each atom of it has a value in the run.
The rest is ADR 113's argument. The example meets every premise for every whole N, as its proofs are proofs in a
free whole N. A statement used elsewhere brings its premises, with a whole formula put in for N by `Placed`, and
each `exp` atom put in as the `exp` of the same power with that formula in, so the premise there is the premise
here at N + 1, not another one.

**Part C.** For each value of the list, whole N whole, the witness is a polynomial in the coordinates with exact
coefficients: `2^-N` is a fraction for each whole N. So it is a field defined at every point, of every order, made
of its list alone, as ADR 121's argument needs. The claimed premises are shown by proofs in a free whole N, so they
hold for every whole N that meets what is given of the lists. The rest is ADR 121's argument.

**Attacks tried, and what refuses each.** Each is a test in `tests/test_whole_numbers_in_premises.py`, in a file
changed by hand, with its message.

| Attack | Refused by |
|---|---|
| `F(y) - exp(y) <= 0` and `exp(y) - 1 - F(y) <= 0` where y < 0, put in at two points: `_instance` keeps `exp(y)`, one free number, so F(x1) - F(x2) <= 1 | check 1: no point under a constant atom (with it off, the file prints the false claim) |
| `exp(N log(F(0)))` or `log(F(y)^2 + 1)` in a premise: no formula is put in for the jet there | check 1: no jet under an `exp`/`log` |
| a root, one over, a sine, pi, or what moves, under a constant atom; an `exp` in `where` | check 1 |
| `F(y)^2 <= exp(2 N log(p))`, nothing given of p | check 2, and the example check, each on its own |
| a premise atom that has a value only through the example (`where=[F(y) > 0]`, example F = p/2) | check 2 runs with the jets as they are |
| an `at_point`, or `moving`, in the proof of a value | check 2: no premise at hand, nothing moves |
| `goes_by` with N := N - 1, N only in the other's premise | check 6 (with it off, the file prints the false claim) |
| `joined` with N := N + 1 and the premise here at N; `exp(2 N log p)` there for `exp(2 N log p)` here; N := x/2 | `Placed` and `_ask_inherited`, unchanged |
| an event that moves N | ADR 108, unchanged |
| a witness `exp(N log c)`, c in the list or not; `2^N` with N not in the list; `exp(N/2 log 2)`, `exp(1 + N log 2)`, `exp(N log(2)^2)`, `exp(N log q)` with q an axis, a nested `exp`, a log alone | check 4 |
| a chosen number inside a power in a claimed premise, `exp(2 N log(C))`, or in `U(exp(C) * y)` | check 5 |

## What was decided against

- **A whole-power atom `{"power": [P, n]}` for any real P.** It would need checker steps for `P^(n+1) = P P^n`,
  signs and order, each proved by induction on n, for one gain: a base that may be zero. ADR 61 refused the same
  atom for real powers, for the same reason.
- **Asking of a constant atom only what is asked of the other unknowns of a premise,** that those which are not
  its points are fixed: a point under `exp` would then pass, and the two-point attack above with it.

## What is not done

- **Powers of a point** (Part B of the design): `exp` and `log` atoms that reach a point of the premise, as
  `(C y)^(2N)` for a Taylor remainder. At a point they would have to be rebuilt as jets are, with the point's
  formula put in their `of`, and `differentiated` refused for them; that changes `_instance`, and is its own change.
  So checks 4 and 5 of the design are later.
- A whole-power atom for bases that may be zero or below; `(-1)^N`; `0^N`.
- `exp`/`log` of a jet in a premise, and roots, one-over or other functions of points, jets or fixed numbers in a
  premise (`C / N`, `sqrt(eps)`).
- b^N in a number's formula (ADR 110): `tells` would have to work it out exactly, with ADR 98's size cap.
- Witnesses of growing degree, sums of N terms, and fields built by recursion or induction over N.
- Fields and premises in `goes` (unchanged), and premises around a `same_for_all` of numbers alone.
  [ADR 122](0122-premises-around-numbers-and-in-goes.md) takes them.
- `p**N` in the printed words: a power prints as `exp(N * log(p))`.

## Consequences

- `certificates/premises.py` asks the shape of each premise (`_ask_shape`) and the proof that it has a value
  (`_check_defined`); `fields_chosen.py` asks the shape of a power in a witness (`_ask_power_of_exact`) and that a
  chosen number is a plain factor of what is claimed; `rules_methods.py` holds whole numbers of premises in
  `goes_by`; `statement_reader.py` reads `everywhere_defined` and whole numbers in field lists.
- The prover takes whole numbers and constant atoms in `everywhere` and `claimed_everywhere`, whole numbers in a
  field's list and powers of exact numbers in its witness, writes `everywhere_defined`, and gives each constant
  atom of an instance a value before `at_point`.
- A substitution of the prover (`_replaced`) without `with_e` now leaves alone an `exp` or `log` that is made of
  none of the names put in for, and is not put in for itself, where it refused every one before. That reaches
  each of its callers, and not only premises: events, the keeps and steps of a method, `repeats`, the `each` of an
  ending, limits, discovery, centres, series, the residuals of a system, and integrals. So a `lasts` with an
  event that halves x now shows a claim with `p ** (2 * N)` in it, as the tests do, where it was refused. Such an
  atom is the same number after the substitution, and the second checker takes nothing from it on trust: it
  puts an event's step into its claims, as it puts in a link or a method, with `Placed`, which asks of each `exp`
  that it is e to the power put in. An event that moves what an `exp` is made of, as x in `exp(x)`, is still
  refused by the prover.
- Every statement without these prints as before. Files of proofs written before have no `everywhere_defined`, and
  are written again.

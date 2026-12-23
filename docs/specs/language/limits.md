---
description: What the language does not do, in groups by topic, with a link from each limit to the page that explains it.
---

# Limits

Every tool stops somewhere. This page lists where Totum stops, so that you can tell a claim it cannot make from a
claim it got wrong. Read it before you build on a word you have not used yet, or when a program is refused and you
want to know whether that is a mistake or a limit.

This page is part of [the language reference](../language.md). Most limits are also on the page of the word they
belong to, and each group below links there.

A limit is a refusal with a message, and not a quiet guess. Here are four of them, as a program meets them:

```python totum
def refused(make):
    try:
        make()
    except ChemError as error:
        print(error)


@main
def four_refusals():
    """Print what Totum says when it is asked for more than it can give."""
    # Two reactions in one: the coefficients have no smallest answer.
    refused(lambda: balance(hydrogen + oxygen >> hydrogen_peroxide + water))
    # A SMILES line is one substance, so a line with two is refused.
    refused(lambda: read_smiles("CC.O"))
    # An exact amplitude of a 1009th of a turn would take too long to write down.
    refused(lambda: turn(1 / 1009))
    # This exact power needs a denominator with over two million bits.
    refused(lambda: quantity("0.5") ** 2_000_000)
```

It prints:

```text
the coefficients are not unique: this combines independent reactions
cannot read the SMILES 'CC.O': it holds several substances; read each part between dots on its own
an exact amplitude cannot hold 1009 steps around the circle, as it would be too slow; use phase(angle), which has a bound on its error
exact result exceeds 2000000 bits; keep the calculation in smaller numbers
```

## Real functions

[Incomplete Gamma](functions.md#incomplete-gamma) takes an exact dimensionless shape
above zero and at most 64. The median requires a shape from 1 to 64. These two words
operate on numbers and quantities.

## Laws and models

A law in the library is a statement of what people have found. Totum checks what follows from it.

- A [derived law](laws.md#core-derived-and-empirical-laws) can use symbolic law declarations
  and checked numerical comparisons from a theorem. The law's range must establish the
  theorem's hypotheses. Unfinished theorems are refused. The theorem and law share the same
  unknown objects. Analytic expressions must use declared unknowns and have a value in the
  range. Bounded agreement laws still use polynomials. Only extra model variables can be
  constrained by the proof context.
- Totum takes core laws as given. Testing a case against a law does not show that nature obeys it, and several laws are
  approximations, as their docstrings say. Each law has its range in [laws](laws.md#laws-and-the-library) and in
  [shortcuts and ranges](../ranges.md).
- The raw physics behind a [reduction](laws.md#reductions) is itself a model, such as molecules as hard balls. It
  may cut time or space into steps. A proved reduction bounds the error against a positive
  exact reference at a stated time. The motion must exist up to that time. The proof covers
  neither the discretization error of a trial nor departures from the model in nature.
- `read_nist_levels` reads local ASD CSV in cm⁻¹ with the uncertainty column enabled. It refuses
  qualified levels and missing uncertainties unless the caller explicitly allows rounding bounds.
- `@fit` marks an already fitted formula and the table cells used to choose it. Totum does not find the
  coefficients; it refuses to compare predictions with those same cells, including arithmetic copies.
  See [fitting a formula](../tables.md#fitting-a-formula).
- A file of proofs says what follows from a law, and not that nature obeys it. See
  [the second checker](../certificates.md#limits).

## Searches and worlds

[Finite state graphs](../finite-states.md) have up to 4,096 explicitly listed Boolean states with one to 64 coordinates each. A claim about a graph is relative to its transition table.

The [finite-state projection bound](../markov.md#finite-markov-chains) proves an escape-probability bound only from outward-rate bounds supplied by the caller. It does not derive those bounds or model a countable process.

These words look for something, or follow things in time. They give data, and a result of "nothing found" is not a
proof.

- `kept`, `rising`, and `reasons` give data, not proofs. An empty list does not show that nothing is kept
  or rises, and `rising` looks at only some sums. See [finding what lasts](../discovery.md).
- `simulate` fires the first reaction in the list whose reactants are all present. It has no rates,
  temperatures, or equilibria.
- `Motion.equilibrium` solves affine rates for at most six states when their matrix is provably
  nonsingular. It refuses nonlinear rates or a matrix that may be singular. A zero rate at the
  derived point does not show that the motion approaches it or is stable. See
  [laws and worlds](laws.md#reusing-a-motion-in-proofs).
- An [event that has to happen](../every-case/lasts.md#events-that-have-to-happen-and-clocks-that-start-again)
  (`first=`) is the only event of its `lasts`, takes `>=` or `<=` only, and is refused where its level may come to zero
  with no change and be left so. Nothing is said after events pile up, and `joined` does not take such a `lasts`. Its
  level takes no field, and a whole number in it is fixed. Inside `same_for_all`, a `when` of `so` names something
  that moves.
- [`settles_at`](../every-case/in-the-end.md#approach-a-named-equilibrium) takes autonomous
  polynomial rates with a closed bound on each moving coordinate. It checks the first Lyapunov
  derivative and up to four more derivatives. It gives no arrival time and takes no events or
  assumptions about what holds throughout a motion.
- [`periodic_orbit`](../rounds.md#a-return-map-on-a-section) takes two autonomous polynomial rates
  and a coordinate section with a transverse crossing. It certifies an orbit from some point
  in the interval. [`hopf_at`](../hopf.md) takes a planar rational polynomial family with one
  parameter and an exact point. It requires a nonzero trace derivative and Lyapunov coefficient.
- A world knows no events, such as a collision, other than what its rules do at each tick. See
  [worlds](../worlds.md).

## Numbers and amplitudes

- Pass numeric library arguments as exact numbers, quantities with the required units, or
  formulas where the law supports them. A Boolean in a numeric argument raises `ChemError`
  naming that argument before the law checks its range. For example, use the number `1`
  for a Mach number of one. A range query with `.applies(...)` returns `False` for a Boolean
  in a numeric argument. Parameters declared to accept truth values, such as flags, still take
  `True` and `False`.

- Exact division and powers in a program, exact quantities, and their unit conversions
  allow up to 2,000,000 bits in each part of a reduced result. See [size of exact
  results](numbers.md#size-of-exact-results).

- `celsius(x)` makes a temperature point from a plain Celsius coordinate. Kelvin `Quantity` values are
  differences, and pH and dB readings are separate bounded log values. See [values](../values.md#numbers)
  and [the number words](vocabulary.md#numbers-units-and-errors).
- `measured` refuses unregistered citations. A program cannot load two different declarations
  under one key. See [sources and conditions](numbers.md#sources-and-conditions).
- `turn` refuses numbers that would need over 256 fractions to write, such as a 1009th of a turn, or a 101st plus
  a 103rd. They would be too slow. Use `phase(angle)`, which has a bound on its error. See
  [exact amplitudes](numbers.md#exact-amplitudes).
- The numerical error function needs its whole input interval in `[-1, 1]`. Gamma
  takes a positive exact number or a formula proved positive. Tangent needs a
  nonzero cosine. See [the real function domains](functions.md).
- `exact_log(2)` has checked rational bounds. An equality that would give a rational witness an
  irrational value, such as `given(t == exact_log(2))`, has no such witness. See
  [the log of a number](../exp-log/exact-log.md).

- [Fresnel integrals](functions.md) take numeric dimensionless arguments. Each output radius
  includes the input radius, since neither integrand exceeds one in magnitude.

## Proofs for every case

The [rank and kernels of a formula matrix](../vectors.md#rank-and-kernels-of-formula-matrices) need
enough pivots that are provably nonzero and a kernel basis valid throughout the current givens.

[Symbolic matrix exponentials](../linear-motions.md#use-a-state-in-a-theorem) use a dimensionless
time formula and require the full rational spectrum of a rational matrix of size one to six.
A nilpotent matrix uses rate zero by default.

[`two_state_relaxation`](../markov.md#two-state-relaxation) needs nonnegative rates whose sum is
provably positive. Rates share a unit and are unitless or in inverse time.

[`follow`](../every-case/numbers-a-motion-defines.md) defines numbers for claims of `show` and the rates of
`lasts`, `happens`, `hits`, `eventually` and `joined`, so far: not in what is given, not in what a motion says, not
as a derivative in a rate, and not where something holds at every point. Only `lasts` takes `ends` in its `using`. Its
start and its `at_time` are sums of products of the arguments and pi, its rates and `until` are smooth, and only
first derivatives in an argument are given. `ends` takes a `lasts_for` as what shows that the motion goes on, and
not `reaches` or a `joined` with `by`. A motion that starts on its level (`leaving`) is not taken.

[`tangent`](../every-case/joining.md#derivatives-in-the-start) gives derivatives in the start up to
order 12, along directions and in numbers that never change and are moved wherever they are, at a
time held fixed: not the derivative at a return or a hit whose moment moves with the start. Its rates
are made of sums, products, roots, one over, waves, e, logs, atan, erf, Gamma of what never changes
and whole numbers; Gamma of what moves is refused, as the checker knows no derivative of Gamma'. No field is taken in
its rates yet. An unknown that the start does not move may not lean on one that it does, nor on a
moved number, nor be inside a root, a log, atan or Gamma. What the derivative divides by has to be
in the motion's own rates: write `(1 + x**2) / sqrt(1 + x**2)` for `sqrt(1 + x**2)`. A direction
holds no moved number, nothing taken for true ties a moved number to anything else, and a number
of `same_for_all` is not moved and is not made of one. Only
`joined`, `tells` and `goes` say what the derivatives are. The second checker works out at most
500,000 products of terms for them: order 2 of 12 unknowns with three roots passes, and order 3
does not, nor does a mixed second derivative of such a flow
([ADR 125](../../adr/0125-higher-derivatives-in-the-start.md)).

These limits are about what the prover can show for numbers that nobody has chosen. The prover also refuses a
claim that it cannot show, with a case if it finds one.

- `increases`, `mean_value`, and `taylor_bound` are for polynomials, waves, roots, quotients, `exp`, and `log`,
  where the proof shows that each denominator, each root, and each log has a value between the ends. They give an
  inequality and no point `c`, and no strict form. A root is refused at a point where it is zero. `show` does not
  look for the formula whose rate gives a claim: you write it. See [intervals](../intervals.md).
- [Box roots](../roots.md#use-the-root-in-a-later-theorem) require a fixed system of rational
  polynomials in one to six variables and a strict Krawczyk inclusion. Their coordinates are
  fixed in a proof. Point witnesses require rational values and cannot sample these coordinates.
- A power of an unknown that is not a whole number or a half is `exp` of a `log`, so its base has to be shown above
  zero, and `(-1) ** n` is refused for a whole `n`. Six of its laws need a hint. See
  [a power that is not a whole number](../exp-log/powers.md).
- `show(..., rates=..., using=[...])` checks a comparison at the last moment in a chain.
  Each theorem contributes only the claims [valid at that moment](../every-case/joining.md#what-each-proof-contributes).
  For a claim from that moment onward, use `joined` with `always`.
- `joined(..., by=(t, T))` waits only for a `hits` with a clock and a deadline, or a `joined` with `by`, with the
  clock `t` itself and a deadline shown from what is given to be at most `T`. `happens`, `settles`, `reaches`, and
  `encloses` say no time, so they are refused, and so is `by` with nothing that waits. `joined(..., first=g >= 0)`
  takes `>=` or `==`, and not `>`. `g` is at most 0 at the start, from what is given, `throughout`, and `start`
  alone, and has a value at every moment. No theorem waits, a theorem about numbers is not used at the first moment,
  `always` is refused, and nothing builds on such a theorem. Both are in the endings of `tells` and the ways of
  `goes`, in `says`, and in no assumption. See [by a deadline, and the first moment](../every-case/joining.md#by-a-deadline-and-the-first-moment-of-something).
- `handed_over(first, second)` takes two theorems that used `reaches`, or a first that used `emerges` (the box that it
  shows is the start of the second), with the same number of them, put together
  in order. It has no rates of its own, so `joined` cannot use it, and it can only be the second of another
  `handed_over`. Each claim that the second starts from, and each it is `given`, has to follow from *one* claim of the
  first's goal, or of what the first is given or starts at about what does not move in it: a positive multiple of it,
  and a number more. Nothing is combined, so a start of `r >= 1` is not shown by `r >= 1/2` and `r <= 4`. A claim that
  the second is given about unknowns that the first never mentions stays assumed. It does not say that the hand-over
  is at the first moment at which the first goal is met, as `reaches` does not say that. Two unknowns that are named
  alike but are not the same unknown are not put together. See [rates that change](../orbits.md#rates-that-change).
- `show(..., sos=...)` checks a supplied sum of positive rational multiples of polynomial squares. The claim has
  to be polynomial and `>= 0`; squares must use plain unknowns and have the same unit when squared. Their exact
  sum must equal the claim. With `totum[sos]`, `sos=True` searches for squares under the same rules. It considers
  at most 48 monomials before filtering by units. See [finding a sum of squares](../every-case.md#finding-a-sum-of-squares).
- A claim that chose by what is given in it, or by the side of an `if`, must change nothing outside itself. It
  is looked at through names, lists, dicts, sets, objects, classes, functions, iterators, and generators, but not
  into objects of Totum, objects written in C, or an error that the program catches. A cache of `functools`
  forgets instead. See [ADR 69](../../adr/0069-choices-stay-in-their-claim.md).
- `partial(f, x)` needs a single real unknown for its axis and a smooth formula. Denominators
  must be nonzero, and square root and logarithm arguments must be positive. In a pointwise comparison, add, subtract, multiply, or take nonnegative whole powers of derivatives. You
  can divide by a formula free of derivatives. There are no validated
  PDE enclosures or initial and boundary value proofs. See [partial derivatives](../language.md#partial-derivatives).
- `field` needs distinct unbounded real unknowns as coordinates and a nonnegative integer
  derivative order. Its name cannot be a word that a proof prints for a function, such as `sin`,
  `partial`, or `pi`. Call it with one exact formula for each coordinate, in that coordinate's unit.
  When an argument changes along an axis, the chain rule needs the next jet entry for that
  argument. A required entry above the declared order is refused even if it would cancel later.
  The rule covers pointwise claims. The proof search can treat applications at symbolically
  different arguments as independent, even if a given relates those arguments. A given about
  a jet at one point gives no identity to differentiate in a neighborhood. In pointwise numeric
  proofs, `given` can compare partial derivatives. Their domains must follow from earlier
  premises. An explicit example assigns exact values to coordinates and individual jet entries,
  with equal values for coincident entries. A comparison involving several jet entries belongs
  in `given`. Name each entry separately in the example, and only entries that some given
  mentions. A `given` about partial derivatives belongs to `show` of a claim about numbers.
  `there_is`, `refutes`, and motion claims refuse it, and branches under one are not joined
  into a `cases` statement.
  [ADR 105](../../adr/0105-fields-of-unknown-shape-and-first-order-parts.md) describes the jet rule
  and evaluation at zero.
- A field is in the rates and claims of `lasts`, `happens`, `hits`, `eventually`, `joined`,
  `tells`, and `goes` only. Every other motion word refuses it, and so does a `repeats` step, and what an event
  makes or when it happens. A field in a rate needs one order more than its derivatives there. A
  `joined` with a field in its rates never says that its goal is sure to come. `kept` and `rising`
  do not differentiate fields. See [ADR 112](../../adr/0112-fields-in-motions.md).
- `everywhere` takes polynomials in unknowns, whole numbers and fields only, with no division, root,
  or other function, and points that the motion claim does not speak of. A claim, and not `where`,
  may also have e to a power and logs of fixed numbers and exact numbers alone, as `p ** (2 * N)`:
  not of a point (`(C * y) ** N`), of a field, or of a root or a division, so far, and not
  `C / N` or `sqrt(eps)` ([ADR 123](../../adr/0123-whole-numbers-in-premises.md)). It needs an example for each field
  in it, and refuses a `given` about a field beside it. A claim about numbers takes none: show it
  outside the block. A stated method may take one, and its example is checked all the same. A
  method that goes by another takes the other's premises word for word. The prover uses a premise only at the arguments of a field application in
  what it proves, and only where `where` is quickly shown there. An equation is differentiated
  only where `where` is `>` or `!=`, and an inequality never. A premise about a derivative holds
  point by point: nothing integrates it, so `|F'| <= L` gives no bound on `F(a) - F(b)`. A field is
  defined at every point. In `goes` a premise names no number of a way or of an assumption, each premise of a
  side of a split is one here, word for word, and the number of a split is no point of one
  ([ADR 122](../../adr/0122-premises-around-numbers-and-in-goes.md)). Around `same_for_all` with numbers alone, a
  premise names no chosen number; a bound that a chosen delta puts on a field is said through one more fixed number d,
  with the premise `F(y)^2 <= d` and `delta - d >= 0` given. With a field chosen, a premise that names what is chosen
  is claimed of it ([ADR 121](../../adr/0121-fields-known-to-exist.md)). A
  `tangent` takes a premise about a field that its rates are without. `lasts_for` takes no whole number and no
  field, and a step that moves on takes no premise at every point and no field in its rates. See
  [ADR 113](../../adr/0113-what-holds-at-every-point.md) and
  [ADR 114](../../adr/0114-differentiate-an-identity-on-an-open-set.md).
- `first_order(f, eps)` checks smoothness on the zero slice. Zero must be in the interior of
  the axis's declared range. Give any needed domain facts using inputs independent of `eps`.
  Denominators and root or log arguments are checked even when their terms cancel.
  The source may contain partial derivatives. Build it before any previous first-order step.
  A moving field argument needs the field to declare enough derivatives for the chain rule.
  All field arguments
  must be defined and smooth at zero, including those retained when a term cancels.
  You can use the result in a later `partial`. Factored pairs can be added, subtracted,
  negated and multiplied. The pairs must use the same axis, and each factor must pass
  the same checks at zero even if its contribution to the result vanishes.
  Uniform bounds on the quadratic remainder are deferred. See [first-order parts](../language.md#first-order-parts).
- `pulled_back(metric, to)` evaluates on symbolic events. It requires a source
  metric with one row and column per old coordinate and one distinct real unknown
  per new coordinate. It computes a tensor and leaves chart invertibility to a
  separate proof. To check curvature in the new chart, first show equality with an explicit
  metric and pass that metric to `Curvature`. See [changing metric coordinates](../language.md#changing-metric-coordinates).
- `least` and `greatest` take written-out polynomials in unknowns. There is no set type.
  See [least and greatest](../finite-sets.md) for the limits on changes and substitutions.
- [`goes`](../goes.md#limits) is no link of any rule but another `goes`. A number of one of its ways is a formula, never
  where something settles. An assumed `always` is never refuted by a moment that is sure to come.
- [Indexed sums and products](../series.md#indexed-families-sums-and-products) use one symbolic
  length and polynomial terms. The ranges start at zero and can include the next index. Arbitrary
  intervals, nested folds and symbolic extrema are outside this rule.
- A theorem that speaks of unknowns has to show something about them on some path, or it is refused. An unproved
  theorem also needs `@theorem(example=[x == 2, ...])`; Totum checks the givens and goals at those exact values.
  A theorem that shows only methods (`tells`) or how motions go (`goes`) has no such check, since no exact
  instance follows a method or a whole life through time, so it needs no example.
  This catches a false goal but does not prove it for every value. `encloses` also checks an exact start against
  its verified tube, and `reaches` checks a verified path from its starting box. With `example_time`,
  `happens` checks the endpoint goal and `settles` checks its bound and direction over a finite run.
  These runs use the [enclosure checker](../flows.md), with polynomial bounds and rates that can include division, exponential, and log. The check reads names
  in the theorem and in functions it calls. An unknown reached only through an attribute, as in
  `state.x is not state.y`, is not seen. See [ADR 67](../../adr/0067-a-theorem-has-to-show-what-it-speaks-of.md)
  and [examples for unknowns](../language.md#examples-for-unknowns).
- A whole unknown is a fixed number of a motion only by `lasts`, `happens`, `hits`, `settles`, `eventually`,
  `returns`, `joined`, `tells` and `goes`, and never has a rate. A number of a way of `goes` is a plain unknown,
  and its formula may be made of whole numbers that are fixed. A list of `same_for_all` may hold one. The rates of
  a `tangent` take none yet. A floor is in no motion. The prover uses one fact of whole
  numbers by itself, `P - 1 >= 0` from `P > 0`; floors and divisors are written by hand. See
  [ADR 108](../../adr/0108-whole-numbers-in-motions.md).
- A root or a log that cancels is still asked to have a value, as a division that cancels is. See
  [what cancels still counts](../every-case-trust.md#what-cancels-still-counts).
- The rate added up by [`returns`](../returns.md) must be a polynomial in the countdown with
  fixed coefficients. A division by the countdown or dependence on another moving unknown is refused.

## Integrals

An `integral` is for a narrow set of formulas, and the page on integrals gives the exact edge. The short version:

- An `integral` is for polynomials and e to a power of them, with a separate path for polynomials in `t`,
  `sin(t)`, and `cos(t)` (also multiplied by e to a polynomial) on the exact rate map `t' = 1`. That path has
  only zero, fixed ordinary-angle, and whole-turn ends.
- With a log, a division, or a root, an integral has its value only between ends in a known order, where each of
  them has a value, and it does not move in a motion.
- Waves do not mix with logs, division, or roots. Positive infinity needs an exponential tail
  with negative rational slope. Substitution of the integration variable uses a polynomial map
  with finite ends. Theorem placement uses the endpoint value of a total integral.
  See [definite integrals](../integrals.md).
- [`gamma_integral`](../integrals.md#power-law-integrals-with-an-oscillating-tail) handles the
  power-law family with `Re s > 0` and `Re b > 0`, or nonzero purely imaginary `b` of known sign.
  The latter requires `Re s < 1` for ordinary convergence, or `abel=True` for the Abel limit.
  Only the principal branch is supported. Complex Gamma rules have no numeric examples, rates
  with changing arguments, or substitution into their arguments.
- `abs_wave_integral` splits only at the half multiples of pi, takes no `t` in its factor, and gives a symbolic
  end a value only for an antiderivative that is zero where the wave is. See
  [the size of a wave](../integrals/waves.md#what-it-does-not-do).
- `by_parts` is the only rule that lets an unknown change along an integral, and it leaves one of its two
  integrals open. See [integration by parts](../integrals/by-parts.md#what-it-does-not-do).

## Lattice rotations

- The [crystallographic check](../geometry.md#rotations-of-periodic-lattices) takes integer matrices of determinant
  one in two or three dimensions, with a matching positive definite rational Gram matrix. It checks a supplied
  rotation of the lattice. Finding symmetries of a crystal's atomic arrangement requires more information.

## Chemistry and drawings

- [Exchange flux limits](../networks.md#a-network-with-a-boundary) are exact amounts per time,
  optionally per mass. They constrain individual boundary columns. They give neither reaction
  rates nor the fluxes that can occur together at steady state.
- [Network conservation checks](../networks.md#check-what-a-network-conserves) use exact
  rational arithmetic. Chemical balance requires formulas and charges. The ATP check
  covers one named ATP hydrolysis pool per call, with all exchanges closed and
  nonnegative flux in each declared direction.

- [Steady-state production proofs](../networks.md#production-at-steady-state) speak about the
  given matrix and limits. Ordinary reactions run forward. Use `weakly_producible` for
  the reversible, bound-free question. `at_most` requires a feasible steady state with a finite
  maximum. `blocked` and `coupled` require both signed bounds to be attained and zero.
  The exact search is for small
  networks and gives no performance guarantee at genome scale.

- A molecular drawing has no coordinate data, so it cannot report a molecule's distances or angles. Exact Euclidean
  points, squared distances, and cosines are available separately in [geometry](../geometry.md). A drawing cannot
  show a bond shared by three atoms, as in diborane, or handedness other than at an atom with four neighbours or
  three and a lone pair. See [bonds](chemistry.md#bonds).
- Two molecules that differ only in where their double bonds are count as one.
- InChI gives an amino acid and its form with a charge at each end the same text, so `read_inchi` gives the one
  with the fewest charges.
- Masses use the abridged IUPAC standard atomic weights and neglect the mass of electrons that ions gain or lose.
- `balance` fails if the coefficients are not unique up to scale.

- A [knockout](../networks.md#gene-essentiality) needs a gene in the supplied rules.
  The intact network must attain a finite positive maximum. A feasible knockout must
  attain a finite nonnegative maximum. Positive reaction lower bounds can make the
  knockout infeasible, which requires a Farkas certificate.

## Sequences and genomes

- `show_gene_reaction` retains its input coding sequences in the proof file, and its words print the
  code, each coding sequence, and each protein in full. Supply public reference sequences. A gene name,
  organism, or citation with a line break or another character that is not printable is refused. Translation needs a whole coding sequence, and the reaction needs an explicit
  organism and citation for each assignment.

- `read_gene_set` reads a local table with one contiguous DNA coding region and one annotated protein
  sequence per row. It requires a reference build in the file and a whole number of codons in every
  coding sequence. Use the library to check translation.
- A sequence is letters, not atoms. `read_genotypes` reads only the raw files of 23andMe and AncestryDNA, and does
  not move positions from one reference genome to another. See [sequences and genomes](../sequences.md).

## The checker and Python

- The `totum` command supplies the names a program is given. For plain Python and editor tools, import
  those names from `totum.prelude`. See the [editor setup](../command.md#let-your-editor-know-the-names)
  and [how Totum runs Python](../command.md#python-in-a-program).
- `--evidence` records imported modules while a program runs, including modules imported with
  `__import__` and modules reached through `use`. The allowed standard-library roots are `array`, `bisect`,
  `collections`, `copy`, `dataclasses`, `fractions`, `functools`, `itertools`, `operator`, `textwrap`, `types`,
  and `zlib`, as well as `totum`. Direct imports of `comb`, `factorial`, `gcd`, `isqrt`, `lcm`, and `perm`
  from `math` are allowed. `import math`, other imports from `math`, `random`, and `decimal` are outside imports.
  The library and examples also test their import statements against this list, including statements in
  functions that checking does not call. `--certified` independently rechecks a theorem that
  directly returns a supported proof word. The return can be inside `with given(...)` and use the
  original Totum words. Other Python control flow remains in the execution of the program.

- `use("name")` looks beside the calling program and then in the library. A local program with the same
  name as a library program is refused, not preferred: `use` raises a `ChemError` that says to rename the
  local one. Every library file name is unique, so the name alone says which program is meant. A library program
  that uses its own sibling is not a collision. See [how `use` finds a program](../../../src/lib/README.md#how-use-finds-a-program).
- [Linear programs](../linear-programs.md) take constraints `A x <= b` with `x >= 0` and rational numbers.
  An unbounded optimum and a feasible system have no certificate of the other kind, and the search raises
  `ValueError`. The exact simplex suits small programs: sparse systems of 72 by 95 took 0.03 s, 150 by 200
  took 3 s, and 300 by 400 took 255 s.
- The [`statistics`](../../../src/lib/statistics/statistics.totum.py) program refuses floats. Its fits, updates and tests
  describe the stated model and exact data only, with no measurement error, selection, or model chosen after
  seeing the data. Poisson tails carry the error bound of `exp`, and a line fit needs two different x values.

## Existential claims

Explicit witnesses for `there_is` use exact polynomials in ordinary or whole unknowns, with
matching units. Bind each chosen unknown once. Terms are substituted simultaneously, so a term
may refer only to unbound unknowns. A bound whole unknown takes a whole constant. Claims that
use roots, waves, divisors with unknowns, or other derived atoms fall outside this rule.

Without a witness, `there_is` and `refutes` search finitely many exact points and refuse the claim
if the search finds none. A `refutes` witness assigns an exact constant to every unknown in the
target's givens and comparison. Point certificates support plain and whole unknowns.
Existential claims and refutations cannot be used as universal comparisons in `show`.

A question (`whether`) asks about one claim about numbers. It is not about a motion, and not about
an unknown with a bound below or a range, whose bound the words could not say. Its side no is one
exact point, as for `refutes`, so its claim and what is given are polynomials in plain or whole
unknowns; its side yes is a claim that `show` proves with `using`, not with `sos=`. It takes no field,
no partial derivative, no root of a box, and no unknown named pi, whose words would read as those of
another question. A question is not a fact that `show`, `using`, a law, or `joined` may use, even
one answered yes. `joined` builds only on claims about numbers and on the motion rules that the
second checker takes as links; it refuses `there_is`, `there_is_by`, `refutes`, `root_between`, and
every other rule.

## Numbers the same for all

[`same_for_all`](claims.md#numbers-the-same-for-all) says that there are numbers, each made of its own list alone.
[ADR 110](../../adr/0110-numbers-the-same-for-all.md) says why each of these is so.

- A formula is made of the unknowns of its list by sums, products, and divisions, with exact numbers, so far. A root,
  pi, `exp`, `log`, a wave, a field, a whole number not in its list, a floor, a least, or an integral in it is
  refused, as the second checker works each number out exactly at the exact witness of the statement. In `tells`
  that stays so.
- A list holds plain unknowns and whole numbers that do not move, and no number: write out what an earlier number is
  made of. A number is a plain unknown, never a whole number.
- What is claimed of the numbers, and the bound of a number, is shown from what is given of the lists alone, with
  each number as a plain factor. What is taken for true at every moment, at first, or at an event, and names a
  number, has to name something that moves, and so does the comparison of `first`.
- In the rates, and in what is taken for true at first, at every moment, or of each motion of `goes`, no root, one
  over something, log, integral, or number that a motion defines is made of a number or a field that is chosen
  ([ADR 126](../../adr/0126-numbers-a-motion-defines-in-claims.md)): `sqrt(C - 2)` in a rate has no value at C = 0,
  and then no motion is spoken of. A polynomial that a bad choice makes false is not caught. A root of what is
  written as a square, as `abs(x - C)` is, is taken. `sqrt(1 + C**2)` and `1 / (1 + C**2)` have a value for every
  C too, and are still refused, as only a square is read as written.
- `show` says one claim, with `show`, `lasts`, `happens`, `hits`, `eventually`, `settles`, `joined`, `tells`, or
  `goes`. It takes no cases, and a comparison that it asks says a second claim, which is refused: ask it around the
  word. Around `goes`, what is assumed of each motion and names a number has to name something that moves, and with
  `exact` a formula is made so that each number is a fraction, as in `tells`.
- No theorem can build on numbers the same for all yet, shown or stated. Only one around `show`, `tells`, or `goes`
  can be stated, as with `stated` alone.
- Premises at every point may stand around numbers alone
  ([ADR 122](../../adr/0122-premises-around-numbers-and-in-goes.md)), but none may name a chosen number: a claim of
  the numbers alone at every point is said in `given`. A bound on a field made of a chosen number, as
  `F(y)^2 <= delta` in the epsilon-delta form, is said through one more fixed number d: the premise `F(y)^2 <= d` and
  the given `delta - d >= 0`, which names delta and something outside its list, so it is taken for true with the rest,
  as any such given is. Their example proofs take what is given but the formulas.
- A field that is chosen ([ADR 121](../../adr/0121-fields-known-to-exist.md)) has a witness that is a polynomial in
  its coordinates and its list: a division, a root, a jet, or another function is refused, even of the list alone, and
  so is a region on which the witness alone has a value. It may have whole powers of exact numbers above zero made of
  whole numbers of its list, as `2 ** -N`, and not `c ** N`, `2 ** (N / 2)` or `q ** N`
  ([ADR 123](../../adr/0123-whole-numbers-in-premises.md)). A list holds no number or field. It is chosen
  only for a motion of `lasts`, `happens`, `hits`, `eventually`, `joined`, `tells`, or `goes`. What is
  claimed of it names nothing outside the lists and its points, with a chosen number as a plain factor; a premise
  that names it and something else is refused. A field that exists by an argument, as a fixed point or an invariant curve, cannot be said.

## Names in the printed words

[`let`](claims.md#names-in-the-printed-words) names a formula for the words alone.
[ADR 124](../../adr/0124-names-in-the-printed-words.md) says why each of these is so.

- A name stands for its formula wherever it is printed, so a name of what moves moves with it, as the unknowns do.
  A statement about a motion says so in a line above its names: "each name stands for its formula at each moment".
- A name is one word of ASCII letters, digits and `_`, that begins with a letter. It is no word of the name of an
  unknown, a field or a motion of the statement, no word of a formula, such as `sqrt` or `pi`, no word that the lines
  print, such as `so`, `given`, `n`, `each`, `stands` or `for`, and no `d` before the parameter of an integral. It
  stands for more than a number or one unknown, and two names stand for two formulas.
- A statement has at most 256 names. A formula is weighed in its terms and their factors, one for each term and
  one for each factor of it. The formula of each name weighs at most 20,000 while it is worked out, a name is a
  factor of one of its terms at most 64 times, and the formulas of all the names weigh 50,000 together. Printing
  the words with names may take two million in work, weighed the same way; a file that asks for more is refused.
- A name may not stand for a formula of what a part of the words binds inside it: the parameter of an integral, a
  number that an ending says there is or is said for each of, a number or field of `same_for_all`, the point of a
  premise, the root of `root_between`, a value of `there_is` with a witness, what a step has anew, what may be other
  for each n, a coordinate of a field, an unknown of a motion that defines numbers, the position or a family value
  of a sum over indices, or the clock of `emerges`. Write such a formula out where it is bound.
- A name of a sum or a product comes only from how the statement was built. A name of one atom, such as a root that
  a law writes, may come from the code of the theorem before it. So a hint, a helper run before the statement, or an
  earlier part that names a root of the statement adds that name to its words. In
  `show(let("r", sqrt(x**2 + y**2)) > 0) and show(sqrt(x**2 + y**2) + x**2 > 0)` the second part prints
  `x**2 + r`, and in the other order `x**2 + sqrt(x**2 + y**2)`. That changes what is shown, not what is said: to
  compare two statements, compare them without names.
- The rules whose words are made while they are checked, or from data of their own, take no name: `partials`,
  `handed_over`, and the network, gene, state, spectrum, Hopf and linear-program claims. A statement about a motion
  followed in boxes (`reaches`) prints without names, and so does a theorem in the words of a law.
- The checker puts each name in where it prints a formula shorter, one name at a time: it does not find the shortest
  form. It never hides the formula that was checked: `r * ir` is printed where the prover wrote a formula over its
  denominator `r`.
- Names hold the atom numbers of their file. A program that reads a statement and numbers its atoms again numbers
  the names too, or prints without them: `in_words(replace(statement, lets=()))`.

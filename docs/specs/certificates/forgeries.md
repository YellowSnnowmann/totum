---
description: How the checker of proof files was tried with forged certificates, and what it refused.
---

# Forgeries that the checker refuses

This page is part of [the proof file](../certificates.md). It says how the checker was tested against files that
were changed to show what is not so.

## Adversarial coverage

The [forgery tests](../../../tests/test_certificates_forged.py) first replay an accepted certificate. They
then change a statement or a proof step and check why the checker refuses it. The tests compare their
cases with the checker's lists of statement rules and primitive steps.

| Statement rule | Forged-certificate test | Exact simulation |
| --- | --- | --- |
| `numbers` | Remove its proof | — |
| `partials` | Change the derivative axis or field jet index, or remove the source domain. Change the evaluation point, axis, or result of a first-order part. | — |
| `cases` | Change the split to leave out equality | — |
| `each_n` | Remove the claim for large n or change either polynomial construction | — |
| `eventually` | Replace its distance and rate with zero | — |
| `lasts` | Reverse the rate | Constant rate |
| `happens` | Replace its count and rate with zero | — |
| `returns` | Change the rate or equality proof, or [give a fixed coefficient a rate](../../../tests/test_returns.py#L119) | Affine rate, and quadratic rate for the moving-coefficient counterexample |
| `hits` | Reverse the rate | Constant rate |
| `settles` | Reverse the rate | Reciprocal of an affine path |
| Indexed `repeats` | Change a recorded fold term while leaving its update alone, or identify two distinct family values | — |
| `repeats` | Change the update from adding one to subtracting one | — |
| `joined` | Remove its links | — |
| `reaches` | Reverse the rate | Constant and affine rates |
| `encloses` | Reverse the rate | Constant and affine rates |
| `handover` | Swap its two links, or splice in a second motion that starts from a tighter box ([test](../../../tests/test_handover.py)) | — |
| `comes_back` | Refer to a missing return statement | — |
| `tells` | Remove the possible endings | — |
| `root` | Change the lower bound | — |
| `no_closed_orbit` | Replace the weight with zero | — |
| `finite_states` | Claim an unreachable state is reachable | — |
| `linear_program` | Change a coordinate of the proposed optimum to violate the constraints | — |
| `finite_spectrum` | Replace the characteristic polynomial, break the skew imaginary part, drop or repeat a filling, or set the particle number to 0, to every site, or to a non-integer | — |
| `network_production` | Add a nutrient to the conserved pool that supposedly has no supply | — |
| `gene_reaction` | Mark the reaction disabled while its one gene is present | — |
| `there_is` | Move the witness onto the excluded boundary | — |
| `refutes` | Move the witness outside the givens | — |
| `same_for_all` | Change the formula of a number, so that its given is another formula; or the witness of a field, with its premise and its example, so that what is claimed of it fails ([test](../../../tests/test_maps_known_to_exist.py)); or name a chosen number or field in the `where` of what is claimed, so that a choice leaves it no point ([test](../../../tests/test_claimed_where.py)) | — |
| `whether` | Put the proof of the claim under the side no | — |

The motion tests sample rational coefficients and initial states with fixed seeds. They solve the
constant-rate paths directly and integrate affine rates exactly by the midpoint rule. The tube tests
include a clock coupled to a second coordinate with a quadratic trajectory. The moving-coefficient
counterexample has a quadratic rate and drifts by `2/3` over the cycle, computed exactly by Simpson's
rule. These are sampled checks of the certified claims for systems with exact trajectories.

| Primitive step | Forged-certificate test |
| --- | --- |
| `given` | Strengthen a nonnegative given to a strictly positive one |
| `moving` | Remove the step that gives the rate's reciprocal a value |
| `above` | Cite an unknown with no lower bound |
| `below` | Cite an unknown with no upper bound |
| `between_bound` | Cite the opposite end of the range |
| `exists` | Use the radicand as the root atom |
| `sum` | Flip the sign of the polynomial the parts must sum to |
| `absurd` | Replace the contradiction with a positive constant |
| `equal` | Double the formula that the two inequalities constrain |
| `nonzero` | Change the multiplier |
| `factors` | Drop the facts about the factors |
| `square` | Use a nonnegativity fact where a nonzero fact is required |
| `integral` | Use the running unknown as the integral atom |
| `least` | Choose the other member |
| `lower` | Use an unknown as the least atom |
| `use` | Use a substitution that changes the exponent |
| `kept` | Use the fact after an update where the proof needs it before the update |
| `window` | Use the order of a different pair of ends |
| `import` | Import the interval's length in place of the coefficient bound |
| `increases` | Change the upper end and keep the old order proof |
| `exp` | Use the exponent as the exponential atom |
| `exp_zero` | Select an exponential with a nonzero power |
| `exp_add` | Repeat one of the two factors |
| `exp_log` | Use the log's argument as the log atom |
| `log_exp` | Use the power as the exponential atom |
| `exp_mono` | Repeat one exponential but keep the original comparison of powers |
| `log_mono` | Repeat one logarithm but keep the original comparison of arguments |
| `exp_bound` | Use the exponent as the exponential atom |
| `log_bound` | Use the log's argument as the log atom |
| `floor` | Swap which side of the floor is proved |
| `whole` | Replace a whole number with half of it |
| `multiple` | Change the quotient while keeping the divisor and multiple |

The prover writes the starting certificates except for `floor` and `multiple`. The tests
handwrite and replay the valid starting records for those two checker steps.

## How we tried to fool it

- Every claim that our tests of the prover show was written down and accepted, 227 in all, and so were the 372
  theorems of the research on three bodies. Those took 0.6 seconds to check, and finding them takes minutes.
- We changed 480,000 of these files at random, in one or two places. It took 102,771 of them. That can be right, as
  a theorem with one more or one less thing given may still follow. So we looked for a case in which such a
  theorem is false, with random numbers, motions in small steps, and repeated steps. There was none. This does not try
  out `happens`.
- For `happens`, we changed another 1,000,000 files, from six theorems. It took 16,451, of which 9,193 said something
  else than before. We tried 8,853 of those in 97,374 states where the goal is not met, with exact numbers, and in
  each the count had a value and fell fast enough. The same test found false statements at once when we took a part
  out of the checker.
- A program with `1 / x` as what counts down showed that the checker asked too much: the proof about the fixed rate
  had to show that the count has a value, too. It never does, so each such theorem was refused. Now only the proof
  about the count has to.
- For `reaches`, we changed another 196,000. It took 60,885, of which 6,077 said something else than before. We
  followed motions from each of those boxes in small steps, and all came to the goal. The same test found false
  statements among those that were refused.
- Facts that are products of given facts ([ADR 32](../../adr/0032-multiply-the-given-facts.md)) are written as a step
  `sum` with one part. We broke 356 such steps in the proofs of eight claims, in six ways, and all were refused.
- This caught an earlier version, which took `repeats` from a start that has no value, such as the root of a
  number below zero.
- A review found what these changes did not. A goal that `joined` took over from another theorem was not asked to
  have a value, so one with the root of -1 in it was accepted. Now each goal needs a proof of its own.
- A review found that `lasts` took a claim with `>` to have a value just after the first moment at which one
  fails. Two claims could give each other a value, and `1 / x > 0` lasted for `x' = -1`. An open integral that
  moves could jump. Each claim with `>` now needs [`values`](rules.md#a-value-at-every-moment).
- For `hits`, the tests change the statement, the clock, the fixed names, and the proofs of a file, and each is
  refused. Motions were also followed in small steps, 300 of them, as a guess and not a proof: each hit zero by its
  deadline.
- For `root`, the tests change the rise, the ends, the goal, the root, and the proofs of a file, and each is
  refused: [roots](../roots.md).
- For `settles`, we changed 1,948,047 files with limits in them. It took 36,250. We tried 30,323 of those against
  motions whose limits are known, in 528,108 runs, and none was false.

---
description: Ranges for overdamped thermal motion, equilibrium linear response, and finite work protocols.
---

# Non-equilibrium ranges

| Law | Program | Holds when |
| --- | --- | --- |
| `langevin_variance` | `fluctuations` | Nonnegative constant diffusion. |
| `langevin_drift` | `fluctuations` | Positive constant mobility. |
| `fokker_planck` | `fluctuations` | Nonnegative smooth density and differentiable force, with positive constant mobility and nonnegative constant diffusion. |
| `stationary_boltzmann` | `fluctuations` | Positive density, mobility, and thermal energy with diffusion equal to mobility times thermal energy. |
| `classical_voltage_fluctuation` | `fluctuations` | The highest frequency is so low that h f is below a fiftieth of k T. |
| `ou_stationary_variance` | `fluctuations` | The pull back toward the middle and the diffusion are both above zero. |
| `interval_escape` | `fluctuations` | The interval and the diffusion are above zero, and the walker starts inside it. |
| `kramers_escape` | `fluctuations` | Positive mobility, thermal energy and curvature magnitudes, with the barrier above the thermal energy. |
| `fluctuation_dissipation` | `fluctuations` | Positive time lag and thermal energy in classical equilibrium linear response. |
| `green_kubo` | `fluctuations` | Positive thermal energy for a stationary equilibrium state in the linear response limit. |
| `reversible_correlations` | `fluctuations` | Positive thermal energy, time reversal symmetry, and two currents of the same time reversal parity. |
| `onsager_reciprocity` | `fluctuations` | Positive thermal energy, time reversal symmetry, and two currents of the same time reversal parity. |
| `detailed_balance` | `markov_fluctuations` | Both weights are positive and both transition probabilities are in [0, 1]. |
| `jarzynski` | `markov_fluctuations` | The rows have positive rational Boltzmann weights on one nonempty state set, with one detailed-balanced Markov step per switch at one bath temperature. |
| `crooks` | `markov_fluctuations` | The protocol is in the Jarzynski range, with one valid state index per weight row. |
| `thermodynamic_uncertainty_relation` | `markov_fluctuations` | The entropy produced and the squared relative spread are both above zero. |
| `steady_paths_make_entropy_more_often_than_they_destroy_it` | `markov_fluctuations` | Every row of `steps` is a distribution, `stationary` is positive and kept by the steps, the paths have a whole positive number of steps, and a step that can happen can also be undone. |

The Boltzmann density requires a finite normalizing integral and natural or
reflecting boundaries for the zero-current proof to give a stationary
probability distribution. The continuous equations use local derivatives
supplied by the caller. Green–Kubo uses a supplied convergent correlation
integral. The Kramers formula is a leading term for a fixed smooth well with
one nondegenerate minimum and exit maximum, with absorption beyond the maximum.
Its relative error tends to zero as barrier energy divided by thermal energy
tends to infinity. The positivity and barrier checks do not bound the error
at a finite barrier.

For Jarzynski, the forward process starts with the first normalized weight
row and applies each transition immediately after changing the weights at
the occupied state. The recurrence sums exponentially weighted forward
probabilities by arrival state. For Crooks, the reverse process starts in
the last normalized weight row and applies each transition before undoing
the corresponding switch. The paired-path equality includes paths with
zero probability in both directions. The arithmetic induction certificates
work for arbitrary lengths. A single certificate that binds those proofs
to the protocol declaration needs variable-size laws.

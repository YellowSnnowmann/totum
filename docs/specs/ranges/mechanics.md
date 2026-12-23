---
description: Checked ranges for fixed-energy paths, Hamiltonian area, and Kepler orbits.
---

# Mechanics ranges

Maupertuis applies to smooth, time-independent potentials and positive definite
quadratic kinetic energy. The Jacobi metric requires E > V throughout the regular
path. The spatial path and energy give travel time through a separate integral.
See [the range catalog](../ranges.md) for the two bounded path searches.

| Law | Program | Holds when |
| --- | --- | --- |
| `maupertuis` | `fixed_energy_paths` | The potential is time independent, E is strictly above V, and T + V equals E. |
| `jacobi_metric` | `fixed_energy_paths` | The potential is time independent, E is strictly above V, and the tangent is nonzero. |
| `path_without_time` | `fixed_energy_paths` | The potential is time independent, E is strictly above V, the tangent is nonzero, and the parameter changes at a positive rate. |
| `patches_keep_their_area` | `hamiltonian_motion` | Nothing rubs: the share of its momentum that a body loses each second is zero. |
| `a_closed_orbit_encloses_two_pi_times_its_action` | `hamiltonian_motion` | The energy and the turn rate are above zero, so that the orbit closes. |
| `an_action_stays_when_its_parameter_changes_slowly` | `hamiltonian_motion` | The turn rate is above zero and rises no faster than a hundredth of its square per unit time. |
| `kepler_third` | `orbits` | Gravity is weak: the orbit is over 1000 times larger than pull / c^2. |
| `power_law_virial` | `mechanics` | Mean kinetic energy is nonnegative, all energies have matching units, and the degree is dimensionless. |
| `collinear_balance` | `collinear_orbits` | The three masses and the ratio are all above zero. |
| `isotropic_hooke` | `elasticity` | The strain component has magnitude below 1/1000 and the diagonal trace below 3/1000. |
| `poisson_ratio` | `elasticity` | The bulk and shear moduli are positive, and Poisson's ratio is between -1 and 1/2. |
| `youngs_modulus` | `elasticity` | The bulk and shear moduli are positive. |
| `bulk_modulus_from_young` | `elasticity` | The two moduli are positive, and Poisson's ratio is between -1 and 1/2. |
| `shear_modulus_from_young` | `elasticity` | The two moduli are positive, and Poisson's ratio is between -1 and 1/2. |
| `bulk_modulus` | `elasticity` | The volume strain has magnitude below 3/1000 and the bulk modulus is positive. |
| `shear_modulus` | `elasticity` | The engineering shear strain has magnitude below 2/1000 and the shear modulus is positive. |
| `hooke` | `elasticity` | The strain has magnitude below one thousandth. |
| `beam_bending` | `elasticity` | Positive modulus, area moment and outer distance, with strain magnitude below 1/1000. |
| `euler_buckling` | `elasticity` | Young's modulus, the second area moment, and the effective column length are positive. |
| `_torsion_with_polar_moment` | `elasticity` | Positive radius, shear modulus and polar area moment, and surface strain below 2/1000. |
| `round_rod_torsion` | `elasticity` | The radius and shear modulus are positive and the surface shear strain is below 2/1000. |
| `p_wave_speed` | `elasticity` | Speed, bulk modulus, shear modulus, and density are positive. |
| `s_wave_speed` | `elasticity` | Speed, shear modulus, and density are positive. |
| `rayleigh_wave_speed` | `elasticity` | Rayleigh speed is positive and sub-shear, and the inferred bulk modulus is positive. |
| `griffith_fracture` | `elasticity` | Tensile stress, Young's modulus, crack half-length, and surface energy are positive. |
| `hertz_contact` | `elasticity` | The force, the radius of the ball, and the modulus are above zero, and the circle of contact is above zero and smaller than the ball. |
| `hooke` | `solids` | The strain has magnitude below one thousandth. |
| `kicked_rotor_fixed_points` | `chaos` | The kick is above zero, and the side is 0 for the fixed point at theta = 0 or 1 for the one at theta = pi, where cos(theta) is (-1)^side. |
| `steady_convection_holds_below_the_critical_rayleigh_number` | `chaos` | The fluid turns over steadily, so r is above 1; b is above zero; and sigma is above b + 1, without which steady convection never loses its stability. |
| `kuramoto_onset` | `coupled_oscillators` | The density of the natural frequencies at their mean is above zero. |
| `lorentzian_synchrony` | `coupled_oscillators` | The half-width is above zero and the coupling is above twice it. |
| `cubic_spring_answers_a_push` | `oscillations` | The swing, the stiffness, the push and its frequency are above zero, and the damping is not below zero. |
| `shaking_holds_a_pendulum_up` | `oscillations` | The length, gravity, the shake and its frequency are above zero, the shake is at most a tenth of the length, and it is at least ten times faster than the free swing. |


---
description: Where the checked laws of spin, measurement, states, scattering, and the ladder of a well hold.
---
# Quantum law ranges

These laws cover angular momentum, cold atoms, decoherence, the Dirac matrices, measurement, mixed states, open systems, scattering, the phase-space brackets of `semiclassical`, and light. The [range catalog](../ranges.md) describes how Totum checks their ranges. The laws of `schrodinger`, `spin`, and `scattering` that state an equation or a bound for every case have no narrower range: see [Laws with no narrower range: quantum](../language/reasons/quantum.md).

| Law | Program | Holds when |
| --- | --- | --- |
| `components_turn_into_each_other` | `angular_momentum` | The argument is three square matrices of one size. |
| `whole_is_j_times_j_plus_one` | `angular_momentum` | The spin is a whole or half whole number, 0 or more. |
| `moyal_matches_poisson` | `semiclassical` | Both powers are whole numbers that are not negative, at least one is below three so that three derivatives of that factor vanish, and the point and hbar are plain numbers on scaled phase space. |
| `degenerate_gas_condenses` | `cold_atoms` | The density, the mass, and the temperature are above zero. |
| `landau_criterion` | `cold_atoms` | The spectrum lists at least one excitation, and the speed is not below zero. |
| `optical_molasses` | `cold_atoms` | The light is tuned below the line, the line has a width, and 1, 2 or 3 pairs of beams cool along as many axes. |
| `doppler_cooling_temperature` | `cold_atoms` | The light is tuned below the line, which has a width; tuned above it, it heats. |
| `magneto_optical_trap` | `cold_atoms` | The field grows away from the middle, and the drag is a drag. With no gradient there is no trap, only molasses. |
| `the_blockade_radius_is_where_the_shift_matches_the_drive` | `cold_atoms` | The coefficient, the drive and the distance are above zero, so a radius at which the shift matches the drive exists and is unique. |
| `a_blockaded_ensemble_is_driven_faster_by_the_root_of_its_count` | `cold_atoms` | The drive is above zero and the atoms are a whole number of at least one. |
| `rotation_sets_the_vortex_density` | `cold_atoms` | The mass and the rotation rate are above zero, so the superfluid turns at all. |
| `overlap_is_coherence` | `decoherence` | There is at least one way, and one record for each. |
| `stripes_or_path` | `decoherence` | The visibility and the knowledge are each from 0 to 1. |
| `coherence_dies_first` | `decoherence` | Both times are above zero. |
| `clifford_rule` | `dirac` | The argument is four square matrices of four by four. |
| `dirac_equation` | `dirac` | The state is a column of four amplitudes, and the momentum has three parts. |
| `metric_bounds_curvature` | `geometric_phase` | Neither length along the settings is below zero, as a distance between states cannot be. |
| `only_the_flux_inside_counts` | `geometric_phase` | The loop has at least two corners, and no side of it passes through the flux, which sits at the origin. |
| `exclusion` | `identical_particles` | Each occupation is a whole number, not below zero. |
| `uncertain` | `ladder_states` | The state has some length: it is not empty and not all zero. |
| `levels_split_evenly` | `magnetic_moments` | The unit and the field are not below zero. |
| `swapped_signs` | `many_particles` | The number of places is a whole number from 1, and the sign is 1 for fermions or -1 for bosons. |
| `superexchange` | `many_particles` | Two electrons on one atom cost energy: the push is above zero. |
| `de_broglie` | `matter_waves` | The wavelength and the momentum are above zero. |
| `uncertainty` | `matter_waves` | Both spreads are not below zero. |
| `results_are_complete` | `measurement` | There is at least one result, and each is a matrix with the same number of rows and columns. |
| `no_two_sharp` | `measurement` | Both are observables and rho is a state, all of one size. |
| `is_state` | `mixed_states` | The argument is a matrix. |
| `whole_and_parts` | `mixed_states` | The three entropies are not below zero. |
| `fidelity_bounds_the_distance` | `mixed_states` | Both are states of one qubit. |
| `times_fit` | `open_systems` | Both times are above zero. |
| `phase_stands_still` | `path_integrals` | The path has a place between its two ends. |
| `no_state_is_below_the_lowest` | `perturbation` | The strength is not below zero, and the state has some length. |
| `klein_nishina` | `quantum_electrodynamics` | Both energies are above zero, and the cosine is from -1 to 1. |
| `could_be_a_wave` | `quantum_light` | The chances are not below zero, they add up to 1, and some light is there. |
| `dicke_ladder` | `quantum_light` | r is 0, 1/2, 1, ... and m runs from -r to r in whole steps. |
| `purcell_enhancement` | `quantum_light` | The rates, the wavelength, the index, the quality and the mode volume are above zero. |
| `collective_splitting` | `quantum_light` | A whole number of emitters from 1 up, and a link above zero. |
| `optical_theorem` | `scattering` | The wave number is above zero. |
| `amplitudes_add` | `superposition` | There is at least one amplitude. |
| `recorded_chances_add` | `superposition` | There is at least one amplitude. |
| `state_is_complete` | `superposition` | The state lists at least one outcome. |
| `averages_change_by_commutators` | `time_evolution` | The observable and the energy are matrices, the state is a matrix, and hbar is above zero. |
| `stays_the_same` | `time_evolution` | The observable and the energy are square matrices of one size. |
| `an_attractive_well_holds_a_level` | `wells` | The count of levels is a whole number from zero up. |
| `a_well_on_a_line_holds_no_more_than_its_pull_allows` | `wells` | The count of levels is a whole number from zero up, and the pull and the mass are above zero. |
| `bertsch_chemical_potential` | `unitary_gas` | The Fermi energy is above zero. |
| `superfluid_onset` | `unitary_gas` | The Fermi temperature is above zero. |
| `tan_adiabatic` | `unitary_gas` | The contact is not below zero, and the mass is above zero. |
| `tan_pressure` | `unitary_gas` | The contact density is not below zero, and the mass is above zero. |

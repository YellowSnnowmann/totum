---
description: Where the checked laws of fluids, heat, gases, solids, plasma, and thermodynamics hold.
---
# Bulk matter ranges

These laws cover matter in bulk. The [range catalog](../ranges.md) describes how Totum checks their ranges. Most state that the sizes in the law are physical: a density, a temperature, or a thickness is above zero, so that a case with none is refused and not told that it fails. Laws that hold for every case are in [Laws with no narrower range: bulk](../language/reasons/bulk.md). The approximations that need more than their arguments say, such as the thickness of a gas or a pipe's roundness, state that in their docstrings and do not have a range that the code could check.

| Law | Program | Holds when |
| --- | --- | --- |
| `bloch` | `bands` | The ring has at least one cell, and the spacing is above zero. |
| `gas_is_kept` | `blast_waves` | The flow is a place, a density, a speed, and a pressure, with the place, the density, and the pressure above zero. |
| `pressure_moves_gas` | `blast_waves` | The flow is a place, a density, a speed, and a pressure, with the place, the density, and the pressure above zero. |
| `no_heat_is_exchanged` | `blast_waves` | The flow is a place, a density, a speed, and a pressure, with the place, the density, and the pressure above zero, and the ratio of heat capacities is above 1. |
| `taylor_onset` | `convection` | The cylinders turn one way, mu below R1^2/R2^2, and the gap is at most a quarter of R1. |
| `bbgky_equation` | `crowd_correlations` | The arguments give a crowd of members (chance, states), a polynomial of fewer than all the particles, which of them as a tuple of distinct numbers, a pair force that can be called, and a mass above zero. |
| `diffusion_equation` | `diffusion` | The density is a function of place and time, and the diffusion rate is above zero. |
| `hydrostatics` | `fluids` | The density is above zero and the depth is not below zero. |
| `buoyancy` | `fluids` | The density of the fluid and gravity are above zero, and the volume under is not below zero. |
| `continuity` | `fluids` | The areas are above zero, and the speeds are not below zero. |
| `smooth_flow` | `fluids` | The Reynolds number is above zero. |
| `dalton` | `gases` | There is at least one gas, and no partial pressure is below zero. |
| `van_der_waals` | `gases` | The amount and the temperature are above zero, and the molecules take up less than the volume. |
| `steady_layers` | `heat_flow` | There is a face on each side of every layer, and each layer has a thickness and a conductivity above zero. |
| `heat_equation` | `heat_flow` | The temperature is a function of place and time, and the diffusivity is above zero. |
| `vortex_lines_do_not_end` | `ideal_flow` | The vorticity is a function of x, y, and z, and the point is three numbers (x, y, z). |
| `chain_correlation` | `lined_up_spins` | The temperature is above zero, and the distance is a whole number, 0 or more. |
| `critical_point` | `lined_up_spins` | The temperature is above zero. |
| `latent_heat` | `phases` | The sample has a mass above zero. |
| `radio_reflection` | `plasma` | The frequency and the peak density are above zero. |
| `sheath_forms` | `plasma_sheaths` | The speed, the temperature and the mass are above zero. |
| `space_charge_limit` | `plasma_sheaths` | The current, the gap, the voltage and the mass are above zero. |
| `bragg` | `solids` | The order is a whole number from 1, and the wavelength and the spacing are above zero. |
| `boltzmann_distribution` | `statistical_mechanics` | The temperature is above zero, and each chance is from 0 to 1. |
| `stefan_boltzmann` | `statistical_mechanics` | The area and the temperature are above zero. |
| `fields_stay_outside` | `superconductivity` | The depth is above zero. |
| `line_nodes_deepen_the_field_in_step_with_the_temperature` | `superconductivity` | The gap and T_c are above zero, and the temperature is above zero and at most T_c / 4. |
| `a_full_gap_hides_the_change_in_depth` | `superconductivity` | The gap and T_c are above zero, and the temperature is above zero and at most T_c / 4. |
| `shapiro_steps` | `superconductivity` | Microwaves drive the junction: the frequency is above zero. Without them there are no microwave-induced steps; the junction can still carry current at finite voltage. |
| `clogston_chandrasekhar_limit` | `superconductivity` | Spin-singlet pairs in a field that acts only on spin, at zero temperature: the gap is above zero. |
| `spontaneous` | `thermodynamics` | The temperature is above zero. |
| `carnot_limit` | `thermodynamics` | The cold side is above 0 K and colder than the hot side, and the heat in is not below zero. |
| `nothing_piles_up` | `viscous_flow` | The flow is one that `Flow` made, with its slopes at a place and a time. |
| `navier_stokes` | `viscous_flow` | The flow is one that `Flow` made, with its slopes at a place and a time. |
| `btk_conductance` | `superconducting_contacts` | The gap is above zero, the energy and the barrier strength are not below zero. |
| `a_short_junction_holds_one_andreev_level_for_each_channel` | `superconducting_contacts` | The junction is far shorter than the coherence length, which shows as a gap far below the correlation energy hbar / dwell time, and the transparency is a chance. |
| `pairs_reach_the_thermal_length_in_a_dirty_metal` | `superconducting_contacts` | The pairs stay in step farther than an electron flies between collisions. |
| `addition_energy` | `single_electron` | The capacitance is above zero and the spacing of the levels is not below zero. |
| `linear_spin_waves` | `opposite_spins` | The coupling is above zero, the neighbours a whole number from 1 up, the spin 1/2, 1, 3/2, ..., and the neighbour average from -1 to 1. |
| `hard_spheres_press_as_carnahan_and_starling_say` | `virial_coefficients` | The packing is at least 0 and below that of the fluid where it freezes, pi / 6 over 1.06448. |
| `rouse_modes` | `polymers` | The friction, bond, and temperature are above zero; the chain has at least two beads, and the mode is a whole number from 1 to one less than the number of beads. |
| `marko_siggia` | `polymers` | The lengths and the temperature are above zero, and the chain is held from 0 up to short of its full length. |
| `longer_chains_are_slower` | `polymers` | The motion is rouse, zimm, or reptation, and the ratios are above zero. |
| `snell_layers` | `seismic_rays` | Both speeds are above zero and both sines are from 0 to 1: the ray is in both layers. |
| `travel_time_slope` | `seismic_rays` | The speed at the turning point is above zero. |
| `gilbert_damping` | `remembering_magnets` | The moment is a direction, of length 1; gamma is above zero; the damping is not negative. |
| `chiral_walls_cost_less` | `remembering_magnets` | A and K are above zero, and abs(D) is below D_c. Above D_c walls pay for themselves, crowd together, and the magnet is a cycloid, not uniform domains with one wall between. |
| `a_chiral_magnet_twists_into_a_cycloid` | `remembering_magnets` | A is above zero, K is zero and D is not zero. With no D there is no twist: the magnet stays uniform, and its period would be endless. With an easy axis the turn is no longer steady, and below D_c the magnet does not twist at all but stays in domains. |
| `the_bands_of_graphene_meet_in_a_cone` | `crystal_bands` | The momentum is measured from the corner of the zone and is above zero but well inside it: under a tenth of 1/(0.142 nm), the carbon-carbon distance that sets the zone's size. |
| `a_magnetic_field_stacks_graphene_as_the_root_of_the_level` | `crystal_bands` | The field and the Fermi velocity are above zero, and the level is a whole number, zero or more: graphene has a level at zero energy, which an ordinary band does not. |
| `a_tall_barrier_lets_a_dirac_electron_straight_through` | `crystal_bands` | The approach is from the front, within a quarter turn of straight on, and the barrier is far taller than the electron's energy, which is what this form of the transmission assumes. |
| `bistable_front` | `reaction_diffusion` | The threshold a is between zero and one, and the diffusivity and the rate are above zero. |
| `eckhaus_growth` | `reaction_diffusion` | The squared wavenumber of the stripe is below one, in units where the band of growing wavenumbers ends at one. |
| `a_drops_edge_pulls_its_angle_round` | `surfaces` | The tension and the contact radius are above zero, both angles are no more than half a turn, and the edge leaves a cosine that an angle can still have. |
| `a_free_surface_cells_up_above_eighty` | `surfaces` | The fall in tension with heat, the depth, the drop across the layer, the viscosity and the spread of heat are all above zero, so the layer is heated from below, where the surface pulls the warm liquid aside and more warm liquid follows. Heated from above it is refused: the drop then runs the other way and the surface damps the flow instead of driving it. |
| `young` | `surfaces` | All three energies are above zero, the angle is no more than half a turn, and the liquid covers only part of the solid, so neither dry nor wetted solid beats the other by more than the liquid's own tension. |

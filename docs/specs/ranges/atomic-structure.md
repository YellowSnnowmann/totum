# Atomic structure ranges

These laws cover central-field levels, angular momentum coupling, and atomic spectra in electric and magnetic fields. The [range catalog](../ranges.md) describes how Totum checks their ranges.

| Law | Program | Holds when |
| --- | --- | --- |
| `central_field_radial` | `hydrogen` | The radius is positive and the orbital angular momentum is nonnegative. |
| `coulomb_level` | `hydrogen` | The principal number is at least one, with positive charge and Rydberg energy. |
| `spin_orbit_zeeman_block` | `fine_structure` | The orbital number is at least one, both spin projections fit, and spin-orbit is positive. |
| `paschen_back_relation` | `fine_structure` | The orbital number is at least one, both spin projections fit, and spin-orbit is positive. |
| `projected_electric_dipole` | `fine_structure` | The principal quantum number is two in the degenerate Coulomb model. |
| `linear_stark_relation` | `fine_structure` | The principal quantum number is two in the degenerate Coulomb model. |
| `moseley_k_alpha` | `atomic_spectra` | The atomic number is at least two and the Rydberg energy is positive. |
| `sodium_quantum_defect` | `atomic_spectra` | Neutral sodium ns₁/₂ levels with integer n from 8 to 12 inclusive. |
| `rydberg_series` | `atomic_spectra` | The Rydberg energy is above zero and n is above the defect, so the level is bound outside the core. |
| `king_relation` | `atomic_spectra` | The two isotopes differ, so mu is not zero, and the first line feels the size of the nucleus, so its field factor is not zero. |
| `two_levels_balance` | `atomic_spectra` | The ratio and the density are not below zero, and the decay, the collision rate, the weights, the gap, and the temperature are above zero. |
| `wigner_eckart` | `angular_momentum` | Both states and the tensor component have allowed angular projections. |
| `fine_structure_rule` | `fine_structure` | The nucleus has at most 10 protons. |
| `spin_projection` | `atomic_terms` | The angular momenta are nonnegative, with a positive allowed total. |
| `magnetic_projection` | `atomic_terms` | The angular momenta are nonnegative, with a positive allowed total. |
| `lande_relation` | `atomic_terms` | The angular momenta are nonnegative, with a positive allowed total. |
| `rydberg_formula` | `hydrogen` | The wavelength is above zero, the levels are whole numbers with lower from 1 and upper above it, and the nucleus has one proton. |
| `predicts_ionization` | `many_electrons` | The atom is one from helium (2) to potassium (19), with the best functions in the table. |
| `filling_rule` | `shells` | The structure is one element: the rule is for the atoms of the periodic table. |
| `a_bound_from_above` | `two_electrons` | Both energies are below zero, so that a tenth of a percent above lies nearer zero. |
| `a_field_shifts_a_level_by_its_polarizability` | `optical_clocks` | The mean square field is above zero. |
| `blackbody_radiation_shifts_a_clock_by_the_fourth_power_of_the_temperature` | `optical_clocks` | The temperature is above zero and the longest line either clock level couples to is shorter than the blackbody peak. |
| `the_recoil_shift_follows_the_photons_momentum` | `optical_clocks` | The frequency and the mass are above zero. |

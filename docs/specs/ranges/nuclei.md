---
description: Where the checked nuclear binding, decay, fission, capture, and stopping laws apply.
---

# Nuclear ranges

| Law | Program | Holds when |
| --- | --- | --- |
| `s_wave_binds` | `nuclear_force` | The depth, radius and mass are above zero, and the depth is under a tenth of m c^2. |
| `odd_even_staggering` | `binding` | The three nuclei are consecutive isotopes of one element, the middle one has at least 16 nucleons, and it is not an odd-odd nucleus with as many neutrons as protons. |
| `liquid_drop` | `binding` | The nucleus has at least 40 protons and neutrons. |
| `one_particle_sets_the_spin` | `shell_model` | One of the two numbers is magic, and the other is one more or one less than magic. |
| `decay_goes_downhill` | `decay` | This way to decay was measured, and so were the masses before and after. |
| `geiger_nuttall` | `alpha_tunnelling` | The numbers of protons and neutrons are both even, and it nearly always emits alphas. |
| `fermi_rule` | `beta_spectrum` | The nucleus has at most 10 protons, so that its pull on the electron is gentle. |
| `ikeda_sum_rule` | `beta_spectrum` | The strengths are counted up to at least 50 MeV of excitation, past the 20 to 50 MeV where configuration mixing moves strength out of the giant resonance. |
| `weisskopf_estimate` | `gamma_decay` | The photon has over 10 keV; below that, electrons of the atom take the energy. |
| `quadrupole_deformation` | `gamma_decay` | The nucleus has an even, positive number of protons and of neutrons, and the strength is above zero. |
| `intrinsic_quadrupole` | `gamma_decay` | The strength is above zero. |
| `first_2_lifetime` | `gamma_decay` | The energy and the strength are above zero. |
| `quadrupole_stiffness` | `fission` | At least 40 nucleons, with a positive proton count at most the mass number. |
| `absorption_pole` | `fission` | Positive rate coefficient, pole denominator and threshold normalization. |
| `inverse_speed_capture` | `fission` | Positive rate and normalization. The pole denominator is within 1% of its threshold value. |
| `bethe_bloch` | `stopping` | Protons in liquid water with kinetic energies from 4758 to 15243 keV, inclusive. |
| `mass_formula_surface` | `binding` | The nucleus has at least 40 protons and neutrons. |
| `mass_formula_coulomb` | `binding` | The nucleus has at least one proton. |
| `split_is_complete` | `fission` | The nuclei have protons and mass numbers, and the loose neutrons are a whole number, not below zero. |
| `exponential_decay` | `decay` | The half-life is above zero, and the time and the numbers of nuclei are not below zero. |
| `photon_allowed` | `gamma_decay` | The order is a whole number from 1, the kind is electric or magnetic, and each state has a spin of 0 or more and a parity of 1 or -1. |
| `mass_number_counts_nucleons` | `isotopes` | The nucleus has a mass number, protons, and neutrons. |
| `isotopes_give_the_atomic_weight` | `isotopes` | The atom is one element whose natural isotopes make up all of it, to a part in 1000, and the weight is above zero. |
| `sound_is_slower_than_light` | `nuclear_matter` | The matter is made by `matter`, or is `soft`, `usual`, or `stiff`, and the density is above zero. |
| `droplet_neutron_skin` | `nuclear_matter` | The nucleus has from 40 to 238 nucleons and no fewer neutrons than protons, and its symmetry energy is above zero and below that of matter. |
| `nucleons_are_kept` | `nuclear_reactions` | Every particle on each side is a nucleus, with a mass number and protons. |
| `the_compound_nucleus_forgets_how_it_was_made` | `nuclear_reactions` | The wavenumber and the spin weight are above zero, each transmission coefficient is from 0 to 1 with at least one above zero, and the entrance and exit are among the channels. |

# Quantum ranges

The [range catalog](../ranges.md) explains how Totum checks these ranges.

For two ideal pulses separated by 2 seconds, the central Ramsey fringe is 0.25 Hz wide
at half its height.

```python totum
atoms = use("driven_atoms")
print(atoms.ramsey_width(quantity("2 s")).show("Hz"))  # 0.25 Hz
```

| Law | Program | Holds when |
| --- | --- | --- |
| `hohenberg_kohn` | `density_and_potential` | An open chain has exact positive hopping strengths and at least one fermion. There must be fewer fermions than sites. |
| `schrodinger_limit` | `dirac` | Positive-energy free waves with momentum magnitude at most mc/10 and (E-mc²)/(mc²) ≥ 0. |
| `schrodinger_limit` | `klein_gordon` | Positive-energy free waves with momentum magnitude at most mc/10 and (E-mc²)/(mc²) ≥ 0. |
| `klein_paradox` | `dirac` | The outgoing-to-incident spinor ratio is positive for the two positive-current modes. |
| `breit_wigner` | `scattering` | Within one full width of the center, with other poles and thresholds at least two full widths from the center. Both detuning and separation are in half-widths. |
| `shell_breit_wigner` | `resonance_poles` | The incident energy is within one full width of a certified simple pole. No other pole or threshold is within two full widths. The background changes the fraction of the unitarity area by at most 1/20 throughout the window, as checked from the Jost derivative. The shell-series tail bounds are trusted, and `certificates.check` does not replay the pole. |
| `levinson_square_well` | `scattering` | The well depth k0 a / pi is a positive rational number, including half-integer thresholds. |
| `length_follows_the_resonance` | `feshbach_resonances` | The fields are above zero, the field is not at the centre, and the width is not zero. |
| `fermi_golden_rule` | `perturbation` | The state density per energy is positive and the proposed rate is nonnegative. |
| `dyson_remainder` | `time_evolution` | Give a nonempty list or tuple of pairs of a Hermitian energy matrix and duration, in chronological order. The matrices have the same size, the durations are nonnegative, and hbar is positive. The centre of each segment turns by at most 400 radians. |
| `follows_the_lower_level` | `time_evolution` | The link is positive, the sweep speed nonnegative, and the transition chance from zero to one. Use hbar = 1. |
| `no_state_turns_orthogonal_before_the_speed_limit` | `time_evolution` | The energy spread and the mean energy above the ground state are both above zero, hbar is positive, and the state does reach an orthogonal one after a nonnegative time. |
| `landau_zener` | `time_evolution` | The link and sweep speed are positive and the transition chance is from zero to one. Use hbar = 1. |
| `optical_bloch` | `driven_atoms` | The Bloch vector has length at most one and the spontaneous decay rate is nonnegative. |
| `steady_scattering` | `driven_atoms` | The spontaneous decay rate is positive. |
| `power_broadening` | `driven_atoms` | The spontaneous decay rate is positive and the drive is nonzero. |
| `light_shift` | `driven_atoms` | The detuning is nonzero and the drive magnitude is at most the detuning magnitude. |
| `ramsey_fringe` | `driven_atoms` | The dark time is nonnegative. |
| `ramsey_linewidth` | `driven_atoms` | The dark time is positive. |
| `rashba_bands` | `spin_orbit` | The wavenumber and alpha are not below zero, the mass is above zero, and the branch is +1 or -1. |
| `the_ends_keep_an_operator_free` | `spin_chains` | The hop and the pairing are above zero, and the chemical potential is not twice the hop, where the band closes. |
| `honeycomb_phase` | `spin_chains` | The couplings are plain numbers and not all of them are zero. |
| `transfer_matrices_commute` | `spin_chains` | Both weight sets have a and b nonzero, so that Delta is defined, and they share it. |

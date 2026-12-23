---
description: Where the checked Friedmann, inflation, and recombination laws apply.
---

# Ranges in cosmology

The [range catalog](../ranges.md) describes how Totum checks these ranges. These laws cover the averaged universe, a quadratic single-field inflation model, and the oldest light.

| Law | Program | Holds when |
| --- | --- | --- |
| `friedmann_constraint` | `expansion` | The scale factor is positive, and matter and radiation shares are nonnegative. |
| `friedmann_acceleration` | `expansion` | The scale factor is positive, and matter and radiation shares are nonnegative. |
| `curvature_growth` | `expansion` | Expansion decelerates at a positive scale factor with nonnegative matter and radiation. |
| `radiation_bounds_expansion` | `expansion` | The scale factor and radiation share are positive, and matter and vacuum are nonnegative. |
| `flat_friedmann` | `expansion` | Distances exceed a hundredth of today's, and the matter share is nonnegative. |
| `equation_of_state` | `expansion` | The density is positive. |
| `dilution` | `expansion` | Distances and the density are positive. |
| `vacuum_density_is_constant` | `expansion` | Distances and the density are positive. |
| `thermal_relic` | `expansion` | The mass is 0.1 GeV to 10 TeV, m/T is over 3/2 at freeze-out, and the rest are positive. |
| `quadratic_potential` | `inflation` | The squared inflaton mass is positive. |
| `potential_eta` | `inflation` | The potential energy density is positive. |
| `quadratic_slow_roll` | `inflation` | The field is nonzero and its squared mass is positive. |
| `slow_roll_friedmann` | `inflation` | The universe expands and the potential energy density is positive. |
| `slow_roll_friction` | `inflation` | The universe expands. |
| `quadratic_roll_rate` | `inflation` | The universe expands on the positive-field branch with positive squared mass. |
| `efolds` | `inflation` | The positive field rolls downhill and both diagnostics stay within the stated tolerance. |
| `slow_roll_observables` | `inflation` | Epsilon is above zero and below one, and eta between minus one and one: the field still rolls slowly. At epsilon = 1 inflation ends, and these first-order forms no longer hold. |
| `superhorizon_matter` | `cmb_perturbations` | The dimensionless gravitational potential has magnitude under one hundredth. |
| `adiabatic_photons` | `cmb_perturbations` | The dimensionless gravitational potential has magnitude under one hundredth. |
| `emission_temperature` | `cmb_perturbations` | The dimensionless gravitational potential has magnitude under one hundredth. |
| `sachs_wolfe` | `cmb_perturbations` | The dimensionless gravitational potential has magnitude under one hundredth. |
| `causally_disconnected` | `cmb_perturbations` | The comoving separation and particle-horizon radius are positive lengths. |
| `silk_damping` | `cmb_perturbations` | The length is positive and redshift is between 1000 and 1500 inclusive. |
| `bao_ruler` | `cmb_perturbations` | The length is positive and the drag redshift is above zero and below ten million. |
| `schutz_will_peak_height` | `black_hole_fields` | The frequency, damping rate, peak height and barrier term are positive. |
| `schutz_will_damping_product` | `black_hole_fields` | The frequency, damping rate, peak height and barrier term are positive. |
| `schutz_will_frequency_quartic` | `black_hole_fields` | The frequency, damping rate, peak height and barrier term are positive. |
| `blandford_znajek` | `rotating_black_holes` | The mass and the shape factor are above zero and the spin is from 0 to 0.95. |
| `penrose_inequality` | `rotating_black_holes` | The slice holds a horizon, of area above zero. |
| `round_mass_sets_the_speed` | `galaxies` | The speed, the radius, and the pull are above zero. |
| `settled_cluster_weighs_what_its_galaxies_say` | `galaxies` | The velocity spread and the radius are above zero, and the range of masses is above zero and runs from low up to high. |
| `tangential_shear` | `galaxies` | The shear and both convergences are plain numbers, and neither convergence is negative. |
| `jeans_collapse` | `galaxies` | The sound speed, the density, and the wavelength are above zero, and `grows` is true or false. |
| `first_peak` | `oldest_light` | The angle is above zero, and the shift is a share from 0 to 1, not counting 1. |
| `hot_gas_dims_the_low_frequencies` | `oldest_light` | The Compton y is above zero, and the electrons are above zero and at most 10 keV, where the series to second order is very accurate. |
| `a_point_lens_makes_two_images` | `galaxies` | The ring is above zero, the source's offset is not below zero, the image is not on the lens, and both the image and the offset are under a hundredth of a radian, where an angle and its sine agree. |
| `oort_constants_set_the_circular_speed` | `galaxies` | The disc turns, so A is above B, and the speed and the radius are above zero. |
| `toomre_stars_steady_a_disc` | `galaxies` | The disc turns, kappa^2 above zero, its spread and density are positive, and `stable` is true or false. |
| `isothermal_time_delay` | `galaxies` | Two images on opposite sides of the lens, the nearer above zero, at plain-number angles. |
| `jouguet_front` | `phase_transitions` | The strength is above zero, the wall runs slower than light, and the plasma ahead of it is at rest: the wall meets it before any shock does. |

## Schwarzschild scalar waves and ringing

In [`black_hole_fields`](../world/cosmos.md#the-cosmos), mass is positive, radius is strictly greater than twice the mass, and degree is nonnegative. The potential and peak bound also hold for real degrees. Separation uses one nonzero spherical harmonic of whole degree and a twice continuously differentiable radial profile, in the angular chart with the cosine of colatitude strictly between −1 and 1. The mode energy has a checked local flux balance. Conservation requires finite energy, passage of the time derivative through the integral, and flux tending to zero at both ends of the tortoise line. These conditions exclude exponential growth in energy for a nonzero mode. [The exponential-tail integral rule](../../adr/0093-check-exponential-tails-of-integrals.md) does not cover an arbitrary mode profile.

Schutz–Will ringing uses a smooth single barrier and large harmonic degree at fixed low overtone. The frequency calculator accepts positive mass, whole harmonic degree at least two, and overtone index zero or one. Zero is the least-damped fundamental and one is the first overtone. The low-degree GW150914 scalar benchmark uses degree two and has no finite-degree WKB error bound. Kerr gravitational modes require the Teukolsky equation.

## Kerr mode bounds

[`kerr_modes`](../world/cosmos.md#the-cosmos) checks Fourier separation in the subextremal Kerr
exterior, away from the polar axis. Its mode certificate fixes spin weight −2, degree and
azimuthal number 2, and a/M = 7/25. `certify_quadrupole()` bounds the dimensionless complex
frequency Mω and angular separation constant A with radius 10⁻¹² each. Each returned real
and imaginary part carries that error bound. Optional centers must be exact, unitless
amplitudes. The checker refuses a proposal if it cannot prove a unique joint root in its
two discs.

The angular series is regular at both poles. The radial series is normalized to its ingoing
Frobenius solution at the outer horizon. At infinity the checker uses Leaver's outgoing
minimal-solution criterion. Both series tails are enclosed by backward recurrence on
invariant discs. A contraction check then uses the same frequency and angular separation
constant in both equations. The frequency enclosure near Mω = 0.41584135 − 0.08786383 i
identifies the radial mode locally. The certificate does not order the overtones or follow
the mode as the spin varies.

## Schwarzschild Hawking transmission

In [`hawking_scattering`](../world/cosmos.md#the-cosmos), give positive exact Schwarzschild mass and
angular frequency in Planck units, and a nonnegative whole harmonic degree. Both ends of the exterior are included.
The power bound uses the stationary Unruh state and ignores back-reaction. It covers the single
angular mode at degree zero and 1/8 ≤ Mω ≤ 1/4 at future null infinity, in units with G = c = ℏ = k = 1.
See the [scattering proof](../../research/gravity/hawking-scattering.md) for the asymptotic estimates.

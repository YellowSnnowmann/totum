---
description: Where the laws of stars, compact stars, and magnetospheres hold.
---
# Astronomy ranges

These laws are about stars and their remains, and about where a planet's field holds off the solar wind. The [range catalog](../ranges.md) describes how Totum checks their ranges. The structure of the star in each law, such as a round shape or hydrogen gas, is a model assumption that the arguments do not carry. Where a law depends on one that it cannot take as an argument, it waits for a redesign instead of stating a range that the code cannot check.

| Law | Program | Holds when |
| --- | --- | --- |
| `light_holds_gas_off` | `accretion` | The gas is fully ionized hydrogen (one free electron per nucleon) and the light is isotropic. |
| `steady_disc` | `accretion` | The viscosity, the rate and the star's radius are above zero, and the place is outside the star. |
| `spectroscopic_mass_function` | `binary_orbits` | A period and a speed above zero, in units of time and of speed: a star seen going round. |
| `diffusive_shock_index` | `shock_acceleration` | The shock compresses the gas, so the ratio is above one, and the index is above zero. |
| `nothing_smaller_stands` | `compact_stars` | The mass and the radius are above zero. |
| `nose_balances_the_wind` | `magnetospheres` | The field, the radius, the distance, and the wind's push are above zero. |
| `dessler_parker_sckopke` | `magnetospheres` | The particles' energy is not below zero, and the field and the radius are above zero. |
| `sweet_parker` | `magnetospheres` | The Alfven speed is above zero and S is above 1, so the sheet is thinner than it is long. |
| `separation_follows_the_density` | `star_oscillations` | The mass and the radius are above zero, and the effective temperature is from 4000 to 7000 K, where solar-like oscillations have been seen. |
| `fundamental_period_follows_the_density` | `star_oscillations` | The mass is 1.5 to 2.5 solar masses, the span of Fitch's models, and the period and the radius are above zero. |
| `five_magnitudes_for_each_tenfold_distance` | `starlight` | The ratio of the distances is above zero. |
| `a_darkened_disc_averages_a_third_and_a_sixth` | `starlight` | A pair of coefficients summing to less than one, so the very edge of the star still shines. |
| `recombinations_spend_the_ionising_photons` | `starlight` | A round cloud of hydrogen of one density around one source, with its edge no longer moving. |
| `star_is_a_blackbody` | `stars` | The radius and the temperature are above zero. |
| `white_dwarfs_stay_below_the_limit` | `stars` | The mass is above zero, and each electron comes with 2 daltons, to a part in 1000. |
| `poynting_robertson_drag` | `solar_system` | Light pushes less than gravity pulls (beta from 0 below 1), and the orbit is slow: G M / a is below a ten thousandth of c^2, so the grain goes below a hundredth of the speed of light. |
| `a_turning_star_sits_on_one_level_surface` | `stars` | The star turns below break-up, and its equator is no closer in than its pole. |
| `a_radiative_surface_darkens_with_its_gravity` | `stars` | It turns below break-up, and both surface temperatures are above zero. |
| `parker_spiral` | `solar_wind` | The wind and the turning are above zero, the colatitude is from 0 to pi, and the distance is at least 2.5 solar radii, past the source surface. |
| `drag_carries_the_cloud` | `solar_wind` | The wind, the drag and the start are above zero, the time is not below zero, and the ejection left faster than the wind, so the wind holds it back rather than pushing it. |
| `the_wind_shifts_the_cosmic_ray_spectrum` | `solar_wind` | The energy and the rest energy are above zero and the potential is not below zero. |
| `line_driven_wind` | `star_winds` | The star's radius and pull are above zero, the Eddington factor is from 0 to below 1, alpha is between 0 and 1, and the distance is from the star's radius out to 100 radii. |
| `activity_follows_the_rossby_number` | `star_activity` | B - V is from 0.4 to 1.4, R'_HK is from 10^-5.2 to 10^-4.2, the span of the stars the fit was made from, and the period is above zero. A value whose bound reaches an end of a span is in it. |
| `roche_lobe` | `tides` | The mass ratio is a number above zero, the radius and the distance are lengths, the radius is not below zero, and the stars are a distance above zero apart: two points of mass on a circular orbit, each turning with it. |
| `isothermal_air_thins_by_e_each_scale_height` | `planet_air` | The pressures, the temperature, the molecule's mass, and the pull are above zero. |
| `a_cycle_trades_tilt_for_stretch` | `three_body_secular` | Both eccentricities are those of a closed orbit, from 0 below 1, and both tilts are cosines, from -1 to 1. |
| `a_round_start_fixes_the_greatest_stretch` | `three_body_secular` | The orbit is tilted far enough for the cycle to run, so the cosine of the starting tilt squared is under 3/5, and the greatest eccentricity is that of a closed orbit, from 0 below 1. |
| `airy_isostasy` | `earth_figure` | The root is not below zero, the height and both densities are above zero, and the mantle is denser than the crust. |
| `pratt_isostasy` | `earth_figure` | The density, the height, the thickness, and the reference density are above zero. |
| `transit_lasts` | `exoplanets` | The orbit is a circle wider than the star and planet together, the planet is smaller than the star, and b is from 0 to below 1 + Rp / R*, so that it crosses the disc. |
| `balmer_decrement` | `nebular_lines` | The ratio is above zero, the gas is from 5000 to 30000 K, and it has from 10 to 500 electrons per cubic centimetre. |

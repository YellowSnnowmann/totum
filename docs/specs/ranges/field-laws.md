---
description: Where the checked laws of circuits, coils, optics, light, and the fields of Maxwell hold.
---
# Field law ranges

These laws cover charges in fields, coils, magnetic circuits, lasers, light at surfaces and slits, scattering, polarization, radiating charges, and matte surfaces. The [range catalog](../ranges.md) describes how Totum checks their ranges. Maxwell's equations, the Lorentz force, and the definitions of inductance and power have no narrower range: see [Laws with no narrower range: fields](../language/reasons/fields.md).

| Law | Program | Holds when |
| --- | --- | --- |
| `ohm` | `circuits` | The resistance has zero slope with respect to current throughout the current interval. |
| `relativistic_cyclotron` | `charges_in_fields` | The mass and the field are above zero, and the charge is not zero. |
| `stays_in_the_source` | `charges_in_fields` | The energy, the field, and the size are above zero, and the charge is not zero. |
| `ideal_transformer` | `coils` | Both numbers of turns are above zero. |
| `wave_obeys_maxwell` | `electromagnetism` | The wave gives its wave number, its turning, and the peaks of its two fields. |
| `shot_noise` | `noise` | The Fano factor for the shot noise is 1 throughout the band. |
| `balance_with_heat` | `lasers` | The shares are from 0 to 1, and the glow rate, wavelength, and temperature are above zero. |
| `lasers_need_an_upside_down_gas` | `lasers` | The numbers of atoms in the high state and in the low state are not below zero. |
| `a_line_absorbs_as_strongly_as_it_glows` | `lasers` | The atom is in empty space (refractive index 1), the rate and the wavelength are above zero, and the numbers of states are whole and positive. |
| `inductance_from_reluctance` | `magnetic_circuits` | The turns and the reluctance are above zero. |
| `empty_space` | `maxwell` | The argument is the fields of a potential at an event, made by `Fields`. |
| `energy_is_conserved` | `maxwell` | The argument is the fields of a potential at an event, and they need no current there. |
| `reflection` | `optics` | Each angle is from 0 to a right angle, measured from the line at right angles to the surface. |
| `snell` | `optics` | Both indices are above zero, and each angle is from 0 to a right angle from the normal. |
| `no_beam_collapses_below_the_townes_power` | `nonlinear_optics` | The power, the wavelength, and the two indices are above zero, so that light focuses itself. |
| `second_harmonic_coherence` | `nonlinear_optics` | The wavelength is above zero and the two indices are different. |
| `manley_rowe` | `nonlinear_optics` | Three frequencies above zero, the highest the sum of the other two. |
| `lugiato_lefever_steady_state` | `nonlinear_optics` | The intensity held is not below zero. |
| `negative_energy_collapses` | `nonlinear_optics` | The beam has a width, V0 above zero, and its energy H is below zero. |
| `pockels_effect` | `nonlinear_optics` | The index is above one and the coefficient is above zero: the crystal has no centre of symmetry. |
| `grating` | `optics` | The wavelength and the spacing are above zero, and the angle is within a right angle of straight ahead. |
| `gaussian_pulse_spreads` | `short_pulses` | The half width is above zero, the dispersion is not zero, and the distance is not below zero. |
| `soliton_order` | `short_pulses` | The dispersion is negative, and the nonlinearity, the peak power and the half width are above zero. |
| `compton` | `photon_scattering` | Both wavelengths are above zero, and the angle is from 0 to a half turn. |
| `filters_only_take_away` | `polarization` | The filter is a matrix of two by two, and the state is a column of two amplitudes. |
| `lienard` | `radiating_charges` | The velocity is below the speed of light, and it and the acceleration have three components. |
| `lambert_total` | `rough_surfaces` | The exitance and the radiance are numbers or quantities with the same unit, and the radiance is not below zero. |
| `lambert_ball` | `rough_surfaces` | The geometric albedo and the Bond albedo are plain numbers, and not below zero. |
| `comb_lines` | `frequency_combs` | The number is a whole number above zero, the spacing is above zero, and the offset is from zero up to, and not including, one spacing. |

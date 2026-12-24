---
description: Ranges for pair-production opacity and the beaming of a moving source.
---

# Relativity ranges

The [range catalog](../ranges.md) lists laws that check their inputs. The laws here are about
light from matter in bulk motion, and about the gamma rays that such a source emits.

Two photons make an electron-positron pair only when they bring more than twice the squared
electron rest energy to their meeting. Photons travelling the same way never do, however
energetic they are, because they carry no invariant mass between them; that is why a cosine of
one is refused at every energy rather than only at low ones.

The beaming laws are for a discrete blob that radiates the same in every direction in its own
frame. A smooth continuous jet is a different case and is not covered: Lorentz contraction of
the emitting volume takes one power off each exponent, which the source gives as three in place
of four for the broadband flux.

| Law | Program | Holds when |
| --- | --- | --- |
| `light_that_makes_a_pair_leaves_its_members_rest_energy_behind` | `relativity` | The two photons bring more than twice the squared electron rest energy to their meeting, and they do not chase each other. |
| `a_moving_blob_brightens_as_the_fourth_power_of_its_doppler_factor` | `relativity` | A discrete blob moves below light speed with the matching Lorentz factor, radiating the same in every direction in its own frame, and is seen at a real angle. |
| `beaming_thins_a_flare_as_the_fifth_power_of_its_doppler_factor` | `relativity` | A blob that brightens below light speed, with a flare of some length and a luminosity, seen at a real angle. |

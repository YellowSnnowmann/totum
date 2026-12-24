---
description: The atoms layer of the world map: what each program claims, where it holds, and what lies deeper.
---
# The world: atoms

This page is part of [the world](../world.md), which says [how to read it](../world.md#how-to-read-it). The programs are in [`src/lib/atoms/`](../../../src/lib/atoms).

## Atoms

| Program | Things and state | Laws | Holds when | Deeper theory | Status |
| --- | --- | --- | --- | --- | --- |
| `hydrogen` | one electron around a nucleus, with quantum numbers n, l, and m | central-field radial equation; Coulomb energy levels; the Rydberg formula; allowed transitions | spin-independent central fields; the physical hydrogenic energy calculator takes at most 13 protons and ignores fine structure | `schrodinger`, `sources` | defined |
| `fine_structure` | the small splittings of hydrogen | spin and orbit; the Lamb shift; the 21 cm line; Zeeman through Paschen–Back; linear Stark splitting | light atoms with one electron; one isolated multiplet for the magnetic crossover; degenerate Coulomb n = 2 at first order for Stark | `dirac`, `atomic_terms`, `perturbation`, `sources` | defined |
| `shells` | the electron configuration of each element | exclusion; filling order; Hund's rule | neutral atoms in their lowest state, with listed exceptions | `identical_particles`, `many_electrons` | defined |
| `atomic_spectra` | screened Coulomb levels, neutral sodium Rydberg levels, and two levels kept by collisions and slow decay | Moseley Kα scaling compared with direct Fe, Cu and Mo measurements; a fitted sodium s-series quantum defect with held-out levels; the two-level balance and the critical density of a forbidden line; the general Rydberg series limit - R / (n - delta)^2 and the Ritz defect; isotope shifts K mu + F delta<r^2> and King's straight line, checked on Ca+ | fixed unit of screening for Kα; sodium ns₁/₂ with n from 8 to 12; a thin line in steady state with no light from outside; a Rydberg level outside the core; King's line to the leading order of the shift | `hydrogen`, `constants`, `isotopes`, `particles`, `sources` | defined |
| `atomic_terms` | configurations of occupied subshells | exact LS levels with total J and parity, jj term multiplicities, Hund ordering against H through Kr, and the weak-field Landé factor | specified occupations of distinct LS or jj subshells; weak field and positive total angular momentum for the Landé factor | `angular_momentum` | defined |
| `stripped_atoms` | sourced excitation and binding ladders | Sommerfeld–Kossel term patterns and Coulomb charge scaling checked against NIST | sodium-like Na I to Si IV; 3d and 4f binding for the Coulomb comparison | `atomic_terms`, `hydrogen`, `constants`, `sources` | defined |
| `periodic_trends` | ionization energy, electronegativity, and radius | trends along periods and groups | as a tendency, with exceptions | `shells`, `many_electrons` | defined |
| `two_electrons` | helium and the hydride ion, with the distance between the two electrons | the energy from above, to a part in 100,000 for helium | a still nucleus, and electrons much slower than light | `identical_particles` | defined |
| `far_atoms` | two or three hydrogen atoms far apart | the constant of the pull C / R^6 between two exact fractions, 0.0002% apart; how easily hydrogen leans, 9/2 exactly; the constant of three atoms | the clouds do not touch, and light crosses the gap faster than the electrons sway, so up to some hundred Bohr radii; the next term is 10% at 14 | `hydrogen` | defined |
| `many_electrons` | an orbital for each electron of an atom or ion, up to calcium, and of chromium and copper | the best energy with one orbital each (Hartree and Fock); ionization energies; Hund's rule; why 4s fills before 3d | electrons dodge each other only on average, which leaves out about 1 eV for each pair; light atoms, as electrons are slow | `schrodinger` | defined |
| `optical_clocks` | a clock transition, its two levels' polarizabilities, and the fields and motion that move it | a level's shift in a field, from its polarizability; the blackbody shift, as the fourth power of the temperature; the recoil shift of a free atom | the scalar static part of the shift, for a transition shorter than the blackbody peak; the recoil is for an atom left free | `statistical_mechanics`, `constants`, `sources` | defined |

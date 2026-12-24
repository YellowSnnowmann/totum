# nuclei

Nuclei: which kinds exist, what binds them, and how they decay, split, and fuse, and the force between two nucleons. It builds on `foundations` (`calculus`, `constants`, `probability`, `simulation`), `particles` (`interactions`, `particles`), `quantum` (`identical_particles`, `scattering`, `schrodinger`, `wells`), and `fields` (`light`). `particles/weak_force` in turn uses `beta_spectrum` from here.

| Program | What it claims |
| --- | --- |
| [`alpha_tunnelling`](alpha_tunnelling.totum.py) | Alpha decay as tunnelling through a wall of charge (Gamow): the Geiger-Nuttall rule for half-lives. |
| [`beta_spectrum`](beta_spectrum.totum.py) | How beta decay shares its energy and how fast it goes (Fermi's rule), and the Ikeda sum rule for Gamow-Teller strength, held to zirconium-90. |
| [`binding`](binding.totum.py) | Binding energy: the liquid-drop mass formula, the pairing gap and odd-even staggering, and the energy released by fission and fusion. |
| [`decay`](decay.totum.py) | The exact survival curve halves after one half-life and obeys its rate equation. Numerical models also cover decay chains and the energy released. |
| [`fission`](fission.totum.py) | A heavy nucleus catches a neutron and splits: the products, the energy, neutron counts, chain reactions, liquid-drop fissility, and the inverse-speed absorption law. |
| [`gamma_decay`](gamma_decay.totum.py) | An excited nucleus sheds energy as light: which photons are allowed, the Weisskopf estimate of the rate, and, from the measured B(E2) of an even-even nucleus, its quadrupole deformation, intrinsic quadrupole moment and the mean life of its first 2+ state. |
| [`isotopes`](isotopes.totum.py) | Atoms of one element with different neutron numbers: mass number, and atomic weight from abundance. |
| [`nuclear_force`](nuclear_force.totum.py) | The force between two nucleons: the reach of the pion, a flat well that binds the deuteron, and what it gets wrong. |
| [`nuclear_matter`](nuclear_matter.totum.py) | Matter made only of nucleons: the pull and push between them, from measurements on nuclei, from soft to stiff. |
| [`nuclear_reactions`](nuclear_reactions.totum.py) | Nuclei that meet: fusion in stars, fission in reactors, and neutrons slowing down; nucleons are kept; a compound nucleus leaves by each channel in proportion to its transmission (Hauser–Feshbach). |
| [`nuclides`](nuclides.totum.py) | A table of the 3340 nuclides known in 2020, with mass, half-life, spin, and decays. |
| [`shell_model`](shell_model.totum.py) | Protons and neutrons in shells: the magic numbers, and how one nucleon outside a shell sets spin and parity. Between shells, deformed nuclei turn as one body, in bands that follow J(J + 1). |
| [`stopping`](stopping.totum.py) | Electronic Bethe–Bloch stopping for protons in liquid water, compared with measured energy loss. |

## How to check

```sh
uv run totum src/lib/nuclei
```

Library programs print nothing and have no `@main`. They are used by other programs with
`use("name")`, not run.

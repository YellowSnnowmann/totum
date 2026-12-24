# quantum

Quantum mechanics: amplitudes, matter waves, the Schrödinger, Klein–Gordon and Dirac equations, spin and angular momentum, identical particles, cold atoms, scattering, and photons. It builds on `foundations` (`calculus`, `constants`, `matrices`, `simulation`), `particles` (`particles`), `nuclei` (`isotopes`), `atoms` (`hydrogen`), `bulk` (`statistical_mechanics`, `superconductivity`), `fields` (`electromagnetism`, `electrostatics`, `lasers`), and `motion` (`oscillations`, `relativity`).

| Program | What it claims |
| --- | --- |
| [`angular_momentum`](angular_momentum.totum.py) | Angular momentum in steps: the turning algebra for spins of any size, and how two of them add. |
| [`cold_atoms`](cold_atoms.totum.py) | Cold bosons condense when counted levels run out, laser cooling has a Doppler and a recoil floor, red-tuned beams drag atoms like syrup and a field gradient turns the drag into a trap, and a fluid whose excitations cost more than speed times momentum flows without friction, with whirls in steps of h / m, 2 m Omega / h of them to the square metre once it is spun; and one Rydberg atom shifts its neighbours out of the laser's reach inside a blockade radius, inside which the atoms are driven together as one. |
| [`decoherence`](decoherence.totum.py) | Interference that fades: records in the surroundings, stripes against knowledge of the path, and a trembling phase. |
| [`density_and_potential`](density_and_potential.totum.py) | The ground density fixes the potential up to a constant for spinless fermions on a partly filled open chain. |
| [`dirac`](dirac.totum.py) | The electron at any speed: the Clifford rule, the Dirac equation, antiparticles, spin, its certified free Schrödinger limit, and Klein step transmission. |
| [`driven_atoms`](driven_atoms.totum.py) | Optical Bloch rates, steady scattering, power broadening, the light shift, and Ramsey fringes compared with a cesium fountain. |
| [`feshbach_resonances`](feshbach_resonances.totum.py) | A magnetic field tunes how cold atoms scatter: the length runs to infinity at a resonance and vanishes a width away, compared with the crossings of lithium-6 and lithium-7. |
| [`spin_orbit`](spin_orbit.totum.py) | The Rashba effect: electrons in a layer whose sides differ split into two spin bands, 2 alpha k apart, and their spins turn as they move. |
| [`energy_slopes`](energy_slopes.totum.py) | The slope of a level with a setting of H is the average of the slope of H in its state (Hellmann and Feynman), shown for matrices, hydrogen, a swing, a box, and the force on a proton in H2+, with where it fails: a wrong state, crossing levels, and orbitals that move with the nuclei. |
| [`geometric_phase`](geometric_phase.totum.py) | Phases that depend on the way taken: a spin led around a loop (Berry), and a charge that passes a hidden field (Aharonov and Bohm). The quantum metric of a family of states, and how it bounds the Berry curvature. |
| [`identical_particles`](identical_particles.totum.py) | Fermions and bosons: exclusion, how many particles fill each state, and the area of two identical particles from their two waves. |
| [`klein_gordon`](klein_gordon.totum.py) | The free scalar equation and its certified free Schrödinger limit. |
| [`ladder_states`](ladder_states.totum.py) | Quanta added and taken away one at a time: why place and momentum do not commute, and steady and squeezed states. |
| [`magnetic_moments`](magnetic_moments.totum.py) | Spins as magnets: level splitting in a field, resonance, and the turning of a spin. |
| [`many_particles`](many_particles.totum.py) | Particles of one kind, counted state by state: why fermions exclude each other, how electrons become qubits, and the superexchange 4 t^2 / U between two atoms. |
| [`matter_waves`](matter_waves.totum.py) | Moving particles as waves: de Broglie wavelength and the uncertainty principle. |
| [`measurement`](measurement.totum.py) | What a measurement finds and leaves behind: sharp and unsharp ones, uncertainty for any two observables, and watched spins. |
| [`mixed_states`](mixed_states.totum.py) | Systems that are not fully known: mixtures, parts of something larger, entropy in bits, and how alike two states are (fidelity) against how well they can be told apart. |
| [`open_systems`](open_systems.totum.py) | Qubits touched by their surroundings: loss, blur, noise, how long energy and phase last, and the echo. |
| [`paired_excitations`](paired_excitations.totum.py) | Bogoliubov mixing of bosonic modes, independent excitations of a dilute condensate, and sound compared with sodium pulse measurements. |
| [`path_integrals`](path_integrals.totum.py) | Every way counts: sums over paths, why Newton's path stands out, and energies without a wave. |
| [`perturbation`](perturbation.totum.py) | Systems that cannot be solved exactly: small changes, and guaranteed bounds on the lowest level. |
| [`quantum_electrodynamics`](quantum_electrodynamics.totum.py) | Light and charges as photon exchange: the magnetism of the electron, Klein-Nishina scattering, and muon pairs. |
| [`quantum_light`](quantum_light.totum.py) | Photons counted one by one: pairs at a mirror, three kinds of light, an atom alone with light, and Dicke's superradiance of many atoms within a wavelength. In a cavity: the Purcell factor, and the 2 g sqrt(N) split of N emitters. |
| [`unitary_gas`](unitary_gas.totum.py) | Fermions at infinite scattering length: the Bertsch parameter, the energy and speed of sound that follow from it, and the superfluid transition at T_c / T_F = 0.167. Tan's contact: the adiabatic and pressure relations at any scattering length. |
| [`resonance_poles`](resonance_poles.totum.py) | Locate a complex elastic pole of constant radial shells, derive its width, and check the isolated line shape against matching and real-axis stepping. |
| [`scattering`](scattering.totum.py) | Waves that bounce off a force: phase shifts of a hard ball and a square well, the low-energy area 4 pi a^2, the optical theorem, Born, Rutherford, Mott for identical charges, the Breit–Wigner pole and Levinson's square-well relation. |
| [`schrodinger`](schrodinger.totum.py) | The equation for slow quantum particles, checked point by point: stationary states, motion, and the flow of probability. |
| [`semiclassical`](semiclassical.totum.py) | WKB transmission from a barrier action, Bohr-Sommerfeld quantization, Morse levels, the quantum virial theorem, the Wigner function of an oscillator level, and the Poisson and Moyal brackets. |
| [`self_polarizing_beams`](self_polarizing_beams.totum.py) | Sokolov–Ternov spin flips, the 92.4% limit and build-up time, and comparisons with storage-ring measurements. |
| [`spin_chains`](spin_chains.totum.py) | Small magnets solved: flips that travel, the order that is lost in a strong field, and the wire whose ends keep an operator free. The Yang-Baxter equation, and the six-vertex transfer matrices that commute because of it. Kitaev's honeycomb, gapless exactly inside the triangle of its three couplings. |
| [`spin`](spin.totum.py) | Spin one half: measuring along any axis, the half-angle rule, and the local limit (CHSH) against the quantum limit. |
| [`superposition`](superposition.totum.py) | The central rule: amplitudes add unless something records the alternative, then chances add. |
| [`time_evolution`](time_evolution.totum.py) | States that change in time, with a proven error: constant Hamiltonians, ordered Dyson terms, the golden rule, adiabatic sweeps, and the quantum speed limits. |
| [`trapped_condensates`](trapped_condensates.totum.py) | The size, density and energy of a cold repulsive cloud, with a radial Gross–Pitaevskii energy check and an in-trap sodium image comparison. |
| [`wells`](wells.totum.py) | A particle in a box, a flat well, a harmonic well, or a spike, or at a barrier, in one dimension: energy levels, how many a well holds, tunnelling, and levels from the area that a swing goes around. |

## How to check

```sh
uv run totum src/lib/quantum
```

Library programs print nothing and have no `@main`. They are used by other programs with
`use("name")`, not run.


## Elastic resonance poles

A p-wave square well has a resonance just above threshold. Use the well and a
box in the complex wave number to get the width in units of ℏ²/(2 μ L²).

```python totum
poles = use("resonance_poles")
box = [(exact("0.01419391"), exact("0.01419393")), (exact("-0.00006716"), exact("-0.00006715"))]
pole = poles.resonance_pole([(1, -exact("9.869"))], 1, box)
assert exact("0.00000381") < pole.width < exact("0.00000382")
```

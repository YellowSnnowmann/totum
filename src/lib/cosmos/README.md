# cosmos

Gravity and the universe: curved spacetime around a mass, Einstein's equations, expansion, the first minutes, the oldest light, galaxies, gravitational waves, and black holes. It builds on `foundations` (`calculus`, `constants`, `simulation`, `spacetime`), `particles` (`particles`), `quantum` (`identical_particles`, `quantum_electrodynamics`), `nuclei` (`beta_spectrum`, `binding`, `decay`, `isotopes`, `nuclear_reactions`), `atoms` (`hydrogen`, `periodic_trends`), `bulk` (`statistical_mechanics`), `motion` (`hamiltonian_motion`, `orbits`), and `astronomy` (`stars`).

| Program | What it claims |
| --- | --- |
| [`black_hole_fields`](black_hole_fields.totum.py) | A massless scalar wave in the Schwarzschild exterior separates into one spherical harmonic and a radial equation. Its potential is positive and peaks inside the photon sphere. The mode obeys a local energy balance. The first-order Schutz–Will frequency gives a scalar benchmark for the GW150914 ringdown. |
| [`black_hole_paths`](black_hole_paths.totum.py) | Light and bodies close to a black hole, followed step by step: its shadow, the last orbit, and falling in. |
| [`causal_structure`](causal_structure.totum.py) | Radial light obeys Raychaudhuri in Schwarzschild. Penrose's global argument gives future null incompleteness for spherical and nonspherical trapped surfaces under supplied geometric premises. Focusing also gives an area law for supplied horizons. |
| [`cmb_perturbations`](cmb_perturbations.totum.py) | Disjoint pasts at recombination, the ordinary Sachs-Wolfe temperature shift, Silk diffusion and the DESI baryon acoustic ruler. |
| [`curved_spacetime`](curved_spacetime.totum.py) | Space and time around one round, still mass (Schwarzschild): the exterior metric is core, and gives still-clock rates, the radial potential, the photon sphere, and the last stable circular orbit. Weak-field light bending and precession have separate formulas. |
| [`einstein_equations`](einstein_equations.totum.py) | Gravity as curvature, checked by computing the curvature itself, at one event or as formulas for every event. Kerr is empty and Kerr–Newman solves Einstein and Maxwell throughout the subextremal exterior chart, away from the axis. The static Birkhoff converse checks supplied spherical vacuum metrics. |
| [`expansion`](expansion.totum.py) | The Friedmann equations count matter, radiation, curvature and vacuum energy. Planck's measured matter and baryon shares accompany Hubble's law, and a relic's cross-section sets the share of it left today. |
| [`phase_transitions`](phase_transitions.totum.py) | A first-order change of phase in the early universe: how much energy the old phase held, and the slowest a bubble wall can run as a detonation. |
| [`first_atoms`](first_atoms.totum.py) | Atoms form slower than the universe cools, because the light of one tears the next apart. So the oldest light got out at redshift 1089, as Planck says. |
| [`first_minutes`](first_minutes.totum.py) | Weak reactions sort neutrons and protons until the expansion outruns them, neutrons decay until photons are too few to split deuterium, and one simple rule for when helium starts gives 6% too much of it. |
| [`galaxy_shapes`](galaxy_shapes.totum.py) | Sérsic profiles with bounded enclosed and total light, and held-out photometry from M 87 and NGC 4478. |
| [`galaxies`](galaxies.totum.py) | Stars in the outskirts of galaxies move faster than visible matter holds, and gas clouds, lumps in the universe, rings of lensed light, the weak shear of a round lens, the delay between lensed images, and the spread of speeds that keeps a disc of stars smooth (Toomre) follow from gravity, checked against SPARC, SLACS, and Coma. |
| [`geodesics`](geodesics.totum.py) | Turn a metric into affine rates and prove what stays constant along free fall. |
| [`gravitational_waves`](gravitational_waves.totum.py) | Ripples from masses circling each other: orbits shrink at the rate the waves carry off; the energy spectrum of a background of waves; and the lasting strain the waves leave behind. |
| [`kerr_modes`](kerr_modes.totum.py) | The spin-weighted Teukolsky equation separates on Kerr. One gravitational quadrupole is certified with common angular and radial eigenvalues and the quasinormal boundary conditions. |
| [`hawking_quanta`](hawking_quanta.totum.py) | Mode mixing gives Hawking and Unruh temperatures. Together with the Kerr first law it fixes the entropy per unit area. Bekenstein's bound 2 pi k E R / (hbar c) caps the entropy of anything of a given energy and size, and a black hole meets it. A hole in anti-de Sitter space has a coldest size and, above T = 1 / (pi L), wins over the empty box (Hawking and Page). In three dimensions the Banados-Teitelboim-Zanelli hole is exactly solvable: its two horizons, its entropy, the Brown-Henneaux central charge and the Cardy count of boundary states all agree, and a smooth Euclidean section gives the same temperature as the mode mixing does. |
| [`hawking_scattering`](hawking_scattering.totum.py) | The exterior potential bounds massless scalar transmission and the s-wave Hawking power in a fixed frequency band. |
| [`inflation`](inflation.totum.py) | The hypothesized quadratic inflaton, slow-roll conditions and growth measured in e-folds, and the tilt and tensor ratio it leaves on the sky, which Planck rules out for this potential. |
| [`kasner_evolution`](kasner_evolution.totum.py) | Check numerical vacuum expansion on a periodic three-torus against continuum residual, Hamiltonian constraint and temporal discretization bounds. |
| [`light_nuclei`](light_nuclei.totum.py) | Eleven nuclear reactions, one by one: helium and deuterium come out as they are seen, and lithium three times too high. |
| [`linear_gravity`](linear_gravity.totum.py) | The first-order curvature of any symmetric Minkowski ripple. Its Riemann tensor is checked against 21 entries of the exact curvature, and its Riemann, Ricci, scalar and Einstein coefficients against a factored construction, which is not proved equal to `Curvature` for Ricci, scalar and Einstein. The vanishing divergence of its Einstein tensor. Pure coordinate ripples have zero curvature. The Einstein tensor differs from −□h̄/2 by divergence terms; supplied derivative premises give the wave equation with matter in Lorenz gauge. A supplied gauge solution gives zero shifted divergence, and a transported shift gives a transported gauge ripple. The gauge result assumes a solution of the sourced wave equation at the event. For cosine modes the coefficient proofs give light-speed propagation and two physical polarizations. The weak Brinkmann wave has plus polarization and gives equal and opposite transverse ring strain. Pointwise mass, dipole and tensor virial balances hold for any symmetric stress tensor; their integration over a box is not checked. |
| [`oldest_light`](oldest_light.totum.py) | The glow of the sky: its photons and perfect blackbody, when atoms would have formed in balance (Saha, 18% too early; see `first_atoms`), three measurements of the dipole, the sound horizon, spot angle, first peak and flatness, and the dip that hot gas in clusters makes in it (Sunyaev-Zeldovich), held to its null near 218 GHz. |
| [`rotating_black_holes`](rotating_black_holes.totum.py) | The energy minimum at the last equatorial timelike orbit, both equatorial light rings at subextremal spin, and the four laws of black holes, including Smarr's formula and the irreducible mass. The merger area comparison follows from focusing under generator transport assumptions. The power a threaded field carries off a turning hole (Blandford and Znajek), and the Penrose inequality, which every Kerr hole obeys. |
| [`stationary_horizons`](stationary_horizons.totum.py) | A regular chart checks a stationary Killing generator. Kerr–Newman has constant surface gravity and horizon potential, and its first law includes electric work. |

## Curvature on flat spacetime

The linear gravity program computes the curvature of a ripple on flat spacetime to first order.
Here the ripple changes only the time-time entry of the metric.

```python totum
gravity = use("linear_gravity")


def h(t, x, y, z):
    return [[x**2, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]


event = tuple(unknown(axis) for axis in ("t", "x", "y", "z"))
assert gravity.linear_curvature(h, event).ricci[1][1] == 1
```

A [pure-gauge wave](../../../docs/specs/ranges/gravity.md#linearised-gauge-and-waves)
can travel at twice the coordinate light speed while carrying zero first-order curvature.
For example, use a coordinate shift with only a time component:

```python totum
gravity = use("linear_gravity")
event = tuple(unknown(axis) for axis in ("t", "x", "y", "z"))
shift = (lambda t, x, y, z: (t - z / 2) ** 3, lambda *_: 0, lambda *_: 0, lambda *_: 0)
ripple = gravity.gauge_ripple(shift)
assert gravity.linear_curvature(ripple, event).riemann[0][3][0][3] == 0
```

A vacuum plane wave with nonzero amplitude has a null covector. This plus
polarization travels along z with phase t − z, using c = 1. Its transverse
tidal curvature is equal and opposite along x and y.

```python totum
gravity = use("linear_gravity")
amplitude = [[0, 0, 0, 0], [0, 1, 0, 0], [0, 0, -1, 0], [0, 0, 0, 0]]
ripple = gravity.vacuum_plane_wave(amplitude, (1, 0, 0, -1))


@theorem
def opposite_tides():
    event = tuple(unknown(axis) for axis in ("t", "x", "y", "z"))
    tidal = gravity.linear_curvature(ripple, event).riemann
    return show(tidal[1][0][1][0] == -tidal[2][0][2][0])
```

## Curvature at a horizon

The cosmos library checks how a metric changes coordinates. In the ingoing Schwarzschild chart, even the horizon has finite curvature.

```python totum
gravity = use("einstein_equations")
ingoing = use("causal_structure").ingoing_schwarzschild(1)
assert gravity.Curvature(ingoing, (0, 2, 0, 0)).strength == exact("3/4")
```

## Free fall in a metric

Use `geodesics.rates` to turn a metric into rates for the four coordinates and their
covariant momenta. For example, time and azimuth are cyclic coordinates in Schwarzschild:
the metric has no dependence on them, so their conjugate momenta stay constant.

```python totum
metric = use("einstein_equations").kerr(1, 0)
geodesics = use("geodesics")


@theorem
def energy_and_angular_momentum_stay():
    t, r, u, phi = (unknown(name) for name in ("t", "r", "u", "phi"))
    p_t, p_r, p_u, p_phi = (unknown(name) for name in ("p_t", "p_r", "p_u", "p_phi"))
    with given(r > 2, u > -1, u < 1):
        motion = geodesics.rates(metric, (t, r, u, phi), (p_t, p_r, p_u, p_phi))
        return show(change(-p_t, motion) == 0) and show(change(p_phi, motion) == 0)
```

Here `u` is the cosine of the polar angle. The assumptions keep the chart away from
the horizon and polar axis. For other metrics, return a four by four table of exact
rational numbers and smooth formulas that Totum can differentiate. The assumptions
must establish symmetry and a nonzero determinant on the chart.
`geodesics.mass_shell(metric, coordinates, momenta)` gives the squared length of
the momentum for use in a claim. The Hamiltonian is half that squared length.
Each coordinate rate is the slope of the Hamiltonian in its momentum. Each momentum
rate is minus the slope in its coordinate.

The rates are per unit of one affine parameter, which measures proper time for a massive
body with momentum per unit mass. Coordinate time `t` moves at its own rate. Pass the
rates to `kept`, `rising`, or `lasts`, or use `show(change(value, motion) == 0)` to
prove conservation. If the claim mentions the affine parameter, append a pair
`(parameter, 1)` for that independent clock. Conservation holds while the path stays in the chart.

## Stationary Killing horizons

Use the outer radius R, spin parameter a = J/M, and charge Q to keep the horizon
calculation rational. This example has mass 13 and checks a pure charge
variation at fixed radius and spin parameter.

```python totum
horizons = use("stationary_horizons")
pull, density_squared = horizons.kerr_newman_horizon(25, 3, -4).section(0)
assert pull == exact("6/317") and density_squared == 634**2
assert horizons.kerr_newman_first_law(25, 3, -4, 0, 0, 1)
```

For a supplied metric, `KillingHorizon(metric, radius, angular_velocity)` uses
coordinates (v, r, u, phi) and calls `metric(r, u)` with series to take exact
derivatives. The metric must be smooth at the cut. Independence of v and phi
makes both translations Killing vectors. The coefficient of ∂v is one, so
the caller chooses the clock that sets the generator's scale. The check lowers
the generator and checks that it is a nonzero multiple of dr and that the cut
is spacelike. Surface gravity follows from the gradient of the generator's
squared norm. To prove constancy, pass an unknown u and show that the returned
surface gravity is independent of u throughout the chart. This checks the
geometry directly. The field-equation and energy-condition routes to a
general zeroth law are outside this calculation.

Kerr–Newman uses the clock at infinity in a regular ingoing chart. The proof
covers R > 0, a² + Q² < R², and −1 < u < 1. The supplied electric potential
vanishes at infinity. Its contraction with the normalized generator gives
the work coefficient Φ on the horizon. The first law applies to variations
within this family. Scaling all lengths gives the charged Smarr relation
M = κ A/(4 pi) + 2 Ω J + Φ Q. The extremal boundary and arbitrary stationary
perturbations are outside its scope. [Adamo and Newman, Kerr–Newman metric](https://www.scholarpedia.org/article/Kerr-Newman_metric)

## Scalar ringing

Use the Schwarzschild potential peak to estimate the real angular frequency and
damping rate. At mass one and harmonic degree 30, the example chooses the
least-damped mode, indexed by zero, in units with G = c = 1.

```python totum
curved = use("curved_spacetime")
assert curved.photon_sphere_radius(2) == 6
assert curved.last_stable_orbit_radius(2) == 12
fields = use("black_hole_fields")
assert fields.regge_wheeler_potential(1, 4, 1) == exact("5/64")
frequency, damping = fields.schutz_will_frequency(1, 30, 0)  # fundamental, G = c = 1
```

## A rotating Kerr mode

```python totum
frequency, separation = use("kerr_modes").certify_quadrupole()
assert exact("0.415841349795") < frequency.re < exact("0.415841349798")
```

Here the frequency is Mω in geometric units, and the coupled solution uses spin weight −2,
l = m = 2 and a/M = 7/25. Each complex value lies within 10⁻¹² of its center. See the [certificate range](../../../docs/specs/ranges/cosmology.md#kerr-mode-bounds).

## Hawking power at infinity

In Planck units, for a fixed Schwarzschild mass of one, the s-wave power in
the band `1/8 <= M omega <= 1/4` is between 0.0000016 and 0.00017.

```python totum
scattering = use("hawking_scattering")
lower, upper = scattering.s_wave_band_power_bounds(1)
assert exact("0.0000016") < lower < upper < exact("0.00017")
```

The Unruh state supplies the horizon occupation and has no incident bath.
The [scattering proof](../../../docs/research/gravity/hawking-scattering.md) gives
the full-exterior transmission bound and the assumptions behind the band power.

## How to check

```sh
uv run totum src/lib/cosmos
```

Library programs print nothing and have no `@main`. They are used by other programs with
`use("name")`, not run.

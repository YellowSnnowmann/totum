---
description: The design of the laws for a far body's tide on a close pair, its averaged form, and the energy gravity stores.
---

# The tide of a far body on a close pair: a design note

This note says which laws the library gains for three bodies in which two are close and the third is far,
what each claims, where it holds, and what it is checked against. It was written before the programs. The
laws are there so that a claim about such a triple can be built on Newton's potential instead of a formula
typed in by hand.

## The setting

Two bodies of masses m1 and m2 make a close pair, and a third of mass m3 is far from both. Positions are
written in Jacobi's vectors: q = x2 - x1 runs across the pair, and Y = x3 - c runs from the pair's centre
of mass c to the far body. With the share α = m1 / (m1 + m2) and β = 1 - α, the far body is Y + β q from
the first member and Y - α q from the second. Newton's potential energy of the far body with the pair is

    U = -G m3 (m1 + m2) [α / |Y + β q| + β / |Y - α q|].

Less the energy it would have with the pair's mass at its centre, -G m3 (m1 + m2) / |Y|, this is the tide.
Each inverse distance is a series in |q| / |Y| with Legendre's polynomials (Murray and Dermott 1999, §6.2;
Naoz 2016, eq. 2), so

    α / |Y + β q| + β / |Y - α q| - 1 / |Y| = Σ_{n ≥ 2} ν c_n |q|^n P_n(cos θ) / |Y|^(n + 1),

with ν = α β, c_n = α^(n-1) - (α - 1)^(n-1), and θ the angle between q and Y. The term n = 1 is zero
because q is measured from the centre of mass. So c_2 = 1, c_3 = α - β and c_4 = 1 - 3 ν. The series
converges while max(α, β) |q| < |Y|.

## What is added

`motion/far_body_tides` (new). All its formulas are exact: polynomials, divisions, and no roots unless the
caller passes one in.

| Function | What it gives |
| --- | --- |
| `multipole_weights(order)` | the weights w_k with \|q\|^n \|Y\|^n P_n(cos θ) = Σ_k w_k (q·Y)^(n-2k) (q·q Y·Y)^k |
| `multipole(order, along, inner, outer)` | that sum, for along = q·Y, inner = q·q, outer = Y·Y |
| `pair_strength(order, share)` | c_n, for n ≥ 1 |
| `tide_term(order, share, along, inner, distance)` | ν c_n \|q\|^n P_n / R^(n+1), with along = q·Ŷ and R = \|Y\| |
| `tide(share, inverse_first, inverse_second, inverse_centre)` | the exact tide, α u1 + β u2 - u0, for inverse distances u |
| `tide_slope_far(share, first, second, centre)` | its derivative along a direction d in Y, -α p1 - β p2 + p0 |
| `tide_slope_pair(share, first, second)` | its derivative along d in q, α β (p2 - p1) |
| `potential_to_fourth_order(...)` | 1/R and the terms n = 2, 3, 4: a `@reduction` |

Here p = (d · r) / |r|^3 for each of the three vectors r = Y + β q, Y - α q and Y. Every function takes
formulas as well as numbers. The tide is per G m3 (m1 + m2), the unit in which it is a number. The exact
tide and its slopes take inverse distances and are linear in them, so a claim that has the distances as
roots clears them without a division, and a claim about complex points takes them part by part.

The weights are given as data as well as through `multipole`, because a claim that works out a mean over
an orbit has to build its own polynomial to find an antiderivative. It builds that polynomial from the
weights, so the claim is made of the law: change a weight, and the claim changes.

`astronomy/three_body_secular` (extended). The averaged quadrupole energy of the test-particle limit,
in the vector form of Katz, Dong and Malhotra (2011) and the elements of Kozai (1962) and Lidov (1962),

    Φ = 1 - 6 e^2 - 3 j_z^2 + 15 e_z^2,

in units of G m3 a^2 / (8 a3^3 (1 - e3^2)^(3/2)). Here e^2 is the eccentricity squared, j_z = sqrt(1 - e^2)
cos i, and e_z = e sin i sin ω. In the elements η = sqrt(1 - e^2), h = j_z and S = sin ω this is
-5 + 6 η^2 - 3 h^2 + 15 (1 - η^2)(1 - h^2 / η^2) S^2. The energy takes the squares e^2, j_z^2 and
e_z^2, so no root is needed. Its slopes in η, ω and h are written out, with the motion they give by
Hamilton's equations in Delaunay's elements: η' = -k Φ_ω, ω' = k Φ_η, Ω' = k Φ_h, with
k = G m3 a^2 / (8 a3^3 (1 - e3^2)^(3/2) sqrt(G (m1 + m2) a)).

`motion/interacting_bodies` (extended). `pair_energy(strength, mass_a, mass_b, inverse_distance)`, the
energy gravity stores in one pair, -G m m' / d, from 1 / d as the tide is, and
`energy_of_gravity(bodies, strength)`, its sum over pairs.

## Where each holds

- The multipole terms and the exact tide are Newton's potential and nothing else: point masses, slower than
  light, in weak gravity. The terms are exact terms of a series; a sum that stops is an approximation.
- `potential_to_fourth_order` holds when the far body is at least four times as far from the centre as the
  pair is wide. There the rest of the series is at most (1/4) ρ^5 / (1 - ρ) with ρ = |q|/|Y| ≤ 1/4, at
  most 1/3072 of 1/|Y|, and the potential is at least 47/48 of 1/|Y|; so `within` is 1/2000.
- The averaged energy holds at quadrupole order, when the inner body is too light to count, and when both
  orbits are averaged: the outer orbit is far (a3 ≫ a) and its period is short against the time the inner
  orbit takes to change. None of that is computable from η, h and S, so the functions do not check it.

## What each is checked against

- The weights against Legendre's polynomials: P_n(1) = 1 and P_n(0) as DLMF §18.6 gives them, for n up
  to 8, and P_2, P_3, P_4 term by term.
- c_2 = 1, c_3 = α - β, c_4 = 1 - 3 ν for every share, as Harrington (1968) and Naoz (2016) have them.
- On the line through the pair, where P_n = 1, the exact tide less its terms through n = 4 is the sum of two
  geometric tails, shown for every case.
- The slopes are the tide's own derivatives, shown for every case with `change` (in the tests, as it
  takes seconds), and on the line through the pair the slope is Newton's pull, `mechanics.gravity`.
- The reduction: the potential through n = 4 against the exact potential with roots, at five cases.
- The averaged energy against the mean of the pointwise quadrupole term of `far_body_tides` over sample
  points of both orbits (a `@reduction`; the sums are exact for trigonometric polynomials of this degree,
  so only the rounding of sines and cosines is left). This ties the two programs together.
- Its slope in η against the published rate of ω (Holman, Touma and Tremaine 1997),
  and its slope in ω against the published rate of e, for every case.
- A round start and the most stretched orbit at ω = 90° have one energy, so Naoz (2016) eq. (20) follows.
- For the Moon, the perigee turns at (3/4) m^2 n at this order, with m the Sun's month over the year. It
  is seen to turn about twice as fast (Espenak, NASA GSFC: the sidereal and anomalistic months). The program says so: the Sun is not far
  enough for the first order to be enough (Clairaut's problem).

## What it does not do

It proves no claim that is posted as an open problem: not the mean of a term over one orbit, not a bound on
the tail, and not that the averaged energy is kept. The averaged energy is the test-particle limit only; the
octupole and the inner orbit's share of the angular momentum (Naoz 2016) are not in it.

## Sources

Kozai, AJ 67, 591 (1962). Lidov, Planet. Space Sci. 9, 719 (1962). Harrington, AJ 73, 190 (1968).
Murray and Dermott, *Solar System Dynamics* (1999), §6.2. Holman, Touma and Tremaine, Nature 386, 254 (1997).
Katz, Dong and Malhotra, PRL 107, 181101 (2011).
Naoz, ARA&A 54, 441 (2016). NIST DLMF, chapter 18. Espenak, *Eclipses and the Moon's Orbit*, NASA GSFC.
Each is registered in `foundations/sources`.

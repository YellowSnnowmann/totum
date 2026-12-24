"""The words about motion: rates of change, what lasts, what happens, and how a motion ends.

A motion is a set of unknowns with rates of change. The words here show claims about it for every
start in a box and for every case of the unknowns, and give each proof to `witness` to write down.

| Module | What it is |
| --- | --- |
| `system.py` | `Motion`, `motion`, its fixed points, and `change` |
| `tangents.py` | `Tangent`, `tangent`: a motion with derivatives of any order in its start |
| `eventually.py` | `eventually`, `happens`, `returns`, and the claims in proportion |
| `lasting.py` | `lasts`, `gronwall`, `lift_angle`, `no_closed_orbit` |
| `stretch.py` | `lasts_for`: a motion goes on for a time, in a box where its rates are smooth |
| `limits.py` | `hits`, `settles`, `settles_at` |
| `follows.py` | `follow`, `ends`, `at_end`: numbers that a motion defines, at its end |

Each module imports the ones above it in this list. `totum.prover.motion` (no s) has the records
that these words leave behind. `totum.motions` is a different package, built on this one.
"""

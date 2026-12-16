# LAT-80 · Uniformity on translated windows

In §4.2–4.3 (lemmas `boxes` and `scaled`), the same estimates serve both
the fixed compact argument and moving slabs. The useful distinction is
which constants can be fixed before choosing the windows.

* `KSZ.Work.LAT80.moving` gives one nontrivial closed interval inside a
  PC tilt window for both centered estimates. The first pair of constants
  may depend on the widths and the duration cutoff. The second pair is
  independent of box centers and separation. Both apply at every scale
  at least one, within the displayed duration restrictions.
  `Moving.envelope` uses zero tilt and the original plane.
* `compact` puts reachability and accuracy for every pair on a single
  event. The exponential rate is independent of the window. Only the
  time radius enters the prefactor. The onset and vanishing error can
  depend also on the spatial radius and minimum duration, and precede the
  environment and tail parameter.
* `slab` uses the actual layer difference for both units. It is an
  estimate on feasible pairs. The local tilt restriction and cubic
  remainder are explicit, even when the translates vary with the scale.
  `cuts` fixes the two translates and the positive continuum duration
  before taking the limit. It includes eventual feasibility, allows
  either cut to move by up to one layer and keeps the actual duration
  in the parabola with coefficient one.

These are consequences of LAT-11 through LAT-13 under PC and the
stationary source. The direct zero-tilt specialization in LAT-14 already
suffices for confinement. It does not need the fixed-cut argument.

For the paper, it may help to distinguish the width based on the limiting
duration from the duration in the parabola in the fixed-cut estimate.
The constants can be shared over translates even though the lattice
threshold for absorbing the cubic term depends on them.

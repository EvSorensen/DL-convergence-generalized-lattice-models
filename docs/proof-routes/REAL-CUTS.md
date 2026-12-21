# From rational cuts to simultaneous composition

The statements below concern the proof of Proposition
`prop:tightness` and the last step of the proof of
`thm:identify`. The routines in `DOV/KSZUnconditional/`
use the same PC, environment, scaling and compact-open kernel space as
the existing theorem.

## The order of quantifiers

A full-measure event for every fixed cut does not immediately give one
event on which the formula holds for all real cuts. Nor does continuity
of a function on an unbounded spatial domain automatically imply
continuity of its supremum. The manuscript uses a simultaneous envelope.
Here fixed-duration square bounds suffice.

* `KSZ.Unconditional.super_limit` and `planar_limit` pass the two
  order inequalities from a single sequence of approximating fields to
  all real space-time endpoints. Feasibility is needed only eventually
  for each choice of endpoints.
* `walls_of_tail` uses Poincaré recurrence for the two translations by
  one spatial unit. The kernel space has a countable base, so almost
  every field returns infinitely often to every one of its neighborhoods
  in either direction. Fix such a field before choosing the real cut u.
  Between rational exterior times a and b, the two vertical scores
  through (u,R) are bounded below in sum along a sequence of arbitrarily
  distant integer shifts R of each sign. The sum of the two scores from
  0 to R and R to 0 across [a,b] tends to minus infinity along these
  sequences by the fixed-duration square bound.
* `crossing` and `confine` extend a prospective optimizer to spatial
  position 0 at a and b. If the intermediate position z lies beyond R,
  the four-point inequality, followed by superadditivity, bounds its
  extended score by the sum of the two crossed scores minus the two
  vertical scores. Choose one R of either sign giving a strict exclusion.
  Continuity preserves the exclusion along rational approximations.
* `all_cuts` and `composition` take a convergent subsequence of
  near-maximizers between those two positions. The limit attains the
  required supremum at the real cut, simultaneously for all choices.

## Finite observations

`real_wedge` passes equality of the laws of individual rational
wedges to any finite set of real sites, heights and targets by bounded
continuous tests. The approximation of distinct starting sites is
eventually injective. `real_independence` approximates disjoint
closed intervals by disjoint rational intervals. Rational evaluations
determine a continuous spatial slice by a measurable embedding.

These are internal results about the lattice limits. The argument using
the four-point inequality does not impose planarity on the abstract
one-sided identification theorem, which already assumes simultaneous
composition in (T1). The identification library and the passage from
TASEP to the exponential model are separate parts of the proof.

# Identifying a continuous field from single-wedge tests

The new reduction in `DOV/KSZUnconditional/Reduction.lean` has two
explicit mathematical premises. Its model hypotheses and conclusions,
including the base and tilted scales and every admissible family of
simultaneous finite sources, agree with `KSZ.Work.END04.theorem_1_1`.

## Input from exponential last passage

`KSZ.Unconditional.ExponentialLimit` concerns the single compact-open
kernel limit for the symmetric exponential rule, under the actual
normalization of REF-09. No theorem about a completed graph at the time
diagonal is required. The candidate estimates give the section copies
and Brownian evolution also for this reference, by taking the full
sequence of exponential fields. The symmetric limit argument gives the
adjoint, and REF-07 gives the flip symmetry. The new comparison uses
the original short-step estimates, including the one-sided lower
barrier estimate.

## Input from field identification

`KSZ.Unconditional.transfer_criterion` uses the three clauses of
`KPZDirectedLandscape.IsDLLaw`. The first two follow from the
[real cut argument](REAL-CUTS.md) and independence. The comparison
gives the law of each rational wedge separately. Approximation of all
data and testing against bounded continuous functions give the full
finite-wedge distribution functions. The criterion applies to the
joint space-time field, so no independence between initial conditions
is asserted.

`KSZ.Unconditional.landscape_field` proves that the reference used
here is the very same DOV witness with coordinates rearranged. This
is needed for both implications of the
[upstream identification theorem](https://github.com/scottnarmstrong/KPZ-directed-landscape/blob/8161c07f773f84cf28ac802f5cd94ade7542357f/identification/KPZIdentification/Frozen/Roots/IsDLLawIffEqDovFieldLaw.lean).

The reduction alone does not verify either premise. The identification
library must be built and the exponential limit must be proved without
appealing to the convergence theorem of this project.

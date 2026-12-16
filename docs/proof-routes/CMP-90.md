# CMP-90 · Order of choices in the barrier estimates

In §§6.2–6.5 the comparison of observations and the regularity lemma
(`lem:regularity`, including `eq:transfer`) must apply at the same cut.
[CMP90](../../Lean/KSZ/Work/CMP90.lean) proves this conditionally on the
lattice estimates and the indicated properties of each candidate limit.

## One law and one choice of constants

The input Brownian profile is pinned at zero. Its disjoint increments
have prescribed independent Gaussian laws. Thus the joint laws of
increments determine its profile law (`twoSided_unique`). It suffices to
verify (T3) for one such law for each candidate. At drift zero it gives
the required forward law for every trial version. Translation invariance
follows directly from convergence along a strictly increasing subsequence.

The theorem `uniform` fixes $r>0$ and $K\ge 1$ for both evolutions
before choosing the test. For a fixed test and admissible smoothing,
`estimates` intersects [the finite-data bound](CMP-13.md) with
[regularity and lower transfer](CMP-17.md). Both conclusions hold for
all sufficiently large $m$, simultaneously for every $j<m^{36}$,
admissible window and pair of trial versions. No union bound over
versions or coupling of the two trials is needed.

## What remains

`barrierInputs` gives the comparison input for one candidate.
`subsequential` supplies the exact estimates argument of
`Model.kszConvergence` given the positive-constant fixed-cut bound
`CMP07.GridBoxes`, (T4) and `REF06.BrownianEvolution` for the candidates,
and the DOV and DV inputs for the same reference law.

The finite-data proof uses (T3) as stated in the paper, for every
positive real duration and every real drift. A rational-time-only
version of CMP-06 would still need an extension or a restriction of the
finite-data proof to the rational mesh. The regularity step alone only
uses rational times at zero drift for the candidate.

The paper could make the order of quantifiers explicit just before
the subdivision argument. Fix the two common constants first, then
the test and smoothing, and finally choose the subdivision fine enough
for both estimates at every cut.

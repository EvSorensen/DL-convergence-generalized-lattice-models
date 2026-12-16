# Work packages for Theorem 1.1

<!-- Generated with python3 scripts/plan.py render -->
This is the dependency map. [Coordination](../CONTRIBUTING.md) explains claims and handoffs.
Run `python3 scripts/plan.py ready --github` for availability and `python3 scripts/plan.py show LAT-05` for a copyable brief.

The module links are existing starting points. Each proposed file belongs to one package. A dash means no planned prerequisite. A record of completion belongs in `plan/landed/` after review, never in this generated index.

- [Source interfaces and the KSZ model](#inputs)
- [Lattice estimates and tightness](#lattice)
- [Reference landscape](#reference)
- [Copies, drift and one-sided comparison](#comparison)
- [Finite sources, assembly and review](#assembly)

<a id="inputs"></a>
## Source interfaces and the KSZ model

[Edit the package specifications](../plan/inputs.json)

<a id="in-01"></a>
### IN-01 · Specify the first KSZ paper’s boundary interfaces

§§3–4 and Lean/GOAL.md, original KSZ §§2–7, 9–11 · **Requires** —

Identify the exact first-paper propositions still needed here. Match the finite quadrant, conditional rule, positive temperature, tilt signs and support to KSZ. Expose only missing cited results as named parameters with a source table. Link checked equivalents when available.

**Review** — Compare the cited edition to lattice-growth-lean’s v6 labels and signatures. Keep joint copies, simultaneous boxes and all-moment estimates out of the input. Document any missing source access.

**Start** [Model](../Lean/KSZ/Model.lean), [Scales](../Lean/KSZ/Scales.lean), [Quantile](../Lean/KSZ/Quantile.lean), [Tilts](../Lean/KSZ/Tilts.lean), [Stationary](../Lean/KSZ/Stationary.lean)

**Own** `Lean/KSZ/Work/IN01.lean`

<a id="in-02"></a>
### IN-02 · Specify the DOV reference law and bounds

§6.1, DOV Definition 10.1, Lemma 10.2, Corollary 10.7, Theorem 10.9 · **Requires** —

Identify the exact continuous-law, disjoint-slab, composition, symmetry and tail statements for a single reference object from the cited edition. Separate source statements from their specialization to KSZ coordinates.

**Review** — Include domain, independent increments, probability quantifiers, two spatial shifts, parabola and the tail range. Do not supply derived ReferenceBoxes or an adjoint as extra hypotheses.

**Start** [ExternalLandscape](../Lean/KSZ/ExternalLandscape.lean), [DOVBound](../Lean/KSZ/DOVBound.lean), [ReferenceCuts](../Lean/KSZ/ReferenceCuts.lean)

**Own** `Lean/KSZ/Work/IN02.lean`

<a id="in-03"></a>
### IN-03 · Specify the rotated exponential input

§6.1, Dauvergne–Virág v4 Corollary 16.1 · **Requires** —

Capture the source statement with its random metric, endpoint convention, sampling grid, coordinates, mode of convergence and reference marginal. Reconcile its law name with the DOV target without assuming equality of the KSZ fields.

**Review** — Identify the topology and any coupling needed. Leave mesh conversion, endpoint error and SymmetricModelLimit to REF. No assumed convergence of a general conditional-quantile model.

**Start** [ExponentialRule](../Lean/KSZ/ExponentialRule.lean), [Model](../Lean/KSZ/Model.lean), [SymmetricLimit](../Lean/KSZ/SymmetricLimit.lean)

**Own** `Lean/KSZ/Work/IN03.lean`

<a id="in-04"></a>
### IN-04 · Specify the DZ uniqueness input

§6.8, Dauvergne–Zhang v3 Theorem 1.3 and (6) · **Requires** —

Translate the published uniqueness principle into a typed source statement, listing precisely the state space, profile class, order, shifts, transitions and independence assumptions.

**Review** — Keep Characterization DL and the passage from rational-time continuous kernels to the cited objects downstream. Check that the source conclusion identifies the right joint law.

**Start** [Characterization](../Lean/KSZ/Characterization.lean), [Transition](../Lean/KSZ/Transition.lean), [Wedges](../Lean/KSZ/Wedges.lean)

**Own** `Lean/KSZ/Work/IN04.lean`

<a id="in-05"></a>
### IN-05 · Check the manuscript-to-model translation

§1.1–1.2, thm:main, eq:constants and eq:scaling · **Requires** —

Match each assumption on the conditional law, quantile version, edge infima and moments to the existing Boundary, Rule, Environment and PC fields. Provide the required constructors or a checked equivalence where representations differ.

**Review** — Check a.s. marks vs every supported gap, missing parents, the source at zero, no endpoint double counting and N = n+1. List any genuinely additional hypothesis explicitly.

**Start** [Model](../Lean/KSZ/Model.lean), [Scales](../Lean/KSZ/Scales.lean), [Quantile](../Lean/KSZ/Quantile.lean), [Tilts](../Lean/KSZ/Tilts.lean), [Stationary](../Lean/KSZ/Stationary.lean)

**Own** `Lean/KSZ/Work/IN05.lean`


<a id="lattice"></a>
## Lattice estimates and tightness

[Edit the package specifications](../plan/lattice.json)

<a id="lat-01"></a>
### LAT-01 · Realize stationary quadrants and the mixed transform

§3.3, ksz.tex:517–559, (mixed), first KSZ Proposition 3.2 · **Requires** [IN-01](#in-01)

Extend the checked layer-increment stationarity to translated pinned quadrants, with the marked finite staircase independent of strictly interior uniforms. Transfer the mixed transform for H^(a,b) to this realization.

**Review** — Test arbitrary finite axis lengths and the two boundary cases i=0 and j=0. The coefficient of H is −(a+b), the horizontal cumulant difference is Kμ(−b)−Kμ(a), and the vertical difference is Kν(−a)−Kν(b).

**Start** [Stationary](../Lean/KSZ/Stationary.lean), [StationaryGrid](../Lean/KSZ/StationaryGrid.lean), [Tilts](../Lean/KSZ/Tilts.lean), [Model](../Lean/KSZ/Model.lean)

**Own** `Lean/KSZ/Work/LAT01.lean`

<a id="lat-16"></a>
### LAT-16 · Prove the mixed boundary transform

§3.3, eq:mixed, KSZ Proposition 3.2 · **Requires** [LAT-01](#lat-01)

Construct IN01.Source on finite arrays using the untilted staircase law and a change of measure on the axes.

**Review** — Include empty sides, allow the four finite moment arguments at endpoints and verify the outgoing tilts −b and −a. Check that the proof takes no paper parameters.

**Start** [Work.IN01](../Lean/KSZ/Work/IN01.lean), [Work.LAT01](../Lean/KSZ/Work/LAT01.lean), [Tilts](../Lean/KSZ/Tilts.lean)

**Own** `Lean/KSZ/Work/LAT16.lean`

<a id="lat-02"></a>
### LAT-02 · Construct and order the finite supporting paths

§3.3, ksz.tex:560–593, (tangent), first KSZ §§5–7 · **Requires** [IN-01](#in-01)

Build the measurable finite backward path kernel with south weight p and west weight 1−p. Iterate the checked single-step supporting bound to a stopped axis or layer, for ordinary finite height differences and for exponentials with a missing parent. Couple ordered tilts by common uniforms.

**Review** — Handle finite support endpoints with a one-sided supporting choice and use the reflected choice 1−p(−v) after exchanging coordinates. Prove the ordering up to first axis contact, including ties.

**Start** [Forms](../Lean/KSZ/Forms.lean), [Minorant](../Lean/KSZ/Minorant.lean), [Envelope](../Lean/KSZ/Envelope.lean), [Quantile](../Lean/KSZ/Quantile.lean), [Model](../Lean/KSZ/Model.lean)

**Own** `Lean/KSZ/Work/LAT02.lean`

<a id="lat-03"></a>
### LAT-03 · Transfer the signed exit estimate to whole-layer landings

§3.4, ksz.tex:597–651, (axis), (hit), (landing), first KSZ Lemma 9.2 · **Requires** [LAT-01](#lat-01), [LAT-02](#lat-02)

Match the signed bound log P(hit) ≤ Δ_s ε²/2+C n ε³ for (s+ε,−s) versus (s+ε,−s−2ε), then derive the translated quadrant exit and both tails of the whole-layer landing.

**Review** — At the right-hand apex b=floor(i−v_s h+u h^(2/3)), use Δ=S_s(i−b−v_s h). Cover empty events, rounding, bounded u h^(2/3), and exhibit constants uniform for s in a compact interval.

**Start** [StationaryGrid](../Lean/KSZ/StationaryGrid.lean), [Velocity](../Lean/KSZ/Velocity.lean), [Tilts](../Lean/KSZ/Tilts.lean), [Model](../Lean/KSZ/Model.lean)

**Own** `Lean/KSZ/Work/LAT03.lean`

<a id="lat-04"></a>
### LAT-04 · Bound all stationary characteristic moments

§3.4, ksz.tex:653–700, Lemma stationary, first KSZ §§9–10 · **Requires** [LAT-01](#lat-01), [LAT-03](#lat-03)

Prove the two-sided Lᵖ bound C p n^(1/3) on |i−v_s n|≤2 via mixed exponential estimates and boundary perturbations. Record bounds uniform on compact tilt intervals and for all p≥1.

**Review** — Separate the mixed-field comparison, exponential maximum for coupled boundary increments, and exit event. Check both tails without assuming that marks and exits are independent. Distinguish the all-order conclusion from the earlier variance bound.

**Start** [Tilts](../Lean/KSZ/Tilts.lean), [StationaryGrid](../Lean/KSZ/StationaryGrid.lean), [ExponentialMoments](../Lean/KSZ/ExponentialMoments.lean)

**Own** `Lean/KSZ/Work/LAT04.lean`

<a id="lat-05"></a>
### LAT-05 · Identify the compact-tilt shape and its Taylor bounds

§4.1, ksz.tex:704–722, §3.2, Lemma curvature · **Requires** —

Minimize the tilted plane over a compact interval, prove the minimizer is the clamped inverse velocity, and provide global tangent-remainder and interior strict-curvature bounds. Reuse the checked sign and derivative of v.

**Review** — Check φ″=−S²/D on the interior, continuity of φ′ across the two clamping points and the uniform quadratic remainder even when a Taylor interval crosses an endpoint.

**Start** [Curvature](../Lean/KSZ/Curvature.lean), [Velocity](../Lean/KSZ/Velocity.lean), [Scales](../Lean/KSZ/Scales.lean)

**Own** `Lean/KSZ/Work/LAT05.lean`

<a id="lat-06"></a>
### LAT-06 · Dominate single-source heights and control boundary directions

§4.1, ksz.tex:735–748, proof of Proposition point · **Requires** [LAT-01](#lat-01), [LAT-04](#lat-04), [LAT-05](#lat-05)

Couple the source-omitting feasible point score with stationary data for the upper characteristic moment. Build the crude lower estimate from one fixed edge path, obtaining ||(f−G)₊||ₚ ≤ C(n+p) in all directions.

**Review** — Identify the fresh uniforms and single-source convention on axes and at the apex. Establish the crude bound up to the boundary, uniformly in n,p, without using the interior estimate under construction.

**Start** [Model](../Lean/KSZ/Model.lean), [StationaryGrid](../Lean/KSZ/StationaryGrid.lean), [Minorant](../Lean/KSZ/Minorant.lean), [Forms](../Lean/KSZ/Forms.lean)

**Own** `Lean/KSZ/Work/LAT06.lean`

<a id="lat-07"></a>
### LAT-07 · Prove the late-cut restart inequality

§4.1, ksz.tex:747–782, (restart) · **Requires** [LAT-02](#lat-02), [LAT-03](#lat-03), [LAT-04](#lat-04), [LAT-05](#lat-05)

Use a fresh pinned stationary walk at the late cut with the same future innovations as the point field. Compare along a supporting path and use conditional Jensen to obtain rₚ(z) ≤ C p n^(1/3)+(E rₚ(W)^p)^(1/p).

**Review** — Pin at the rounded characteristic station. Bound the centered walk at its selected site by a maximum and a landing tail. Prove the upper field and landing independent of the lower field including all cut-layer uniforms.

**Start** [GridCut](../Lean/KSZ/GridCut.lean), [StationaryGrid](../Lean/KSZ/StationaryGrid.lean), [Slabs](../Lean/KSZ/Slabs.lean), [WalkMomentGrid](../Lean/KSZ/WalkMomentGrid.lean)

**Own** `Lean/KSZ/Work/LAT07.lean`

<a id="lat-08"></a>
### LAT-08 · Close the stopped recursion throughout the interior cone

§4.1, ksz.tex:783–803, (point) · **Requires** [LAT-03](#lat-03), [LAT-06](#lat-06), [LAT-07](#lat-07)

Iterate the scalar recursion using a finite Markov chain of marginal landing kernels, stopped upon leaving a larger cone or reaching bounded size. Combine the two signs into the uniform point estimate.

**Review** — Bound the probability of first exit at size n_j by C exp(−c n_j) via transition thresholds proportional to (n_j/n_k)^(1/6). Sum the disjoint pth-moment exit costs before taking the pth root.

**Start** [Model](../Lean/KSZ/Model.lean), [Velocity](../Lean/KSZ/Velocity.lean), [GridCut](../Lean/KSZ/GridCut.lean)

**Own** `Lean/KSZ/Work/LAT08.lean`

<a id="lat-09"></a>
### LAT-09 · Prove a one-point upper bound in every direction

§4.1, ksz.tex:805–815, (upper) · **Requires** [LAT-01](#lat-01), [LAT-05](#lat-05), [LAT-08](#lat-08)

Convert interior pth moments and curvature to the negative quadratic penalty. Outside the interior cone shift the tilt by a fixed small amount opposite to the sign of ρ−v_s and bound the stationary height by its two legs.

**Review** — Deliver P(F_s>−c(i−v_s n)²/n+u n^(1/3))≤C exp(−cu) with constants uniform on an inner tilt interval, including axes. Chernoff each leg separately.

**Start** [Velocity](../Lean/KSZ/Velocity.lean), [StationaryGrid](../Lean/KSZ/StationaryGrid.lean), [ExponentialMoments](../Lean/KSZ/ExponentialMoments.lean)

**Own** `Lean/KSZ/Work/LAT09.lean`

<a id="lat-10"></a>
### LAT-10 · Chain the lower side of the uniform box estimate

§4.2, ksz.tex:824–872, (box) · **Requires** [LAT-05](#lat-05), [LAT-08](#lat-08)

Construct the dyadic grid of reachable coarse and fine connector endpoints in a translated moving box. Use one-point lower tails, superadditivity, and a union bound to get a simultaneous lower bound for all eligible pairs.

**Review** — Count at most C 2^(4j) links at generation j, include rounding and the terminal fine generation, and verify that the weighted link costs sum to C a m^(1/3). Handle small m separately.

**Start** [GridCut](../Lean/KSZ/GridCut.lean), [Core](../Lean/KSZ/Core.lean), [Round](../Lean/KSZ/Round.lean), [Model](../Lean/KSZ/Model.lean)

**Own** `Lean/KSZ/Work/LAT10.lean`

<a id="lat-11"></a>
### LAT-11 · Bound both sides of one box and the upper side of separated boxes

§4.2, ksz.tex:872–886, (box), (two-box) · **Requires** [LAT-09](#lat-09), [LAT-10](#lat-10)

Add external vertices before and after the endpoint boxes. Compare the total score to the two connectors and use the single-pair estimate to get the upper single-box bound and the upper two-box bound C a m^(1/3)−c d²/m.

**Review** — Track displacement using the centers in the moving frame and feasibility for m/2≤duration≤2m. Cover remote centers, connector costs, and bounded m without assuming independence between boxes.

**Start** [GridCut](../Lean/KSZ/GridCut.lean), [Core](../Lean/KSZ/Core.lean), [Model](../Lean/KSZ/Model.lean)

**Own** `Lean/KSZ/Work/LAT11.lean`

<a id="lat-12"></a>
### LAT-12 · Scale and sum the global lattice envelope

§4.3, ksz.tex:893–935, (global) · **Requires** [LAT-11](#lat-11)

Partition dyadic layer durations and moving coordinates in a finite time window. Weight the exceptional probabilities to prove the simultaneous upper envelope on every feasible lattice pair, with arbitrary spatial endpoints.

**Review** — Keep the term −c(y−x)²/h and both positive logarithms, log₊(1/h) and log(2+|x|+|y|). Verify summability uniformly in the integer scale and handle the smallest positive layer gap.

**Start** [Model](../Lean/KSZ/Model.lean), [Scales](../Lean/KSZ/Scales.lean), [Round](../Lean/KSZ/Round.lean), [GridCut](../Lean/KSZ/GridCut.lean)

**Own** `Lean/KSZ/Work/LAT12.lean`

<a id="lat-13"></a>
### LAT-13 · Retilt compact cells and recover the unit parabola

§4.3, ksz.tex:935–969, (sharp) and fixed-cut refinement · **Requires** [LAT-05](#lat-05), [LAT-11](#lat-11)

Cover compact endpoint sets by cells in their local characteristic frames. Solve for v_σ at the central displacement and Taylor-expand the plane with the canonical space and height scales. Supply the sharp compact estimate and the two-fixed-cuts estimate.

**Review** — Prove the coefficient of (y−x)²/h is exactly one. Keep the compact remainder deterministic at fixed T,R,ε, uniform over endpoints, and the fixed-cut tail constants independent of interval locations and h. Track one-layer rounding.

**Start** [Scales](../Lean/KSZ/Scales.lean), [Velocity](../Lean/KSZ/Velocity.lean), [Curvature](../Lean/KSZ/Curvature.lean), [Round](../Lean/KSZ/Round.lean)

**Own** `Lean/KSZ/Work/LAT13.lean`

<a id="lat-80"></a>
### LAT-80 · Export the translated two-endpoint box estimates

§4.2–4.3, ksz.tex:824–969, Lemmas boxes and scaled, uses in §§6–7 · **Requires** [LAT-11](#lat-11), [LAT-12](#lat-12), [LAT-13](#lat-13)

Package the one-box fluctuation, separated-box upper tail, global envelope, sharp compact bound, and fixed-cuts h^(2/3)-interval estimate for the actual lattice environment. Expose moving-frame and translated-slab formulations for later localization and moving drift.

**Review** — Specialize at arbitrary translated cut and spatial interval centers and at a variable slab size with canonical rescaling. Document the probability quantifiers, allowable tilt range, feasibility, and dependence of constants versus the eventual lattice threshold.

**Start** [Model](../Lean/KSZ/Model.lean), [Scales](../Lean/KSZ/Scales.lean), [GridCut](../Lean/KSZ/GridCut.lean), [Round](../Lean/KSZ/Round.lean), [LocalDriftGeometry](../Lean/KSZ/LocalDriftGeometry.lean)

**Own** `Lean/KSZ/Work/LAT80.lean`

<a id="lat-14"></a>
### LAT-14 · Confine the recursive midpoint witnesses

§5, ksz.tex:980–1006, dyadic split and compact confinement · **Requires** [LAT-80](#lat-80)

Use the checked cut theorem to select finite maximizing witnesses recursively and group through any one selected station. Combine the global envelope with the lower bound on root scores to confine every selected station to a common deterministic compact.

**Review** — Show the total error is at most 2^J e_N with e_N=O(log(2+N)/N^(1/3)). The compact and limsup exceptional probability are independent of J when N tends to infinity at fixed depth.

**Start** [GridCut](../Lean/KSZ/GridCut.lean), [Round](../Lean/KSZ/Round.lean), [FiniteSources](../Lean/KSZ/FiniteSources.lean), [Model](../Lean/KSZ/Model.lean)

**Own** `Lean/KSZ/Work/LAT14.lean`

<a id="lat-15"></a>
### LAT-15 · Control end connectors under perturbation of both endpoints

§5, ksz.tex:1007–1039, parabolic deficit and modulus · **Requires** [LAT-14](#lat-14), [LAT-80](#lat-80)

Use the parabolic deficit at each rounded split to bound the deviation and the first and last segment displacements. Compare old and perturbed pairs through their common middle segment in both orders to obtain the lattice modulus.

**Review** — For perturbation at most 4^(−J), prove feasibility and comparable terminal durations. Bound displacement by C 2^(−2J/3)√(1+J)+o_J(1) and the score modulus by C(1+J)2^(−J/3)+o_J(1). Uniformity in the enlarged compact must survive rounding.

**Start** [GridCut](../Lean/KSZ/GridCut.lean), [Round](../Lean/KSZ/Round.lean), [Interpolate](../Lean/KSZ/Interpolate.lean), [VertexSharp](../Lean/KSZ/VertexSharp.lean)

**Own** `Lean/KSZ/Work/LAT15.lean`

<a id="lat-90"></a>
### LAT-90 · Prove the existing VertexSharp predicate

§4.3, ksz.tex:893–917, (sharp), Lean/KSZ/VertexSharp.lean:20–38 · **Requires** [LAT-80](#lat-80)

Instantiate the compact sharp estimate for every pair of lattice layers within one layer of the two prescribed times, using the canonical scales and the actual environment law. Prove VertexSharp r c e with the existing quantifier order.

**Review** — Use each endpoint’s own layer in vertexSpace and the actual positive vertex duration (l−k)/(n+1). Match the feasible index conditions, absorb the fixed-duration and remainder terms, and feed the result to the already checked VertexSharp.interpolate.

**Start** [VertexSharp](../Lean/KSZ/VertexSharp.lean), [Model](../Lean/KSZ/Model.lean), [Scales](../Lean/KSZ/Scales.lean)

**Own** `Lean/KSZ/Work/LAT90.lean`

<a id="lat-91"></a>
### LAT-91 · Prove Midpoints for the interpolated lattice laws

§5, ksz.tex:980–1043, Lean/KSZ/Conclusion.lean:34–43 · **Requires** [LAT-15](#lat-15), [LAT-80](#lat-80)

Transfer compact boundedness and the two-sided grid modulus through the spacetime interpolation, including enlarged endpoint windows. Prove the exact Midpoints predicate for the point-field laws as an input to the checked tightness argument.

**Review** — Produce M,C,q with q=2^(−1/3), and deterministic e(j,n)→0 for each fixed j. At tolerance ε obtain eventually j, eventually n, failure probability ≤ε simultaneously for boundedOn and oscillationOn at distance 4^(−j). Cover interpolation vertices at slightly larger separation.

**Start** [Conclusion](../Lean/KSZ/Conclusion.lean), [Interpolate](../Lean/KSZ/Interpolate.lean), [Tightness](../Lean/KSZ/Tightness.lean), [Model](../Lean/KSZ/Model.lean)

**Own** `Lean/KSZ/Work/LAT91.lean`


<a id="reference"></a>
## Reference landscape

[Edit the package specifications](../plan/reference.json)

<a id="ref-01"></a>
### REF-01 · Realize the DOV law on the KSZ kernel space

§6.1, Lemma on the reference landscape, (T1). DOV Definition 10.1, Lemma 10.2 and Theorem 10.9 · **Requires** [IN-02](#in-02)

Map the continuous DOV field to Law on Domain with the paper's order of coordinates. Transport translation invariance, independent restrictions on slabs with disjoint interiors, and simultaneous max-plus composition. Specialize at rational cuts and apply ReferenceComposition.semigroup.

**Review** — Produce TranslationInvariant DL, SlabIndependent DL and ReferenceComposition DL for one named law. Check independence for the restricted random kernels, including adjacent slabs, and retain the original all-real statement of (T1).

**Start** [ExternalLandscape](../Lean/KSZ/ExternalLandscape.lean), [ReferenceCuts](../Lean/KSZ/ReferenceCuts.lean), [Characterization](../Lean/KSZ/Characterization.lean)

**Own** `Lean/KSZ/Work/REF01.lean`

<a id="ref-02"></a>
### REF-02 · Control parabolic excess on translated spatial boxes

§6.1, (T2) and the spatial growth bound. DOV Lemma 10.2 and Corollary 10.7 · **Requires** [IN-02](#in-02), [REF-01](#ref-01)

Obtain the normalized duration-one estimate, move the two box centers separately by skew stationarity after restoring the parabola, then apply 1:2:3 scaling. Derive UniformReferenceBoxes on each bounded time horizon by covering the enlarged boxes at small durations and summing the exponential tail.

**Review** — Show the normalized estimate for every real h>0 and every pair of unit intervals with uniform constants. Obtain UniformReferenceBoxes DL and its boxes, linear and far consequences. Account for the number of small-duration boxes uniformly as h tends to zero.

**Start** [ReferenceTail](../Lean/KSZ/ReferenceTail.lean), [ReferenceFar](../Lean/KSZ/ReferenceFar.lean), [ExternalLandscape](../Lean/KSZ/ExternalLandscape.lean)

**Own** `Lean/KSZ/Work/REF02.lean`

<a id="ref-03"></a>
### REF-03 · Complete the PC verification for the symmetric exponential model

§6.1, first paragraph of the reference proof · **Requires** —

Reuse the existing exponential boundary, sample, minimum_law and mark_mono. Establish the support of the gap and assemble the PC fields for the explicit rule, including the two edge infima, edge exponential moment, monotonicity, Lipschitz bound and transformed convexity.

**Review** — Export the PC witness for the existing symmetric boundary and rule. Track the quantifiers for every supported gap and mark versus almost every mark. Use the existing symmetry and moment calculations.

**Start** [ExponentialRule](../Lean/KSZ/ExponentialRule.lean), [ExponentialSample](../Lean/KSZ/ExponentialSample.lean), [ExponentialMoments](../Lean/KSZ/ExponentialMoments.lean), [Scales](../Lean/KSZ/Scales.lean)

**Own** `Lean/KSZ/Work/REF03.lean`

<a id="ref-09"></a>
### REF-09 · Construct an iid environment and evaluate the exponential scales

§6.1, the staggered-layer calculation and even-layer alignment · **Requires** [REF-03](#ref-03)

Supply an Environment from iid uniform marks and use bulk_independent and bulk_law for the rate-one weights. Use the existing mean, variance and third moment at rate 1/2 to evaluate pcScales for REF-03.

**Review** — Exhibit the environment, prove (v,S,D,α,β)=(1/2,8,16,2,1) and verify the factor 2 per time layer in the centered score. Keep the environment general wherever the scale calculation does not use it.

**Start** [Model](../Lean/KSZ/Model.lean), [ExponentialRule](../Lean/KSZ/ExponentialRule.lean), [ExponentialMoments](../Lean/KSZ/ExponentialMoments.lean), [SymmetricScale](../Lean/KSZ/SymmetricScale.lean), [Scales](../Lean/KSZ/Scales.lean)

**Own** `Lean/KSZ/Work/REF09.lean`

<a id="ref-04"></a>
### REF-04 · Match DV coordinates, mesh and endpoint weights

§6.1, rotated exponential coordinates and endpoint conventions. DV Corollary 16.1 · **Requires** [REF-09](#ref-09), [IN-03](#in-03)

Relate KSZ vertices and admissible pairs to (i−j,i+j)=(2N^(2/3)x,Nt), including parity and the height divisor 2N^(1/3). Bound the error from adding or omitting the endpoint uniformly over compact interior windows by a maximum of rate-one weights.

**Review** — Prove the two coordinate maps converge uniformly on compact windows and that the maximum endpoint error divided by N^(1/3) converges to zero in probability by a polynomial-cardinality union bound.

**Start** [SymmetricScale](../Lean/KSZ/SymmetricScale.lean), [ExponentialSample](../Lean/KSZ/ExponentialSample.lean), [ExternalLandscape](../Lean/KSZ/ExternalLandscape.lean)

**Own** `Lean/KSZ/Work/REF04.lean`

<a id="ref-05"></a>
### REF-05 · Identify the full exponential kernel law from the graph limit

§6.1, continuous subsequential limits on s<t. DV Corollary 16.1 · **Requires** [IN-03](#in-03), [REF-01](#ref-01), [REF-04](#ref-04)

Deduce convergence of the interpolated exponential fields from DV graph convergence. For moving interior pairs, control every interpolation vertex using the single-valued limit graph. Transfer the resulting compact-open convergence to laws by applying the DV upper bound to closed sets of graphs.

**Review** — Conclude convergence of the entire sequence in the compact-open topology and exhibit SymmetricModelLimit DL using REF-03. Check any graph boundary convention only on s<t. The proof must be upstream of KSZ identification.

**Start** [SymmetricLimit](../Lean/KSZ/SymmetricLimit.lean), [ExternalLandscape](../Lean/KSZ/ExternalLandscape.lean), [Limit](../Lean/KSZ/Limit.lean)

**Own** `Lean/KSZ/Work/REF05.lean`

<a id="ref-06"></a>
### REF-06 · Prove stationary Brownian evolution with drift and its height mean

§§5–6.1, (T3), including the scaled mean formula · **Requires** [REF-02](#ref-02), [REF-03](#ref-03), [REF-05](#ref-05), [CMP-04](#cmp-04)

Obtain the unit-time pinned law from symmetric balance for the exponential limit. Establish a finite first moment, compare the two-unit mean from independent composition with its value from reference scaling, and use scaling and skew symmetry to recover all durations and drifts. Reuse the drift convention from CMP-04.

**Review** — For every real m and h>0 show the entire repinned output has law B_m and E[P_h B_m(0)]=h m²/4. Supply a centering or stationarity argument for the zero-drift mean, and justify extension from rational to real h wherever used.

**Start** [SymmetricLimit](../Lean/KSZ/SymmetricLimit.lean), [ReferenceForward](../Lean/KSZ/ReferenceForward.lean), [ReferenceTail](../Lean/KSZ/ReferenceTail.lean), [SectionLaw](../Lean/KSZ/SectionLaw.lean)

**Own** `Lean/KSZ/Work/REF06.lean`

<a id="ref-07"></a>
### REF-07 · Identify reversal and the zero-drift spatial transpose

§6.1, reference proof after the endpoint comparison · **Requires** [REF-04](#ref-04), [REF-05](#ref-05), [REF-06](#ref-06)

Transport a 180-degree rotation of the exponential array, with its endpoints exchanged, through the field limit. Identify the section of the rotated kernel and reflect both spatial profiles to transfer zero-drift Brownian invariance to the transpose.

**Review** — Give the field identity under (s,x;t,y)↦(−t,−y;−s,−x) and a transpose invariance theorem for zero-drift increments. State the spatial transpose and time reversal as separate maps.

**Start** [ReferenceFlip](../Lean/KSZ/ReferenceFlip.lean), [ReferenceForward](../Lean/KSZ/ReferenceForward.lean), [SymmetricLimit](../Lean/KSZ/SymmetricLimit.lean)

**Own** `Lean/KSZ/Work/REF07.lean`

<a id="ref-08"></a>
### REF-08 · Construct reference copies for finitely many centers

§6.1, (T4) via the localized exponential model · **Requires** [REF-01](#ref-01), [REF-03](#ref-03), [REF-04](#ref-04), [REF-05](#ref-05), [CMP-01](#cmp-01), [CMP-80](#cmp-80)

Use a maximizing path in exponential last passage. Extend both ends of the time interval to rule out exits using compact-window bounds from DOV and the exponential field limit. Apply strip resampling and weak transfer at unit time, then use reference scaling to transport the entire coupling to all positive real durations.

**Review** — Verify the marginal copy law on the closed interval [−R/2,R/2], the uniform per-center error Ce^(−cR), and mutual independence of grouped copies for pairwise disjoint G+[−R,R].

**Start** [Work.REF04](../Lean/KSZ/Work/REF04.lean), [Work.REF05](../Lean/KSZ/Work/REF05.lean), [Work.CMP01](../Lean/KSZ/Work/CMP01.lean), [Work.CMP80](../Lean/KSZ/Work/CMP80.lean)

**Own** `Lean/KSZ/Work/REF08.lean`

<a id="ref-10"></a>
### REF-10 · Build the DZ upper semicontinuous state-space interface

Conclusion of §6, application of DZ Theorem 1.3 and (6) · **Requires** [IN-04](#in-04), [REF-02](#ref-02)

Represent a finite rational seed as a hypograph and its positive-duration response as a continuous spatial function. Prove measurability and subquadratic upper growth for the reference. For a law satisfying SameWedges, transfer the required output properties by the wedge laws and take the countable simultaneous event.

**Review** — Cover times s=t using the seed itself and s<t using continuous outputs. Show the growth and measurability steps apply under the exact hypotheses of Characterization DL, with no additional bound assumed on the candidate.

**Start** [Characterization](../Lean/KSZ/Characterization.lean), [Wedges](../Lean/KSZ/Wedges.lean), [Limit](../Lean/KSZ/Limit.lean), [ReferenceFar](../Lean/KSZ/ReferenceFar.lean)

**Own** `Lean/KSZ/Work/REF10.lean`

<a id="ref-11"></a>
### REF-11 · Match DZ transition hypotheses and recover the continuous field law

Conclusion of §6, rational times, finite wedges and single-source recovery. DZ Theorem 1.3 and (6) · **Requires** [IN-04](#in-04), [REF-10](#ref-10)

Translate SameWedges to one-time KPZ fixed point transition marginals using the variational formula and rational profile evaluations. Match independent interval actions, order for all allowed time comparisons and vertical shifts. Send a one-point seed through the common landscape realization to recover field coordinates.

**Review** — Derive joint equality on a countable dense set of interior pairs from the single common realization, then equality of kernel laws by continuity. Do not infer joint increment laws merely from the one-time marginals.

**Start** [Characterization](../Lean/KSZ/Characterization.lean), [Wedges](../Lean/KSZ/Wedges.lean), [Limit](../Lean/KSZ/Limit.lean)

**Own** `Lean/KSZ/Work/REF11.lean`

<a id="ref-80"></a>
### REF-80 · Assemble the reference evolution satisfying (T1)–(T4)

§6.1, first assertion of the reference lemma and hypotheses of Theorem 1.3 · **Requires** [REF-01](#ref-01), [REF-02](#ref-02), [REF-06](#ref-06), [REF-08](#ref-08)

Package the four properties for the same DOV reference law. Include field invariance, independent slabs and composition, normalized parabolic box estimates, the stationary input for all drifts and its mean, and the coupled localized copies.

**Review** — Check all four statements against the displayed manuscript quantifiers, including all h>0, all real drifts, the explicit hm²/4 mean and joint group independence for every finite center set.

**Start** [ExternalLandscape](../Lean/KSZ/ExternalLandscape.lean), [ReferenceCuts](../Lean/KSZ/ReferenceCuts.lean), [ReferenceFar](../Lean/KSZ/ReferenceFar.lean), [Conclusion](../Lean/KSZ/Conclusion.lean)

**Own** `Lean/KSZ/Work/REF80.lean`

<a id="ref-90"></a>
### REF-90 · Deduce reference balance using the checked symmetric limit

§6.1, staggered layers, joint stationary convergence and the adjoint identity · **Requires** [REF-02](#ref-02), [REF-05](#ref-05)

Use the square tail from REF-02 and the exponential limit from REF-05 with SymmetricModelLimit.adjoint and ReferenceAdjoint.balance. Record the pinned pair transformation (B,Y)↦(Y(0)−Y,Y(0)−B) for the reference law and the integrated identity for the actual test class.

**Review** — Check that the positive rational durations used by the comparison are covered. Cite the checked staggered-layer and pin-integration proofs. If a consumer needs real durations, justify that extension separately. Use only reference symmetry.

**Start** [SymmetricLimit](../Lean/KSZ/SymmetricLimit.lean), [ReferencePin](../Lean/KSZ/ReferencePin.lean), [ReferenceIntegrate](../Lean/KSZ/ReferenceIntegrate.lean), [ReferenceFlip](../Lean/KSZ/ReferenceFlip.lean)

**Own** `Lean/KSZ/Work/REF90.lean`

<a id="ref-91"></a>
### REF-91 · Export the DZ characterization for continuous KSZ kernels

Conclusion of §6 and the characterization field in LandscapeInputs. DZ Theorem 1.3 and (6) · **Requires** [REF-11](#ref-11)

Assemble the DZ specialization as Characterization DL for the reference law and apply identifyLaw with response_shift and the existing order reduction.

**Review** — Type-check exactly Characterization DL for arbitrary μ with SlabIndependent, PreservesOrder, the stated rational vertical shifts and SameWedges. The result must not assume a coupling, candidate reversibility or additional tail hypothesis.

**Start** [Characterization](../Lean/KSZ/Characterization.lean), [ExternalLandscape](../Lean/KSZ/ExternalLandscape.lean), [Conclusion](../Lean/KSZ/Conclusion.lean)

**Own** `Lean/KSZ/Work/REF91.lean`


<a id="comparison"></a>
## Copies, drift and one-sided comparison

[Edit the package specifications](../plan/comparison.json)

<a id="cmp-01"></a>
### CMP-01 · Resample a finite family of spatial strips

§5.1, proof of Proposition on localized sections · **Requires** —

On a finite lattice slab, keep the original marks inside each translated strip and take separate independent marks outside it. Construct the joint kernel/section law, its individual marginals and independence of separated groups.

**Review** — Check arbitrary finite centers, overlapping strips within a group, multiple disjoint groups, boundary rounding and the neighboring interpolation vertices.

**Start** [Model](../Lean/KSZ/Model.lean), [Slabs](../Lean/KSZ/Slabs.lean), [StationaryGrid](../Lean/KSZ/StationaryGrid.lean)

**Own** `Lean/KSZ/Work/CMP01.lean`

<a id="cmp-02"></a>
### CMP-02 · Bound the loss at an exterior split

§5.1, exterior split and parabolic deficit · **Requires** [LAT-80](#lat-80)

On the slab's own spatial and height scales, show an exterior split loses cR² relative to the uncut score, simultaneously over starts in the half-strip and adjacent terminal vertices outside probability Ce⁻ᶜᴿ.

**Review** — Handle near-end times and distant stations with the global box bound, the remaining compact with sharp coefficient one, and keep R fixed before sending slab length to infinity.

**Start** [Deletion](../Lean/KSZ/Deletion.lean), [VertexSharp](../Lean/KSZ/VertexSharp.lean), [Round](../Lean/KSZ/Round.lean)

**Own** `Lean/KSZ/Work/CMP02.lean`

<a id="cmp-80"></a>
### CMP-80 · Pass joint section copies to a weak limit

§5.1, final paragraph and condition (T4) · **Requires** —

Prove a model-independent finite-product transfer lemma. From copied sections with the correct marginals, separated-group independence and a per-center sup-distance error tending to zero off mass ε, construct copies of the limiting sections with exact agreement off mass ε.

**Review** — Check joint tightness of a finite product, independence passing in law, and Portmanteau on {distance > η} followed by η ↓ 0. No independence between a copy and the original kernel and no single coupling over all finite sets.

**Start** [JointLaw](../Lean/KSZ/JointLaw.lean), [Moving](../Lean/KSZ/Moving.lean), [StripIndep](../Lean/KSZ/StripIndep.lean)

**Own** `Lean/KSZ/Work/CMP80.lean`

<a id="cmp-03"></a>
### CMP-03 · Construct candidate limit copies

§5.1, deletion estimate and Proposition on localized sections · **Requires** [CMP-01](#cmp-01), [CMP-02](#cmp-02), [CMP-80](#cmp-80)

Apply the existing deletion inequality to the original and resampled slab, compare each with their common deleted field, and invoke the generic transfer to give (T4) for every candidate subsequential law.

**Review** — Bound the number of diamond vertices by CH² and the normalized logarithmic loss by o(1). Record constants per center independent of the family size and account for ⌊Nh⌋/N without imposing scaling invariance.

**Start** [Deletion](../Lean/KSZ/Deletion.lean), [Interpolate](../Lean/KSZ/Interpolate.lean), [Moving](../Lean/KSZ/Moving.lean)

**Own** `Lean/KSZ/Work/CMP03.lean`

<a id="cmp-04"></a>
### CMP-04 · Prove the moving-tilt walk invariance principle

§5.2, tilted triangular array · **Requires** —

Extend the stationary-walk limit to the triangular array s_N=θN⁻¹ᐟ³, with variance rate two and slope 2αθ. Prove a two-sided maximal inequality with a linear envelope and tight random intercept.

**Review** — Use uniform exponential moments near the base tilt, retain the two independent halves and rounding, and recover the existing zero-drift limit at θ=0.

**Start** [Tilts](../Lean/KSZ/Tilts.lean), [WalkDonsker](../Lean/KSZ/WalkDonsker.lean), [WalkMoment](../Lean/KSZ/WalkMoment.lean), [WalkCLTScale](../Lean/KSZ/WalkCLTScale.lean)

**Own** `Lean/KSZ/Work/CMP04.lean`

<a id="cmp-05"></a>
### CMP-05 · Identify the full variational output at a moving drift

§5.2, variational limit and centered output · **Requires** [CMP-04](#cmp-04), [LAT-80](#lat-80)

Jointly with the independent tilted input and candidate kernel, recover the unpinned variational output on compact target intervals. Identify its pinned increments from the exact stationary output law.

**Review** — Trap the maximizing stations using the linear envelope and parabolic box upper bounds with a fixed competitor, control the cut error, and retain the additive height at the rounded origin.

**Start** [WalkForward](../Lean/KSZ/WalkForward.lean), [WalkPinValue](../Lean/KSZ/WalkPinValue.lean), [GridCut](../Lean/KSZ/GridCut.lean), [JointLaw](../Lean/KSZ/JointLaw.lean)

**Own** `Lean/KSZ/Work/CMP05.lean`

<a id="cmp-06"></a>
### CMP-06 · Identify the candidate's additive mean

§5.2, final paragraph and (T3) · **Requires** [CMP-05](#cmp-05), [LAT-04](#lat-04)

Prove uniform integrability of the scaled tilted height from the stationary second moment at the moving characteristic and the product-law increments to the measured station. Evaluate its mean by Taylor expansion and obtain h m²/4.

**Review** — Treat every fixed real m and needed rational h>0, verify the O(N²ᐟ³) displacement and rounding, and record uniform normalized constants when rescaling h. No independence of the height and the correction sum is needed.

**Start** [WalkPin](../Lean/KSZ/WalkPin.lean), [WalkPinCompact](../Lean/KSZ/WalkPinCompact.lean), [Velocity](../Lean/KSZ/Velocity.lean), [Stationary](../Lean/KSZ/Stationary.lean)

**Own** `Lean/KSZ/Work/CMP06.lean`

<a id="cmp-07"></a>
### CMP-07 · Bound normalized short-time changes and remote maximizers

§6.2, change and far estimates · **Requires** [LAT-80](#lat-80), [REF-80](#ref-80)

Derive unit-interval exponential tails for sup|A(B+g)−(B+g)| and Gaussian-in-distance tails for the existence of a distant maximizing start, for either normalized evolution and deterministic g with bounded Lipschitz constant.

**Review** — Sum over all input boxes using Brownian maxima and the translated two-endpoint bounds. Include the spatially transposed kernel through its box law, the diagonal lower competitor, and uniformity in interval duration.

**Start** [BrownianFarSup](../Lean/KSZ/BrownianFarSup.lean), [ReferenceFar](../Lean/KSZ/ReferenceFar.lean), [ReferenceTail](../Lean/KSZ/ReferenceTail.lean), [Trial](../Lean/KSZ/Trial.lean)

**Own** `Lean/KSZ/Work/CMP07.lean`

<a id="cmp-08"></a>
### CMP-08 · Construct clipped observations and their one-site laws

§6.2, localized change estimate, §6.3, observations · **Requires** [CMP-03](#cmp-03), [CMP-07](#cmp-07), [REF-80](#ref-80)

For a finite set and radius R, realize the T4 copies independently of the Brownian input, take the local supremum and clip the change. Construct the common single-site slope law and Window.LocalCopies at the first radius.

**Review** — Check measurable endpoint evaluation, true/clipped agreement ≤Ce⁻ᶜᴿ, a uniform exponential moment after clipping, and unchanged one-site marginals under extra centers. Distinguish the copy's half-window from its independence buffer.

**Start** [LocalTransform](../Lean/KSZ/LocalTransform.lean), [StripIndep](../Lean/KSZ/StripIndep.lean), [SwitchLaw](../Lean/KSZ/SwitchLaw.lean), [Doubling](../Lean/KSZ/Doubling.lean)

**Own** `Lean/KSZ/Work/CMP08.lean`

<a id="cmp-09"></a>
### CMP-09 · Couple consecutive radii over the same kernel

§6.2, proof of the two-slopes lemma · **Requires** [CMP-08](#cmp-08)

Glue the radius-R and radius-2R section couplings conditionally on the original kernel. Attach an independent Brownian input. Build ResponseWindow and NestedRadii witnesses for the dyadic sequence of one-site laws.

**Review** — Show the added Brownian increments have the required product Gaussian law independent of the smaller observation. Decrease the common slope radius so the agreement loss fits slopeError at every radius.

**Start** [NestedRadii](../Lean/KSZ/NestedRadii.lean), [Doubling](../Lean/KSZ/Doubling.lean), [RadiusScale](../Lean/KSZ/RadiusScale.lean), [Disintegrate](../Lean/KSZ/Disintegrate.lean)

**Own** `Lean/KSZ/Work/CMP09.lean`

<a id="cmp-10"></a>
### CMP-10 · Realize the diagonal mean experiment

§6.2, same-slope Brownian change of law · **Requires** [CMP-06](#cmp-06), [CMP-08](#cmp-08), [REF-80](#ref-80)

Use constant-drift Brownian paths to realize MeanExperiment for each dyadic radius and both evolutions. Match the local mark's tilted law, actual mean and the true and clipped fourth moments.

**Review** — In normalized units establish p²/4 for the true change, derive the two-sided density from variance two and verify the same slope radius and moment constant used by RadiusData.

**Start** [CycleReading](../Lean/KSZ/CycleReading.lean), [TiltedReading](../Lean/KSZ/TiltedReading.lean), [NormalTilt](../Lean/KSZ/NormalTilt.lean)

**Own** `Lean/KSZ/Work/CMP10.lean`

<a id="cmp-11"></a>
### CMP-11 · Realize the two-site drift cycle

§6.2, cycle identity for two slopes · **Requires** [CMP-06](#cmp-06), [CMP-08](#cmp-08), [REF-80](#ref-80)

At separated centers build the piecewise-linear drift input via its normalized Brownian likelihood and use stationary increments to supply PairTilt and the independent localized factors required by PairExperiment.

**Review** — Verify signs of the neighboring slopes and telescoping input statistic, fourth moment of the product of true factors, and per-site agreement under the actual tilted law.

**Start** [FullCycle](../Lean/KSZ/FullCycle.lean), [CycleReading](../Lean/KSZ/CycleReading.lean), [TiltedReading](../Lean/KSZ/TiltedReading.lean)

**Own** `Lean/KSZ/Work/CMP11.lean`

<a id="cmp-12"></a>
### CMP-12 · Realize the three-site drift cycle

§6.2, cycle identity for three slopes · **Requires** [CMP-06](#cmp-06), [CMP-08](#cmp-08), [REF-80](#ref-80)

Realize TripleExperiment for arbitrary three sufficiently small real slopes from a finite Brownian drift change, stationarity and separated copies at the three centers.

**Review** — Prove independence of the first copy from the pair and of the latter two. Bound the true triple product by moments without asserting independence of the true heights. Cover coincident slopes.

**Start** [FullCycle](../Lean/KSZ/FullCycle.lean), [CycleReading](../Lean/KSZ/CycleReading.lean), [NormalTilt](../Lean/KSZ/NormalTilt.lean), [CopySubset](../Lean/KSZ/CopySubset.lean)

**Own** `Lean/KSZ/Work/CMP12.lean`

<a id="cmp-13"></a>
### CMP-13 · Assemble the finite data for both short evolutions

§§6.2–6.4, passage from finite radii to observations · **Requires** [CMP-08](#cmp-08), [CMP-09](#cmp-09), [CMP-10](#cmp-10), [CMP-11](#cmp-11), [CMP-12](#cmp-12)

Build Window.FiniteData for the candidate and reference with common positive analytic radius and uniform K for all sufficiently small comparison durations. Identify their radius-zero observations with the literal window coordinates.

**Review** — Use one common sequence A per evolution across all center sets. Feed witnesses to the existing site-law, Fourier and switching implications without postulating an adaptive observation law.

**Start** [FiniteData](../Lean/KSZ/FiniteData.lean), [RadiusData](../Lean/KSZ/RadiusData.lean), [Multipliers](../Lean/KSZ/Multipliers.lean), [StaticSwitch](../Lean/KSZ/StaticSwitch.lean)

**Own** `Lean/KSZ/Work/CMP13.lean`

<a id="cmp-14"></a>
### CMP-14 · Control barrier heights, exterior tests and pin moments

§6.5, testing the initial and final profiles, regularity lemma · **Requires** [CMP-07](#cmp-07)

Transport the short-time change estimates to dominated drifted initial profiles over every cut duration up to t. Bound the four exterior tests, zero-height tests, shift and pin events, and the second moment of the window envelope for both trials.

**Review** — Treat zero cut duration by BarrierOrbit.initial, handle both transposes in their actual orientation, sum the exterior ray estimates and include the deterministic 1/δ cutoff in the m⁸⁰ budget.

**Start** [BarrierOrbit](../Lean/KSZ/BarrierOrbit.lean), [BrownianFar](../Lean/KSZ/BrownianFar.lean), [WindowRegularity](../Lean/KSZ/WindowRegularity.lean), [PaperWindow](../Lean/KSZ/PaperWindow.lean)

**Own** `Lean/KSZ/Work/CMP14.lean`

<a id="cmp-15"></a>
### CMP-15 · Localize the lower reference barrier and transfer its drift

§6.5, lower-barrier transfer estimate · **Requires** [CMP-07](#cmp-07), [REF-90](#ref-90), [REF-07](#ref-07)

For a dominated lower test, compare the true reference-transpose output and locally modified output on [x−1,x+1]. Apply LocalWeight.transfer with a=log(1/δ)²ᐟ³ to get Transfer uniformly in centers and cut times, and hence Window.LowerControl.

**Review** — Use the verified Gaussian density and sixth norm C exp(5a/2), the existing reference far estimate, and ReferenceBalance.transpose with the reference flip and translation laws. Treat u=0 separately and get error small enough for all later mesh unions.

**Start** [ReferenceFar](../Lean/KSZ/ReferenceFar.lean), [ReferenceFlip](../Lean/KSZ/ReferenceFlip.lean), [BrownianFarSup](../Lean/KSZ/BrownianFarSup.lean), [LocalWeight](../Lean/KSZ/LocalWeight.lean), [LocalDrift](../Lean/KSZ/LocalDrift.lean), [WindowRate](../Lean/KSZ/WindowRate.lean)

**Own** `Lean/KSZ/Work/CMP15.lean`

<a id="cmp-16"></a>
### CMP-16 · Bound the local oscillations and motion tests

§6.5, final paragraph of the regularity lemma · **Requires** [CMP-06](#cmp-06), [CMP-07](#cmp-07), [CMP-15](#cmp-15), [REF-80](#ref-80)

Derive the six local PathTest bounds at the coarse and fine meshes. Use forward Brownian increments for the trial outputs, absolute-change bounds for motion and the localized transfer for the lower barrier.

**Review** — Check the union bound at fine width δ¹⁰ and threshold δ³, and the coarse exponent proportional to log²(1/δ). Take the stronger negligible transfer error needed here before weakening it to m⁻²⁴ for LowerControl.

**Start** [BrownianFarSup](../Lean/KSZ/BrownianFarSup.lean), [WindowRegularity](../Lean/KSZ/WindowRegularity.lean), [PaperWindow](../Lean/KSZ/PaperWindow.lean), [Transfer](../Lean/KSZ/Transfer.lean)

**Own** `Lean/KSZ/Work/CMP16.lean`

<a id="cmp-17"></a>
### CMP-17 · Assemble uniform path regularity at every cut

§6.5, regularity lemma on the literal subdivision · **Requires** [CMP-14](#cmp-14), [CMP-16](#cmp-16)

Construct Window.Regularity for both trials at every j<m³⁶, for all windows satisfying the existing AtCut and Paper predicates and every allowed smoothing law.

**Review** — Check each of the sixteen constructors against its individual failure bound m⁻¹⁸⁰, plus integrability and second moment ≤m⁸⁰. Thresholds may depend on fixed test data. No oscillation estimate for the upper barrier.

**Start** [WindowRegularity](../Lean/KSZ/WindowRegularity.lean), [PaperEstimates](../Lean/KSZ/PaperEstimates.lean), [PaperScale](../Lean/KSZ/PaperScale.lean), [BarrierOrbit](../Lean/KSZ/BarrierOrbit.lean)

**Own** `Lean/KSZ/Work/CMP17.lean`

<a id="cmp-90"></a>
### CMP-90 · Discharge BarrierInputs for each candidate limit

§§6.2–6.5, inputs to the one-sided comparison · **Requires** [CMP-13](#cmp-13), [CMP-15](#cmp-15), [CMP-17](#cmp-17)

For every subsequential candidate law, every variance-two Brownian profile law and admissible test, prove Test.ProbabilityEstimates and hence BarrierInputs μ DL from the three constructed witness families.

**Review** — Check common r,K, eventual-in-m bounds uniform over every j, arbitrary compactly supported bounded-density smoothing and the quantifiers over both trial versions. The existing comparison and identification implications consume this package.

**Start** [Conclusion](../Lean/KSZ/Conclusion.lean), [PaperEstimates](../Lean/KSZ/PaperEstimates.lean), [Experiments](../Lean/KSZ/Experiments.lean), [FiniteData](../Lean/KSZ/FiniteData.lean)

**Own** `Lean/KSZ/Work/CMP90.lean`


<a id="assembly"></a>
## Finite sources, assembly and review

[Edit the package specifications](../plan/assembly.json)

<a id="fin-01"></a>
### FIN-01 · Put a finite family of inputs on the common grid

§1.2, thm:main, finite-source paragraph · **Requires** —

Specify finite nonempty site sets on a common layer per profile, converging deterministic data and the centered finite-source field. Verify measurability on each compact domain after its start time.

**Review** — Respect negative infinity outside the support, possible coincident limiting sites, eventually feasible pairs and different start layers across profiles. Keep one environment.

**Start** [Model](../Lean/KSZ/Model.lean), [FiniteSources](../Lean/KSZ/FiniteSources.lean), [Scales](../Lean/KSZ/Scales.lean)

**Own** `Lean/KSZ/Work/FIN01.lean`

<a id="fin-02"></a>
### FIN-02 · Prove continuity of a moving finite maximum

§1.2, thm:main and §5, end of convergence argument · **Requires** —

For locally uniformly converging kernels and converging finite source data, bound the error of the shifted maximum on compact target sets strictly after the start. Give a continuous mapping statement retaining the original kernel coordinate.

**Review** — Use a common compact enlargement for the moving coordinates and any finite family. No independence or unique maximizer is available.

**Start** [Continuum](../Lean/KSZ/Continuum.lean), [Wedges](../Lean/KSZ/Wedges.lean), [Model](../Lean/KSZ/Model.lean)

**Own** `Lean/KSZ/Work/FIN02.lean`

<a id="fin-03"></a>
### FIN-03 · Pass the deterministic finite-source error through interpolation

§1.2 and §3.1, finite-source estimates · **Requires** [FIN-01](#fin-01)

Use height_error_ae and the fixed-cardinality logarithmic error, scaled vertically. Compare interpolated outputs to maxima of shifted kernels on compact sets via a modulus of continuity.

**Review** — Control all neighboring vertices together. Interpolation and max need not commute. Exclude infeasible placeholders from variational expressions.

**Start** [FiniteSources](../Lean/KSZ/FiniteSources.lean), [Interpolate](../Lean/KSZ/Interpolate.lean), [Model](../Lean/KSZ/Model.lean)

**Own** `Lean/KSZ/Work/FIN03.lean`

<a id="fin-04"></a>
### FIN-04 · Obtain joint weak convergence of profiles and kernel

§1.2, thm:main, final paragraph · **Requires** [FIN-02](#fin-02), [FIN-03](#fin-03)

Given compact-open kernel convergence, combine the finite-maximum mapping and negligible interpolation error into the joint conclusion for every fixed finite family.

**Review** — Use the same limiting landscape sample throughout. Test the one-site case and two profiles with different starting times. No appeal to a separate KPZ fixed point result.

**Start** [FiniteSources](../Lean/KSZ/FiniteSources.lean), [JointLaw](../Lean/KSZ/JointLaw.lean), [Conclusion](../Lean/KSZ/Conclusion.lean)

**Own** `Lean/KSZ/Work/FIN04.lean`

<a id="end-01"></a>
### END-01 · Match the reference parameters in the convergence theorem

§6.1 and §6.8, Lemma 6.1 and identification · **Requires** [REF-80](#ref-80), [REF-90](#ref-90), [REF-91](#ref-91)

Produce the arguments of kszConvergence from the same reference law via the existing reductions, using the DOV, DV and DZ adapters.

**Review** — Trace LandscapeInputs field by field. No assumed pair equality, transpose invariance of the candidate or new uniqueness principle.

**Start** [ExternalLandscape](../Lean/KSZ/ExternalLandscape.lean), [Conclusion](../Lean/KSZ/Conclusion.lean), [SymmetricLimit](../Lean/KSZ/SymmetricLimit.lean)

**Own** `Lean/KSZ/Work/END01.lean`

<a id="end-02"></a>
### END-02 · Close joint kernel convergence at the base law

§1.2 thm:main, §§5–6 · **Requires** [IN-05](#in-05), [END-01](#end-01), [LAT-90](#lat-90), [LAT-91](#lat-91), [CMP-90](#cmp-90)

Instantiate kszConvergence at the paper’s normalized law and prove the joint four-coordinate compact-open convergence result relative to the named inputs.

**Review** — Review the full elaborated type and every nested structure. Midpoints, VertexSharp, estimates and all reference specializations must be discharged. Check the interpolation at all feasible neighbors.

**Start** [Conclusion](../Lean/KSZ/Conclusion.lean), [ExternalLandscape](../Lean/KSZ/ExternalLandscape.lean)

**Own** `Lean/KSZ/Work/END02.lean`

<a id="end-03"></a>
### END-03 · Recompute the limit at every fixed interior tilt

§1.2 thm:main, second sentence · **Requires** [END-02](#end-02)

Use the existing tilt transport and the base proof with opposite signs, recomputing the characteristic, centering and scales at each interior tilt.

**Review** — Compare kszConvergence_tilt and the new signature. Preserve the edge condition and quantify over every fixed interior tilt. Avoid inferring uniform convergence over all tilts.

**Start** [Conclusion](../Lean/KSZ/Conclusion.lean), [Tilts](../Lean/KSZ/Tilts.lean), [Velocity](../Lean/KSZ/Velocity.lean)

**Own** `Lean/KSZ/Work/END03.lean`

<a id="end-04"></a>
### END-04 · Assemble the entire relative Theorem 1.1

§1.2 thm:main, all conclusions · **Requires** [END-03](#end-03), [FIN-04](#fin-04), [LAT-16](#lat-16)

Prove the kernel, fixed tilt and finite-source clauses with LAT-16 supplying Proposition 3.2. Expose only the three directed landscape sources as external mathematical inputs.

**Review** — Cross-read the original statement, including simultaneous finite families, product topology and deterministic scaling. List every residual input with source and specialization.

**Start** [Conclusion](../Lean/KSZ/Conclusion.lean), [FiniteSources](../Lean/KSZ/FiniteSources.lean)

**Own** `Lean/KSZ/Work/END04.lean`

<a id="end-99"></a>
### END-99 · Audit the release statement and reproduce the build

thm:main and Lean/GOAL.md completion criteria · **Requires** [END-04](#end-04)

Independently compare the elaborated public statement and assumptions with the manuscript and three directed landscape papers. Record the clean pinned build, live axiom audit, source hashes and archive reproduction in a release review.

**Review** — Verify there are no internal probability estimates as parameters. Review all imports including files outside the historical report. Publish a new archive only after separate maintainer approval.

**Start** [Conclusion](../Lean/KSZ/Conclusion.lean), [ExternalLandscape](../Lean/KSZ/ExternalLandscape.lean), [FiniteSources](../Lean/KSZ/FiniteSources.lean)

**Own** `docs/release-review.md`

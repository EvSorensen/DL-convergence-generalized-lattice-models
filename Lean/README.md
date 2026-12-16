# KSZ convergence in Lean

**Start with [Theorem 1.1](KSZ/Work/END04.lean).** Import `KSZ.Work.END04` and inspect `KSZ.Work.END04.theorem_1_1` and `KSZ.Work.END04.Joint`. The [assumption guide](../docs/assumptions.md) describes the three directed landscape inputs and the model. Follow the [full build instructions](../docs/verification.md) for all modules and the [review](../docs/three-sources.md) for the assembled proof.

The rest of this guide describes earlier reductions used by the proof. Their intermediate hypotheses are visible in [Conclusion](KSZ/Conclusion.lean) and [ExternalLandscape](KSZ/ExternalLandscape.lean). [END-02](KSZ/Work/END02.lean) supplies the bounds and the comparison for subsequential limits. [END-03](KSZ/Work/END03.lean) handles every fixed interior tilt. [FIN-04](KSZ/Work/FIN04.lean) gives joint convergence of the kernel and a fixed finite family of profiles.

## Reproduce the earlier root report

Use this section to inspect the historical `KSZ.lean` import. Its named report predates the public theorem.

Run these commands from the directory containing `lakefile.toml` with Elan installed. Lean and Mathlib are pinned at v4.36.0. The first build requires access to the dependencies in `lake-manifest.json`.

```sh
lake exe cache get
lake build KSZ
lake env lean KSZ.lean
```

The last command reproduces [the axiom report](axioms.txt). Lake may recommend the newer module syntax for files importing Mathlib. These notices do not change the proof terms. No custom axioms, admitted lemmas or proof placeholders are used. The reported logical foundations are `propext`, `Classical.choice` and `Quot.sound`. This report describes dependencies of proofs. It does not certify that every argument of a theorem has been constructed.

For a quick inspection of the exact statements, import `KSZ.Conclusion` and run

```lean
#check KSZ.Model.kszConvergence
#print KSZ.BarrierInputs
#check KSZ.Model.upperAtCuts
#check KSZ.Model.sectionLaw
#check KSZ.Model.Stationary.donsker
#check KSZ.Model.Stationary.walk_limit
#check KSZ.Model.forwardEquilibrium
#print KSZ.ForwardEquilibrium
#print KSZ.ReferenceInputs
#print KSZ.Test.ProbabilityEstimates
#print KSZ.Window.Paper
#print KSZ.Window.Regularity
#print KSZ.Window.LowerControl
#print KSZ.Trial.Forward
#print KSZ.Window.FiniteData
#print KSZ.RadiusData
#print KSZ.NestedRadii
#print KSZ.PairExperiment
#print KSZ.PairTilt
#check KSZ.RadiusData.sequence
#check KSZ.Window.eventually_siteLaws
#print KSZ.Window.SiteLaws
#print KSZ.Window.CopyModel
#print KSZ.Window.LocalErrors
#print KSZ.Window.SlopeEstimate
#print KSZ.TwoSlope
#check KSZ.Window.eventually_observations
#check KSZ.Window.eventually_switches
#check KSZ.Window.near_contact
#check KSZ.Test.AtCut.adjacent
#check KSZ.TwoSided.recover
#check KSZ.oneSidedIdentification
#print KSZ.Characterization
```

## Hypotheses of the earlier reduction

| Input | Meaning |
|---|---|
| `b : Boundary`, `r : Rule`, `e : Environment`, `h : b.PC r` | Boundary laws with positive variances and exponential moments, a measurable update satisfying the conditional sampling law and (PC), edge scores with exponential moments and independent uniform marks. Lean derives the strict third-cumulant sign. |
| `DL`, `Characterization DL`, `DyadicTail DL`, `OriginMoment DL`, `TranslationInvariant DL` | The reference law, specialized Dauvergne–Zhang uniqueness implication, summable upper-tail estimate, finite first absolute moments at spatial zero and translation invariance. The construction and characterization of the directed landscape and the exponential reference identification remain external. |
| `ReferenceInputs DL` | Composition of independent positive rational-time sections in law and detailed balance of the pinned Brownian input and output of the reference. |
| `Midpoints` | On any compact set supply a high-probability bound and an oscillation estimate at all sufficiently fine fixed depths, eventually in lattice size. The proof handles the order of limits, finite prefix and compactness. |
| `VertexSharp` | For each rational time pair and fixed spatial window supply the sharp two-sided parabolic estimate of §4 at feasible pairs on the neighboring layers. The threshold in lattice size may depend on the window and tail parameter. The unit coefficient of the quadratic correction is essential. |
| `estimates` | Supply `BarrierInputs μ DL` for every subsequential limit μ. This is the short-time comparison in the next section. |

## Rational cuts and one-sided identification

**Localized composition.** `Model.upperAtCuts` uses the two-sided estimate on fixed windows. For a cut at $u$ compare a source $x$ with $x+1$ and $x-1$. The lattice quadrangle inequality traps a cut witness between two fixed cut coordinates when strict inequalities hold at those coordinates. The sharp parabolic estimate makes both inequalities hold for sufficiently distant coordinates almost surely in the limit. The approximating fields can be selected from a full-measure set of environments. This gives both cut inequalities at rational times and rational external sites, with arbitrary real intermediate positions. Translation invariance and independence then give `Model.sectionLaw`, which is used in the convergence proof.

**Forward equilibrium for the lattice limit.** `Model.Stationary.donsker` proves convergence of the un-tilted stationary walk to the two-sided Brownian profile of variance rate two. It uses the scalar central limit theorem on disjoint blocks and a fourth-moment bound for the linearly interpolated walk. Joint convergence along a further subsequence preserves independence of the input and kernel and the marginal law of the output, pinned at its rounded origin.

For an output at $y$, compare with outputs at $y+1$ and $y-1$. The two-sided tail bound supplies distant input stations on both sides, and the lattice quadrangle inequality traps a maximizing station between them. Comparing this witness with arbitrary competitors for other terminal points cancels the unknown absolute height. In the limit the pinned output agrees with the centered variational profile. Thus `Model.forwardEquilibrium` supplies `Trial.Forward` for every rational positive duration. The abstract `oneSidedIdentification` theorem takes `ForwardEquilibrium` explicitly. The KSZ convergence theorem derives it. For these lattice limits, [CMP-04](KSZ/Work/CMP04.lean), [CMP-05](KSZ/Work/CMP05.lean) and [CMP-06](KSZ/Work/CMP06.lean) treat the tilted triangular array and establish the drift-dependent **mean** in (T3).

**Reference and candidate.** For $B$ with the two-sided Brownian law and $Y$ the reference output, detailed balance requires equality in law of $(B,Y)$ and $(Y(0)-Y,Y(0)-B)$. Lean uses this equality to exchange the roles of the two barriers. The absolute height is integrated against Lebesgue measure. For either kernel the upper test can be moved across a step by pointwise max-plus duality. The candidate needs neither reversal symmetry nor Brownian invariance of its transpose.

**Hybrid integrals.** `barrierOrbit_exists` obtains the laws of the outer barriers from section composition and parabolic bounds. For $m^{36}$ subintervals, `Test.bridge` averages the length between independent barriers at the cut. `Test.bridge_first` and `Test.bridge_last` identify the endpoints with the actual smoothed pairings. `Test.AtCut.first` and `Test.AtCut.next` express adjacent terms with the same outer barrier laws. Lean constructs both cell families, the comparison of expected lengths, and the telescoping estimate. The older two-kernel integral in `HybridFlow` is an auxiliary formulation.

**What the local input means.** For each dominated initial barrier pair and compactly supported smoothing law with a bounded density, `Test.ProbabilityEstimates` requires probability bounds uniformly over the subdivision points for sufficiently large $m$. The threshold may depend on the fixed smoothing law.

Lean constructs both meshes at the literal scales $\delta=t/m^{36}$, $\rho=\delta^{1/3}$, $r=\log^2(1/\delta)$, $\eta=\rho r$. It proves the inequalities in `Window.Design`, including the bound on the number of cells and the fine-mesh error. The finite sites are the leftmost minima of the upper barrier in the fine cells, together with zero. Their use permits an arbitrary continuous upper profile.

The comparison uses three groups of probability estimates. See [CMP-13](KSZ/Work/CMP13.lean), [CMP-17](KSZ/Work/CMP17.lean) and [CMP-90](KSZ/Work/CMP90.lean) for the construction and uniformity for lattice subsequential limits.

* `Window.Regularity` asks for a second moment at most $m^{80}$ for the envelope, including the cutoff, and at most $m^{-180}$ failure probability for each of sixteen explicit conditions on the paths, heights and shift. These give an expected discarded cost at most $m^{-40}$ per evolution. There is no upper-barrier oscillation hypothesis.
* `Window.LowerControl` asks for two localizations of lower-barrier increments with error at most $m^{-24}$ and a change of law with sixth norm at most $\sqrt m$. With Brownian reflection, Harris correlation and a pinned Gaussian bump, this yields `Window.near_contact`. The proof uses a bound $3m^{-38}+m^{-40}$ on the expected length of nonseparated samples. This rate suffices for convergence. A separate argument retains the sharper exponent described below.
* For each evolution separately supply `Window.FiniteData` with common moment and slope bounds. The exact requirements and how they lead to switching are given below.

The resulting one-step error is at most $7m^{-38}$, so the full sum is at most $7m^{-2}$. `TwoSided.recover` passes from equality of pairings to finite-wedge laws through weighted Brownian support, deterministic tents, joint pin measures and disintegration. `Characterization DL` supplies the last identification.

**The contact exponent.** [ContactExponent.lean](KSZ/ContactExponent.lean) treats the event that $U-(L_*+s)<10\eta$ somewhere on the window. For every $\kappa>0$ it bounds the expected admissible length on this event by $\delta^{7/6-\kappa}$ for all sufficiently large $m$, with $\delta=t/m^{36}$. The bound is uniform over continuous upper-barrier laws satisfying the path estimates. This sharper statement uses a sixth norm at most $m^{\min(\kappa,1)}$, as available from the manuscript’s subpolynomial transfer estimate. It does not follow for every $\kappa$ from the single $\sqrt m$ budget in the convergence theorem.

## From one-site estimates to adaptive switching

The assumptions in [FiniteData.lean](KSZ/FiniteData.lean) describe finite collections of observations at finite radii. In this section $r=\log^2(1/\delta)$ as in the paper. Write $a>0$ for the small analytic radius, called `r` in the Lean definitions, and $K$ for the uniform moment constant.

* At radius $R_n=2^n r/2$ the sample comprises the two adjacent input increments and the clipped local change. Its first two coordinates are independent centered Gaussians of variance $2R_n$. The change $D_n$ obeys $|D_n|\le R_n$ and $\mathbb E e^{4a|D_n|}\le K^4$. For successive radii the added input increments have the Gaussian product law and are independent of the smaller observation. The changes agree except on an event of probability at most $e_n=K^2 e^{-12a^2R_n}$.
* For real slopes of absolute value below $a$, `PairExperiment` and `TripleExperiment` specify the laws after tilting the input. The marginal change at each site is sampled with the Brownian density for its two slopes. The local copies are independent along the cycle. The true changes need only give the same joint increment law as the input before tilting. The model must also supply fourth moment and agreement bounds. `MeanExperiment` uses the mean $p^2/4$ for the true change at constant slope $p$.
* At $R_0$, any finite set of centers admits a coupling as in `Window.CopyModel`. The auxiliary copies are independent of the Brownian input. Groups of copies at cross-distances greater than $\eta$ in the switching coordinates are independent. The output change at a center uses only a local copy and increments within $\eta/2$. The one-site triple has the same marginal law for every choice of centers, and the localized output agrees with the actual output at each site except with probability at most $e_0$.

**Two slopes.** Lean constructs the finite transform as the integral of the complex tilt and the exponential of the height change. It proves separate holomorphy, differentiates the integral and cancels the derivative of the normalized input density. The Gaussian fourth moment and two applications of Cauchy–Schwarz give a successive difference of at most $2K^2 e^{-3a^2 R_n}$. The bound is summable uniformly on the bidisc. Lean proves convergence of derivatives, the two real cycle identities and the diagonal derivative of the limit. The cycle proof uses equality of the laws of normalized exponential weights before the change of measure. It needs no independence of the true changes.

**Fourier comparison.** Lean derives $J(p,q)=\exp((p^3-q^3)/24)$ from the limit identities. The two one-site characteristic-function ratios equal evaluations of the first finite transform. Each is therefore within $m^{-260}$ of its limiting value on the frequency square of radius $a/(4\rho)$ for all sufficiently large $m$. The code uses $e^{-i\xi x}$, so the slopes for the left and right factors are $-2i\rho\xi$ and $-2i\rho\zeta$. Splitting the Brownian increments and the copies at the two inner cuts proves the exact multiplier identity. Replacing all observed heights by actual outputs costs a finite union of the single-site errors. The centered forward laws then supply the same Brownian target. The comparison only divides by Gaussian characteristic functions, which are nonzero.

The original mixed vector has a residual part plus two independent Gaussian increments of variance $3r\rho^2$. Lean constructs this decomposition even for coincident endpoints. Fourier inversion of the product Gaussian and Fubini give a bound uniform over measurable middle tests. The integrated transform error is at most $m^{-190}$, using the Gaussian bound outside the frequency square. On the endpoint square $[-1,1]^2$ the middle test can depend on the two fixed heights. Including the tails gives the joint test bound $m^{-140}$ in `Window.eventually_observations`.

**Switching.** For each possible end of a stretch, the observed vector determines selection, survival and the retained height. The suffix is reconstructed from increments based at the retained position. Its independence follows by splitting the localized copies and Brownian increments at that deterministic position. Summing the resulting unnormalized identities proves the restart rule, including a skip at the last decision. There are at most $N=m^{26}$ decisions. Two exceptional masses of at most $m^{-140}$ each and the branch discrepancy times $N(N+1)$ total at most $m^{-80}$ in `Window.eventually_switches`. The construction does not condition on avoiding the exceptions or on selection.

**Scope of the comparison.** [CMP-06](KSZ/Work/CMP06.lean) proves the Brownian evolution used in the comparison. [CMP-90](KSZ/Work/CMP90.lean) combines the finite observations, localization and uniform path estimates for subsequential limits of the lattice laws. An arbitrary kernel satisfying just (T1)–(T4) need not come with the lattice estimates used here. The standalone general identification theorem remains outside this Lean result.

## Map of the proofs

The files in [KSZ](KSZ) are organized by argument.

| Files | What Lean checks |
|---|---|
| Interpolate, Model, Scales, Round | Measurable field, exact values at grid points, moment formulas, scale identities, convergence of rounded endpoints and eventual feasibility. Index `n` represents lattice size `N = n+1`. |
| Quantile, ConvexMoment, Residual, Average, Rigidity, Curvature | Midpoint equality, convexity of the averaged score, orthogonality to affine functions and a strict quadratic moment. Independence and finite edges exclude a zero residual. |
| Tilts, Velocity | Exponential tilting preserves the conditional law and (PC). The velocity is strictly decreasing on the tilt domain. |
| Lower, RoundedCut, Moving | Simultaneous support of actual gradients, the lower cut inequality for the model, and its passage to weak limits at moving locations. |
| Minorant, Forms, Evaluate, Upper, GridCut, Deletion | Supporting linear forms, missing parents, the exponential convolution bound, a two-sided grid cut with vanishing rescaled error and the deletion estimate. |
| FiniteSources | Simultaneous comparison on a full-measure event for finite initial data. The height lies within $\log(m)/\gamma$ above the best contribution from $m$ eligible sources. The comparison also applies after restarting at a cut. |
| Stationary | The corner flip, independence after regrouping, and the product law for all increments of a two-sided stationary height function after any finite number of layers. |
| StationaryGrid, Walk, WalkOutput, WalkFrame | Finite cones for a stationary start, interpolation of the pinned walk, the exact output marginal and the recentered two-sided bound. |
| WalkCLTScale, WalkCLTReindex, WalkCLT, WalkBlocks | Variance normalization, the scalar central limit theorem on a rounded interval and independence on disjoint blocks. |
| WalkMomentSum, WalkMomentGrid, WalkMomentLin, WalkMoment, WalkTight | Fourth moments from the i.i.d. increments through linear interpolation and tightness by a grid estimate on each compact interval. |
| WalkRecover, WalkDonsker | Reconstruction from consecutive increments, moving finite-dimensional laws and weak convergence of the centered equilibrium walk. |
| JointLaw, WalkTrap, WalkLimit, WalkForward | Joint tightness of input, field and pinned output, localization by two comparisons and the variational formula for the limiting increment law. |
| Core, Composition | Auxiliary deterministic cone inequalities, log-sum error, parabolic cost and variational composition with attainment under supplied convergence and localization estimates. The independent rational-cut proof used by the main theorem is listed below. |
| Translate, Invariance | Exact equivariance at lattice shifts and translation invariance at all space-time displacements in the limit. |
| VertexSharp, Sharp | Control of the change in the quadratic correction during interpolation. The two-sided bound yields summable dyadic and absolute origin tails. |
| Slabs, Tightness, Envelope, OriginTail | Independence of whole rational spatial arrays on disjoint time intervals, including adjacent intervals. Compact-open tightness from fixed-depth oscillation estimates. Portmanteau and Borel–Cantelli for the logarithmic envelope. An integer tail sum implies integrability at spatial zero. |
| Monge, BoundCut, CutMoving, CutAttain | Interlacing at both edge cases, lattice quadrangle inequality, localization between two cut stations, convergence of moving evaluations and extraction of the cut witness. |
| ApproximateLaw, MongeTail, CutLaw, SectionLaw | Realizations approaching a typical limit, square-window tails, the upper cut inequality, independence of adjacent sections and composition in law. |
| BrownianGrid, BrownianProcess, BrownianLaw | Kolmogorov extension, a continuous modification using fourth moments and grid estimates, and construction of the two-sided law. |
| Sublinear, BrownianDifference, BrownianIncrements, Outward | Time inversion, the law of the normalized difference, disjoint increments and the outward representation about each cell center. |
| PolygonProjection, Polygon, Support | Gaussian projection, absolute continuity for pinned polygonal shifts and weighted small-ball probabilities. |
| Contact, Harris, Shift, Continuum, CellData | Pin and shift intervals, opposite monotonicity on product spaces and extension to continuous paths. Integration over the independent barriers gives a factor of at most $169 C\eta^2$ times the two marginal contact probabilities. |
| ReflectedGrid, ReflectedIncrements, Reflection, Transfer | Reflection with overshoot control, independence on the two sides of the center, and the sixth-moment estimate for the lower event. |
| Minimizer, Partition, Overlap, BumpDensity, BadBound | Measurable leftmost minimizers, finite covering and overlap, the pinned shift with exact twelfth moment, and Gaussian increment tails. |
| CellRegular, Window, WindowFamily, WindowCount, WindowScale | Joint measurability and integrability, actual barrier cell laws, construction of the family of contact events and numerical estimates. |
| PinLength, PinIntegral, PairLength, UniformShift | Measurable admissible intervals, pin translation, discretization from below, endpoint length and the uniform smoothing law. |
| WindowGood, WindowError, WindowRegularity, AverageTests, WindowStep, WindowValue | Deterministic contact charging, the exceptional sets, conditional averaging and the integrated comparison. |
| Switch, Stretch, SwitchLaw | The finite schedule, shortened last step, selection of the next stretch, contraction of continuation errors and comparison at fixed pins. |
| Strip, Resume, ResumeTail, StretchTag, Predict | Deterministic splitting, reconstruction from a suffix and recognition of each possible ending from a fixed strip of observations. |
| SwitchMeas, StripMeas, Resample, Renewal | Measurable decisions, independent resampling at each candidate and the unconditional restart identity. |
| PastFuture, StripIndep, StripLaw, StripStart, StripMatch, Procedure | Independence at a cut, resampling the initial height and testing the restricted transition law against a common measurable function. |
| SwitchSizes, SwitchExceptions, SwitchGaussian, SwitchMarginal, ReferenceForward, StaticSwitch | Schedule and mesh counts, Brownian tails, union of single-site and pairwise failures, and the separated comparison. |
| LocalTransform, NormalPair, NormalTilt, LocalDerivative, ClippedMoments | The two exterior ratios as transforms of the same triple of local observations, complex normalization, differentiability under the integral and cancellation on the diagonal. |
| BrownFourth, RadiusComparison, NestedRadii, RadiusScale, Doubling | Exact fourth moment of the Gaussian factor, comparison under a common tilt and geometric decay through the doubled radii. |
| FullCycle, TiltedReading, CycleLimit, CycleReading | Change of measure from equal increment laws, density of the two real slopes, replacement on a coupling and factorization of the cycles. |
| RadiusData, SlopeSequence, ResponseTail, FiniteData | Construction of the limiting transform and its derivative, true displacement tail, and both multiplier estimates. |
| TwoSlope, FourierLow, FrequencyScale, FrequencySplit, FourierBounds | Cubic transform from real cycle and derivative data, perturbation of the two multipliers, and integrated low- and high-frequency errors. |
| FourierGaussian, Convolution, IndependentNoise, ConnectorIndep, GaussianRead | Gaussian density and inversion, construction of the independent residual representation and the smoothing formula. |
| SmoothTransform, WeightedFourier, ConnectorTails, SmoothCompare | Weighted characteristic functions, inversion and the joint test bound after truncating the two endpoint coordinates. |
| CopySubset, LocalSplit, OuterBlocks, OuterIndep, OuterNormal, BlockProduct, Ratios | Enlarging the set of centers, splitting at the two exterior blocks and the exact product of the characteristic-function ratios. |
| ExternalVector, Multipliers | Coupling the all-output vector to Brownian increments and comparing the original observations from separate estimates for each model. |
| Trial, BarrierOrbit, BarrierBalance, TransposePins | Continuous versions, composition for the transposed barrier laws, the reference adjoint from pinned balance and the pointwise upper test. |
| HybridBridge, HybridStep, WindowRate, Experiments | The two endpoint pairings, identification of consecutive terms, and a short-step proof using the estimates listed above. |
| PaperScale, PaperWindow, PaperEstimates | Both ceiling partitions at the manuscript scales and verification of the numerical requirements for a step. |
| SharpHits, SharpScale, SharpLow, ContactCost, ContactExponent | Near-contact rate with arbitrary exponent slack along the subdivision sequence. |
| HybridFlow, HybridSup, HybridBounds | Two-kernel intermediate expectations, their endpoints, the variational formula on rational triples, integrability at rational switching times and Lipschitz dependence on the shift. |
| Counting, Measured, Comparison | A pinned bump forces the minimizer into an enlarged cell. Hölder and geometric overlap bound the upper contacts. A grid of $m^{36}$ time steps permits slack in all powers, with adjacent error at most $7m^{-38}$ and total error at most $7m^{-2}$. |
| ProfileGrowth, FiniteWindows, PairBounds, ProbeOrder, PinGap | Localization, output continuity, integrability of the positive gap, finite observation windows and integration over the free pin. |
| TentProfiles, RandomTests, TestBounds, Approximation | A small downward shift before conditioning preserves contact inequalities on growing compact sets. A strict growth bound controls both tails. A common test sequence works for both laws. |
| Tents, Cylinders, Observe, Determine, Disintegrate | Steep tents determine finite constraints by first relaxing their thresholds. Uniqueness of the infinite joint measure uses an exhaustion by finite cylinders. The pin is recovered from the initial value at zero. Fubini on finite windows recovers conditional expectations. |
| Transition, Wedges | Continuity of each observable expectation by a pathwise stability bound and dominated convergence, and locally uniform finite-wedge approximation. |
| Limit, Characterization, Conclusion | Laws on continuous kernels, profiled tests, order and shift rules, recovery of each finite-wedge law jointly at all rational targets, and convergence of the full sequence from tightness and uniqueness. |

The earlier reduction stopped short of joint convergence for finite-source outputs. [FIN-04](KSZ/Work/FIN04.lean) now proves that step. The bounded counterexample in Section 2 and the convergence results for the three nonlinear families in Section 7 still await complete Lean verification.

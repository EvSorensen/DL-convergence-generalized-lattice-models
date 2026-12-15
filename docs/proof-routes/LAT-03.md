# LAT-03 · Reflected slope monotonicity at ties and finite-rectangle exit translation

[Manuscript §3.4, Lemma `lem:exit`](../../ksz.tex#L597-L651) · [Lean proof](../../Lean/KSZ/Work/LAT03.lean)

`KSZ.Work.LAT03` proves all three claims of Lemma `lem:exit` (`eq:hit`, `eq:axis`, `eq:landing`) uniformly for tilts `s` in any compact interval `[lo, hi]` inside the open opposite-tilt domain `{t | b.TiltDomain t}`, taking only `b.PC r` and `IN01.Source`.

## Reflected left-hand slope at ties

### Manuscript argument

For the left tail of the whole-layer landing `I_*` in [`eq:landing`](../../ksz.tex#L643-L651), the paper invokes coordinate exchange directly ("Exchanging the coordinates proves the left tail").

### Lean argument

In `KSZ.Work.LAT02`, the supporting south probability `route b r pc (u, v)` is defined as the **right** derivative of `r.θ u` away from a finite right endpoint of `b.I` (and the left derivative at a finite right endpoint). Reflecting a quadrant path via `UpRightPath.reflect` transforms `inputPathKernel b r pc` into the swapped-coordinate path measure driven by `reflectedRoute b r pc (u, w) = 1 - route b r pc (u, -w)` (`LAT02.map_reflect_inputPathKernel`), which is the **left** derivative of `(swapRule r).θ u` away from a finite left endpoint of `-b.I` (and the right derivative at a finite left endpoint).

At an interior kink (tie) of `r.θ u`, `reflectedRoute` and `route (swapBoundary b) (swapRule r) (LAT02.PC.swap pc)` need not be equal. Instead, [`reflectedRoute_le_swapRoute`](../../Lean/KSZ/Work/LAT03.lean) proves that for every `u ∈ (0, 1)` and `w ∈ (swapBoundary b).I`:

- at a finite endpoint of `(swapBoundary b).I`, both coincide by uniqueness of the one-sided derivative;
- at an interior point `w`, convexity gives `reflectedRoute ≤ route_swap` (left derivative at most right derivative).

Since larger south probabilities increase horizontal exit probabilities (`LAT02.quenched_exit_tail_order`), the reflected vertical exit probability is dominated pointwise on `GoodUniformInput` by the canonical horizontal exit probability on `(swapBoundary b, swapRule r)` at tilt `-s`, yielding [`vertical_exit_hit_le`](../../Lean/KSZ/Work/LAT03.lean) with opposite imbalance `-Δ_s(i, j)`.

## Finite-rectangle staircase translation

For [`eq:axis`](../../ksz.tex#L634-L641), the paper translates the quadrant apex to `(b, 0)` using stationarity of the staircase construction. Lean proves the exact annealed translation identity [`horizontal_exit_shift_eq`](../../Lean/KSZ/Work/LAT03.lean) directly on `IN01.law b s (-s) (k + m) n` without introducing an ambient infinite environment: the deterministic left-block staircase `u(a) = n` for `a < k` and `0` for `a ≥ k` (`LAT01.staircase_route` + `LAT01.route_law`) maps `IN01.Input (k + m) n` measure-preservingly to the shifted quadrant `IN01.Input m n`, while pathwise `drawPath_exit_fst_sub` gives `(drawPath q (k + m) n u).exit.1 - k = (drawPath (shiftTransitionField q k 0) m n u).exit.1`.

## Consequences

- No tie-free or continuity assumption on `r.θ u` is needed for the reflected left tail.
- `horizontal_exit_hit_le` is stated in exponential form (avoiding `Real.log 0`) and `layer_landing_tail` holds for all `u ≥ 0` (covering `u ≥ 1`) at any translated initial layer `k : ℤ`.
- All constants are uniform on `[lo, hi]` with an automatic interior margin derived from openness and convexity of `{t | b.TiltDomain t}` (`tiltDomain_margin`).

## Suggestion for the authors

The manuscript statement and proof remain valid as written. If the authors wish to make the tie-breaking convention completely explicit when exchanging coordinates, one sentence noting that reflection turns the right derivative into the left derivative, which is at most the right derivative of the swapped quantile and therefore preserves the upper bound on horizontal exits, closes the gap at non-differentiable points.

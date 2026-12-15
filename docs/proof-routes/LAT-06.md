# LAT-06 · Closed velocity range for upper domination and apex-inclusive crude lower bound

[Manuscript §4.1, Proposition `prop:point`](../../ksz.tex#L723-L746) · [Lean proof](../../Lean/KSZ/Work/LAT06.lean)

`KSZ.Work.LAT06` formalizes the first two estimates in the proof of Proposition `prop:point`: the upper characteristic moment `‖(G - f)_+‖_p ≤ C p n^(1/3)` via stationary domination and the crude lower moment `‖(f - G)_+‖_p ≤ C (n + p)` in every direction.

## Stronger range for the upper half and dependency separation for the lower half

### Manuscript argument

In [`ksz.tex:724-746`](../../ksz.tex#L724-L746), Proposition `prop:point` restricts `i / n` to a closed interval `K` strictly inside the open velocity range `(v_{J.hi}, v_{J.lo})` (which is needed later for the late-cut recursion in `LAT-07`/`LAT-08`), and derives the crude lower bound `r_p(z) ≤ C (n + p)` for `z = (i, j)` via a single deterministic path using pure-coordinate edge bounds and a common exponential moment.

### Lean argument

1. **Upper half on the full closed velocity range.** Because `KSZ.Work.LAT04.stationary_moment_quadrant` is already uniform over the entire closed tilt window `[J.lo, J.hi]` (using the interior margin `LAT03.tiltDomain_margin`), [`point_upper_moment`](../../Lean/KSZ/Work/LAT06.lean) proves `‖(G(src, src + (i, j)) - f(i, j))_+‖_p ≤ C p n^(1/3)` on the full closed velocity range `Icc (b.velocity J.hi) (b.velocity J.lo)` and at any source `src : Site`, with [`point_upper_moment_subinterval`](../../Lean/KSZ/Work/LAT06.lean) specializing directly to `src = (0, 0)` and `K ⊆ Ioo (b.velocity J.hi) (b.velocity J.lo)`.
2. **Crude lower bound without `IN01.Source`, down to the axes and apex.** [`deterministic_path_lower`](../../Lean/KSZ/Work/LAT06.lean) explicitly follows `i` east steps (matching [`height_bottom_axis`](../../Lean/KSZ/Work/LAT06.lean)) followed by `j` north steps via `south_le`, visiting `i + j` pairwise distinct sites all distinct from `src` (`eastNorthSite_injective`, `eastNorthSite_ne_source`). Combining `J.shape_min`, `J.pc.edgeExp`, and independence of distinct site marks yields the uniform exponential tail `Pr((f - G)_+ > C₀ n + t) ≤ exp(-c t)` ([`point_lower_excess_exp_tail`](../../Lean/KSZ/Work/LAT06.lean)) with leading constant `1`, and integrating via `LAT04.memLp_and_eLpNorm_le_of_exp_tail` + Minkowski yields `‖(f - G)_+‖_p ≤ C (n + p)` ([`point_lower_moment_crude`](../../Lean/KSZ/Work/LAT06.lean)) for all `i, j : ℕ` (including `i = 0`, `j = 0`, and `i = j = 0`) using only `J : TiltWindow b r` and no `IN01.Source`.

## Consequences

- Downstream consumers (`LAT-08`) can invoke `point_lower_moment_crude` on arbitrary vertices including coordinate axes and the apex `n = 0` without needing any case split or `IN01.Source` input.
- `point_upper_moment` covers any closed subinterval of `[v_{J.hi}, v_{J.lo}]`, including endpoints, and arbitrary source shifts `src : Site`.

## Suggestion for the authors

No manuscript change is needed; the paper's proof of these two steps already supports both observations directly.

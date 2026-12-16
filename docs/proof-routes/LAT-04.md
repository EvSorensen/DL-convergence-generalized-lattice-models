# LAT-04 · Deterministic cutoff and elementary layer-cake for all-order stationary moments

[Manuscript §3.4, Lemma `lem:stationary`](../../ksz.tex#L899-L946) · [Lean proof](../../Lean/KSZ/Work/LAT04.lean)

`KSZ.Work.LAT04` proves the full all-order characteristic moment bound `‖H^s(i, j) - ℓ_s(i, j)‖_p ≤ C p n^(1/3)` (`eq:stationary`) for every finite real `p ≥ 1`, uniformly over any compact interval `[lo, hi]` inside `{t | b.TiltDomain t}` and all `i + j ≥ 1` with `|i - v_s (i + j)| ≤ 2`, on both `IN01.law` ([`stationary_moment_input`](../../Lean/KSZ/Work/LAT04.lean)) and translated pinned stationary quadrants ([`stationary_moment_quadrant`](../../Lean/KSZ/Work/LAT04.lean)), taking only `b.PC r` and `IN01.Source`.

## Deterministic cutoff instead of extending the boundary past `i`

### Manuscript argument

In [`ksz.tex:922-944`](../../ksz.tex#L922-L944), the paper bounds the coupled difference `D_1 + ... + D_τ` along the horizontal exit `τ = τ_X ∈ {0, ..., i}` by truncating the exit at `k = ⌊c₁ u n^(2/3)⌋` and applying a union bound with the exit tail `Pr(τ > k)` from Lemma `lem:exit` (`LAT-03`) and the exponential Markov inequality on the deterministic prefix sum `D_1 + ... + D_k`.

### Lean argument

On the finite rectangle `IN01.Input i j`, the bottom boundary has length `i`, whereas `k₀ = ⌊c₁ u n^(2/3)⌋` may exceed `i` for large `u`. Instead of extending the boundary with extra auxiliary uniforms or invoking Doob's maximal inequality, [`coupled_diff_comparison_lp`](../../Lean/KSZ/Work/LAT04.lean) uses the capped deterministic cutoff `k = min i k₀`:

- Because `0 ≤ D_l` a.s. (`LAT02.lowerQuantile_expTilt_mono`), the prefix sum `D ω m` is monotone in `m`;
- Whenever `τ ≤ k₀`, we also have `τ ≤ i`, hence `τ ≤ min i k₀ = k` and `D ω τ ≤ D ω k`;
- Thus `{t < D ω τ} ⊆ {k₀ + 1 ≤ τ} ∪ {t < D ω k}` a.e. under the joint field-path law `Pjoint = uniformInputLaw.compProd κ` without assuming any independence between the boundary increments and the exit `τ`;
- The first event is bounded by decreasing the vertical tilt to stationary `(a₂, -a₂)` via `LAT02.annealed_exit_tail_order` and applying `LAT03.horizontal_exit_tail` (using `k₀ + 1 > (d_{a₂})_+ + (c₁/2) u n^(2/3)` for `u ≥ u₀`);
- The second event uses `Pjoint.fst = uniformInputLaw` and the product MGF bound `E[exp(λ D ω k)] = (E[exp(λ D_1)])^k ≤ exp(C_d ε k)` (`coupled_boundary_mgf_le` + `coupled_cutoff_mgf_tail`), where `k ≤ k₀ ≤ c₁ u n^(2/3)` ensures `C_d ε k ≤ (λ / 2) t`.

For the single-step increment MGF `E[exp(λ D_1)] ≤ 1 + C_d (a₂ - a₁)`, Lean adapts the scalar four-exponential identity `exp(λ(y - x)) - 1 ≤ (exp(2λy) - exp(2λx)) + (exp(-2λx) - exp(-2λy))` (for `x ≤ y`, `λ ≥ 0`) from `kolodziejek/lattice-growth-lean@2c1e4cc` (`ExactExit.lean`, Apache-2.0) and combines it with the Lipschitz bound on `a ↦ mgf(a ± 2λ) / mgf(a)` on `[lo - δ, hi + δ]`.

## Elementary layer-cake tail-to-`L^p` bound without Gamma / Stirling

### Manuscript argument

The paper converts the exponential tails `Pr(X > t) ≤ A exp(-c t / S)` into `‖X‖_p ≤ C p S` for `p ≥ 1` via standard integration (`Γ(p + 1)^(1/p) = O(p)`).

### Lean argument

[`memLp_and_eLpNorm_le_of_exp_tail`](../../Lean/KSZ/Work/LAT04.lean) uses the layer-cake identity `∫⁻ ‖X‖ₑ^p = ∫⁻ t > 0, P{t < X} · p t^(p-1)` together with the elementary pointwise bound (with `K = 2 p S / c`):

`t^(p - 1) = K^(p - 1) (t / K)^(p - 1) ≤ K^(p - 1) exp((p - 1) t / K) ≤ K^(p - 1) exp(c t / (2 S))`

derived solely from `y ≤ exp y` and `(p - 1) / p ≤ 1`. This absorbs the polynomial factor into half of the exponential decay and evaluates the remaining integral `∫_0^∞ exp(-(c / (2S)) t) dt = 2 S / c` directly, yielding the explicit constant `‖X‖_p ≤ (2 A / c) p S` for every real `p ≥ 1` without Gamma-function asymptotics or Stirling's formula.

## Consequences

- Both `H_+ - H^s` and `H^s - H_-` are handled by a single theorem [`coupled_diff_comparison_lp`](../../Lean/KSZ/Work/LAT04.lean), and conditional Jensen on `quenchedPathMeasure` transfers the `L^p` bound from `Z(ω, π) = max (D ω π.exit.1) 0` on `Pjoint` back to `diff ω` on `uniformInputLaw`.
- The public theorem [`memLp_and_eLpNorm_le_of_exp_tail`](../../Lean/KSZ/Work/LAT04.lean) is directly reusable in `LAT-06` (for the crude lower tail bound) and downstream moment packages.
- All constants are uniform on `[lo, hi]` and across all finite real `p ≥ 1`, with no extra hypotheses beyond `b.PC r` and `IN01.Source`.

## Suggestion for the authors

No manuscript change is required; the capped cutoff `k = min(i, ⌊c₁ u n^(2/3)⌋)` is a minor technical convenience that avoids mentioning boundary indices beyond `i` when `u` is large.

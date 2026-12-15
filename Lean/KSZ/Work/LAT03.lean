import KSZ.Work.LAT01
import KSZ.Work.LAT02
import KSZ.Velocity
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Stationary quadrant exit bounds and whole-layer landing tails (LAT-03)

Implements §3.4 of `ksz.tex` (lines 597–651, Lemma `lem:exit`, equations `(axis)`, `(hit)`,
`(landing)`) for general boundaries and rules satisfying `b.PC r` and the single external input
`IN01.Source`:

1. Signed positive horizontal exit estimate (`horizontal_exit_hit_le`, eq. `(hit)`): for `n = i + j ≥ 1`
   and small `ε > 0`, the averaged probability of `τ_X ≥ 1` under `IN01.law b s (-s) i j` is bounded
   by `exp(Δ_s(i, j) ε² / 2 + C n ε³)` with signed imbalance `Δ_s(i, j) = i A_s - j B_s`, uniform
   for `s` in any compact interval inside `{t | b.TiltDomain t}`. Derived from path tilt ordering,
   exponential horizontal comparison for `(s + ε, -s)` vs. `(s + ε, -s - 2ε)` at rate `ε / 2`,
   Cauchy–Schwarz, `IN01.mixed`, and a uniform cubic Taylor expansion of the second finite
   difference of the cumulant generating functions.
2. Reflected vertical exit estimate (`vertical_exit_hit_le`): compares `LAT02.reflectedRoute` with
   `LAT02.route` on `(swapBoundary b, swapRule r)` at every point of `-b.I` including ties and
   finite endpoints (`reflectedRoute_le_swapRoute`), and transfers `horizontal_exit_hit_le` via
   `LAT02.map_reflect_inputPathKernel` and `LAT02.swapInput`.
3. Translated quadrant exit tail (`horizontal_exit_tail`, eq. `(axis)`): justifies translating the
   quadrant by `k` steps horizontally via `LAT01.staircase_route` and `LAT01.route_law`, yielding
   `Pr(τ_X > (d_s)_+ + w) ≤ C exp(-c w³ / n²)` for all `w ≥ 0` and `i + j ≥ 1` (covering both
   axes, empty events, and floor error).
4. Whole-layer landing tails (`layer_landing_right_tail`, `layer_landing_left_tail`,
   `layer_landing_tail`, `layer_landing_tail_compProd`, eq. `(landing)`): verifies exact transition
   matching (`stationaryLayer_quadrant_match`) for `LAT02.layer_landing_tails_le_quadrant_exits` at
   an arbitrary translated initial layer `k : ℤ`, averages via `LAT01.tilted_input`, and proves
   `Pr(|I_* - (i - v_s h)| > u h^{2/3}) ≤ C exp(-c u³)` uniformly on any compact tilt interval.

Elementary Cauchy–Schwarz and second-finite-difference cubic CGF Taylor helpers are adapted from
`kolodziejek/lattice-growth-lean` at revision `2c1e4ccb9109887d45d4531d14856012c2d60193` (Apache-2.0,
`LatticeGrowth/Analysis/ExitCGFExpansion.lean` and `LatticeGrowth/KPZ/ExactExit.lean`), modified for
`KSZ.Model.Boundary.PC`, `IN01.Source`, `LAT01` staircases, and `LAT02` reflected/layer path kernels.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal unitInterval Classical
open KSZ.Model

noncomputable section

namespace KSZ.Work.LAT03

private local instance : IsProbabilityMeasure Boundary.uniform where
  measure_univ := by
    rw [Boundary.uniform, Measure.restrict_apply_univ, Real.volume_Ioo]
    simp

private local instance (b : Boundary) : IsProbabilityMeasure b.incoming := by
  unfold Boundary.incoming
  infer_instance

private local instance (b : Boundary) : IsProbabilityMeasure b.diffLaw := by
  have hm : Measurable Boundary.difference := measurable_fst.sub measurable_snd
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance

/-! ## Section 1: Signed imbalance, exit shift, and uniform tilt margin -/

/-- Signed curvature imbalance `Δ_s(i, j) = i A_s - j B_s`. -/
def imbalance (b : Boundary) (s : ℝ) (i j : ℕ) : ℝ :=
  (i : ℝ) * tiltVar b.μ s - (j : ℝ) * tiltVar b.ν (-s)

/-- Signed horizontal exit shift `d_s(i, j) = Δ_s(i, j) / A_s`. -/
def exitShift (b : Boundary) (s : ℝ) (i j : ℕ) : ℝ :=
  imbalance b s i j / tiltVar b.μ s

theorem imbalance_eq_S_mul (b : Boundary) {s : ℝ} (hs : b.TiltDomain s) (i j : ℕ) :
    imbalance b s i j =
      (tiltVar b.μ s + tiltVar b.ν (-s)) *
        ((i : ℝ) - b.velocity s * ((i : ℝ) + (j : ℝ))) := by
  have hS : 0 < tiltVar b.μ s + tiltVar b.ν (-s) := (b.tilt hs).S_pos
  unfold imbalance Boundary.velocity
  field_simp [hS.ne']
  ring

theorem imbalance_sub_left (b : Boundary) (s : ℝ) {i k : ℕ} (j : ℕ) (hk : k ≤ i) :
    imbalance b s (i - k) j = imbalance b s i j - (k : ℝ) * tiltVar b.μ s := by
  unfold imbalance
  rw [Nat.cast_sub hk]
  ring

theorem imbalance_swap (b : Boundary) (s : ℝ) (i j : ℕ) :
    imbalance (LAT02.swapBoundary b) (-s) j i = -imbalance b s i j := by
  unfold imbalance LAT02.swapBoundary
  simp only [neg_neg]
  ring

/-- Any compact interval inside the open convex set `{t | b.TiltDomain t}` admits a uniform
positive margin `2 * δ` still contained in `{t | b.TiltDomain t}`. -/
theorem tiltDomain_margin (b : Boundary) {lo hi : ℝ} (hord : lo ≤ hi)
    (hdom : ∀ t ∈ Icc lo hi, b.TiltDomain t) :
    ∃ δ > 0, ∀ t ∈ Icc (lo - 2 * δ) (hi + 2 * δ), b.TiltDomain t := by
  have hopen : IsOpen {t | b.TiltDomain t} :=
    isOpen_interior.inter (isOpen_interior.preimage continuous_neg)
  have hlo : lo ∈ {t | b.TiltDomain t} := hdom lo (left_mem_Icc.mpr hord)
  have hhi : hi ∈ {t | b.TiltDomain t} := hdom hi (right_mem_Icc.mpr hord)
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hopen lo hlo
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.mp hopen hi hhi
  let δ : ℝ := min (r₁ / 4) (r₂ / 4)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hleft : lo - 2 * δ ∈ {t | b.TiltDomain t} := by
    apply hball₁
    rw [Metric.mem_ball, Real.dist_eq, show lo - 2 * δ - lo = -(2 * δ) by ring, abs_neg,
      abs_of_pos (by positivity)]
    have : δ ≤ r₁ / 4 := min_le_left _ _
    linarith
  have hright : hi + 2 * δ ∈ {t | b.TiltDomain t} := by
    apply hball₂
    rw [Metric.mem_ball, Real.dist_eq, show hi + 2 * δ - hi = 2 * δ by ring,
      abs_of_pos (by positivity)]
    have : δ ≤ r₂ / 4 := min_le_right _ _
    linarith
  refine ⟨δ, hδ, fun t ht => ?_⟩
  exact (convex_iff_ordConnected.mp b.tiltDomain_convex).out hleft hright ht

/-! ## Section 2: Uniform cubic Taylor bound for the exit CGF combination -/

/-- Second forward finite difference `D_h^2 f(x) = f(x + 2h) - 2 f(x + h) + f(x)`. -/
private def secondDiff (f : ℝ → ℝ) (x h : ℝ) : ℝ :=
  f (x + 2 * h) - 2 * f (x + h) + f x

/-- Exact Rains–EJS cumulant combination for `(s + ε, -s)` and `(s + ε, -s - 2ε)`. -/
private def exitCGFLambda (b : Boundary) (i j : ℕ) (s ε : ℝ) : ℝ :=
  (i : ℝ) / 2 * secondDiff (cgf id (b.μ : Measure ℝ)) s ε -
    (j : ℝ) / 2 * secondDiff (cgf id (b.ν : Measure ℝ)) (-s) (-ε)

private theorem nonneg_on_unit_of_hasDerivAt_nonneg {ϕ ϕ' : ℝ → ℝ} (h0 : ϕ 0 = 0)
    (hd : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt ϕ (ϕ' u) u)
    (hge : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ ϕ' u) :
    ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ ϕ u := by
  have hcont : ContinuousOn ϕ (Icc 0 1) :=
    fun u hu => (hd u hu).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ ϕ (interior (Icc 0 1)) :=
    fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt
  have hle := (convex_Icc (0 : ℝ) 1).mul_sub_le_image_sub_of_le_deriv hcont hdiff (C := 0)
    (fun u hu => by rw [(hd u (interior_subset hu)).deriv]; exact hge u (interior_subset hu))
  intro u hu
  have h := hle 0 ⟨le_rfl, zero_le_one⟩ u hu hu.1
  linarith

private theorem abs_le_on_unit_of_hasDerivAt_abs_le {g g' B B' : ℝ → ℝ}
    (hg0 : g 0 = 0) (hB0 : B 0 = 0)
    (hdg : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' u) u)
    (hdB : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt B (B' u) u)
    (hbd : ∀ u ∈ Icc (0 : ℝ) 1, |g' u| ≤ B' u) :
    ∀ u ∈ Icc (0 : ℝ) 1, |g u| ≤ B u := by
  have hsub := nonneg_on_unit_of_hasDerivAt_nonneg (ϕ := fun u => B u - g u)
    (ϕ' := fun u => B' u - g' u) (by simp [hg0, hB0])
    (fun u hu => (hdB u hu).sub (hdg u hu))
    (fun u hu => by linarith [(le_abs_self (g' u)).trans (hbd u hu)])
  have hadd := nonneg_on_unit_of_hasDerivAt_nonneg (ϕ := fun u => B u + g u)
    (ϕ' := fun u => B' u + g' u) (by simp [hg0, hB0])
    (fun u hu => (hdB u hu).add (hdg u hu))
    (fun u hu => by linarith [(neg_le_abs (g' u)).trans (hbd u hu)])
  intro u hu
  exact abs_le.mpr ⟨by linarith [hadd u hu], by linarith [hsub u hu]⟩

/-- Quadratic Taylor remainder bound with signed step `t : ℝ`. Adapted from
`lattice-growth-lean` (`ExitCGFExpansion.lean`, Apache-2.0). -/
private theorem abs_sub_quadratic_taylor_le {f : ℝ → ℝ} {x t M : ℝ}
    (hd : ∀ n < 3, ∀ z ∈ uIcc x (x + t), DifferentiableAt ℝ (iteratedDeriv n f) z)
    (hM : ∀ z ∈ uIcc x (x + t), |iteratedDeriv 3 f z| ≤ M) :
    |f (x + t) - f x - t * deriv f x - (1 / 2) * iteratedDeriv 2 f x * t ^ 2| ≤
      M / 6 * |t| ^ 3 := by
  have hmem (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : x + u * t ∈ uIcc x (x + t) := by
    have heq : x + u * t = (1 - u) • x + u • (x + t) := by simp only [smul_eq_mul]; ring
    rw [heq]
    exact (convex_uIcc x (x + t)) left_mem_uIcc right_mem_uIcc
      (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u)
  have hcomp (n : ℕ) (hn : n < 3) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun v => iteratedDeriv n f (x + v * t))
        (iteratedDeriv (n + 1) f (x + u * t) * t) u := by
    have hz : DifferentiableAt ℝ (iteratedDeriv n f) (x + u * t) := hd n hn _ (hmem u hu)
    have h1 : HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n + 1) f (x + u * t)) (x + u * t) := by
      rw [iteratedDeriv_succ]
      exact hz.hasDerivAt
    have h2 : HasDerivAt (fun v : ℝ => x + v * t) t u := by
      simpa using ((hasDerivAt_id u).mul_const t).const_add x
    exact h1.comp u h2
  let g₂ : ℝ → ℝ := fun u => t ^ 2 * (iteratedDeriv 2 f (x + u * t) - iteratedDeriv 2 f x)
  let g₁ : ℝ → ℝ := fun u => t * (deriv f (x + u * t) - deriv f x) - t ^ 2 * iteratedDeriv 2 f x * u
  let g₀ : ℝ → ℝ := fun u =>
    f (x + u * t) - f x - t * deriv f x * u - (1 / 2) * iteratedDeriv 2 f x * t ^ 2 * u ^ 2
  let B₂ : ℝ → ℝ := fun u => M * |t| ^ 3 * u
  let B₁ : ℝ → ℝ := fun u => M * |t| ^ 3 * u ^ 2 / 2
  let B₀ : ℝ → ℝ := fun u => M * |t| ^ 3 * u ^ 3 / 6
  have hstep₂ : ∀ u ∈ Icc (0 : ℝ) 1, |g₂ u| ≤ B₂ u := by
    refine abs_le_on_unit_of_hasDerivAt_abs_le
      (g' := fun u => t ^ 2 * (iteratedDeriv 3 f (x + u * t) * t))
      (B' := fun _ => M * |t| ^ 3)
      (by simp [g₂]) (by simp [B₂]) ?_ ?_ ?_
    · intro u hu
      have h := ((hcomp 2 (by omega) u hu).sub_const (iteratedDeriv 2 f x)).const_mul (t ^ 2)
      simpa [g₂] using h
    · intro u _
      simpa [B₂] using (hasDerivAt_id u).const_mul (M * |t| ^ 3)
    · intro u hu
      rw [abs_mul, abs_mul, abs_pow]
      have h3 := hM (x + u * t) (hmem u hu)
      calc
        |t| ^ 2 * (|iteratedDeriv 3 f (x + u * t)| * |t|)
          = |t| ^ 3 * |iteratedDeriv 3 f (x + u * t)| := by ring
        _ ≤ |t| ^ 3 * M := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = M * |t| ^ 3 := by ring
  have hstep₁ : ∀ u ∈ Icc (0 : ℝ) 1, |g₁ u| ≤ B₁ u := by
    refine abs_le_on_unit_of_hasDerivAt_abs_le (by simp [g₁]) (by simp [B₁]) ?_ ?_ hstep₂
    · intro u hu
      have h1 := hcomp 1 (by omega) u hu
      simp only [iteratedDeriv_one] at h1
      have h : HasDerivAt g₁
          (t * (iteratedDeriv 2 f (x + u * t) * t) - t ^ 2 * iteratedDeriv 2 f x * 1) u :=
        ((h1.sub_const (deriv f x)).const_mul t).sub
          ((hasDerivAt_id u).const_mul (t ^ 2 * iteratedDeriv 2 f x))
      refine h.congr_deriv ?_
      dsimp [g₂]
      ring
    · intro u _
      have h : HasDerivAt B₁ (M * |t| ^ 3 * ((2 : ℕ) * u ^ (2 - 1)) / 2) u :=
        (((hasDerivAt_pow 2 u).const_mul (M * |t| ^ 3)).div_const 2)
      refine h.congr_deriv ?_
      dsimp [B₂]
      ring
  have hstep₀ : ∀ u ∈ Icc (0 : ℝ) 1, |g₀ u| ≤ B₀ u := by
    refine abs_le_on_unit_of_hasDerivAt_abs_le (by simp [g₀]) (by simp [B₀]) ?_ ?_ hstep₁
    · intro u hu
      have h0 := hcomp 0 (by omega) u hu
      simp only [iteratedDeriv_zero, zero_add, iteratedDeriv_one] at h0
      have h : HasDerivAt g₀
          (deriv f (x + u * t) * t - t * deriv f x * 1 -
            (1 / 2) * iteratedDeriv 2 f x * t ^ 2 * ((2 : ℕ) * u ^ (2 - 1))) u :=
        (((h0.sub_const (f x)).sub ((hasDerivAt_id u).const_mul (t * deriv f x))).sub
          ((hasDerivAt_pow 2 u).const_mul ((1 / 2) * iteratedDeriv 2 f x * t ^ 2)))
      refine h.congr_deriv ?_
      dsimp [g₁]
      ring
    · intro u _
      have h : HasDerivAt B₀ (M * |t| ^ 3 * ((3 : ℕ) * u ^ (3 - 1)) / 6) u :=
        (((hasDerivAt_pow 3 u).const_mul (M * |t| ^ 3)).div_const 6)
      refine h.congr_deriv ?_
      dsimp [B₁]
      ring
  have h1 := hstep₀ 1 ⟨zero_le_one, le_rfl⟩
  have hg₀1 : g₀ 1 = f (x + t) - f x - t * deriv f x - (1 / 2) * iteratedDeriv 2 f x * t ^ 2 := by
    dsimp [g₀]
    rw [one_mul]
    ring
  have hB₀1 : B₀ 1 = M / 6 * |t| ^ 3 := by
    dsimp [B₀]
    ring
  rwa [hg₀1, hB₀1] at h1

private theorem abs_secondDiff_sub_iteratedDeriv_two_le {f : ℝ → ℝ} {x h M : ℝ}
    (hd : ∀ n < 3, ∀ z ∈ uIcc x (x + 2 * h), DifferentiableAt ℝ (iteratedDeriv n f) z)
    (hM : ∀ z ∈ uIcc x (x + 2 * h), |iteratedDeriv 3 f z| ≤ M) :
    |secondDiff f x h - iteratedDeriv 2 f x * h ^ 2| ≤ (5 / 3) * M * |h| ^ 3 := by
  have hmid : x + h ∈ uIcc x (x + 2 * h) := by
    have heq : x + h = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (x + 2 * h) := by
      simp only [smul_eq_mul]; ring
    rw [heq]
    exact (convex_uIcc x (x + 2 * h)) left_mem_uIcc right_mem_uIcc
      (by norm_num) (by norm_num) (by norm_num)
  have hsub : uIcc x (x + h) ⊆ uIcc x (x + 2 * h) :=
    uIcc_subset_uIcc left_mem_uIcc hmid
  have h2 := abs_sub_quadratic_taylor_le (f := f) (x := x) (t := 2 * h) (M := M) hd hM
  have h1 := abs_sub_quadratic_taylor_le (f := f) (x := x) (t := h) (M := M)
    (fun n hn z hz => hd n hn z (hsub hz)) (fun z hz => hM z (hsub hz))
  let R₂ := f (x + 2 * h) - f x - (2 * h) * deriv f x -
    (1 / 2) * iteratedDeriv 2 f x * (2 * h) ^ 2
  let R₁ := f (x + h) - f x - h * deriv f x - (1 / 2) * iteratedDeriv 2 f x * h ^ 2
  have hdecomp : secondDiff f x h - iteratedDeriv 2 f x * h ^ 2 = R₂ - 2 * R₁ := by
    dsimp [secondDiff, R₂, R₁]; ring
  rw [hdecomp]
  have habs2 : |2 * h| ^ 3 = 8 * |h| ^ 3 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
  calc
    |R₂ - 2 * R₁| ≤ |R₂| + |2 * R₁| := abs_sub _ _
    _ = |R₂| + 2 * |R₁| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ M / 6 * |2 * h| ^ 3 + 2 * (M / 6 * |h| ^ 3) := by gcongr
    _ = (5 / 3) * M * |h| ^ 3 := by rw [habs2]; ring

private theorem analyticOnNhd_iteratedDeriv_cgf (η : Measure ℝ) (n : ℕ) :
    AnalyticOnNhd ℝ (iteratedDeriv n (cgf id η)) (interior (integrableExpSet id η)) := by
  rw [iteratedDeriv_eq_iterate]
  exact analyticOnNhd_cgf.iterated_deriv n

private theorem exists_iteratedDeriv_cgf_bound (η : Measure ℝ) {K : Set ℝ} (hK : IsCompact K)
    (hsub : K ⊆ interior (integrableExpSet id η)) (n : ℕ) :
    ∃ M ≥ 0, ∀ t ∈ K, |iteratedDeriv n (cgf id η) t| ≤ M := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, le_rfl, fun _ ht => False.elim ht⟩
  have hcont : ContinuousOn (fun t => |iteratedDeriv n (cgf id η) t|) K := fun t ht =>
    ((analyticOnNhd_iteratedDeriv_cgf η n t (hsub ht)).continuousAt.norm).continuousWithinAt
  obtain ⟨t₀, _, hmax⟩ := hK.exists_isMaxOn hne hcont
  exact ⟨|iteratedDeriv n (cgf id η) t₀|, abs_nonneg _, fun t ht => isMaxOn_iff.mp hmax t ht⟩

private theorem exists_exitCGFLambda_cubic_bound (b : Boundary) {u v : ℝ}
    (hJ : ∀ t ∈ Icc u v, b.TiltDomain t) :
    ∃ C > 0, ∀ {s ε : ℝ} (i j : ℕ),
      0 ≤ ε → u ≤ s → s + 2 * ε ≤ v →
      exitCGFLambda b i j s ε ≤
        (1 / 2 : ℝ) * imbalance b s i j * ε ^ 2 + C * ((i : ℝ) + (j : ℝ)) * ε ^ 3 := by
  have hμ : Icc u v ⊆ interior (integrableExpSet id (b.μ : Measure ℝ)) := fun t ht => (hJ t ht).1
  have hν : Icc (-v) (-u) ⊆ interior (integrableExpSet id (b.ν : Measure ℝ)) := fun t ht => by
    have := (hJ (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).2
    simpa using this
  obtain ⟨Mμ, hMμ0, hMμ⟩ :=
    exists_iteratedDeriv_cgf_bound (b.μ : Measure ℝ) isCompact_Icc hμ 3
  obtain ⟨Mν, hMν0, hMν⟩ :=
    exists_iteratedDeriv_cgf_bound (b.ν : Measure ℝ) isCompact_Icc hν 3
  let C : ℝ := (5 / 6) * (Mμ + Mν) + 1
  have hCpos : 0 < C := by dsimp [C]; linarith
  refine ⟨C, hCpos, fun {s ε} i j hε hus hsv => ?_⟩
  have hs_dom : b.TiltDomain s := hJ s ⟨hus, by linarith⟩
  have hsegμ : uIcc s (s + 2 * ε) ⊆ Icc u v :=
    uIcc_subset_Icc ⟨hus, by linarith⟩ ⟨by linarith, hsv⟩
  have hsegν : uIcc (-s) (-s + 2 * (-ε)) ⊆ Icc (-v) (-u) :=
    uIcc_subset_Icc ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have hdiffμ := abs_secondDiff_sub_iteratedDeriv_two_le
    (f := cgf id (b.μ : Measure ℝ)) (x := s) (h := ε) (M := Mμ)
    (fun m _ z hz => (analyticOnNhd_iteratedDeriv_cgf _ m z (hμ (hsegμ hz))).differentiableAt)
    (fun z hz => hMμ z (hsegμ hz))
  have hdiffν := abs_secondDiff_sub_iteratedDeriv_two_le
    (f := cgf id (b.ν : Measure ℝ)) (x := -s) (h := -ε) (M := Mν)
    (fun m _ z hz => (analyticOnNhd_iteratedDeriv_cgf _ m z (hν (hsegν hz))).differentiableAt)
    (fun z hz => hMν z (hsegν hz))
  rw [abs_of_nonneg hε] at hdiffμ
  rw [abs_neg, abs_of_nonneg hε] at hdiffν
  let Rμ := secondDiff (cgf id (b.μ : Measure ℝ)) s ε -
    iteratedDeriv 2 (cgf id (b.μ : Measure ℝ)) s * ε ^ 2
  let Rν := secondDiff (cgf id (b.ν : Measure ℝ)) (-s) (-ε) -
    iteratedDeriv 2 (cgf id (b.ν : Measure ℝ)) (-s) * (-ε) ^ 2
  have himb : imbalance b s i j =
      (i : ℝ) * iteratedDeriv 2 (cgf id (b.μ : Measure ℝ)) s -
        (j : ℝ) * iteratedDeriv 2 (cgf id (b.ν : Measure ℝ)) (-s) := by
    unfold imbalance
    rw [tiltVar_eq_cgf hs_dom.1, tiltVar_eq_cgf hs_dom.2]
  have hsplit : exitCGFLambda b i j s ε - (1 / 2 : ℝ) * imbalance b s i j * ε ^ 2 =
      (i : ℝ) / 2 * Rμ - (j : ℝ) / 2 * Rν := by
    rw [himb]
    dsimp [exitCGFLambda, Rμ, Rν]
    ring
  have hRμ : |Rμ| ≤ 2 * C * ε ^ 3 := hdiffμ.trans
    (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (pow_nonneg hε 3))
  have hRν : |Rν| ≤ 2 * C * ε ^ 3 := hdiffν.trans
    (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (pow_nonneg hε 3))
  have hbd : |(i : ℝ) / 2 * Rμ - (j : ℝ) / 2 * Rν| ≤ C * ((i : ℝ) + (j : ℝ)) * ε ^ 3 := calc
    |(i : ℝ) / 2 * Rμ - (j : ℝ) / 2 * Rν|
      ≤ |(i : ℝ) / 2 * Rμ| + |(j : ℝ) / 2 * Rν| := abs_sub _ _
    _ = (i : ℝ) / 2 * |Rμ| + (j : ℝ) / 2 * |Rν| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (i : ℝ) / 2 by positivity),
          abs_of_nonneg (show (0 : ℝ) ≤ (j : ℝ) / 2 by positivity)]
    _ ≤ (i : ℝ) / 2 * (2 * C * ε ^ 3) + (j : ℝ) / 2 * (2 * C * ε ^ 3) := by gcongr
    _ = C * ((i : ℝ) + (j : ℝ)) * ε ^ 3 := by ring
  linarith [(le_abs_self _).trans hbd]

/-! ## Section 3: Claim 1 — Signed positive horizontal exit bound (`eq:hit`) -/

/-- Elementary Cauchy–Schwarz inequality for nonnegative square-integrable functions. Adapted
from `lattice-growth-lean` (`ExactExit.lean`, Apache-2.0). -/
private theorem integrable_and_integral_mul_le_sqrt_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f g : Ω → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nonneg : ∀ ω, 0 ≤ f ω) (hg_nonneg : ∀ ω, 0 ≤ g ω)
    (hf2 : Integrable (fun ω => (f ω) ^ 2) P)
    (hg2 : Integrable (fun ω => (g ω) ^ 2) P)
    (hA : 0 < ∫ ω, (f ω) ^ 2 ∂P) (hB : 0 < ∫ ω, (g ω) ^ 2 ∂P) :
    Integrable (fun ω => f ω * g ω) P ∧
      (∫ ω, f ω * g ω ∂P) ≤ Real.sqrt ((∫ ω, (f ω) ^ 2 ∂P) * (∫ ω, (g ω) ^ 2 ∂P)) := by
  have hint : Integrable (fun ω => f ω * g ω) P := by
    refine ((hf2.add hg2).const_mul (1 / 2 : ℝ)).mono'
      (hf_meas.mul hg_meas).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf_nonneg ω) (hg_nonneg ω))]
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (f ω - g ω)]
  refine ⟨hint, ?_⟩
  let A := ∫ ω, (f ω) ^ 2 ∂P
  let B := ∫ ω, (g ω) ^ 2 ∂P
  let a := Real.sqrt A
  let b := Real.sqrt B
  have ha_pos : 0 < a := Real.sqrt_pos.mpr hA
  have hb_pos : 0 < b := Real.sqrt_pos.mpr hB
  have hab_pos : 0 < a * b := mul_pos ha_pos hb_pos
  have ha2 : a ^ 2 = A := Real.sq_sqrt hA.le
  have hb2 : b ^ 2 = B := Real.sq_sqrt hB.le
  have hpt (ω : Ω) :
      f ω * g ω / (a * b) ≤ (1 / 2 : ℝ) * ((f ω) ^ 2 / A + (g ω) ^ 2 / B) := by
    have hsq : 0 ≤ (f ω / a - g ω / b) ^ 2 := sq_nonneg _
    have hexpand :
        (f ω / a - g ω / b) ^ 2 =
          (f ω) ^ 2 / A + (g ω) ^ 2 / B - 2 * (f ω * g ω / (a * b)) := by
      rw [← ha2, ← hb2]
      field_simp [ha_pos.ne', hb_pos.ne']
      ring
    linarith
  have hint_rhs : Integrable (fun ω => (1 / 2 : ℝ) * ((f ω) ^ 2 / A + (g ω) ^ 2 / B)) P :=
    ((hf2.div_const A).add (hg2.div_const B)).const_mul (1 / 2 : ℝ)
  have hle := integral_mono (hint.div_const (a * b)) hint_rhs hpt
  have hrhs_eq : (∫ ω, (1 / 2 : ℝ) * ((f ω) ^ 2 / A + (g ω) ^ 2 / B) ∂P) = 1 := by
    rw [integral_const_mul, integral_add (hf2.div_const A) (hg2.div_const B),
      integral_div, integral_div]
    change (1 / 2 : ℝ) * (A / A + B / B) = 1
    rw [div_self hA.ne', div_self hB.ne']
    norm_num
  rw [integral_div, hrhs_eq] at hle
  have hmul : ∫ ω, f ω * g ω ∂P ≤ a * b := (div_le_one hab_pos).mp hle
  simpa only [a, b, A, B, ← Real.sqrt_mul hA.le] using hmul

private theorem measurable_kernel_real {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : ProbabilityTheory.Kernel α β) {s : Set β} (hs : MeasurableSet s) :
    Measurable (fun a => (κ a).real s) := by
  simpa only [measureReal_def] using (κ.measurable_coe hs).ennreal_toReal

private theorem integrable_kernel_real {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure α} [IsFiniteMeasure P] (κ : ProbabilityTheory.Kernel α β) [IsMarkovKernel κ]
    {s : Set β} (hs : MeasurableSet s) :
    Integrable (fun a => (κ a).real s) P := by
  refine Integrable.of_bound (measurable_kernel_real κ hs).aestronglyMeasurable 1 (ae_of_all _ fun a => ?_)
  rw [Real.norm_of_nonneg measureReal_nonneg, measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

private theorem integral_kernel_real_le_one {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure α) [IsProbabilityMeasure P] (κ : ProbabilityTheory.Kernel α β) [IsMarkovKernel κ]
    {s : Set β} (hs : MeasurableSet s) :
    (∫ a, (κ a).real s ∂P) ≤ 1 := by
  have hm := integral_mono (integrable_kernel_real (P := P) κ hs) (integrable_const (1 : ℝ)) fun a => by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  simpa using hm

private theorem compProd_real_snd_eq_integral {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure α) [IsProbabilityMeasure P] (κ : ProbabilityTheory.Kernel α β) [IsMarkovKernel κ]
    {s : Set β} (hs : MeasurableSet s) :
    (P.compProd κ).real (univ ×ˢ s) = ∫ a, (κ a).real s ∂P := by
  rw [measureReal_def, Measure.compProd_apply (MeasurableSet.univ.prod hs)]
  have hpre (a : α) : Prod.mk a ⁻¹' (univ ×ˢ s) = s := by ext x; simp
  simp_rw [hpre]
  have h1 : ∀ a : α, κ a s = ENNReal.ofReal ((κ a).real s) := fun a => by
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  simp_rw [h1]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_kernel_real κ hs)
      (ae_of_all _ fun _ => measureReal_nonneg),
    ENNReal.toReal_ofReal (integral_nonneg fun _ => measureReal_nonneg)]

/-- Exact CGF form of the positive horizontal exit bound for `(s + ε, -s)` vs. `(s + ε, -s - 2ε)`. -/
private theorem horizontal_exit_hit_le_cgf (src : IN01.Source) {b : Boundary} {r : Rule}
    (pc : b.PC r) {γ s ε : ℝ} (hg : Rate b r γ) (hε : 0 < ε) (hε_le : ε ≤ 2 * γ)
    (h₀ : b.TiltDomain s) (h₁ : b.TiltDomain (s + ε)) (h₂ : b.TiltDomain (s + 2 * ε))
    (i j : ℕ) :
    (∫ ω, (LAT02.inputPathKernel b r pc i j ω).real {π | 1 ≤ π.exit.1} ∂IN01.law b s (-s) i j) ≤
      Real.exp (exitCGFLambda b i j s ε) := by
  obtain ⟨ha₁, ha₂, hcoeff₁, hcoeff₂, _, hε2_mem⟩ :=
    IN01.exit_parameters hg hε hε_le h₀ h₁ h₂
  have hsμ : s ∈ integrableExpSet id (b.μ : Measure ℝ) := interior_subset h₀.1
  have hsν : -s ∈ integrableExpSet id (b.ν : Measure ℝ) := interior_subset h₀.2
  -- Step 1: Path ordering from `(s, -s)` to `(s + ε, -s)`.
  have hord := (LAT02.annealed_exit_tail_order pc i j (by linarith : s ≤ s + ε) (le_rfl : -s ≤ -s)
    hsμ hsν ha₁.bottom ha₁.left (1 : ℝ)).1
  have hset : ({π : LAT02.UpRightPath i j | (1 : ℝ) ≤ (π.exit.1 : ℝ)} : Set _) =
      {π | 1 ≤ π.exit.1} := by
    ext π; exact_mod_cast Iff.rfl
  rw [hset] at hord
  -- Step 2: Pull back to `uniformInputLaw i j` via `coupleInput_measurePreserving`.
  have hmp₁ := LAT02.coupleInput_measurePreserving b ha₁.bottom ha₁.left i j
  have hmp₂ := LAT02.coupleInput_measurePreserving b ha₂.bottom ha₂.left i j
  have hmeas_q : Measurable (fun ω : IN01.Input i j =>
      (LAT02.inputPathKernel b r pc i j ω).real {π | 1 ≤ π.exit.1}) :=
    measurable_kernel_real _ MeasurableSet.of_discrete
  have hpull :
      (∫ ω, (LAT02.inputPathKernel b r pc i j ω).real {π | 1 ≤ π.exit.1} ∂IN01.law b (s + ε) (-s) i j) =
      ∫ ω, (LAT02.inputPathKernel b r pc i j (LAT02.coupleInput b (s + ε) (-s) i j ω)).real
        {π | 1 ≤ π.exit.1} ∂LAT02.uniformInputLaw i j := by
    rw [← hmp₁.map_eq, integral_map hmp₁.measurable.aemeasurable hmeas_q.aestronglyMeasurable]
  -- Step 3: Exponential horizontal exit comparison at exponent `ε / 2` on `GoodUniformInput`.
  let H₁ : IN01.Input i j → ℝ :=
    fun ω => IN01.fieldAt r (LAT02.coupleInput b (s + ε) (-s) i j ω) i j
  let H₂ : IN01.Input i j → ℝ :=
    fun ω => IN01.fieldAt r (LAT02.coupleInput b (s + ε) (-s - 2 * ε) i j ω) i j
  have hae : ∀ᵐ ω ∂LAT02.uniformInputLaw i j,
      (LAT02.inputPathKernel b r pc i j (LAT02.coupleInput b (s + ε) (-s) i j ω)).real
        {π | 1 ≤ π.exit.1} ≤ Real.exp ((ε / 2) * (H₂ ω - H₁ ω)) := by
    filter_upwards [LAT02.ae_goodUniformInput pc i j] with ω hω
    exact LAT02.input_exp_exit_horizontal pc hg hε2_mem
      (fun k => LAT02.lowerQuantile_expTilt_mem_supp _ ha₁.bottom (hω.1 k))
      (fun k => LAT02.lowerQuantile_expTilt_mem_supp _ ha₁.left (hω.2.1 k))
      (fun k => LAT02.lowerQuantile_expTilt_mem_supp _ ha₂.bottom (hω.1 k))
      (fun k => LAT02.lowerQuantile_expTilt_mem_supp _ ha₂.left (hω.2.1 k))
      hω.2.2 rfl (fun _ => le_rfl)
  -- Step 4: Cauchy–Schwarz + `IN01.mixed` and `IN01.mixed_integrable`.
  let f : IN01.Input i j → ℝ := fun ω => Real.exp ((ε / 2) * H₂ ω)
  let g : IN01.Input i j → ℝ := fun ω => Real.exp (-(ε / 2) * H₁ ω)
  have hf_meas : Measurable f :=
    Real.measurable_exp.comp (measurable_const.mul ((IN01.fieldAt_meas r i j).comp hmp₂.measurable))
  have hg_meas : Measurable g :=
    Real.measurable_exp.comp (measurable_const.mul ((IN01.fieldAt_meas r i j).comp hmp₁.measurable))
  have hf_sq : (fun ω => (f ω) ^ 2) = fun ω => Real.exp (-((s + ε) + (-s - 2 * ε)) * H₂ ω) := by
    funext ω; dsimp [f]; rw [hcoeff₂, sq, ← Real.exp_add]; congr 1; ring
  have hg_sq : (fun ω => (g ω) ^ 2) = fun ω => Real.exp (-((s + ε) + (-s)) * H₁ ω) := by
    funext ω; dsimp [g]; rw [hcoeff₁, sq, ← Real.exp_add]; congr 1; ring
  have hf2_int : Integrable (fun ω => (f ω) ^ 2) (LAT02.uniformInputLaw i j) := by
    rw [hf_sq]
    exact hmp₂.integrable_comp_of_integrable (IN01.mixed_integrable src pc ha₂ i j)
  have hg2_int : Integrable (fun ω => (g ω) ^ 2) (LAT02.uniformInputLaw i j) := by
    rw [hg_sq]
    exact hmp₁.integrable_comp_of_integrable (IN01.mixed_integrable src pc ha₁ i j)
  have hf2_val : (∫ ω, (f ω) ^ 2 ∂LAT02.uniformInputLaw i j) =
      Real.exp (IN01.exponent b (s + ε) (-s - 2 * ε) i j) := by
    rw [hf_sq]
    have hme : Measurable (fun ω : IN01.Input i j =>
        Real.exp (-((s + ε) + (-s - 2 * ε)) * IN01.fieldAt r ω i j)) :=
      Real.measurable_exp.comp (measurable_const.mul (IN01.fieldAt_meas r i j))
    rw [← IN01.mixed src pc ha₂ i j, ← hmp₂.map_eq,
      integral_map hmp₂.measurable.aemeasurable hme.aestronglyMeasurable]
  have hg2_val : (∫ ω, (g ω) ^ 2 ∂LAT02.uniformInputLaw i j) =
      Real.exp (IN01.exponent b (s + ε) (-s) i j) := by
    rw [hg_sq]
    have hme : Measurable (fun ω : IN01.Input i j =>
        Real.exp (-((s + ε) + (-s)) * IN01.fieldAt r ω i j)) :=
      Real.measurable_exp.comp (measurable_const.mul (IN01.fieldAt_meas r i j))
    rw [← IN01.mixed src pc ha₁ i j, ← hmp₁.map_eq,
      integral_map hmp₁.measurable.aemeasurable hme.aestronglyMeasurable]
  obtain ⟨hint_fg, hcs⟩ := integrable_and_integral_mul_le_sqrt_nonneg hf_meas hg_meas
    (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le) hf2_int hg2_int
    (hf2_val ▸ Real.exp_pos _) (hg2_val ▸ Real.exp_pos _)
  have hfg : (fun ω => f ω * g ω) = fun ω => Real.exp ((ε / 2) * (H₂ ω - H₁ ω)) := by
    funext ω; dsimp [f, g]; rw [← Real.exp_add]; congr 1; ring
  rw [hfg] at hint_fg hcs
  have := ha₁.probability i j
  have hint_q : Integrable (fun ω =>
      (LAT02.inputPathKernel b r pc i j (LAT02.coupleInput b (s + ε) (-s) i j ω)).real
        {π | 1 ≤ π.exit.1}) (LAT02.uniformInputLaw i j) :=
    hmp₁.integrable_comp_of_integrable
      (integrable_kernel_real (LAT02.inputPathKernel b r pc i j) MeasurableSet.of_discrete)
  have hmono := integral_mono_ae hint_q hint_fg hae
  refine (hord.trans (hpull.trans_le (hmono.trans hcs))).trans_eq ?_
  rw [hf2_val, hg2_val, ← Real.exp_add]
  have hexp_eq :
      IN01.exponent b (s + ε) (-s - 2 * ε) i j + IN01.exponent b (s + ε) (-s) i j =
        2 * exitCGFLambda b i j s ε := by
    unfold IN01.exponent exitCGFLambda secondDiff
    rw [show -(-s - 2 * ε) = s + 2 * ε by ring, show -(s + ε) = -s - ε by ring,
      show - -s = s by ring, show -s + 2 * (-ε) = -s - 2 * ε by ring,
      show -s + (-ε) = -s - ε by ring]
    ring
  rw [hexp_eq, show (2 : ℝ) * exitCGFLambda b i j s ε =
      exitCGFLambda b i j s ε + exitCGFLambda b i j s ε by ring,
    Real.exp_add, ← sq, Real.sqrt_sq (Real.exp_pos _).le]

/-- **Claim 1 of LAT-03 (`eq:hit`)**: signed positive horizontal exit bound uniform on any compact
interval `[lo, hi] ⊆ {t | b.TiltDomain t}`. Stated in exponential form so probability zero is
handled directly. -/
theorem horizontal_exit_hit_le (src : IN01.Source) {b : Boundary} {r : Rule} (pc : b.PC r)
    {lo hi : ℝ} (hord : lo ≤ hi) (hdom : ∀ t ∈ Icc lo hi, b.TiltDomain t) :
    ∃ ε₀ > 0, ∃ C > 0,
      ∀ s ∈ Icc lo hi, ∀ ε ∈ Ioc 0 ε₀, ∀ i j : ℕ, 1 ≤ i + j →
        (∫ ω, (LAT02.inputPathKernel b r pc i j ω).real {π | 1 ≤ π.exit.1} ∂IN01.law b s (-s) i j) ≤
          Real.exp ((1 / 2 : ℝ) * imbalance b s i j * ε ^ 2 + C * ((i : ℝ) + (j : ℝ)) * ε ^ 3) := by
  obtain ⟨δ, hδ, hJ⟩ := tiltDomain_margin b hord hdom
  obtain ⟨γ, hg⟩ := pc.rate
  obtain ⟨C, hC, hcub⟩ := exists_exitCGFLambda_cubic_bound b hJ
  let ε₀ : ℝ := min δ (2 * γ)
  have hε₀ : 0 < ε₀ := lt_min hδ (mul_pos (by norm_num) hg.pos)
  refine ⟨ε₀, hε₀, C, hC, fun s hs ε hε i j _ => ?_⟩
  have hε_δ : ε ≤ δ := hε.2.trans (min_le_left _ _)
  have hε_2γ : ε ≤ 2 * γ := hε.2.trans (min_le_right _ _)
  have h₀ : b.TiltDomain s := hdom s hs
  have h₁ : b.TiltDomain (s + ε) := hJ (s + ε) ⟨by linarith [hs.1, hε.1], by linarith [hs.2]⟩
  have h₂ : b.TiltDomain (s + 2 * ε) := hJ (s + 2 * ε) ⟨by linarith [hs.1, hε.1], by linarith [hs.2]⟩
  exact (horizontal_exit_hit_le_cgf src pc hg hε.1 hε_2γ h₀ h₁ h₂ i j).trans
    (Real.exp_le_exp.mpr (hcub i j hε.1.le (by linarith [hs.1]) (by linarith [hs.2])))

/-! ## Section 4: Reflected choice at ties and vertical exit bound -/

/-- Exact comparison between the reflected one-sided slope `reflectedRoute` (`1 - p(-w)`) and the
canonical right-sided slope `route` on `(swapBoundary b, swapRule r)`: they coincide at any finite
endpoint of `-b.I`, and in the interior the left derivative is at most the right derivative. -/
theorem reflectedRoute_le_swapRoute {b : Boundary} {r : Rule} (pc : b.PC r)
    {u w : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hw : w ∈ (LAT02.swapBoundary b).I) :
    LAT02.reflectedRoute b r pc (u, w) ≤
      LAT02.route (LAT02.swapBoundary b) (LAT02.swapRule r) (LAT02.PC.swap pc) (u, w) := by
  let b' := LAT02.swapBoundary b
  let r' := LAT02.swapRule r
  let pc' := LAT02.PC.swap pc
  let p₁ := (LAT02.reflectedRoute b r pc (u, w)).val
  let p₂ := (LAT02.route b' r' pc' (u, w)).val
  change p₁ ≤ p₂
  have hd₁ := LAT02.reflectedRoute_hasDerivWithinAt pc hu hw
  have hd₂ := LAT02.route_hasDerivWithinAt pc' hu hw
  have hnt := LAT02.nontrivial_I b'
  by_cases hleast : IsLeast b'.I w
  · have hnotmax : ¬ IsGreatest b'.I w := by
      intro hmax
      obtain ⟨y, hy, hne⟩ := hnt.exists_ne w
      exact hne (le_antisymm (hmax.2 hy) (hleast.2 hy))
    rw [ite_eq_left hleast] at hd₁
    rw [ite_eq_right hnotmax] at hd₂
    exact ((hd₁.derivWithin (uniqueDiffWithinAt_Ioi w)).symm.trans
      (hd₂.derivWithin (uniqueDiffWithinAt_Ioi w))).le
  · by_cases hmax : IsGreatest b'.I w
    · rw [ite_eq_right hleast] at hd₁
      rw [ite_eq_left hmax] at hd₂
      exact ((hd₁.derivWithin (uniqueDiffWithinAt_Iio w)).symm.trans
        (hd₂.derivWithin (uniqueDiffWithinAt_Iio w))).le
    · obtain ⟨z, hz, hlt⟩ : ∃ z ∈ b'.I, w < z := by
        by_contra! hle
        exact hmax ⟨hw, hle⟩
      rw [ite_eq_right hmax] at hd₂
      have ht : Tendsto (slope (r'.θ u) w) (𝓝[>] w) (𝓝 p₂) := by
        simpa only [hasDerivWithinAt_iff_tendsto_slope,
          sdiff_singleton_eq_self (show w ∉ Ioi w from fun h => lt_irrefl w h)] using hd₂
      refine ge_of_tendsto ht ?_
      filter_upwards [Ioo_mem_nhdsGT hlt] with t ht'
      have ht_mem : t ∈ b'.I := pc'.interval.out hw hz ⟨ht'.1.le, ht'.2.le⟩
      have hsup := LAT02.reflectedRoute_supporting pc hu hw ht_mem
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr ht'.1)]
      linarith

private theorem quenchedPathMeasure_congr_rect {q q' : LAT02.TransitionField} {m n : ℕ}
    (h : ∀ i < m, ∀ j < n, q i j = q' i j) :
    LAT02.quenchedPathMeasure q m n = LAT02.quenchedPathMeasure q' m n := by
  refine Measure.ext_of_singleton fun π => ?_
  rw [LAT02.quenchedPathMeasure_singleton, LAT02.quenchedPathMeasure_singleton]
  congr 1
  have hwt : ∀ {a c : ℕ} (p : LAT02.UpRightPath a c), a ≤ m → c ≤ n → p.weight q = p.weight q' := by
    intro a c p ha hc
    induction p with
    | origin => rfl
    | @east a c p ih =>
      cases c with
      | zero => simpa [LAT02.UpRightPath.weight, LAT02.UpRightPath.edgeWeights] using ih (by omega) (by omega)
      | succ c =>
        simp only [LAT02.UpRightPath.weight, LAT02.UpRightPath.edgeWeights, List.prod_cons]
        rw [h a (by omega) c (by omega)]
        exact congrArg ((1 - _) * ·) (ih (by omega) (by omega))
    | @north a c p ih =>
      cases a with
      | zero => simpa [LAT02.UpRightPath.weight, LAT02.UpRightPath.edgeWeights] using ih (by omega) (by omega)
      | succ a =>
        simp only [LAT02.UpRightPath.weight, LAT02.UpRightPath.edgeWeights, List.prod_cons]
        rw [h a (by omega) c (by omega)]
        exact congrArg (_ * ·) (ih (by omega) (by omega))
  exact hwt π le_rfl le_rfl

private theorem swapInput_measurePreserving (b : Boundary) {a c : ℝ}
    (ha : a ∈ integrableExpSet id (b.μ : Measure ℝ))
    (hc : c ∈ integrableExpSet id (b.ν : Measure ℝ)) (m n : ℕ) :
    MeasurePreserving (LAT02.swapInput (m := m) (n := n))
      (IN01.law b a c m n) (IN01.law (LAT02.swapBoundary b) c a n m) := by
  have := expTilt_probability ha
  have := expTilt_probability hc
  let μ₁ := Stationary.iid (Fin m) (expTilt (b.μ : Measure ℝ) a)
  let ν₁ := Stationary.iid (Fin n) (expTilt (b.ν : Measure ℝ) c)
  let U₁ := Stationary.iid (Fin m × Fin n) Boundary.uniform
  let U₂ := Stationary.iid (Fin n × Fin m) Boundary.uniform
  have : IsProbabilityMeasure μ₁ := by unfold μ₁ Stationary.iid; infer_instance
  have : IsProbabilityMeasure ν₁ := by unfold ν₁ Stationary.iid; infer_instance
  have : IsProbabilityMeasure U₁ := by unfold U₁ Stationary.iid; infer_instance
  have : IsProbabilityMeasure U₂ := by unfold U₂ Stationary.iid; infer_instance
  have hswap12 : MeasurePreserving
      (fun p : (Fin m → ℝ) × (Fin n → ℝ) × (Fin m × Fin n → ℝ) => (p.2.1, p.1, p.2.2))
      (μ₁.prod (ν₁.prod U₁)) (ν₁.prod (μ₁.prod U₁)) :=
    (measurePreserving_prodAssoc ν₁ μ₁ U₁).comp
      ((Measure.measurePreserving_swap.prod (MeasurePreserving.id U₁)).comp
        ((measurePreserving_prodAssoc μ₁ ν₁ U₁).symm MeasurableEquiv.prodAssoc))
  have htr : MeasurePreserving
      (fun u : Fin m × Fin n → ℝ => fun p : Fin n × Fin m => u (p.2, p.1)) U₁ U₂ :=
    ⟨Measurable.of_eval fun _ => measurable_pi_apply _,
      Measure.map_infinitePi_infinitePi_of_inj (P := fun _ => Boundary.uniform)
        (Equiv.prodComm (Fin n) (Fin m)).injective⟩
  have hcomp := ((MeasurePreserving.id ν₁).prod ((MeasurePreserving.id μ₁).prod htr)).comp hswap12
  exact hcomp

/-- Signed positive vertical exit bound, obtained by reflecting the path law via
`LAT02.map_reflect_inputPathKernel`, dominating `reflectedRoute` by `route` on
`(swapBoundary b, swapRule r)` at every gap (including ties), and invoking
`horizontal_exit_hit_le`. -/
theorem vertical_exit_hit_le (src : IN01.Source) {b : Boundary} {r : Rule} (pc : b.PC r)
    {lo hi : ℝ} (hord : lo ≤ hi) (hdom : ∀ t ∈ Icc lo hi, b.TiltDomain t) :
    ∃ ε₀ > 0, ∃ C > 0,
      ∀ s ∈ Icc lo hi, ∀ ε ∈ Ioc 0 ε₀, ∀ i j : ℕ, 1 ≤ i + j →
        (∫ ω, (LAT02.inputPathKernel b r pc i j ω).real {π | 1 ≤ π.exit.2} ∂IN01.law b s (-s) i j) ≤
          Real.exp (-(1 / 2 : ℝ) * imbalance b s i j * ε ^ 2 + C * ((i : ℝ) + (j : ℝ)) * ε ^ 3) := by
  have hdom' : ∀ t ∈ Icc (-hi) (-lo), (LAT02.swapBoundary b).TiltDomain t := fun t ht => by
    have h := hdom (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    exact ⟨by simpa [LAT02.swapBoundary] using h.2, by simpa [LAT02.swapBoundary] using h.1⟩
  obtain ⟨ε₀, hε₀, C, hC, hhit⟩ :=
    horizontal_exit_hit_le src (LAT02.PC.swap pc) (by linarith : -hi ≤ -lo) hdom'
  refine ⟨ε₀, hε₀, C, hC, fun s hs ε hε i j hij => ?_⟩
  have hs_dom : b.TiltDomain s := hdom s hs
  have hsμ : s ∈ integrableExpSet id (b.μ : Measure ℝ) := interior_subset hs_dom.1
  have hsν : -s ∈ integrableExpSet id (b.ν : Measure ℝ) := interior_subset hs_dom.2
  have := (IN01.admissible_of_interior (b := -s) hs_dom (by simpa using hs_dom)).probability i j
  have hs_dom' : (LAT02.swapBoundary b).TiltDomain (-s) :=
    hdom' (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have := (IN01.admissible_of_interior (b := s) hs_dom' (by simpa using hs_dom')).probability j i
  have hmp_c := LAT02.coupleInput_measurePreserving b hsμ hsν i j
  have hmp_sw := swapInput_measurePreserving b hsμ hsν i j
  -- Rewrite vertical exit probability as reflected horizontal exit probability.
  have hrefl (ω : IN01.Input i j) :
      (LAT02.inputPathKernel b r pc i j ω).real {π | 1 ≤ π.exit.2} =
      (LAT02.quenchedPathMeasure (LAT02.inputTransitionReflected b r pc (LAT02.swapInput ω)) j i).real
        {π | 1 ≤ π.exit.1} := by
    rw [← LAT02.map_reflect_inputPathKernel b r pc ω, measureReal_def, measureReal_def,
      Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
    congr 2
    ext π
    simp [LAT02.UpRightPath.exit_reflect]
  -- Pointwise domination on `GoodUniformInput` using `reflectedRoute_le_swapRoute`.
  have hae_le : ∀ᵐ ω ∂LAT02.uniformInputLaw i j,
      (LAT02.quenchedPathMeasure
          (LAT02.inputTransitionReflected b r pc (LAT02.swapInput (LAT02.coupleInput b s (-s) i j ω)))
          j i).real {π | 1 ≤ π.exit.1} ≤
      (LAT02.inputPathKernel (LAT02.swapBoundary b) (LAT02.swapRule r) (LAT02.PC.swap pc) j i
          (LAT02.swapInput (LAT02.coupleInput b s (-s) i j ω))).real {π | 1 ≤ π.exit.1} := by
    filter_upwards [LAT02.ae_goodUniformInput pc i j] with ω hω
    let ω₀ := LAT02.coupleInput b s (-s) i j ω
    let ω' := LAT02.swapInput ω₀
    have hgaps := LAT02.fieldAt_gaps_mem pc (ω := ω₀)
      (fun k => LAT02.lowerQuantile_expTilt_mem_supp _ hsμ (hω.1 k))
      (fun k => LAT02.lowerQuantile_expTilt_mem_supp _ hsν (hω.2.1 k))
      hω.2.2
    let q₁ : LAT02.TransitionField := fun a c =>
      if a < j ∧ c < i then LAT02.inputTransitionReflected b r pc ω' a c else 0
    have hq₁_eq : LAT02.quenchedPathMeasure (LAT02.inputTransitionReflected b r pc ω') j i =
        LAT02.quenchedPathMeasure q₁ j i :=
      quenchedPathMeasure_congr_rect fun a ha c hc => by simp [q₁, ha, hc]
    have hq₁_le : ∀ a c, q₁ a c ≤
        LAT02.inputTransition (LAT02.swapBoundary b) (LAT02.swapRule r) (LAT02.PC.swap pc) ω' a c := by
      intro a c
      by_cases hac : a < j ∧ c < i
      · simp only [q₁, ite_eq_left hac, LAT02.inputTransitionReflected, LAT02.inputTransition,
          LAT02.quadrantTransition, dite_eq_left hac]
        have hu : ω'.2.2 (⟨a, hac.1⟩, ⟨c, hac.2⟩) ∈ Ioo (0 : ℝ) 1 :=
          (hω.2.2 (⟨c, hac.2⟩, ⟨a, hac.1⟩)).1
        have hgap : IN01.fieldAt (LAT02.swapRule r) ω' (a + 1) c -
            IN01.fieldAt (LAT02.swapRule r) ω' a (c + 1) ∈ (LAT02.swapBoundary b).I := by
          rw [LAT02.fieldAt_swapInput r ω₀ (by omega) (by omega),
            LAT02.fieldAt_swapInput r ω₀ (by omega) (by omega),
            LAT02.swapBoundary_I, Set.mem_neg, neg_sub]
          exact hgaps c hac.2 a hac.1
        exact reflectedRoute_le_swapRoute pc hu hgap
      · simp only [q₁, ite_eq_right hac]
        exact (LAT02.inputTransition (LAT02.swapBoundary b) (LAT02.swapRule r)
          (LAT02.PC.swap pc) ω' a c).property.1
    rw [hq₁_eq]
    have hord := (LAT02.quenched_exit_tail_order hq₁_le j i (1 : ℝ)).1
    have hset : ({π : LAT02.UpRightPath j i | (1 : ℝ) ≤ (π.exit.1 : ℝ)} : Set _) =
        {π | 1 ≤ π.exit.1} := by ext π; exact_mod_cast Iff.rfl
    simpa only [hset, LAT02.inputPathKernel_apply] using hord
  have hmeas_lhs : Measurable (fun ω : IN01.Input i j =>
      (LAT02.inputPathKernel b r pc i j ω).real {π | 1 ≤ π.exit.2}) :=
    measurable_kernel_real _ MeasurableSet.of_discrete
  have hmeas_rhs : Measurable (fun ω : IN01.Input j i =>
      (LAT02.inputPathKernel (LAT02.swapBoundary b) (LAT02.swapRule r) (LAT02.PC.swap pc) j i ω).real
        {π | 1 ≤ π.exit.1}) :=
    measurable_kernel_real _ MeasurableSet.of_discrete
  have hle_swap :
      (∫ ω, (LAT02.inputPathKernel b r pc i j ω).real {π | 1 ≤ π.exit.2} ∂IN01.law b s (-s) i j) ≤
      (∫ ω, (LAT02.inputPathKernel (LAT02.swapBoundary b) (LAT02.swapRule r) (LAT02.PC.swap pc) j i ω).real
        {π | 1 ≤ π.exit.1} ∂IN01.law (LAT02.swapBoundary b) (-s) s j i) := by
    rw [← hmp_c.map_eq, integral_map hmp_c.measurable.aemeasurable hmeas_lhs.aestronglyMeasurable]
    rw [← hmp_sw.map_eq, ← hmp_c.map_eq, Measure.map_map hmp_sw.measurable hmp_c.measurable,
      integral_map (hmp_sw.measurable.comp hmp_c.measurable).aemeasurable hmeas_rhs.aestronglyMeasurable]
    refine integral_mono_ae
      (hmp_c.integrable_comp_of_integrable
        (integrable_kernel_real (LAT02.inputPathKernel b r pc i j) MeasurableSet.of_discrete))
      ((hmp_sw.comp hmp_c).integrable_comp_of_integrable
        (integrable_kernel_real
          (LAT02.inputPathKernel (LAT02.swapBoundary b) (LAT02.swapRule r) (LAT02.PC.swap pc) j i)
          MeasurableSet.of_discrete)) ?_
    filter_upwards [hae_le] with ω hω
    simpa only [Function.comp_apply, hrefl] using hω
  have hbound := hhit (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ ε hε j i (by omega)
  simp only [neg_neg] at hbound
  refine hle_swap.trans (hbound.trans_eq ?_)
  rw [imbalance_swap b s i j]
  congr 1
  ring

/-! ## Section 5: Quadrant translation and Claim 2 (`eq:axis`) -/

private def shiftTransitionField (q : LAT02.TransitionField) (k l : ℕ) : LAT02.TransitionField :=
  fun i j => q (k + i) (l + j)

private theorem exit_bounds {m n : ℕ} (π : LAT02.UpRightPath m n) :
    π.exit.1 ≤ m ∧ π.exit.2 ≤ n := by
  rcases π.exit_on_axes with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-- Pathwise horizontal translation of the first-hit coordinate under `drawPath`. -/
private theorem drawPath_exit_fst_sub (q : LAT02.TransitionField) (k m n : ℕ) (u : ℕ → ℝ) :
    (LAT02.drawPath q (k + m) n u).exit.1 - k =
      (LAT02.drawPath (shiftTransitionField q k 0) m n u).exit.1 := by
  cases m with
  | zero =>
    simp only [Nat.add_zero, LAT02.drawPath, LAT02.UpRightPath.exit_left]
    exact Nat.sub_eq_zero_of_le (exit_bounds (LAT02.drawPath q k n u)).1
  | succ m =>
    cases n with
    | zero =>
      simp only [LAT02.drawPath, Nat.add_succ, LAT02.UpRightPath.exit_bottom]
      omega
    | succ n =>
      have hq : shiftTransitionField q k 0 m n = q (k + m) n := by
        simp [shiftTransitionField]
      simp only [Nat.add_succ]
      by_cases hu : u 0 < (q (k + m) n).val
      · have hu' : u 0 < (shiftTransitionField q k 0 m n).val := by rwa [hq]
        simp only [LAT02.drawPath, ite_eq_left hu, ite_eq_left hu', LAT02.UpRightPath.exit]
        exact drawPath_exit_fst_sub q k (m + 1) n (fun t => u (t + 1))
      · have hu' : ¬ u 0 < (shiftTransitionField q k 0 m n).val := by rwa [hq]
        simp only [LAT02.drawPath, ite_eq_right hu, ite_eq_right hu', LAT02.UpRightPath.exit]
        exact drawPath_exit_fst_sub q k m (n + 1) (fun t => u (t + 1))
termination_by m + n

private theorem quenched_exit_fst_shift_eq (q : LAT02.TransitionField) (k m n : ℕ)
    {w : ℕ} (hw : 1 ≤ w) :
    (LAT02.quenchedPathMeasure q (k + m) n).real {π | k + w ≤ π.exit.1} =
      (LAT02.quenchedPathMeasure (shiftTransitionField q k 0) m n).real {π | w ≤ π.exit.1} := by
  have h1 := LAT02.drawPath_hasLaw q (k + m) n
  have h2 := LAT02.drawPath_hasLaw (shiftTransitionField q k 0) m n
  rw [← h1.measureReal_eq MeasurableSet.of_discrete, ← h2.measureReal_eq MeasurableSet.of_discrete]
  congr 1
  ext u
  simp only [Set.mem_ofPred_eq]
  have hsub := drawPath_exit_fst_sub q k m n u
  omega

/-- Extract the translated quadrant input based at `(k, 0)` inside a `(k + m) × n` rectangle. -/
private def shiftInput (r : Rule) (k m n : ℕ) (ω : IN01.Input (k + m) n) : IN01.Input m n :=
  (fun i => ω.1 ⟨k + i.val, by omega⟩,
   fun j => IN01.fieldAt r ω k (j.val + 1) - IN01.fieldAt r ω k j.val,
   fun p => ω.2.2 (⟨k + p.1.val, by omega⟩, p.2))

private theorem fieldAt_shiftInput (r : Rule) (k m n : ℕ) (ω : IN01.Input (k + m) n)
    {i j : ℕ} (hi : i ≤ m) (hj : j ≤ n) :
    IN01.fieldAt r (shiftInput r k m n ω) i j =
      IN01.fieldAt r ω (k + i) j - IN01.fieldAt r ω k 0 := by
  have h0 := IN01.solves_fieldAt r ω
  have hs : IN01.Solves r (shiftInput r k m n ω)
      (fun a c => IN01.fieldAt r ω (k + a) c - IN01.fieldAt r ω k 0) := by
    refine ⟨by simp, fun i' => ?_, fun j' => ?_, fun i' j' => ?_⟩
    · have hb := h0.bottom ⟨k + i'.val, by omega⟩
      dsimp only [shiftInput]
      rw [show k + (i'.val + 1) = k + i'.val + 1 by omega, hb]
      ring
    · dsimp only [shiftInput]
      simp only [Nat.add_zero]
      ring
    · have hc := h0.cell ⟨k + i'.val, by omega⟩ j'
      dsimp only [shiftInput]
      rw [show k + (i'.val + 1) = k + i'.val + 1 by omega, hc]
      have hsub : (IN01.fieldAt r ω (k + i'.val + 1) j'.val - IN01.fieldAt r ω k 0) -
          (IN01.fieldAt r ω (k + i'.val) (j'.val + 1) - IN01.fieldAt r ω k 0) =
          IN01.fieldAt r ω (k + i'.val + 1) j'.val - IN01.fieldAt r ω (k + i'.val) (j'.val + 1) := by
        ring
      rw [hsub]
      ring
  exact (IN01.solves_fieldAt r (shiftInput r k m n ω)).unique hs hi hj

/-- Stationarity of the translated quadrant input via `LAT01.staircase_route` and
`LAT01.route_law`, sweeping the `k × n` left block while keeping the remaining bottom edges and
strictly interior marks independent. -/
private theorem shiftInput_measurePreserving {b : Boundary} {r : Rule} (pc : b.PC r)
    {s : ℝ} (hs : b.TiltDomain s) (k m n : ℕ) :
    MeasurePreserving (shiftInput r k m n)
      (IN01.law b s (-s) (k + m) n) (IN01.law b s (-s) m n) := by
  let bt := b.tilt hs
  have hlaw (a c : ℕ) : IN01.law b s (-s) a c = LAT01.baseLaw bt a c := rfl
  rw [hlaw (k + m) n, hlaw m n]
  let u : Fin (k + m) → ℕ := fun i => if i.val < k then n else 0
  have hu : Antitone u := by
    intro i₁ i₂ hle
    dsimp only [u]
    split_ifs <;> omega
  have hn : ∀ i, u i ≤ n := fun i => by dsimp [u]; split_ifs <;> omega
  have hr := LAT01.staircase_route u hu hn
  have hroute := LAT01.route_law (F := IN01.fieldAt r) (X := id)
    (pc.tilt hs).toConditionalQuantile (MeasurePreserving.id _) (IN01.solves_fieldAt r) hr
  let S := Finset.univ.filter (fun p : Fin (k + m) × Fin n => p.2.val < u p.1)
  have hprojH : MeasurePreserving
      (fun x : Fin (k + m) → ℝ => fun i : Fin m => x ⟨k + i.val, by omega⟩)
      (Stationary.iid (Fin (k + m)) (bt.μ : Measure ℝ))
      (Stationary.iid (Fin m) (bt.μ : Measure ℝ)) :=
    ⟨Measurable.of_eval fun _ => measurable_pi_apply _,
      Measure.map_infinitePi_infinitePi_of_inj (P := fun _ => (bt.μ : Measure ℝ))
        (fun i₁ i₂ h => Fin.ext (by
          have := congrArg Fin.val h; dsimp at this; omega))⟩
  have hnotmem (p : Fin m × Fin n) : (⟨k + p.1.val, by omega⟩, p.2) ∉ S := by
    simp [S, u]
  let emb : Fin m × Fin n → {z : Fin (k + m) × Fin n // z ∉ S} :=
    fun p => ⟨(⟨k + p.1.val, by omega⟩, p.2), hnotmem p⟩
  have hemb_inj : Function.Injective emb := by
    intro p₁ p₂ h
    have hv := congrArg Subtype.val h
    have h1 := congrArg (fun z : Fin (k + m) × Fin n => z.1.val) hv
    have h2 := congrArg Prod.snd hv
    dsimp [emb] at h1 h2
    exact Prod.ext (Fin.ext (by omega)) h2
  have hprojU : MeasurePreserving
      (fun w : {z : Fin (k + m) × Fin n // z ∉ S} → ℝ => fun p : Fin m × Fin n => w (emb p))
      (Stationary.iid {z : Fin (k + m) × Fin n // z ∉ S} Boundary.uniform)
      (Stationary.iid (Fin m × Fin n) Boundary.uniform) :=
    ⟨Measurable.of_eval fun _ => measurable_pi_apply _,
      Measure.map_infinitePi_infinitePi_of_inj (P := fun _ => Boundary.uniform) hemb_inj⟩
  have hreassoc : MeasurePreserving
      (fun p : ((Fin m → ℝ) × (Fin n → ℝ)) × (Fin m × Fin n → ℝ) => (p.1.1, p.1.2, p.2))
      (((Stationary.iid (Fin m) (bt.μ : Measure ℝ)).prod
          (Stationary.iid (Fin n) (bt.ν : Measure ℝ))).prod
        (Stationary.iid (Fin m × Fin n) Boundary.uniform))
      (LAT01.baseLaw bt m n) :=
    measurePreserving_prodAssoc _ _ _
  have hcomp := hreassoc.comp (((hprojH.prod (MeasurePreserving.id _)).prod hprojU).comp hroute)
  convert hcomp using 1
  funext ω
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · funext i
    dsimp only [Function.comp_apply, Prod.map, id_eq, shiftInput, LAT01.edges, u]
    have hge : ¬ (k + i.val < k) := by omega
    simp only [hge, ↓reduceIte]
    rw [(IN01.solves_fieldAt r ω).bottom ⟨k + i.val, by omega⟩, add_sub_cancel_left]
  · funext j
    dsimp only [Function.comp_apply, Prod.map, id_eq, shiftInput, LAT01.edges]
    have hcard : (Finset.univ.filter (fun i : Fin (k + m) => j.val < u i)).card = k := by
      have hfilt : Finset.univ.filter (fun i : Fin (k + m) => j.val < u i) =
          Finset.univ.filter (fun i : Fin (k + m) => i.val < k) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, u]
        split_ifs with hlt
        · exact iff_of_true j.isLt hlt
        · exact iff_of_false (Nat.not_lt_zero _) hlt
      rw [hfilt]
      let f : Fin k ↪ Fin (k + m) := ⟨fun a => ⟨a.val, by omega⟩,
        fun a₁ a₂ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      have himg : Finset.univ.filter (fun i : Fin (k + m) => i.val < k) = Finset.univ.map f := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f]
        exact ⟨fun h => ⟨⟨i.val, h⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ => ha ▸ a.isLt⟩
      rw [himg, Finset.card_map, Finset.card_fin]
    rw [hcard]

/-- Exact equality of annealed horizontal exit probabilities under translating the quadrant
apex horizontally by `k` steps. -/
theorem horizontal_exit_shift_eq {b : Boundary} {r : Rule} (pc : b.PC r)
    {s : ℝ} (hs : b.TiltDomain s) (k m n : ℕ) {w : ℕ} (hw : 1 ≤ w) :
    (∫ ω, (LAT02.inputPathKernel b r pc (k + m) n ω).real {π | k + w ≤ π.exit.1}
        ∂IN01.law b s (-s) (k + m) n) =
      ∫ ω, (LAT02.inputPathKernel b r pc m n ω).real {π | w ≤ π.exit.1}
        ∂IN01.law b s (-s) m n := by
  have hmp := shiftInput_measurePreserving pc hs k m n
  have hmeas : Measurable (fun ω : IN01.Input m n =>
      (LAT02.inputPathKernel b r pc m n ω).real {π | w ≤ π.exit.1}) :=
    measurable_kernel_real _ MeasurableSet.of_discrete
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hmeas.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  change (LAT02.quenchedPathMeasure (LAT02.inputTransition b r pc ω) (k + m) n).real
      {π | k + w ≤ π.exit.1} =
    (LAT02.quenchedPathMeasure (LAT02.inputTransition b r pc (shiftInput r k m n ω)) m n).real
      {π | w ≤ π.exit.1}
  rw [quenched_exit_fst_shift_eq _ k m n hw]
  congr 1
  refine quenchedPathMeasure_congr_rect fun i hi j hj => ?_
  simp only [shiftTransitionField, Nat.zero_add, LAT02.inputTransition, LAT02.quadrantTransition,
    dite_eq_left (And.intro hi hj), dite_eq_left (show k + i < k + m ∧ j < n by omega)]
  have h1 := fieldAt_shiftInput r k m n ω (i := i + 1) (j := j) (by omega) (by omega)
  have h2 := fieldAt_shiftInput r k m n ω (i := i) (j := j + 1) (by omega) (by omega)
  rw [h1, h2]
  have hsub : (IN01.fieldAt r ω (k + (i + 1)) j - IN01.fieldAt r ω k 0) -
      (IN01.fieldAt r ω (k + i) (j + 1) - IN01.fieldAt r ω k 0) =
      IN01.fieldAt r ω (k + i + 1) j - IN01.fieldAt r ω (k + i) (j + 1) := by
    rw [show k + (i + 1) = k + i + 1 by omega]; ring
  rw [hsub]
  rfl

/-- **Claim 2 of LAT-03 (`eq:axis`)**: cubic tail bound for the horizontal exit `τ_X` above
`(d_s)_+`, uniform over any compact interval `[lo, hi] ⊆ {t | b.TiltDomain t}`, all `i + j ≥ 1`
(including both axes), and all `w ≥ 0`. -/
theorem horizontal_exit_tail (src : IN01.Source) {b : Boundary} {r : Rule} (pc : b.PC r)
    {lo hi : ℝ} (hord : lo ≤ hi) (hdom : ∀ t ∈ Icc lo hi, b.TiltDomain t) :
    ∃ C > 0, ∃ c > 0,
      ∀ s ∈ Icc lo hi, ∀ i j : ℕ, 1 ≤ i + j → ∀ w : ℝ, 0 ≤ w →
        (∫ ω, (LAT02.inputPathKernel b r pc i j ω).real
            {π | max (exitShift b s i j) 0 + w < (π.exit.1 : ℝ)} ∂IN01.law b s (-s) i j) ≤
          C * Real.exp (-c * w ^ 3 / ((i : ℝ) + (j : ℝ)) ^ 2) := by
  obtain ⟨ε₀, hε₀, C₁, hC₁, hhit⟩ := horizontal_exit_hit_le src pc hord hdom
  -- Positive uniform lower bound `A_min ≤ tiltVar b.μ s` on `[lo, hi]`.
  have hcontA : ContinuousOn (tiltVar b.μ) (Icc lo hi) := fun s hs => by
    have ha := (analyticOnNhd_iteratedDeriv_cgf (b.μ : Measure ℝ) 2 s (hdom s hs).1).continuousAt
    have heq : tiltVar b.μ =ᶠ[𝓝 s] iteratedDeriv 2 (cgf id (b.μ : Measure ℝ)) := by
      filter_upwards [isOpen_interior.eventually_mem (hdom s hs).1] with t ht
      exact tiltVar_eq_cgf ht
    exact (ha.congr heq.symm).continuousWithinAt
  obtain ⟨sA, hsA, hminA⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hord) hcontA
  let Amin : ℝ := tiltVar b.μ sA
  have hAmin : 0 < Amin := (b.tilt (hdom sA hsA)).hA
  have hA_ge : ∀ s ∈ Icc lo hi, Amin ≤ tiltVar b.μ s := fun s hs => hminA hs
  let η : ℝ := min (ε₀ / 2) (Amin / (8 * C₁))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  let c : ℝ := (Amin / 8) * η ^ 2
  have hc : 0 < c := by dsimp [c]; positivity
  let C : ℝ := Real.exp (8 * c)
  have hC : 0 < C := Real.exp_pos _
  have hC_ge1 : 1 ≤ C := Real.one_le_exp (by positivity)
  refine ⟨C, hC, c, hc, fun s hs i j hij w hw => ?_⟩
  have hs_dom : b.TiltDomain s := hdom s hs
  have := (IN01.admissible_of_interior (b := -s) hs_dom (by simpa using hs_dom)).probability i j
  let nR : ℝ := (i : ℝ) + (j : ℝ)
  have hnR_ge1 : 1 ≤ nR := by dsimp [nR]; exact_mod_cast hij
  have hnR_pos : 0 < nR := zero_lt_one.trans_le hnR_ge1
  by_cases hw2 : w < 2
  · -- Case 1: `0 ≤ w < 2` absorbed in `C = exp(8 c)`.
    have hprob_le1 :
        (∫ ω, (LAT02.inputPathKernel b r pc i j ω).real
          {π | max (exitShift b s i j) 0 + w < (π.exit.1 : ℝ)} ∂IN01.law b s (-s) i j) ≤ 1 :=
      integral_kernel_real_le_one (IN01.law b s (-s) i j) (LAT02.inputPathKernel b r pc i j)
        MeasurableSet.of_discrete
    have hfrac : w ^ 3 / nR ^ 2 ≤ 8 := by
      have hw3 : w ^ 3 ≤ 8 := by nlinarith [sq_nonneg w]
      have hn2 : 1 ≤ nR ^ 2 := by nlinarith
      exact (div_le_iff₀ (sq_pos_of_pos hnR_pos)).mpr (by nlinarith)
    have h1_le : 1 ≤ C * Real.exp (-c * w ^ 3 / nR ^ 2) := by
      dsimp [C]
      rw [← Real.exp_add]
      apply Real.one_le_exp
      have : c * (w ^ 3 / nR ^ 2) ≤ c * 8 := mul_le_mul_of_nonneg_left hfrac hc.le
      linarith [show -c * w ^ 3 / nR ^ 2 = -(c * (w ^ 3 / nR ^ 2)) by ring]
    exact hprob_le1.trans h1_le
  · push Not at hw2
    let dplus : ℝ := max (exitShift b s i j) 0
    have hdplus_nn : 0 ≤ dplus := le_max_right _ _
    let k : ℕ := Nat.floor (dplus + w)
    have hset : ({π : LAT02.UpRightPath i j | dplus + w < (π.exit.1 : ℝ)} : Set _) =
        {π | k + 1 ≤ π.exit.1} := by
      ext π
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro hlt
        have hk_le : (k : ℝ) ≤ dplus + w := Nat.floor_le (add_nonneg hdplus_nn hw)
        have hlt' : (k : ℝ) < (π.exit.1 : ℝ) := hk_le.trans_lt hlt
        exact_mod_cast (Nat.cast_lt.mp hlt')
      · intro hge
        have hlt_k1 : dplus + w < (k : ℝ) + 1 := Nat.lt_floor_add_one (dplus + w)
        exact hlt_k1.trans_le (by exact_mod_cast hge)
    rw [hset]
    by_cases hki : k < i
    · -- Case 3: `w ≥ 2` and `k < i`. Translate the quadrant horizontally by `k`.
      have heq_add : k + (i - k) = i := Nat.add_sub_of_le hki.le
      have hshift :
          (∫ ω, (LAT02.inputPathKernel b r pc i j ω).real {π | k + 1 ≤ π.exit.1}
              ∂IN01.law b s (-s) i j) =
          ∫ ω, (LAT02.inputPathKernel b r pc (i - k) j ω).real {π | 1 ≤ π.exit.1}
              ∂IN01.law b s (-s) (i - k) j := by
        have hrew : ∀ {i' : ℕ} (hi' : k + (i - k) = i'),
            (∫ ω, (LAT02.inputPathKernel b r pc i' j ω).real {π | k + 1 ≤ π.exit.1}
                ∂IN01.law b s (-s) i' j) =
            ∫ ω, (LAT02.inputPathKernel b r pc (i - k) j ω).real {π | 1 ≤ π.exit.1}
                ∂IN01.law b s (-s) (i - k) j := by
          rintro _ rfl
          exact horizontal_exit_shift_eq pc hs_dom k (i - k) j (w := 1) le_rfl
        exact hrew heq_add
      rw [hshift]
      have hk_gt : dplus + w - 1 < (k : ℝ) := by
        linarith [Nat.lt_floor_add_one (dplus + w)]
      have hw_lt_2n : w < 2 * nR := by
        have hk_lt_i : (k : ℝ) < (i : ℝ) := Nat.cast_lt.mpr hki
        have : (i : ℝ) ≤ nR := by dsimp [nR]; linarith [Nat.cast_nonneg (α := ℝ) j]
        linarith
      let ε : ℝ := η * w / nR
      have hε_pos : 0 < ε := by dsimp [ε]; positivity
      have hε_le : ε ≤ ε₀ := by
        have hη1 : η ≤ ε₀ / 2 := min_le_left _ _
        calc
          ε = η * (w / nR) := by dsimp [ε]; ring
          _ ≤ (ε₀ / 2) * 2 := mul_le_mul hη1 ((div_le_iff₀ hnR_pos).mpr hw_lt_2n.le)
              (by positivity) (by positivity)
          _ = ε₀ := by ring
      have hsub_pos : 1 ≤ (i - k) + j := by omega
      have hhit_bd := hhit s hs ε ⟨hε_pos, hε_le⟩ (i - k) j hsub_pos
      have hA_pos : 0 < tiltVar b.μ s := hAmin.trans_le (hA_ge s hs)
      have himb_le : imbalance b s (i - k) j ≤ -(Amin / 2) * w := by
        rw [imbalance_sub_left b s j hki.le]
        have hds : exitShift b s i j * tiltVar b.μ s = imbalance b s i j :=
          div_mul_cancel₀ _ hA_pos.ne'
        have hd_le_dplus : exitShift b s i j ≤ dplus := le_max_left _ _
        have hdiff : exitShift b s i j - (k : ℝ) ≤ -(w / 2) := by linarith
        have hmul : (exitShift b s i j - (k : ℝ)) * tiltVar b.μ s ≤ -(w / 2) * tiltVar b.μ s :=
          mul_le_mul_of_nonneg_right hdiff hA_pos.le
        have hmin_mul : Amin * (w / 2) ≤ tiltVar b.μ s * (w / 2) :=
          mul_le_mul_of_nonneg_right (hA_ge s hs) (by positivity)
        linarith
      have hsub_le_n : ((i - k : ℕ) : ℝ) + (j : ℝ) ≤ nR := by
        dsimp [nR]; rw [Nat.cast_sub hki.le]; linarith [Nat.cast_nonneg (α := ℝ) k]
      have hquad : (1 / 2 : ℝ) * imbalance b s (i - k) j * ε ^ 2 ≤ -(Amin / 4) * w * ε ^ 2 := by
        have := mul_le_mul_of_nonneg_right himb_le (by positivity : 0 ≤ (1 / 2 : ℝ) * ε ^ 2)
        linarith
      have hcub : C₁ * (((i - k : ℕ) : ℝ) + (j : ℝ)) * ε ^ 3 ≤ (Amin / 8) * w * ε ^ 2 := by
        have h1 : C₁ * (((i - k : ℕ) : ℝ) + (j : ℝ)) * ε ^ 3 ≤ C₁ * nR * ε ^ 3 := by gcongr
        have h2 : C₁ * nR * ε ^ 3 = (C₁ * η) * (w * ε ^ 2) := by
          dsimp [ε]; field_simp [hnR_pos.ne']
        have hη2 : η ≤ Amin / (8 * C₁) := min_le_right _ _
        have h3 : C₁ * η ≤ Amin / 8 := by
          have := mul_le_mul_of_nonneg_left hη2 hC₁.le
          have hcanc : C₁ * (Amin / (8 * C₁)) = Amin / 8 := by field_simp [hC₁.ne']
          linarith
        linarith [mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ w * ε ^ 2)]
      have halg : -(Amin / 8) * w * ε ^ 2 = -c * w ^ 3 / nR ^ 2 := by
        dsimp [ε, c]; field_simp [hnR_pos.ne']
      have hexp_le : Real.exp ((1 / 2 : ℝ) * imbalance b s (i - k) j * ε ^ 2 +
            C₁ * (((i - k : ℕ) : ℝ) + (j : ℝ)) * ε ^ 3) ≤
          Real.exp (-c * w ^ 3 / nR ^ 2) :=
        Real.exp_le_exp.mpr (by linarith)
      exact (hhit_bd.trans hexp_le).trans (le_mul_of_one_le_left (Real.exp_pos _).le hC_ge1)
    · -- Case 2: `i ≤ k`, so `{π | k + 1 ≤ π.exit.1}` is empty.
      have hempty : ({π : LAT02.UpRightPath i j | k + 1 ≤ π.exit.1} : Set _) = ∅ := by
        ext π
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        have := (exit_bounds π).1
        omega
      rw [hempty]
      simp only [measureReal_empty, integral_zero]
      positivity

/-- Joint field-and-path (`compProd`) formulation of `horizontal_exit_tail`. -/
theorem horizontal_exit_tail_compProd (src : IN01.Source) {b : Boundary} {r : Rule} (pc : b.PC r)
    {lo hi : ℝ} (hord : lo ≤ hi) (hdom : ∀ t ∈ Icc lo hi, b.TiltDomain t) :
    ∃ C > 0, ∃ c > 0,
      ∀ s ∈ Icc lo hi, ∀ i j : ℕ, 1 ≤ i + j → ∀ w : ℝ, 0 ≤ w →
        ((IN01.law b s (-s) i j).compProd (LAT02.inputPathKernel b r pc i j)).real
            {p | max (exitShift b s i j) 0 + w < (p.2.exit.1 : ℝ)} ≤
          C * Real.exp (-c * w ^ 3 / ((i : ℝ) + (j : ℝ)) ^ 2) := by
  obtain ⟨C, hC, c, hc, htail⟩ := horizontal_exit_tail src pc hord hdom
  refine ⟨C, hC, c, hc, fun s hs i j hij w hw => ?_⟩
  have hs_dom : b.TiltDomain s := hdom s hs
  have := (IN01.admissible_of_interior (b := -s) hs_dom (by simpa using hs_dom)).probability i j
  have hset : ({p : IN01.Input i j × LAT02.UpRightPath i j |
        max (exitShift b s i j) 0 + w < (p.2.exit.1 : ℝ)} : Set _) =
      univ ×ˢ {π | max (exitShift b s i j) 0 + w < (π.exit.1 : ℝ)} := by
    ext p; simp
  rw [hset, compProd_real_snd_eq_integral _ _ MeasurableSet.of_discrete]
  exact htail s hs i j hij w hw

/-! ## Section 6: Claim 3 — Whole-layer landing tails (`eq:landing`) -/

/-- Exact transition-field matching (`hmatch`) between the stationary whole-layer transition
starting at arbitrary layer `k : ℤ` and the inscribed quadrant anchored at `(b_apex, k - b_apex)`.
Proved pointwise before averaging, supplying the exact hypothesis of
`LAT02.layer_landing_tails_le_quadrant_exits`. -/
theorem stationaryLayer_quadrant_match {b : Boundary} {r : Rule} (pc : b.PC r)
    (k b_apex : ℤ) (m n : ℕ) (p : Stationary.Layer × Noise)
    {i' j' : ℕ} (hi' : i' < m) (hj' : j' < n) :
    LAT02.stationaryLayerTransition b r pc k p (0 + i' + j' + 1) (b_apex + i' + 1) =
      LAT02.inputTransition b r pc (LAT01.input r b_apex (k - b_apex) m n p) i' j' := by
  simp only [Nat.zero_add, LAT02.stationaryLayerTransition, LAT02.layerTransition,
    LAT02.inputTransition, LAT02.quadrantTransition, dite_eq_left (And.intro hi' hj')]
  congr 1
  apply Prod.ext
  · dsimp only [LAT01.input, LAT01.inside]
    apply congrArg p.2
    apply Prod.ext
    · rfl
    · dsimp; omega
  · have hq1 := LAT01.quadrant_eq r b_apex (k - b_apex) m n p (i := i' + 1) (j := j')
      (by omega) (by omega)
    have hq2 := LAT01.quadrant_eq r b_apex (k - b_apex) m n p (i := i') (j := j' + 1)
      (by omega) (by omega)
    rw [← hq1, ← hq2]
    dsimp only [LAT01.quadrant]
    have hk : b_apex + (k - b_apex) = k := by ring
    have hidx1 : b_apex + ((i' + 1 : ℕ) : ℤ) = b_apex + (i' : ℤ) + 1 := by push_cast; ring
    have hidx2 : b_apex + (i' : ℤ) + 1 - 1 = b_apex + (i' : ℤ) := by ring
    have ht1 : i' + 1 + j' = i' + j' + 1 := by omega
    have ht2 : i' + (j' + 1) = i' + j' + 1 := by omega
    rw [hk, hidx1, hidx2, ht1, ht2]
    ring

/-- Right tail of the whole-layer stationary landing `I_*` from `(k + h, i)` down to any
translated initial layer `k : ℤ`, uniform on any compact tilt interval `[lo, hi]`. -/
theorem layer_landing_right_tail (src : IN01.Source) {b : Boundary} {r : Rule} (pc : b.PC r)
    {lo hi : ℝ} (hord : lo ≤ hi) (hdom : ∀ t ∈ Icc lo hi, b.TiltDomain t) :
    ∃ C > 0, ∃ c > 0,
      ∀ (s : ℝ) (hs : b.TiltDomain s), s ∈ Icc lo hi →
      ∀ (e : Environment) (k i : ℤ) (h : ℕ), 1 ≤ h → ∀ u : ℝ, 0 ≤ u →
        (∫ p, (LAT02.stationaryLayerKernel b r pc k h i p).real
            {π | ((i : ℝ) - b.velocity s * (h : ℝ)) + u * (h : ℝ) ^ (2 / 3 : ℝ) < (π.landing i : ℝ)}
            ∂((Stationary.iid ℤ (b.tilt hs).diffLaw).prod (e.law : Measure Noise))) ≤
          C * Real.exp (-c * u ^ 3) := by
  obtain ⟨ε₀, hε₀, C₁, hC₁, hhit⟩ := horizontal_exit_hit_le src pc hord hdom
  have hcontS : ContinuousOn (fun s => tiltVar b.μ s + tiltVar b.ν (-s)) (Icc lo hi) := fun s hs => by
    have hμ := (analyticOnNhd_iteratedDeriv_cgf (b.μ : Measure ℝ) 2 s (hdom s hs).1).continuousAt
    have hν := ((analyticOnNhd_iteratedDeriv_cgf (b.ν : Measure ℝ) 2 (-s) (hdom s hs).2).continuousAt).comp
      continuous_neg.continuousAt
    have heqμ : tiltVar b.μ =ᶠ[𝓝 s] iteratedDeriv 2 (cgf id (b.μ : Measure ℝ)) := by
      filter_upwards [isOpen_interior.eventually_mem (hdom s hs).1] with t ht
      exact tiltVar_eq_cgf ht
    have heqν : (fun t => tiltVar b.ν (-t)) =ᶠ[𝓝 s]
        (fun t => iteratedDeriv 2 (cgf id (b.ν : Measure ℝ)) (-t)) := by
      filter_upwards [continuousAt_neg.eventually (isOpen_interior.eventually_mem (hdom s hs).2)]
        with t ht
      exact tiltVar_eq_cgf ht
    exact ((hμ.congr heqμ.symm).add (hν.congr heqν.symm)).continuousWithinAt
  obtain ⟨sS, hsS, hminS⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hord) hcontS
  let Smin : ℝ := tiltVar b.μ sS + tiltVar b.ν (-sS)
  have hSmin : 0 < Smin := (b.tilt (hdom sS hsS)).S_pos
  let η : ℝ := min ε₀ (Smin / (8 * C₁))
  have hη : 0 < η := lt_min hε₀ (by positivity)
  let c : ℝ := (Smin / 8) * η ^ 2
  have hc : 0 < c := by dsimp [c]; positivity
  let C : ℝ := Real.exp (8 * c)
  have hC : 0 < C := Real.exp_pos _
  have hC_ge1 : 1 ≤ C := Real.one_le_exp (by positivity)
  refine ⟨C, hC, c, hc, fun s hs hs_mem e k i h hh u hu => ?_⟩
  let P := (Stationary.iid ℤ (b.tilt hs).diffLaw).prod (e.law : Measure Noise)
  have : IsProbabilityMeasure (e.law : Measure Noise) := e.law.prop
  have : IsProbabilityMeasure (Stationary.iid ℤ (b.tilt hs).diffLaw) := by
    unfold Stationary.iid; infer_instance
  have : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  have hhR_ge1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hhR_pos : (0 : ℝ) < (h : ℝ) := zero_lt_one.trans_le hhR_ge1
  have hv_int : 0 < b.velocity s ∧ b.velocity s < 1 := by
    rw [b.velocity_eq hs]; exact (b.tilt hs).v_interior
  by_cases hu_small : u * (h : ℝ) ^ (2 / 3 : ℝ) < 2
  · -- Small distance: `u h^{2/3} < 2 ⇒ u < 2`, absorbed in `C = exp(8 c)`.
    have hh23_ge1 : (1 : ℝ) ≤ (h : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow hhR_ge1 (by norm_num)
    have hu_lt2 : u < 2 := by nlinarith
    have hu3_le8 : u ^ 3 ≤ 8 := by nlinarith [sq_nonneg u]
    have hprob_le1 :
        (∫ p, (LAT02.stationaryLayerKernel b r pc k h i p).real
            {π | ((i : ℝ) - b.velocity s * (h : ℝ)) + u * (h : ℝ) ^ (2 / 3 : ℝ) < (π.landing i : ℝ)}
            ∂P) ≤ 1 :=
      integral_kernel_real_le_one P (LAT02.stationaryLayerKernel b r pc k h i)
        MeasurableSet.of_discrete
    have h1_le : 1 ≤ C * Real.exp (-c * u ^ 3) := by
      dsimp [C]; rw [← Real.exp_add]; apply Real.one_le_exp; nlinarith
    exact hprob_le1.trans h1_le
  · push Not at hu_small
    let bR : ℤ := Int.floor (((i : ℝ) - b.velocity s * (h : ℝ)) + u * (h : ℝ) ^ (2 / 3 : ℝ))
    have hset :
        ({π : LAT02.LayerPath h |
            ((i : ℝ) - b.velocity s * (h : ℝ)) + u * (h : ℝ) ^ (2 / 3 : ℝ) < (π.landing i : ℝ)} : Set _) =
        {π | bR + 1 ≤ π.landing i} := by
      ext π
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro hlt
        have hfl : (bR : ℝ) ≤ ((i : ℝ) - b.velocity s * (h : ℝ)) + u * (h : ℝ) ^ (2 / 3 : ℝ) :=
          Int.floor_le _
        have : (bR : ℝ) < (π.landing i : ℝ) := hfl.trans_lt hlt
        have : bR < π.landing i := Int.cast_lt.mp this
        omega
      · intro hge
        have hlt1 : ((i : ℝ) - b.velocity s * (h : ℝ)) + u * (h : ℝ) ^ (2 / 3 : ℝ) < (bR : ℝ) + 1 :=
          Int.lt_floor_add_one _
        exact hlt1.trans_le (by exact_mod_cast hge)
    rw [hset]
    by_cases hbR_lt : bR < i
    · -- Possible landing: `i - h ≤ bR < i`, so `1 ≤ m ≤ h` and `m + n = h`.
      have hbR_ge : i - (h : ℤ) ≤ bR := by
        apply Int.le_floor.mpr
        have h1 : b.velocity s * (h : ℝ) < (h : ℝ) := by nlinarith [hv_int.2]
        have h2 : 0 ≤ u * (h : ℝ) ^ (2 / 3 : ℝ) := by positivity
        push_cast
        linarith
      let m : ℕ := (i - bR).toNat
      have hm_cast : (m : ℤ) = i - bR := Int.toNat_of_nonneg (by omega)
      have hm_le : m ≤ h := by omega
      let n : ℕ := h - m
      have hmn : m + n = h := Nat.add_sub_of_le hm_le
      have hbm : bR + (m : ℤ) = i := by omega
      have := (IN01.admissible_of_interior (b := -s) hs (by simpa using hs)).probability m n
      -- Step 1: Pointwise layer-to-quadrant domination before averaging.
      have hdom_pt (p : Stationary.Layer × Noise) :
          (LAT02.stationaryLayerKernel b r pc k h i p).real {π | bR + 1 ≤ π.landing i} ≤
          (LAT02.inputPathKernel b r pc m n (LAT01.input r bR (k - bR) m n p)).real
            {π | 1 ≤ π.exit.1} := by
        have hmatch : ∀ a < m, ∀ c < n,
            LAT02.stationaryLayerTransition b r pc k p (0 + a + c + 1) (bR + a + 1) =
              LAT02.inputTransition b r pc (LAT01.input r bR (k - bR) m n p) a c :=
          fun a ha c hc => stationaryLayer_quadrant_match pc k bR m n p ha hc
        have hlt := (LAT02.layer_landing_tails_le_quadrant_exits hmatch 1).1
        have hrew : ∀ {h' : ℕ} (hh' : m + n = h'),
            (LAT02.layerPathMeasure (LAT02.stationaryLayerTransition b r pc k p) 0 h' i).real
              {π | bR + 1 ≤ π.landing i} =
            (LAT02.layerPathMeasure (LAT02.stationaryLayerTransition b r pc k p) 0 (m + n) (bR + m)).real
              {π | bR + (1 : ℕ) ≤ π.landing (bR + m)} := by
          rintro _ rfl; simp only [hbm, Nat.cast_one]
        simpa only [LAT02.stationaryLayerKernel_apply, LAT02.inputPathKernel_apply, hrew hmn] using hlt
      -- Step 2: Average via `LAT01.tilted_input`.
      have hmp := LAT01.tilted_input pc hs e bR (k - bR) m n
      have havg :
          (∫ p, (LAT02.stationaryLayerKernel b r pc k h i p).real {π | bR + 1 ≤ π.landing i} ∂P) ≤
          ∫ ω, (LAT02.inputPathKernel b r pc m n ω).real {π | 1 ≤ π.exit.1} ∂IN01.law b s (-s) m n := by
        rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
          (measurable_kernel_real _ MeasurableSet.of_discrete).aestronglyMeasurable]
        exact integral_mono
          (integrable_kernel_real (LAT02.stationaryLayerKernel b r pc k h i) MeasurableSet.of_discrete)
          (hmp.integrable_comp_of_integrable
            (integrable_kernel_real (LAT02.inputPathKernel b r pc m n) MeasurableSet.of_discrete))
          hdom_pt
      -- Step 3: Evaluate imbalance `S_s (i - bR - v_s h)` and choose `ε = η u h^{-1/3}`.
      have hu_pos : 0 < u := by
        by_contra! hle
        have h0 : u = 0 := le_antisymm hle hu
        rw [h0, zero_mul] at hu_small
        linarith
      have hbR_gt : ((i : ℝ) - b.velocity s * (h : ℝ)) + u * (h : ℝ) ^ (2 / 3 : ℝ) - 1 < (bR : ℝ) := by
        linarith [Int.lt_floor_add_one (((i : ℝ) - b.velocity s * (h : ℝ)) + u * (h : ℝ) ^ (2 / 3 : ℝ))]
      have hbound_uh : u * (h : ℝ) ^ (2 / 3 : ℝ) < (h : ℝ) := by
        have h1 : ((i : ℝ) - b.velocity s * (h : ℝ)) + u * (h : ℝ) ^ (2 / 3 : ℝ) < (bR : ℝ) + 1 :=
          Int.lt_floor_add_one _
        have h2 : (bR : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast (show bR + 1 ≤ i by omega)
        have h3 : b.velocity s * (h : ℝ) < (h : ℝ) := by nlinarith [hv_int.2]
        linarith
      let ε : ℝ := η * u * (h : ℝ) ^ (-(1 / 3 : ℝ))
      have hε_pos : 0 < ε := by dsimp [ε]; positivity
      have hpow_div : (h : ℝ) ^ (2 / 3 : ℝ) / (h : ℝ) = (h : ℝ) ^ (-(1 / 3 : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hhR_pos]; norm_num
      have hε_le : ε ≤ ε₀ := by
        have hratio : u * (h : ℝ) ^ (-(1 / 3 : ℝ)) < 1 := by
          rw [← hpow_div, ← mul_div_assoc, div_lt_one hhR_pos]
          exact hbound_uh
        calc
          ε = η * (u * (h : ℝ) ^ (-(1 / 3 : ℝ))) := by dsimp [ε]; ring
          _ ≤ η * 1 := mul_le_mul_of_nonneg_left hratio.le hη.le
          _ = η := mul_one _
          _ ≤ ε₀ := min_le_left _ _
      have hhit_bd := hhit s hs_mem ε ⟨hε_pos, hε_le⟩ m n (by omega)
      have hmnR : (m : ℝ) + (n : ℝ) = (h : ℝ) := by exact_mod_cast hmn
      have hmR : (m : ℝ) = (i : ℝ) - (bR : ℝ) := by exact_mod_cast hm_cast
      have hS_ge : Smin ≤ tiltVar b.μ s + tiltVar b.ν (-s) := hminS hs_mem
      have himb_le : imbalance b s m n ≤ -(Smin / 2) * (u * (h : ℝ) ^ (2 / 3 : ℝ)) := by
        rw [imbalance_eq_S_mul b hs m n, hmnR, hmR]
        have hdiff : (i : ℝ) - (bR : ℝ) - b.velocity s * (h : ℝ) ≤
            -(1 / 2 : ℝ) * (u * (h : ℝ) ^ (2 / 3 : ℝ)) := by linarith
        have hS_pos : 0 < tiltVar b.μ s + tiltVar b.ν (-s) := (b.tilt hs).S_pos
        have h1 := mul_le_mul_of_nonneg_left hdiff hS_pos.le
        have h2 := mul_le_mul_of_nonneg_right hS_ge (by positivity : 0 ≤ (1 / 2 : ℝ) * (u * (h : ℝ) ^ (2 / 3 : ℝ)))
        linarith
      have hquad : (1 / 2 : ℝ) * imbalance b s m n * ε ^ 2 ≤
          -(Smin / 4) * (u * (h : ℝ) ^ (2 / 3 : ℝ)) * ε ^ 2 := by
        have := mul_le_mul_of_nonneg_right himb_le (by positivity : 0 ≤ (1 / 2 : ℝ) * ε ^ 2)
        linarith
      have hcub : C₁ * ((m : ℝ) + (n : ℝ)) * ε ^ 3 ≤
          (Smin / 8) * (u * (h : ℝ) ^ (2 / 3 : ℝ)) * ε ^ 2 := by
        rw [hmnR]
        have hpow_1 : (h : ℝ) * (h : ℝ) ^ (-(1 / 3 : ℝ)) = (h : ℝ) ^ (2 / 3 : ℝ) := calc
          (h : ℝ) * (h : ℝ) ^ (-(1 / 3 : ℝ))
            = (h : ℝ) ^ (1 : ℝ) * (h : ℝ) ^ (-(1 / 3 : ℝ)) := by rw [Real.rpow_one]
          _ = (h : ℝ) ^ (2 / 3 : ℝ) := by rw [← Real.rpow_add hhR_pos]; norm_num
        have h1 : C₁ * (h : ℝ) * ε ^ 3 = (C₁ * η) * (u * (h : ℝ) ^ (2 / 3 : ℝ) * ε ^ 2) := by
          have : (h : ℝ) * ε = η * u * (h : ℝ) ^ (2 / 3 : ℝ) := by
            dsimp [ε]; rw [← mul_assoc, mul_comm (h : ℝ) (η * u), mul_assoc, hpow_1]
          calc
            C₁ * (h : ℝ) * ε ^ 3 = C₁ * ((h : ℝ) * ε) * ε ^ 2 := by ring
            _ = C₁ * (η * u * (h : ℝ) ^ (2 / 3 : ℝ)) * ε ^ 2 := by rw [this]
            _ = (C₁ * η) * (u * (h : ℝ) ^ (2 / 3 : ℝ) * ε ^ 2) := by ring
        have hη2 : η ≤ Smin / (8 * C₁) := min_le_right _ _
        have h2 : C₁ * η ≤ Smin / 8 := by
          have := mul_le_mul_of_nonneg_left hη2 hC₁.le
          have hcanc : C₁ * (Smin / (8 * C₁)) = Smin / 8 := by field_simp [hC₁.ne']
          linarith
        have h3 := mul_le_mul_of_nonneg_right h2
          (by positivity : 0 ≤ u * (h : ℝ) ^ (2 / 3 : ℝ) * ε ^ 2)
        linarith
      have halg : -(Smin / 8) * (u * (h : ℝ) ^ (2 / 3 : ℝ)) * ε ^ 2 = -c * u ^ 3 := by
        have hsq : ((h : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 = (h : ℝ) ^ (-(2 / 3 : ℝ)) := by
          rw [sq, ← Real.rpow_add hhR_pos]; norm_num
        have hcancel : (h : ℝ) ^ (2 / 3 : ℝ) * ((h : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 = 1 := by
          rw [hsq, ← Real.rpow_add hhR_pos]; norm_num
        dsimp [ε, c]
        calc
          -(Smin / 8) * (u * (h : ℝ) ^ (2 / 3 : ℝ)) * (η * u * (h : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2
            = -(Smin / 8 * η ^ 2) * u ^ 3 *
                ((h : ℝ) ^ (2 / 3 : ℝ) * ((h : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2) := by ring
          _ = -(Smin / 8 * η ^ 2) * u ^ 3 := by rw [hcancel, mul_one]
          _ = -(Smin / 8 * η ^ 2 * u ^ 3) := by ring
          _ = -(Smin / 8 * η ^ 2) * u ^ 3 := by ring
      have hexp_le : Real.exp ((1 / 2 : ℝ) * imbalance b s m n * ε ^ 2 +
            C₁ * ((m : ℝ) + (n : ℝ)) * ε ^ 3) ≤ Real.exp (-c * u ^ 3) :=
        Real.exp_le_exp.mpr (by linarith)
      exact (havg.trans (hhit_bd.trans hexp_le)).trans
        (le_mul_of_one_le_left (Real.exp_pos _).le hC_ge1)
    · -- Impossible landing: `i ≤ bR`, so `{π | bR + 1 ≤ π.landing i}` is empty.
      have hempty : ({π : LAT02.LayerPath h | bR + 1 ≤ π.landing i} : Set _) = ∅ := by
        ext π
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        have := (π.landing_mem_Icc i).2
        omega
      rw [hempty]
      simp only [measureReal_empty, integral_zero]
      positivity

/-- Left tail of the whole-layer stationary landing `I_*` from `(k + h, i)` down to any
translated initial layer `k : ℤ`, uniform on any compact tilt interval `[lo, hi]`, proved via the
reflected vertical exit bound (`vertical_exit_hit_le`). -/
theorem layer_landing_left_tail (src : IN01.Source) {b : Boundary} {r : Rule} (pc : b.PC r)
    {lo hi : ℝ} (hord : lo ≤ hi) (hdom : ∀ t ∈ Icc lo hi, b.TiltDomain t) :
    ∃ C > 0, ∃ c > 0,
      ∀ (s : ℝ) (hs : b.TiltDomain s), s ∈ Icc lo hi →
      ∀ (e : Environment) (k i : ℤ) (h : ℕ), 1 ≤ h → ∀ u : ℝ, 0 ≤ u →
        (∫ p, (LAT02.stationaryLayerKernel b r pc k h i p).real
            {π | (π.landing i : ℝ) < ((i : ℝ) - b.velocity s * (h : ℝ)) - u * (h : ℝ) ^ (2 / 3 : ℝ)}
            ∂((Stationary.iid ℤ (b.tilt hs).diffLaw).prod (e.law : Measure Noise))) ≤
          C * Real.exp (-c * u ^ 3) := by
  obtain ⟨ε₀, hε₀, C₁, hC₁, hhit⟩ := vertical_exit_hit_le src pc hord hdom
  have hcontS : ContinuousOn (fun s => tiltVar b.μ s + tiltVar b.ν (-s)) (Icc lo hi) := fun s hs => by
    have hμ := (analyticOnNhd_iteratedDeriv_cgf (b.μ : Measure ℝ) 2 s (hdom s hs).1).continuousAt
    have hν := ((analyticOnNhd_iteratedDeriv_cgf (b.ν : Measure ℝ) 2 (-s) (hdom s hs).2).continuousAt).comp
      continuous_neg.continuousAt
    have heqμ : tiltVar b.μ =ᶠ[𝓝 s] iteratedDeriv 2 (cgf id (b.μ : Measure ℝ)) := by
      filter_upwards [isOpen_interior.eventually_mem (hdom s hs).1] with t ht
      exact tiltVar_eq_cgf ht
    have heqν : (fun t => tiltVar b.ν (-t)) =ᶠ[𝓝 s]
        (fun t => iteratedDeriv 2 (cgf id (b.ν : Measure ℝ)) (-t)) := by
      filter_upwards [continuousAt_neg.eventually (isOpen_interior.eventually_mem (hdom s hs).2)]
        with t ht
      exact tiltVar_eq_cgf ht
    exact ((hμ.congr heqμ.symm).add (hν.congr heqν.symm)).continuousWithinAt
  obtain ⟨sS, hsS, hminS⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hord) hcontS
  let Smin : ℝ := tiltVar b.μ sS + tiltVar b.ν (-sS)
  have hSmin : 0 < Smin := (b.tilt (hdom sS hsS)).S_pos
  let η : ℝ := min ε₀ (Smin / (8 * C₁))
  have hη : 0 < η := lt_min hε₀ (by positivity)
  let c : ℝ := (Smin / 8) * η ^ 2
  have hc : 0 < c := by dsimp [c]; positivity
  let C : ℝ := Real.exp (8 * c)
  have hC : 0 < C := Real.exp_pos _
  have hC_ge1 : 1 ≤ C := Real.one_le_exp (by positivity)
  refine ⟨C, hC, c, hc, fun s hs hs_mem e k i h hh u hu => ?_⟩
  let P := (Stationary.iid ℤ (b.tilt hs).diffLaw).prod (e.law : Measure Noise)
  have : IsProbabilityMeasure (e.law : Measure Noise) := e.law.prop
  have : IsProbabilityMeasure (Stationary.iid ℤ (b.tilt hs).diffLaw) := by
    unfold Stationary.iid; infer_instance
  have : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  have hhR_ge1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hhR_pos : (0 : ℝ) < (h : ℝ) := zero_lt_one.trans_le hhR_ge1
  have hv_int : 0 < b.velocity s ∧ b.velocity s < 1 := by
    rw [b.velocity_eq hs]; exact (b.tilt hs).v_interior
  by_cases hu_small : u * (h : ℝ) ^ (2 / 3 : ℝ) < 2
  · have hh23_ge1 : (1 : ℝ) ≤ (h : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow hhR_ge1 (by norm_num)
    have hu_lt2 : u < 2 := by nlinarith
    have hu3_le8 : u ^ 3 ≤ 8 := by nlinarith [sq_nonneg u]
    have hprob_le1 :
        (∫ p, (LAT02.stationaryLayerKernel b r pc k h i p).real
            {π | (π.landing i : ℝ) < ((i : ℝ) - b.velocity s * (h : ℝ)) - u * (h : ℝ) ^ (2 / 3 : ℝ)}
            ∂P) ≤ 1 :=
      integral_kernel_real_le_one P (LAT02.stationaryLayerKernel b r pc k h i)
        MeasurableSet.of_discrete
    have h1_le : 1 ≤ C * Real.exp (-c * u ^ 3) := by
      dsimp [C]; rw [← Real.exp_add]; apply Real.one_le_exp; nlinarith
    exact hprob_le1.trans h1_le
  · push Not at hu_small
    let bL : ℤ := Int.ceil (((i : ℝ) - b.velocity s * (h : ℝ)) - u * (h : ℝ) ^ (2 / 3 : ℝ))
    have hset :
        ({π : LAT02.LayerPath h |
            (π.landing i : ℝ) < ((i : ℝ) - b.velocity s * (h : ℝ)) - u * (h : ℝ) ^ (2 / 3 : ℝ)} : Set _) =
        {π | π.landing i ≤ bL - 1} := by
      ext π
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro hlt
        have hcl : ((i : ℝ) - b.velocity s * (h : ℝ)) - u * (h : ℝ) ^ (2 / 3 : ℝ) ≤ (bL : ℝ) :=
          Int.le_ceil _
        have : (π.landing i : ℝ) < (bL : ℝ) := hlt.trans_le hcl
        have : π.landing i < bL := Int.cast_lt.mp this
        omega
      · intro hle
        have hgt : (bL : ℝ) - 1 < ((i : ℝ) - b.velocity s * (h : ℝ)) - u * (h : ℝ) ^ (2 / 3 : ℝ) := by
          linarith [Int.ceil_lt_add_one (((i : ℝ) - b.velocity s * (h : ℝ)) - u * (h : ℝ) ^ (2 / 3 : ℝ))]
        exact (show (π.landing i : ℝ) ≤ (bL : ℝ) - 1 by exact_mod_cast hle).trans_lt hgt
    rw [hset]
    by_cases hbL_gt : i - (h : ℤ) < bL
    · -- Possible landing: `i - h < bL ≤ i`, so `0 ≤ m < h`, `1 ≤ n ≤ h`, `m + n = h`.
      have hbL_le : bL ≤ i := by
        apply Int.ceil_le.mpr
        have h1 : 0 < b.velocity s * (h : ℝ) := mul_pos hv_int.1 hhR_pos
        have h2 : 0 ≤ u * (h : ℝ) ^ (2 / 3 : ℝ) := by positivity
        linarith
      let m : ℕ := (i - bL).toNat
      have hm_cast : (m : ℤ) = i - bL := Int.toNat_of_nonneg (by omega)
      have hm_le : m ≤ h := by omega
      let n : ℕ := h - m
      have hmn : m + n = h := Nat.add_sub_of_le hm_le
      have hbm : bL + (m : ℤ) = i := by omega
      have := (IN01.admissible_of_interior (b := -s) hs (by simpa using hs)).probability m n
      have hdom_pt (p : Stationary.Layer × Noise) :
          (LAT02.stationaryLayerKernel b r pc k h i p).real {π | π.landing i ≤ bL - 1} ≤
          (LAT02.inputPathKernel b r pc m n (LAT01.input r bL (k - bL) m n p)).real
            {π | 1 ≤ π.exit.2} := by
        have hmatch : ∀ a < m, ∀ c < n,
            LAT02.stationaryLayerTransition b r pc k p (0 + a + c + 1) (bL + a + 1) =
              LAT02.inputTransition b r pc (LAT01.input r bL (k - bL) m n p) a c :=
          fun a ha c hc => stationaryLayer_quadrant_match pc k bL m n p ha hc
        have hlt := (LAT02.layer_landing_tails_le_quadrant_exits hmatch 1).2
        have hrew : ∀ {h' : ℕ} (hh' : m + n = h'),
            (LAT02.layerPathMeasure (LAT02.stationaryLayerTransition b r pc k p) 0 h' i).real
              {π | π.landing i ≤ bL - 1} =
            (LAT02.layerPathMeasure (LAT02.stationaryLayerTransition b r pc k p) 0 (m + n) (bL + m)).real
              {π | π.landing (bL + m) ≤ bL - (1 : ℕ)} := by
          rintro _ rfl; simp only [hbm, Nat.cast_one]
        simpa only [LAT02.stationaryLayerKernel_apply, LAT02.inputPathKernel_apply, hrew hmn] using hlt
      have hmp := LAT01.tilted_input pc hs e bL (k - bL) m n
      have havg :
          (∫ p, (LAT02.stationaryLayerKernel b r pc k h i p).real {π | π.landing i ≤ bL - 1} ∂P) ≤
          ∫ ω, (LAT02.inputPathKernel b r pc m n ω).real {π | 1 ≤ π.exit.2} ∂IN01.law b s (-s) m n := by
        rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
          (measurable_kernel_real _ MeasurableSet.of_discrete).aestronglyMeasurable]
        exact integral_mono
          (integrable_kernel_real (LAT02.stationaryLayerKernel b r pc k h i) MeasurableSet.of_discrete)
          (hmp.integrable_comp_of_integrable
            (integrable_kernel_real (LAT02.inputPathKernel b r pc m n) MeasurableSet.of_discrete))
          hdom_pt
      have hu_pos : 0 < u := by
        by_contra! hle
        have h0 : u = 0 := le_antisymm hle hu
        rw [h0, zero_mul] at hu_small
        linarith
      have hbL_lt : (bL : ℝ) < ((i : ℝ) - b.velocity s * (h : ℝ)) - u * (h : ℝ) ^ (2 / 3 : ℝ) + 1 :=
        Int.ceil_lt_add_one _
      have hbound_uh : u * (h : ℝ) ^ (2 / 3 : ℝ) < (h : ℝ) := by
        have h1 : (i : ℝ) - (h : ℝ) ≤ (bL : ℝ) - 1 := by
          exact_mod_cast (show i - (h : ℤ) ≤ bL - 1 by omega)
        have h2 : 0 < b.velocity s * (h : ℝ) := mul_pos hv_int.1 hhR_pos
        linarith
      let ε : ℝ := η * u * (h : ℝ) ^ (-(1 / 3 : ℝ))
      have hε_pos : 0 < ε := by dsimp [ε]; positivity
      have hpow_div : (h : ℝ) ^ (2 / 3 : ℝ) / (h : ℝ) = (h : ℝ) ^ (-(1 / 3 : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hhR_pos]; norm_num
      have hε_le : ε ≤ ε₀ := by
        have hratio : u * (h : ℝ) ^ (-(1 / 3 : ℝ)) < 1 := by
          rw [← hpow_div, ← mul_div_assoc, div_lt_one hhR_pos]
          exact hbound_uh
        calc
          ε = η * (u * (h : ℝ) ^ (-(1 / 3 : ℝ))) := by dsimp [ε]; ring
          _ ≤ η * 1 := mul_le_mul_of_nonneg_left hratio.le hη.le
          _ = η := mul_one _
          _ ≤ ε₀ := min_le_left _ _
      have hhit_bd := hhit s hs_mem ε ⟨hε_pos, hε_le⟩ m n (by omega)
      have hmnR : (m : ℝ) + (n : ℝ) = (h : ℝ) := by exact_mod_cast hmn
      have hmR : (m : ℝ) = (i : ℝ) - (bL : ℝ) := by exact_mod_cast hm_cast
      have hS_ge : Smin ≤ tiltVar b.μ s + tiltVar b.ν (-s) := hminS hs_mem
      have hneg_imb_le : -imbalance b s m n ≤ -(Smin / 2) * (u * (h : ℝ) ^ (2 / 3 : ℝ)) := by
        rw [imbalance_eq_S_mul b hs m n, hmnR, hmR]
        have hdiff : (bL : ℝ) - ((i : ℝ) - b.velocity s * (h : ℝ)) ≤
            -(1 / 2 : ℝ) * (u * (h : ℝ) ^ (2 / 3 : ℝ)) := by linarith
        have hS_pos : 0 < tiltVar b.μ s + tiltVar b.ν (-s) := (b.tilt hs).S_pos
        have h1 := mul_le_mul_of_nonneg_left hdiff hS_pos.le
        have h2 := mul_le_mul_of_nonneg_right hS_ge
          (by positivity : 0 ≤ (1 / 2 : ℝ) * (u * (h : ℝ) ^ (2 / 3 : ℝ)))
        linarith
      have hquad : -(1 / 2 : ℝ) * imbalance b s m n * ε ^ 2 ≤
          -(Smin / 4) * (u * (h : ℝ) ^ (2 / 3 : ℝ)) * ε ^ 2 := by
        have := mul_le_mul_of_nonneg_right hneg_imb_le (by positivity : 0 ≤ (1 / 2 : ℝ) * ε ^ 2)
        linarith
      have hcub : C₁ * ((m : ℝ) + (n : ℝ)) * ε ^ 3 ≤
          (Smin / 8) * (u * (h : ℝ) ^ (2 / 3 : ℝ)) * ε ^ 2 := by
        rw [hmnR]
        have hpow_1 : (h : ℝ) * (h : ℝ) ^ (-(1 / 3 : ℝ)) = (h : ℝ) ^ (2 / 3 : ℝ) := calc
          (h : ℝ) * (h : ℝ) ^ (-(1 / 3 : ℝ))
            = (h : ℝ) ^ (1 : ℝ) * (h : ℝ) ^ (-(1 / 3 : ℝ)) := by rw [Real.rpow_one]
          _ = (h : ℝ) ^ (2 / 3 : ℝ) := by rw [← Real.rpow_add hhR_pos]; norm_num
        have h1 : C₁ * (h : ℝ) * ε ^ 3 = (C₁ * η) * (u * (h : ℝ) ^ (2 / 3 : ℝ) * ε ^ 2) := by
          have : (h : ℝ) * ε = η * u * (h : ℝ) ^ (2 / 3 : ℝ) := by
            dsimp [ε]; rw [← mul_assoc, mul_comm (h : ℝ) (η * u), mul_assoc, hpow_1]
          calc
            C₁ * (h : ℝ) * ε ^ 3 = C₁ * ((h : ℝ) * ε) * ε ^ 2 := by ring
            _ = C₁ * (η * u * (h : ℝ) ^ (2 / 3 : ℝ)) * ε ^ 2 := by rw [this]
            _ = (C₁ * η) * (u * (h : ℝ) ^ (2 / 3 : ℝ) * ε ^ 2) := by ring
        have hη2 : η ≤ Smin / (8 * C₁) := min_le_right _ _
        have h2 : C₁ * η ≤ Smin / 8 := by
          have := mul_le_mul_of_nonneg_left hη2 hC₁.le
          have hcanc : C₁ * (Smin / (8 * C₁)) = Smin / 8 := by field_simp [hC₁.ne']
          linarith
        have h3 := mul_le_mul_of_nonneg_right h2
          (by positivity : 0 ≤ u * (h : ℝ) ^ (2 / 3 : ℝ) * ε ^ 2)
        linarith
      have halg : -(Smin / 8) * (u * (h : ℝ) ^ (2 / 3 : ℝ)) * ε ^ 2 = -c * u ^ 3 := by
        have hsq : ((h : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 = (h : ℝ) ^ (-(2 / 3 : ℝ)) := by
          rw [sq, ← Real.rpow_add hhR_pos]; norm_num
        have hcancel : (h : ℝ) ^ (2 / 3 : ℝ) * ((h : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 = 1 := by
          rw [hsq, ← Real.rpow_add hhR_pos]; norm_num
        dsimp [ε, c]
        calc
          -(Smin / 8) * (u * (h : ℝ) ^ (2 / 3 : ℝ)) * (η * u * (h : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2
            = -(Smin / 8 * η ^ 2) * u ^ 3 *
                ((h : ℝ) ^ (2 / 3 : ℝ) * ((h : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2) := by ring
          _ = -(Smin / 8 * η ^ 2) * u ^ 3 := by rw [hcancel, mul_one]
      have hexp_le : Real.exp (-(1 / 2 : ℝ) * imbalance b s m n * ε ^ 2 +
            C₁ * ((m : ℝ) + (n : ℝ)) * ε ^ 3) ≤ Real.exp (-c * u ^ 3) :=
        Real.exp_le_exp.mpr (by linarith)
      exact (havg.trans (hhit_bd.trans hexp_le)).trans
        (le_mul_of_one_le_left (Real.exp_pos _).le hC_ge1)
    · -- Impossible landing: `bL ≤ i - h`, so `{π | π.landing i ≤ bL - 1}` is empty.
      have hempty : ({π : LAT02.LayerPath h | π.landing i ≤ bL - 1} : Set _) = ∅ := by
        ext π
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        have := (π.landing_mem_Icc i).1
        omega
      rw [hempty]
      simp only [measureReal_empty, integral_zero]
      positivity

/-- **Claim 3 of LAT-03 (`eq:landing`)**: two-sided cubic tail for the whole-layer stationary
supporting path landing `I_* = π.landing i` from `(k + h, i)` down to any translated initial layer
`k : ℤ`, uniform on any compact tilt interval `[lo, hi] ⊆ {t | b.TiltDomain t}`. -/
theorem layer_landing_tail (src : IN01.Source) {b : Boundary} {r : Rule} (pc : b.PC r)
    {lo hi : ℝ} (hord : lo ≤ hi) (hdom : ∀ t ∈ Icc lo hi, b.TiltDomain t) :
    ∃ C > 0, ∃ c > 0,
      ∀ (s : ℝ) (hs : b.TiltDomain s), s ∈ Icc lo hi →
      ∀ (e : Environment) (k i : ℤ) (h : ℕ), 1 ≤ h → ∀ u : ℝ, 0 ≤ u →
        (∫ p, (LAT02.stationaryLayerKernel b r pc k h i p).real
            {π | u * (h : ℝ) ^ (2 / 3 : ℝ) < |(π.landing i : ℝ) - ((i : ℝ) - b.velocity s * (h : ℝ))|}
            ∂((Stationary.iid ℤ (b.tilt hs).diffLaw).prod (e.law : Measure Noise))) ≤
          C * Real.exp (-c * u ^ 3) := by
  obtain ⟨CR, hCR, cR, hcR, hR⟩ := layer_landing_right_tail src pc hord hdom
  obtain ⟨CL, hCL, cL, hcL, hL⟩ := layer_landing_left_tail src pc hord hdom
  refine ⟨CR + CL, add_pos hCR hCL, min cR cL, lt_min hcR hcL, fun s hs hs_mem e k i h hh u hu => ?_⟩
  let P := (Stationary.iid ℤ (b.tilt hs).diffLaw).prod (e.law : Measure Noise)
  have : IsProbabilityMeasure (e.law : Measure Noise) := e.law.prop
  have : IsProbabilityMeasure (Stationary.iid ℤ (b.tilt hs).diffLaw) := by
    unfold Stationary.iid; infer_instance
  have : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  let SR : Set (LAT02.LayerPath h) :=
    {π | ((i : ℝ) - b.velocity s * (h : ℝ)) + u * (h : ℝ) ^ (2 / 3 : ℝ) < (π.landing i : ℝ)}
  let SL : Set (LAT02.LayerPath h) :=
    {π | (π.landing i : ℝ) < ((i : ℝ) - b.velocity s * (h : ℝ)) - u * (h : ℝ) ^ (2 / 3 : ℝ)}
  have hsub :
      {π : LAT02.LayerPath h |
        u * (h : ℝ) ^ (2 / 3 : ℝ) < |(π.landing i : ℝ) - ((i : ℝ) - b.velocity s * (h : ℝ))|} ⊆
      SR ∪ SL := by
    intro π hπ
    rcases lt_abs.mp (Set.mem_ofPred_eq.mp hπ) with h1 | h2
    · exact Or.inl (by dsimp [SR]; linarith)
    · exact Or.inr (by dsimp [SL]; linarith)
  have hpt (p : Stationary.Layer × Noise) :
      (LAT02.stationaryLayerKernel b r pc k h i p).real
        {π | u * (h : ℝ) ^ (2 / 3 : ℝ) < |(π.landing i : ℝ) - ((i : ℝ) - b.velocity s * (h : ℝ))|} ≤
      (LAT02.stationaryLayerKernel b r pc k h i p).real SR +
        (LAT02.stationaryLayerKernel b r pc k h i p).real SL :=
    (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le SR SL)
  have hint_mono := integral_mono
    (integrable_kernel_real (P := P) (LAT02.stationaryLayerKernel b r pc k h i)
      MeasurableSet.of_discrete)
    ((integrable_kernel_real (P := P) (LAT02.stationaryLayerKernel b r pc k h i)
      MeasurableSet.of_discrete).add
      (integrable_kernel_real (P := P) (LAT02.stationaryLayerKernel b r pc k h i)
        MeasurableSet.of_discrete))
    hpt
  simp only [Pi.add_apply] at hint_mono
  rw [integral_add
    (integrable_kernel_real (P := P) (LAT02.stationaryLayerKernel b r pc k h i)
      MeasurableSet.of_discrete)
    (integrable_kernel_real (P := P) (LAT02.stationaryLayerKernel b r pc k h i)
      MeasurableSet.of_discrete)]
    at hint_mono
  have hbdR := (hR s hs hs_mem e k i h hh u hu).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left cR cL)) (by positivity))) hCR.le)
  have hbdL := (hL s hs hs_mem e k i h hh u hu).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right cR cL)) (by positivity))) hCL.le)
  linarith

/-- Joint stationary-field and supporting-path (`compProd`) formulation of `layer_landing_tail`,
for any translated initial layer `k : ℤ`, start station `i : ℤ`, height `h ≥ 1`, and `u ≥ 0`
(in particular `u ≥ 1`). -/
theorem layer_landing_tail_compProd (src : IN01.Source) {b : Boundary} {r : Rule} (pc : b.PC r)
    {lo hi : ℝ} (hord : lo ≤ hi) (hdom : ∀ t ∈ Icc lo hi, b.TiltDomain t) :
    ∃ C > 0, ∃ c > 0,
      ∀ (s : ℝ) (hs : b.TiltDomain s), s ∈ Icc lo hi →
      ∀ (e : Environment) (k i : ℤ) (h : ℕ), 1 ≤ h → ∀ u : ℝ, 0 ≤ u →
        (((Stationary.iid ℤ (b.tilt hs).diffLaw).prod (e.law : Measure Noise)).compProd
            (LAT02.stationaryLayerKernel b r pc k h i)).real
            {q | u * (h : ℝ) ^ (2 / 3 : ℝ) <
              |(q.2.landing i : ℝ) - ((i : ℝ) - b.velocity s * (h : ℝ))|} ≤
          C * Real.exp (-c * u ^ 3) := by
  obtain ⟨C, hC, c, hc, htail⟩ := layer_landing_tail src pc hord hdom
  refine ⟨C, hC, c, hc, fun s hs hs_mem e k i h hh u hu => ?_⟩
  let P := (Stationary.iid ℤ (b.tilt hs).diffLaw).prod (e.law : Measure Noise)
  have : IsProbabilityMeasure (e.law : Measure Noise) := e.law.prop
  have : IsProbabilityMeasure (Stationary.iid ℤ (b.tilt hs).diffLaw) := by
    unfold Stationary.iid; infer_instance
  have : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  have hset : ({q : (Stationary.Layer × Noise) × LAT02.LayerPath h |
        u * (h : ℝ) ^ (2 / 3 : ℝ) <
          |(q.2.landing i : ℝ) - ((i : ℝ) - b.velocity s * (h : ℝ))|} : Set _) =
      univ ×ˢ {π | u * (h : ℝ) ^ (2 / 3 : ℝ) <
        |(π.landing i : ℝ) - ((i : ℝ) - b.velocity s * (h : ℝ))|} := by
    ext q; simp
  rw [hset, compProd_real_snd_eq_integral _ _ MeasurableSet.of_discrete]
  exact htail s hs hs_mem e k i h hh u hu

end KSZ.Work.LAT03

import KSZ.Work.LAT01
import KSZ.Work.LAT03
import KSZ.Work.LAT05
import KSZ.Work.LAT06
import KSZ.Work.LAT08

/-!
# One-point upper tail in every direction (§4.1, `LAT-09`)

Completes Proposition `prop:point` (`ksz.tex:723-734`, proof lines `805-815`, eq. `(upper)`) for
general `J : TiltWindow b r` and `IN01.Source`:

For any closed set `K ⊆ Ioo (b.velocity J.hi) (b.velocity J.lo)` and any compact set
`K₀ ⊆ interior K`, there exist uniform constants `C > 0` and `c > 0` such that for every
`s ∈ Icc J.lo J.hi` with `b.velocity s ∈ K₀`, every `e : Environment`, every `src : Site`,
every `i, j : ℕ` with `n = i + j ≥ 1` (including both axes `i = 0` and `j = 0`), and every
`u ≥ 1` (indeed every `u ≥ 0`),
`Pr { F_s(src, src + (i, j)) > -c (i - v_s n)^2 / n + u n^(1/3) } ≤ C exp(-c u)`.

Proof structure:
1. **Compact separation (`compact_subset_interior_sep`)**: obtain a uniform gap `δ_sep > 0`
   between `K₀` and `Kᶜ`.
2. **Uniform quadratic Taylor upper bound (`taylor_quad_upper_of_deriv2_le`)**: a single
   two-sided second-order Taylor lemma drives both:
   - the uniform linear plane decrease (`plane_tilt_shift_drop`) when shifting the tilt from `s`
     to `s' = s + σ η` with `σ` opposite to the sign of `ρ - v_s` and fixed small `η > 0`, and
   - the uniform quadratic CGF upper bound (`cgf_quad_upper`) on compact subsets of the interior
     of the exponential-moment domain.
3. **Separate-leg Chernoff bound (`centered_iid_leg_chernoff`)**: applies exponential Markov to a
   sum of `m : ℕ` i.i.d. centered tilted increments (including `m = 0`) at a fixed small parameter
   `θ > 0`, without assuming mutual independence between the horizontal and vertical legs.
4. **Main theorem (`point_upper_tail_from`, `point_upper_tail`, `point_upper_tail_nat`,
   `prop_point`)**:
   - Inside `K`: combines `TiltWindow.shape_strict_bound` with `LAT08.point_moment` and Markov at
     moment order `p = u / (2 C_pt)` (absorbing `u < 2 C_pt` into `C = 2`).
   - Outside `K` (including both axes): shifts `s ↦ s'`, uses `LAT06.point_le_quadrant_ae` for
     stationary domination in the same uniforms, telescopes the stationary quadrant into its bottom
     horizontal leg (`LAT01.input_law`) and right vertical leg (`LAT01.top_right`), and applies a
     union bound plus separate Chernoff estimates to each leg.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal Classical
open KSZ.Model

noncomputable section

namespace KSZ.Work.LAT09

private local instance : IsProbabilityMeasure Boundary.uniform where
  measure_univ := by
    rw [Boundary.uniform, Measure.restrict_apply_univ, Real.volume_Ioo]
    simp

/-! ## Section 1: Compact separation and second-order Taylor upper bound -/

/-- A compact subset `K₀` of `interior K` is uniformly separated from `Kᶜ`. -/
private theorem compact_subset_interior_sep {K K₀ : Set ℝ} (hK₀_comp : IsCompact K₀)
    (hK₀_sub : K₀ ⊆ interior K) (hK₀_ne : K₀.Nonempty) :
    ∃ δ > 0, ∀ x ∈ K₀, ∀ y : ℝ, y ∉ K → δ ≤ |y - x| := by
  have hrad : ∀ x : ℝ, x ∈ K₀ → ∃ r > 0, Metric.ball x r ⊆ interior K := fun x hx =>
    Metric.isOpen_iff.mp isOpen_interior x (hK₀_sub hx)
  choose r hr_pos hr_sub using fun x (hx : x ∈ K₀) => hrad x hx
  let rad : ℝ → ℝ := fun x => if hx : x ∈ K₀ then r x hx else 1
  have hrad_pos : ∀ x, 0 < rad x := fun x => by
    dsimp [rad]; split_ifs with hx
    · exact hr_pos x hx
    · exact zero_lt_one
  have hcover : K₀ ⊆ ⋃ x ∈ K₀, Metric.ball x (rad x / 2) := fun x hx =>
    Set.mem_biUnion hx (Metric.mem_ball_self (half_pos (hrad_pos x)))
  obtain ⟨F, hFK₀, hFfin, hFcov⟩ := hK₀_comp.elim_finite_subcover_image
    (fun x _ => Metric.isOpen_ball) hcover
  let Ffs : Finset ℝ := hFfin.toFinset
  have hFne : Ffs.Nonempty := by
    rcases hK₀_ne with ⟨x, hx⟩
    have hxF := hFcov hx
    simp only [Set.mem_iUnion] at hxF
    rcases hxF with ⟨x₀, hx₀F, _⟩
    exact ⟨x₀, hFfin.mem_toFinset.mpr hx₀F⟩
  let δ : ℝ := Finset.inf' Ffs hFne (fun x => rad x / 2)
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hFne).mpr fun x _ => half_pos (hrad_pos x)
  refine ⟨δ, hδ_pos, fun x hx y hy => ?_⟩
  have hxF := hFcov hx
  simp only [Set.mem_iUnion] at hxF
  rcases hxF with ⟨x₀, hx₀F, hxx₀⟩
  have hx₀K₀ : x₀ ∈ K₀ := hFK₀ hx₀F
  have hrad_eq : rad x₀ = r x₀ hx₀K₀ := dite_eq_left hx₀K₀
  have hball_sub : Metric.ball x₀ (rad x₀) ⊆ K := by
    rw [hrad_eq]; exact (hr_sub x₀ hx₀K₀).trans interior_subset
  have hy_not_ball : ¬ dist y x₀ < rad x₀ := fun hlt => hy (hball_sub hlt)
  have hdist_ge : rad x₀ ≤ dist y x₀ := not_lt.mp hy_not_ball
  have htri : dist y x₀ ≤ dist y x + dist x x₀ := dist_triangle y x x₀
  have hxx₀' : dist x x₀ < rad x₀ / 2 := hxx₀
  have hδ_le : δ ≤ rad x₀ / 2 :=
    Finset.inf'_le (f := fun z => rad z / 2) (hFfin.mem_toFinset.mpr hx₀F)
  have hdyx : dist y x = |y - x| := Real.dist_eq y x
  linarith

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

/-- Two-sided quadratic Taylor upper bound from a uniform second-derivative upper bound on `[l, u]`. -/
private theorem taylor_quad_upper_of_deriv2_le {f f' f'' : ℝ → ℝ} {l u M : ℝ}
    (hf : ∀ t ∈ Icc l u, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Icc l u, HasDerivAt f' (f'' t) t)
    (hM : ∀ t ∈ Icc l u, |f'' t| ≤ M)
    {x y : ℝ} (hx : x ∈ Icc l u) (hy : y ∈ Icc l u) :
    f y - f x - f' x * (y - x) ≤ (M / 2) * (y - x) ^ 2 := by
  let h : ℝ := y - x
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t * h ∈ Icc l u := fun t ht => by
    have h1 : x + t * h = (1 - t) * x + t * y := by dsimp [h]; ring
    rw [h1]
    exact convex_Icc l u hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  let g : ℝ → ℝ := fun t => (M / 2) * (t * h) ^ 2 - (f (x + t * h) - f x - f' x * (t * h))
  let g' : ℝ → ℝ := fun t => M * t * h ^ 2 - (f' (x + t * h) - f' x) * h
  let g'' : ℝ → ℝ := fun t => (M - f'' (x + t * h)) * h ^ 2
  have hlin (t : ℝ) : HasDerivAt (fun s : ℝ => x + s * h) h t := by
    have := ((hasDerivAt_id t).mul_const h).const_add x
    simpa only [id_eq, one_mul] using this
  have hdg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht => by
    have h1 : HasDerivAt (fun s : ℝ => (M / 2) * (s * h) ^ 2) (M * t * h ^ 2) t := by
      have hsq : HasDerivAt (fun s : ℝ => (s * h) ^ 2) (2 * (t * h) * h) t := by
        have hd := ((hasDerivAt_id t).mul_const h).pow 2
        refine (hd.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
        simp only [id_eq, one_mul, Nat.cast_ofNat]
        ring
      exact (hsq.const_mul (M / 2)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ => f (x + s * h)) (f' (x + t * h) * h) t :=
      (hf (x + t * h) (hseg t ht)).comp t (hlin t)
    have h3 : HasDerivAt (fun s : ℝ => f' x * (s * h)) (f' x * h) t := by
      have := ((hasDerivAt_id t).mul_const h).const_mul (f' x)
      simpa only [id_eq, one_mul] using this
    have hsub : HasDerivAt (fun s : ℝ => f (x + s * h) - f x - f' x * (s * h))
        ((f' (x + t * h) - f' x) * h) t :=
      ((h2.sub_const (f x)).sub h3).congr_deriv (by ring)
    exact h1.sub hsub
  have hdg' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g' (g'' t) t := fun t ht => by
    have h1 : HasDerivAt (fun s : ℝ => M * s * h ^ 2) (M * h ^ 2) t := by
      have := ((hasDerivAt_id t).const_mul M).mul_const (h ^ 2)
      simpa only [id_eq, mul_one] using this
    have h2 : HasDerivAt (fun s : ℝ => (f' (x + s * h) - f' x) * h)
        (f'' (x + t * h) * h ^ 2) t := by
      have hc := (((hf' (x + t * h) (hseg t ht)).comp t (hlin t)).sub_const (f' x)).mul_const h
      exact hc.congr_deriv (by ring)
    exact (h1.sub h2).congr_deriv (by dsimp [g'']; ring)
  have hg''_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ g'' t := fun t ht => by
    dsimp [g'']
    have hle : f'' (x + t * h) ≤ M := (le_abs_self _).trans (hM _ (hseg t ht))
    exact mul_nonneg (sub_nonneg.mpr hle) (sq_nonneg h)
  have hg'_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ g' t :=
    nonneg_on_unit_of_hasDerivAt_nonneg (by dsimp [g']; simp) hdg' hg''_nn
  have hg_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ g t :=
    nonneg_on_unit_of_hasDerivAt_nonneg (by dsimp [g]; simp) hdg hg'_nn
  have h1 := hg_nn 1 ⟨zero_le_one, le_rfl⟩
  dsimp [g, h] at h1
  have hxy : x + 1 * (y - x) = y := by ring
  rw [hxy, one_mul] at h1
  linarith

/-! ## Section 2: Uniform CGF quadratic upper bound and single-leg Chernoff inequality -/

private theorem cgf_quad_upper (μ : ProbabilityMeasure ℝ) {l u : ℝ} (hlu : l ≤ u)
    (hdom : ∀ t ∈ Icc l u, t ∈ interior (integrableExpSet id (μ : Measure ℝ))) :
    ∃ M₂ ≥ (1 : ℝ), ∀ c ∈ Icc l u, ∀ θ : ℝ, c + θ ∈ Icc l u →
      cgf id (μ : Measure ℝ) (c + θ) - cgf id (μ : Measure ℝ) c - tiltMoment μ 1 c * θ ≤
        (M₂ / 2) * θ ^ 2 := by
  have hcont : ContinuousOn (fun t => |tiltVar μ t|) (Icc l u) := fun t ht =>
    (tiltVar_hasDerivAt (μ := μ) (hdom t ht)).continuousAt.abs.continuousWithinAt
  obtain ⟨t₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hlu) hcont
  let M₂ : ℝ := max |tiltVar μ t₀| 1
  have hM₂_ge1 : 1 ≤ M₂ := le_max_right _ _
  refine ⟨M₂, hM₂_ge1, fun c hc θ hct => ?_⟩
  have hf : ∀ t ∈ Icc l u, HasDerivAt (cgf id (μ : Measure ℝ)) (tiltMoment μ 1 t) t := fun t ht => by
    rw [tiltMean_eq_cgf (hdom t ht)]
    exact (analyticAt_cgf (hdom t ht)).differentiableAt.hasDerivAt
  have hf' : ∀ t ∈ Icc l u, HasDerivAt (tiltMoment μ 1) (tiltVar μ t) t := fun t ht =>
    tiltMean_hasDerivAt (hdom t ht)
  have hbd : ∀ t ∈ Icc l u, |tiltVar μ t| ≤ M₂ := fun t ht =>
    le_trans (hmax ht) (le_max_left _ _)
  have htay := taylor_quad_upper_of_deriv2_le hf hf' hbd hc hct
  simpa only [add_sub_cancel_left] using htay

private theorem markov_exp_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {θ M τ : ℝ} (hθ : 0 < θ)
    (hint : Integrable (fun ω => Real.exp (θ * X ω)) P)
    (hmgf : (∫ ω, Real.exp (θ * X ω) ∂P) ≤ M) :
    P.real {ω | τ < X ω} ≤ M * Real.exp (-θ * τ) := by
  have hsub : {ω | τ < X ω} ⊆ {ω | Real.exp (θ * τ) ≤ Real.exp (θ * X ω)} := fun ω hω =>
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hω) hθ.le)
  have hmeas_le : P.real {ω | τ < X ω} ≤ P.real {ω | Real.exp (θ * τ) ≤ Real.exp (θ * X ω)} :=
    measureReal_mono hsub (measure_ne_top P _)
  have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun _ => (Real.exp_pos _).le)
    hint (Real.exp (θ * τ))
  have hdiv : P.real {ω | Real.exp (θ * τ) ≤ Real.exp (θ * X ω)} ≤ M / Real.exp (θ * τ) := by
    rw [le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact hmk.trans hmgf
  refine hmeas_le.trans (hdiv.trans_eq ?_)
  rw [div_eq_mul_inv, ← Real.exp_neg, neg_mul]

/-- Uniform Chernoff upper bound for a sum of `m` i.i.d. centered tilted increments (including
`m = 0`), with parameter `θ` chosen uniformly over `[l, u]`. -/
private theorem centered_iid_leg_chernoff {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : ProbabilityMeasure ℝ} {c θ M₂ : ℝ} {m : ℕ}
    (hc : c ∈ interior (integrableExpSet id (μ : Measure ℝ)))
    (hct : c + θ ∈ interior (integrableExpSet id (μ : Measure ℝ)))
    (hθ : 0 < θ)
    (hquad : cgf id (μ : Measure ℝ) (c + θ) - cgf id (μ : Measure ℝ) c -
      tiltMoment μ 1 c * θ ≤ (M₂ / 2) * θ ^ 2)
    {Y : Ω → Fin m → ℝ}
    (hmp : MeasurePreserving Y P (Stationary.iid (Fin m) (expTilt (μ : Measure ℝ) c)))
    (τ : ℝ) :
    P.real {ω | τ < ∑ k : Fin m, (Y ω k - tiltMoment μ 1 c)} ≤
      Real.exp ((M₂ / 2) * θ ^ 2 * (m : ℝ) - θ * τ) := by
  let ν : Measure ℝ := expTilt (μ : Measure ℝ) c
  have hν_prob : IsProbabilityMeasure ν := expTilt_probability (interior_subset hc)
  have hc_int : c ∈ integrableExpSet id (μ : Measure ℝ) := interior_subset hc
  have hct_int : c + θ ∈ integrableExpSet id (μ : Measure ℝ) := interior_subset hct
  have hmgf_c_pos : 0 < mgf id (μ : Measure ℝ) c := mgf_pos hc_int
  have hmgf_ct_pos : 0 < mgf id (μ : Measure ℝ) (c + θ) := mgf_pos hct_int
  -- Single-step MGF identity and bound under `ν = expTilt μ c`.
  have hstep_eq : (∫ x, Real.exp (θ * (x - tiltMoment μ 1 c)) ∂ν) =
      Real.exp (cgf id (μ : Measure ℝ) (c + θ) - cgf id (μ : Measure ℝ) c -
        tiltMoment μ 1 c * θ) := by
    have hmul : (fun x : ℝ => Real.exp (θ * (x - tiltMoment μ 1 c))) =
        fun x : ℝ => Real.exp (-(θ * tiltMoment μ 1 c)) * Real.exp (θ * x) := by
      funext x; rw [← Real.exp_add]; congr 1; ring
    rw [hmul, integral_const_mul]
    have hmgf_eq : (∫ x, Real.exp (θ * x) ∂ν) =
        mgf id (μ : Measure ℝ) (c + θ) / mgf id (μ : Measure ℝ) c := by
      simpa only [mgf, id_eq] using mgf_expTilt (μ : Measure ℝ) c θ
    rw [hmgf_eq, cgf, cgf, ← Real.log_div hmgf_ct_pos.ne' hmgf_c_pos.ne',
      sub_eq_add_neg, Real.exp_add, Real.exp_log (div_pos hmgf_ct_pos hmgf_c_pos),
      mul_comm, show -(θ * tiltMoment μ 1 c) = -(tiltMoment μ 1 c * θ) by ring]
  have hstep_mgf : (∫ x, Real.exp (θ * (x - tiltMoment μ 1 c)) ∂ν) ≤
      Real.exp ((M₂ / 2) * θ ^ 2) :=
    hstep_eq.le.trans (Real.exp_le_exp.mpr hquad)
  have hstep_pos : 0 < ∫ x, Real.exp (θ * (x - tiltMoment μ 1 c)) ∂ν := by
    rw [hstep_eq]; exact Real.exp_pos _
  -- Product MGF of the `m`-step i.i.d. sum.
  let g : (Fin m → ℝ) → ℝ := fun z => ∏ k : Fin m, Real.exp (θ * (z k - tiltMoment μ 1 c))
  have hg_meas : Measurable g :=
    Finset.measurable_prod _ fun k _ =>
      Real.measurable_exp.comp (measurable_const.mul ((measurable_pi_apply k).sub measurable_const))
  have hpi_eq : Stationary.iid (Fin m) ν = Measure.pi (fun _ : Fin m => ν) := by
    simp only [Stationary.iid, Measure.infinitePi_eq_pi]
  have hmp_pi : MeasurePreserving Y P (Measure.pi fun _ : Fin m => ν) := hpi_eq ▸ hmp
  have hg_int_eq : (∫ z, g z ∂Measure.pi fun _ : Fin m => ν) =
      (∫ x, Real.exp (θ * (x - tiltMoment μ 1 c)) ∂ν) ^ m := by
    simpa [g, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      MeasureTheory.integral_fintype_prod_eq_prod
        (μ := fun _ : Fin m => ν)
        (f := fun (_ : Fin m) (x : ℝ) => Real.exp (θ * (x - tiltMoment μ 1 c)))
  have hg_int : Integrable g (Measure.pi fun _ : Fin m => ν) := by
    by_contra hni
    have h0 := integral_undef hni
    rw [hg_int_eq] at h0
    exact (pow_pos hstep_pos m).ne' h0
  have hcomp : (fun ω => Real.exp (θ * ∑ k : Fin m, (Y ω k - tiltMoment μ 1 c))) = g ∘ Y := by
    funext ω; simp only [Function.comp_apply, g, Finset.mul_sum, Real.exp_sum]
  have hY_int : Integrable (fun ω => Real.exp (θ * ∑ k : Fin m, (Y ω k - tiltMoment μ 1 c))) P := by
    rw [hcomp]
    exact hmp_pi.integrable_comp_of_integrable hg_int
  have hY_mgf : (∫ ω, Real.exp (θ * ∑ k : Fin m, (Y ω k - tiltMoment μ 1 c)) ∂P) ≤
      Real.exp ((M₂ / 2) * θ ^ 2 * (m : ℝ)) := by
    have heq : (∫ ω, Real.exp (θ * ∑ k : Fin m, (Y ω k - tiltMoment μ 1 c)) ∂P) =
        (∫ x, Real.exp (θ * (x - tiltMoment μ 1 c)) ∂ν) ^ m := by
      calc
        (∫ ω, Real.exp (θ * ∑ k : Fin m, (Y ω k - tiltMoment μ 1 c)) ∂P)
          = ∫ ω, g (Y ω) ∂P := by rw [hcomp]; rfl
        _ = ∫ z, g z ∂Measure.map Y P :=
            (integral_map hmp_pi.measurable.aemeasurable hg_meas.aestronglyMeasurable).symm
        _ = (∫ x, Real.exp (θ * (x - tiltMoment μ 1 c)) ∂ν) ^ m := by
            rw [hmp_pi.map_eq, hg_int_eq]
    rw [heq]
    have hpow := pow_le_pow_left₀ (integral_nonneg fun _ => (Real.exp_pos _).le) hstep_mgf m
    refine hpow.trans_eq ?_
    rw [← Real.exp_nat_mul]
    congr 1; ring
  have hmk := markov_exp_tail hθ hY_int hY_mgf (τ := τ)
  refine hmk.trans_eq ?_
  rw [← Real.exp_add]
  congr 1; ring

/-! ## Section 3: Uniform linear plane drop under opposite tilt shift -/

/-- Shifting `s` by a small fixed amount `η` opposite to the sign of `ρ - v_s` decreases the
stationary plane by at least `c₃ * n` uniformly over `s ∈ [J.lo, J.hi]` and `ρ ∈ [0, 1]` with
`|ρ - v_s| ≥ δ_sep`, while staying inside `[J.lo - δ_dom, J.hi + δ_dom]` (leaving an extra margin
`δ_dom` inside `TiltDomain` for the leg Chernoff bounds). -/
private theorem plane_tilt_shift_drop {b : Boundary} {r : Rule} (J : TiltWindow b r)
    {δ_dom δ_sep : ℝ} (hδ_dom : 0 < δ_dom) (hδ_sep : 0 < δ_sep)
    (hmargin : ∀ t ∈ Icc (J.lo - 2 * δ_dom) (J.hi + 2 * δ_dom), b.TiltDomain t) :
    ∃ η > 0, η ≤ δ_dom ∧ ∃ c₃ > 0,
      ∀ s ∈ Icc J.lo J.hi, ∀ ρ ∈ Icc (0 : ℝ) 1, δ_sep ≤ |ρ - b.velocity s| →
        let s' : ℝ := s + (if b.velocity s < ρ then -1 else 1) * η
        s' ∈ Icc (J.lo - δ_dom) (J.hi + δ_dom) ∧
        J.plane s' ρ (1 - ρ) - J.plane s ρ (1 - ρ) ≤ -c₃ := by
  let l : ℝ := J.lo - δ_dom
  let u : ℝ := J.hi + δ_dom
  have hlu : l ≤ u := by dsimp [l, u]; linarith [J.ordered]
  have hdom_lu : ∀ t ∈ Icc l u, b.TiltDomain t := fun t ht =>
    hmargin t ⟨by dsimp [l] at ht; linarith [ht.1], by dsimp [u] at ht; linarith [ht.2]⟩
  -- Uniform positive lower bound `S_min > 0` for `S(s) = tiltVar μ s + tiltVar ν (-s)` on `[J.lo, J.hi]`.
  let Sfn : ℝ → ℝ := fun t => tiltVar b.μ t + tiltVar b.ν (-t)
  have hS_cont : ContinuousOn Sfn (Icc J.lo J.hi) := fun t ht => by
    have hd := J.inside t ht
    exact ((tiltVar_hasDerivAt (μ := b.μ) hd.1).continuousAt.add
      ((tiltVar_hasDerivAt (μ := b.ν) hd.2).comp t (hasDerivAt_neg' t)).continuousAt).continuousWithinAt
  obtain ⟨tS, htS, hS_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr J.ordered) hS_cont
  let S_min : ℝ := Sfn tS
  have hS_min_pos : 0 < S_min := (b.tilt (J.inside tS htS)).S_pos
  -- Uniform upper bound `M₃` for `|tiltThird b.μ t|` and `|tiltThird b.ν (-t)|` on `[l, u]`.
  have h3μ_cont : ContinuousOn (fun t => |tiltThird b.μ t|) (Icc l u) := fun t ht => by
    have hd := (hdom_lu t ht).1
    have hana : AnalyticAt ℝ (iteratedDeriv 3 (cgf id (b.μ : Measure ℝ))) t := by
      have h0 := (analyticAt_cgf hd).deriv.deriv.deriv
      simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using h0
    have hev : tiltThird b.μ =ᶠ[𝓝 t] iteratedDeriv 3 (cgf id (b.μ : Measure ℝ)) := by
      filter_upwards [isOpen_interior.eventually_mem hd] with z hz using tiltThird_eq_cgf hz
    exact (hana.continuousAt.congr hev.symm).abs.continuousWithinAt
  have h3ν_cont : ContinuousOn (fun t => |tiltThird b.ν (-t)|) (Icc l u) := fun t ht => by
    have hd := (hdom_lu t ht).2
    have hana : AnalyticAt ℝ (iteratedDeriv 3 (cgf id (b.ν : Measure ℝ))) (-t) := by
      have h0 := (analyticAt_cgf hd).deriv.deriv.deriv
      simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using h0
    have hev : tiltThird b.ν =ᶠ[𝓝 (-t)] iteratedDeriv 3 (cgf id (b.ν : Measure ℝ)) := by
      filter_upwards [isOpen_interior.eventually_mem hd] with z hz using tiltThird_eq_cgf hz
    exact ((hana.continuousAt.congr hev.symm).comp continuous_neg.continuousAt).abs.continuousWithinAt
  obtain ⟨tμ, _, hmaxμ⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hlu) h3μ_cont
  obtain ⟨tν, _, hmaxν⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hlu) h3ν_cont
  let M₃ : ℝ := |tiltThird b.μ tμ| + |tiltThird b.ν (-tν)| + 1
  have hM₃_pos : 0 < M₃ := by dsimp [M₃]; positivity
  let η : ℝ := min δ_dom (S_min * δ_sep / (2 * M₃))
  have hη_pos : 0 < η := lt_min hδ_dom (by positivity)
  have hη_le_dom : η ≤ δ_dom := min_le_left _ _
  have hη_le_quad : η ≤ S_min * δ_sep / (2 * M₃) := min_le_right _ _
  let c₃ : ℝ := (3 / 4 : ℝ) * S_min * δ_sep * η
  have hc₃_pos : 0 < c₃ := by dsimp [c₃]; positivity
  refine ⟨η, hη_pos, hη_le_dom, c₃, hc₃_pos, fun s hs ρ hρ hgap => ?_⟩
  intro s'
  have hs_lu : s ∈ Icc l u := ⟨by dsimp [l]; linarith [hs.1], by dsimp [u]; linarith [hs.2]⟩
  have hs'_lu : s' ∈ Icc l u := by
    dsimp [s', l, u]
    split_ifs <;> constructor <;> linarith [hs.1, hs.2]
  refine ⟨hs'_lu, ?_⟩
  -- Apply `taylor_quad_upper_of_deriv2_le` to `f(t) = J.plane t ρ (1 - ρ)`.
  let f : ℝ → ℝ := fun t => J.plane t ρ (1 - ρ)
  let f' : ℝ → ℝ := fun t => ρ * tiltVar b.μ t - (1 - ρ) * tiltVar b.ν (-t)
  let f'' : ℝ → ℝ := fun t => ρ * tiltThird b.μ t + (1 - ρ) * tiltThird b.ν (-t)
  have hf : ∀ t ∈ Icc l u, HasDerivAt f (f' t) t := fun t ht => by
    have hd := hdom_lu t ht
    have h1 := (tiltMean_hasDerivAt (μ := b.μ) hd.1).const_mul ρ
    have h2 := ((tiltMean_hasDerivAt (μ := b.ν) hd.2).comp t (hasDerivAt_neg' t)).const_mul (1 - ρ)
    exact ((h1.add h2).congr_deriv (by dsimp [f']; ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun y => by dsimp [f, TiltWindow.plane, Function.comp_apply])
  have hf' : ∀ t ∈ Icc l u, HasDerivAt f' (f'' t) t := fun t ht => by
    have hd := hdom_lu t ht
    have h1 := (tiltVar_hasDerivAt (μ := b.μ) hd.1).const_mul ρ
    have h2 := ((tiltVar_hasDerivAt (μ := b.ν) hd.2).comp t (hasDerivAt_neg' t)).const_mul (1 - ρ)
    exact ((h1.sub h2).congr_deriv (by dsimp [f'']; ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun y => by dsimp [f', Function.comp_apply])
  have hM : ∀ t ∈ Icc l u, |f'' t| ≤ M₃ := fun t ht => by
    have h1 : |tiltThird b.μ t| ≤ |tiltThird b.μ tμ| := hmaxμ ht
    have h2 : |tiltThird b.ν (-t)| ≤ |tiltThird b.ν (-tν)| := hmaxν ht
    have hρ0 : 0 ≤ ρ := hρ.1
    have hρ1 : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ.2
    calc
      |f'' t| ≤ |ρ * tiltThird b.μ t| + |(1 - ρ) * tiltThird b.ν (-t)| := abs_add_le _ _
      _ = ρ * |tiltThird b.μ t| + (1 - ρ) * |tiltThird b.ν (-t)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hρ0, abs_of_nonneg hρ1]
      _ ≤ 1 * |tiltThird b.μ tμ| + 1 * |tiltThird b.ν (-tν)| :=
          add_le_add (mul_le_mul hρ.2 h1 (abs_nonneg _) zero_le_one)
            (mul_le_mul (by linarith) h2 (abs_nonneg _) zero_le_one)
      _ ≤ M₃ := by dsimp [M₃]; linarith
  have htay := taylor_quad_upper_of_deriv2_le hf hf' hM hs_lu hs'_lu
  -- Evaluate the linear term `f'(s) * (s' - s) ≤ -S_min * δ_sep * η`.
  have hSs_ge : S_min ≤ Sfn s := hS_min hs
  have hSs_pos : 0 < Sfn s := (b.tilt (J.inside s hs)).S_pos
  have hf's_eq : f' s = Sfn s * (ρ - b.velocity s) := by
    dsimp [f', Sfn, Boundary.velocity]
    rw [mul_sub, mul_div_cancel₀ _ hSs_pos.ne']
    ring
  have hdiff_eq : s' - s = (if b.velocity s < ρ then -1 else 1) * η := by dsimp [s']; ring
  have hlin_le : f' s * (s' - s) ≤ -S_min * δ_sep * η := by
    rw [hf's_eq, hdiff_eq]
    by_cases hlt : b.velocity s < ρ
    · rw [ite_eq_left hlt]
      have habs : ρ - b.velocity s = |ρ - b.velocity s| := (abs_of_pos (sub_pos.mpr hlt)).symm
      rw [habs]
      have h1 : S_min * δ_sep ≤ Sfn s * |ρ - b.velocity s| :=
        mul_le_mul hSs_ge hgap hδ_sep.le hSs_pos.le
      have h2 := mul_le_mul_of_nonneg_right h1 hη_pos.le
      linarith
    · rw [ite_eq_right hlt]
      have hle : ρ - b.velocity s ≤ 0 := sub_nonpos.mpr (not_lt.mp hlt)
      have habs : ρ - b.velocity s = -|ρ - b.velocity s| := by
        rw [abs_of_nonpos hle, neg_neg]
      rw [habs]
      have h1 : S_min * δ_sep ≤ Sfn s * |ρ - b.velocity s| :=
        mul_le_mul hSs_ge hgap hδ_sep.le hSs_pos.le
      have h2 := mul_le_mul_of_nonneg_right h1 hη_pos.le
      linarith
  have hsq_eq : (s' - s) ^ 2 = η ^ 2 := by
    rw [hdiff_eq]; split_ifs <;> ring
  have hquad_le : (M₃ / 2) * η ^ 2 ≤ (1 / 4 : ℝ) * S_min * δ_sep * η := by
    have h1 : M₃ * η ≤ S_min * δ_sep / 2 := by
      have := mul_le_mul_of_nonneg_left hη_le_quad hM₃_pos.le
      have hc : M₃ * (S_min * δ_sep / (2 * M₃)) = S_min * δ_sep / 2 := by
        field_simp [hM₃_pos.ne']
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hη_pos.le
    linarith
  rw [hsq_eq] at htay
  change f s' - f s ≤ -c₃
  dsimp [c₃]
  linarith

/-! ## Section 4: Main one-point upper tail theorem and full Proposition `prop:point` -/

/-- Stationary quadrant telescoping along the bottom horizontal leg and right vertical leg,
valid for all `i, j : ℕ` (including both axes `i = 0` and `j = 0`). -/
private theorem quadrant_sub_plane_eq_legs {b : Boundary} {r : Rule} (J : TiltWindow b r)
    (s : ℝ) (q : Stationary.Layer × Noise) (i j : ℕ) :
    LAT01.quadrant r 0 0 q i j - J.plane s (i : ℝ) (j : ℝ) =
      (∑ k : Fin i, ((LAT01.input r 0 0 i j q).1 k - tiltMoment b.μ 1 s)) +
      (∑ l : Fin j, ((LAT01.quadrant r 0 0 q i (l.val + 1) - LAT01.quadrant r 0 0 q i l.val) -
        tiltMoment b.ν 1 (-s))) := by
  have hsol := LAT01.solves r 0 0 i j q
  have hbot : (∑ k : Fin i, (LAT01.input r 0 0 i j q).1 k) =
      LAT01.quadrant r 0 0 q i 0 - LAT01.quadrant r 0 0 q 0 0 := by
    have he (k : Fin i) : (LAT01.input r 0 0 i j q).1 k =
        LAT01.quadrant r 0 0 q (k.val + 1) 0 - LAT01.quadrant r 0 0 q k.val 0 := by
      rw [hsol.bottom k, add_sub_cancel_left]
    simp_rw [he]
    exact (Fin.sum_univ_eq_sum_range
      (fun k => LAT01.quadrant r 0 0 q (k + 1) 0 - LAT01.quadrant r 0 0 q k 0) i).trans
      (Finset.sum_range_sub (fun k => LAT01.quadrant r 0 0 q k 0) i)
  have hright : (∑ l : Fin j, (LAT01.quadrant r 0 0 q i (l.val + 1) - LAT01.quadrant r 0 0 q i l.val)) =
      LAT01.quadrant r 0 0 q i j - LAT01.quadrant r 0 0 q i 0 :=
    (Fin.sum_univ_eq_sum_range
      (fun l => LAT01.quadrant r 0 0 q i (l + 1) - LAT01.quadrant r 0 0 q i l) j).trans
      (Finset.sum_range_sub (fun l => LAT01.quadrant r 0 0 q i l) j)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hbot, hright, hsol.apex]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, TiltWindow.plane]
  ring

/-- Exterior-regime Chernoff step: given a shifted tilt `s'` with uniform linear plane decrease
`J.plane s' i j - J.plane s i j ≤ -c₃ nR` and quadratic CGF bounds at `θμ, θν > 0`, dominates the
point height by the `s'`-stationary quadrant and bounds its bottom and right legs separately. -/
private theorem exterior_upper_tail {b : Boundary} {r : Rule} (J : TiltWindow b r)
    {s s' c c₃ θμ θν M₂μ M₂ν u : ℝ} {e : Environment} {i j : ℕ}
    (hs_mem : s ∈ Icc J.lo J.hi) (hs'_dom : b.TiltDomain s')
    (hθμ_pos : 0 < θμ) (hθν_pos : 0 < θν)
    (hM₂μ_pos : 0 < M₂μ) (hM₂ν_pos : 0 < M₂ν)
    (hc₃_pos : 0 < c₃) (hc_le_c3 : c ≤ c₃ / 2)
    (hc_le_θμ : c ≤ θμ / 2) (hc_le_θν : c ≤ θν / 2)
    (hθμ_le : θμ ≤ c₃ / (2 * M₂μ)) (hθν_le : θν ≤ c₃ / (2 * M₂ν))
    (hs'_θμ_dom : s' + θμ ∈ interior (integrableExpSet id (b.μ : Measure ℝ)))
    (hns'_θν_dom : -s' + θν ∈ interior (integrableExpSet id (b.ν : Measure ℝ)))
    (hquadμ : cgf id (b.μ : Measure ℝ) (s' + θμ) - cgf id (b.μ : Measure ℝ) s' -
      tiltMoment b.μ 1 s' * θμ ≤ (M₂μ / 2) * θμ ^ 2)
    (hquadν : cgf id (b.ν : Measure ℝ) (-s' + θν) - cgf id (b.ν : Measure ℝ) (-s') -
      tiltMoment b.ν 1 (-s') * θν ≤ (M₂ν / 2) * θν ^ 2)
    (hij : 1 ≤ i + j) (hu : 0 ≤ u)
    (hdrop_ij : J.plane s' (i : ℝ) (j : ℝ) - J.plane s (i : ℝ) (j : ℝ) ≤
      -c₃ * ((i : ℝ) + (j : ℝ))) :
    (e.law : Measure Noise).real
        {ω | -c * ((i : ℝ) - b.velocity s * ((i : ℝ) + (j : ℝ))) ^ 2 / ((i : ℝ) + (j : ℝ)) +
          u * ((i : ℝ) + (j : ℝ)) ^ (1 / 3 : ℝ) <
          height r ω (0, 0) (i + j) i - J.plane s (i : ℝ) (j : ℝ)} ≤
      2 * Real.exp (-c * u) := by
  let nR : ℝ := (i : ℝ) + (j : ℝ)
  have hnR_ge1 : (1 : ℝ) ≤ nR := by dsimp [nR]; exact_mod_cast hij
  have hnR_pos : 0 < nR := zero_lt_one.trans_le hnR_ge1
  have hn13_ge1 : (1 : ℝ) ≤ nR ^ (1 / 3 : ℝ) := Real.one_le_rpow hnR_ge1 (by norm_num)
  have hv_int : 0 < b.velocity s ∧ b.velocity s < 1 := by
    rw [b.velocity_eq (J.inside s hs_mem)]
    exact (b.tilt (J.inside s hs_mem)).v_interior
  have hquad_le_n : ((i : ℝ) - b.velocity s * nR) ^ 2 / nR ≤ nR := by
    have habs : |(i : ℝ) - b.velocity s * nR| ≤ nR :=
      abs_le.mpr ⟨by dsimp [nR]; nlinarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) j],
        by dsimp [nR]; nlinarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) j]⟩
    have hsq : ((i : ℝ) - b.velocity s * nR) ^ 2 ≤ nR ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [div_le_iff₀ hnR_pos]
    simpa only [sq] using hsq
  let E₀ : Set Noise :=
    {ω | -c * ((i : ℝ) - b.velocity s * nR) ^ 2 / nR + u * nR ^ (1 / 3 : ℝ) <
      height r ω (0, 0) (i + j) i - J.plane s (i : ℝ) (j : ℝ)}
  have hE₀_meas : MeasurableSet E₀ :=
    measurableSet_lt measurable_const ((height_meas r (0, 0) (i + j) i).sub measurable_const)
  let P : Measure (Stationary.Layer × Noise) :=
    (Stationary.iid ℤ (b.tilt hs'_dom).diffLaw).prod (e.law : Measure Noise)
  have hdiff_prob : IsProbabilityMeasure (b.tilt hs'_dom).diffLaw := by
    have hm : Measurable Boundary.difference := measurable_fst.sub measurable_snd
    have hinc : IsProbabilityMeasure (b.tilt hs'_dom).incoming := by
      unfold Boundary.incoming; infer_instance
    exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr hinc
  have hP_prob : IsProbabilityMeasure P := by dsimp [P, Stationary.iid]; infer_instance
  have hmp_snd : MeasurePreserving Prod.snd P (e.law : Measure Noise) := measurePreserving_snd
  have hlift : (e.law : Measure Noise).real E₀ = P.real (Prod.snd ⁻¹' E₀) := by
    rw [measureReal_def, measureReal_def, hmp_snd.measure_preimage hE₀_meas.nullMeasurableSet]
  change (e.law : Measure Noise).real E₀ ≤ _
  rw [hlift]
  let Bleg : Stationary.Layer × Noise → ℝ := fun q =>
    ∑ k : Fin i, ((LAT01.input r 0 0 i j q).1 k - tiltMoment b.μ 1 s')
  let Rleg : Stationary.Layer × Noise → ℝ := fun q =>
    ∑ l : Fin j, ((LAT01.quadrant r 0 0 q i (l.val + 1) - LAT01.quadrant r 0 0 q i l.val) -
      tiltMoment b.ν 1 (-s'))
  let τ : ℝ := (c₃ / 4) * nR + (u / 2) * nR ^ (1 / 3 : ℝ)
  have hae_sub : ∀ᵐ q ∂P, q ∈ Prod.snd ⁻¹' E₀ → q ∈ {q | τ < Bleg q} ∪ {q | τ < Rleg q} := by
    filter_upwards [LAT06.point_le_quadrant_ae J.pc hs'_dom e (0, 0) i j] with q hdom hq
    have hgt : -c * ((i : ℝ) - b.velocity s * nR) ^ 2 / nR + u * nR ^ (1 / 3 : ℝ) <
        height r q.2 (0, 0) (i + j) i - J.plane s (i : ℝ) (j : ℝ) := hq
    have hpen : -(c₃ / 2) * nR ≤ -c * ((i : ℝ) - b.velocity s * nR) ^ 2 / nR := by
      have h1 : c * (((i : ℝ) - b.velocity s * nR) ^ 2 / nR) ≤ (c₃ / 2) * nR :=
        mul_le_mul hc_le_c3 hquad_le_n (by positivity) (half_pos hc₃_pos).le
      have heq : -c * ((i : ℝ) - b.velocity s * nR) ^ 2 / nR =
          -(c * (((i : ℝ) - b.velocity s * nR) ^ 2 / nR)) := by ring
      linarith
    have hsum_gt : 2 * τ < Bleg q + Rleg q := by
      have htele := quadrant_sub_plane_eq_legs J s' q i j
      dsimp [τ, Bleg, Rleg]
      linarith
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
    linarith
  have hunion : P.real (Prod.snd ⁻¹' E₀) ≤ P.real {q | τ < Bleg q} + P.real {q | τ < Rleg q} := by
    have h1 : P.real (Prod.snd ⁻¹' E₀) ≤ P.real ({q | τ < Bleg q} ∪ {q | τ < Rleg q}) := by
      rw [measureReal_def, measureReal_def]
      exact ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hae_sub)
    exact h1.trans (measureReal_union_le _ _)
  have hB_mp : MeasurePreserving (fun q => (LAT01.input r 0 0 i j q).1) P
      (Stationary.iid (Fin i) (expTilt (b.μ : Measure ℝ) s')) :=
    measurePreserving_fst.comp (LAT01.input_law (J.pc.tilt hs'_dom).toConditionalQuantile e 0 0 i j)
  have hB_ch := centered_iid_leg_chernoff (μ := b.μ) hs'_dom.1 hs'_θμ_dom hθμ_pos hquadμ hB_mp τ
  have hR_mp : MeasurePreserving
      (fun q (l : Fin j) => LAT01.quadrant r 0 0 q i (l.val + 1) - LAT01.quadrant r 0 0 q i l.val) P
      (Stationary.iid (Fin j) (expTilt (b.ν : Measure ℝ) (-s'))) :=
    measurePreserving_snd.comp (LAT01.top_right J.pc hs'_dom e 0 0 i j)
  have hR_ch := centered_iid_leg_chernoff (μ := b.ν) hs'_dom.2 hns'_θν_dom hθν_pos hquadν hR_mp τ
  have hB_exp : (M₂μ / 2) * θμ ^ 2 * (i : ℝ) - θμ * τ ≤ -c * u := by
    have hMθ : (M₂μ / 2) * θμ ≤ c₃ / 4 := by
      have := mul_le_mul_of_nonneg_left hθμ_le (by positivity : (0 : ℝ) ≤ M₂μ / 2)
      have hc : (M₂μ / 2) * (c₃ / (2 * M₂μ)) = c₃ / 4 := by
        field_simp [hM₂μ_pos.ne']; ring
      linarith
    have hi_le : (i : ℝ) ≤ nR := by dsimp [nR]; linarith [Nat.cast_nonneg (α := ℝ) j]
    have h1 : (M₂μ / 2) * θμ ^ 2 * (i : ℝ) ≤ θμ * ((c₃ / 4) * nR) := by
      calc
        (M₂μ / 2) * θμ ^ 2 * (i : ℝ) = θμ * (((M₂μ / 2) * θμ) * (i : ℝ)) := by ring
        _ ≤ θμ * ((c₃ / 4) * nR) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hMθ hi_le (Nat.cast_nonneg i) (by positivity)) hθμ_pos.le
    have h2 : (θμ / 2) * u ≤ θμ * ((u / 2) * nR ^ (1 / 3 : ℝ)) := by
      have : u ≤ u * nR ^ (1 / 3 : ℝ) := le_mul_of_one_le_right hu hn13_ge1
      nlinarith
    have h3 : c * u ≤ (θμ / 2) * u := mul_le_mul_of_nonneg_right hc_le_θμ hu
    dsimp [τ]; linarith
  have hR_exp : (M₂ν / 2) * θν ^ 2 * (j : ℝ) - θν * τ ≤ -c * u := by
    have hMθ : (M₂ν / 2) * θν ≤ c₃ / 4 := by
      have := mul_le_mul_of_nonneg_left hθν_le (by positivity : (0 : ℝ) ≤ M₂ν / 2)
      have hc : (M₂ν / 2) * (c₃ / (2 * M₂ν)) = c₃ / 4 := by
        field_simp [hM₂ν_pos.ne']; ring
      linarith
    have hj_le : (j : ℝ) ≤ nR := by dsimp [nR]; linarith [Nat.cast_nonneg (α := ℝ) i]
    have h1 : (M₂ν / 2) * θν ^ 2 * (j : ℝ) ≤ θν * ((c₃ / 4) * nR) := by
      calc
        (M₂ν / 2) * θν ^ 2 * (j : ℝ) = θν * (((M₂ν / 2) * θν) * (j : ℝ)) := by ring
        _ ≤ θν * ((c₃ / 4) * nR) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hMθ hj_le (Nat.cast_nonneg j) (by positivity)) hθν_pos.le
    have h2 : (θν / 2) * u ≤ θν * ((u / 2) * nR ^ (1 / 3 : ℝ)) := by
      have : u ≤ u * nR ^ (1 / 3 : ℝ) := le_mul_of_one_le_right hu hn13_ge1
      nlinarith
    have h3 : c * u ≤ (θν / 2) * u := mul_le_mul_of_nonneg_right hc_le_θν hu
    dsimp [τ]; linarith
  have hB_le : P.real {q | τ < Bleg q} ≤ Real.exp (-c * u) :=
    hB_ch.trans (Real.exp_le_exp.mpr hB_exp)
  have hR_le : P.real {q | τ < Rleg q} ≤ Real.exp (-c * u) :=
    hR_ch.trans (Real.exp_le_exp.mpr hR_exp)
  linarith

/-- **One-point upper tail in every direction from an arbitrary source `src : Site` (`ksz.tex:805-815`)**:
for every closed `K ⊆ Ioo (b.velocity J.hi) (b.velocity J.lo)` and compact `K₀ ⊆ interior K`,
there exist uniform `C > 0, c > 0` such that for every `s ∈ Icc J.lo J.hi` with `b.velocity s ∈ K₀`,
every `e : Environment`, every `src : Site`, every `i, j : ℕ` with `1 ≤ i + j` (including both axes
`i = 0` and `j = 0`), and every `u ≥ 0`,
`Pr { height r ω src (i + j) i - J.plane s i j > -c (i - v_s (i + j))^2 / (i + j) + u (i + j)^(1/3) } ≤ C exp(-c u)`. -/
theorem point_upper_tail_from (srcIn : IN01.Source) {b : Boundary} {r : Rule} (J : TiltWindow b r)
    {K K₀ : Set ℝ} (hK_closed : IsClosed K) (hK_sub : K ⊆ Ioo (b.velocity J.hi) (b.velocity J.lo))
    (hK₀_compact : IsCompact K₀) (hK₀_sub : K₀ ⊆ interior K) :
    ∃ C > 0, ∃ c > 0,
      ∀ s ∈ Icc J.lo J.hi, b.velocity s ∈ K₀ →
      ∀ (e : Environment) (src : Site) (i j : ℕ), 1 ≤ i + j →
      ∀ u : ℝ, 0 ≤ u →
        (e.law : Measure Noise).real
            {ω | -c * ((i : ℝ) - b.velocity s * ((i : ℝ) + (j : ℝ))) ^ 2 / ((i : ℝ) + (j : ℝ)) +
              u * ((i : ℝ) + (j : ℝ)) ^ (1 / 3 : ℝ) <
              height r ω src (i + j) i - J.plane s (i : ℝ) (j : ℝ)} ≤
          C * Real.exp (-c * u) := by
  by_cases hK₀_ne : K₀.Nonempty
  swap
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun s _ hs => (hK₀_ne ⟨_, hs⟩).elim⟩
  -- Step 1: Collect uniform constants for both the interior (`ρ ∈ K`) and exterior (`ρ ∉ K`) regimes.
  obtain ⟨δ_sep, hδ_sep, hsep⟩ := compact_subset_interior_sep hK₀_compact hK₀_sub hK₀_ne
  obtain ⟨c_curv, hc_curv, hstrict⟩ := J.shape_strict_bound
  obtain ⟨C_pt, hC_pt, hpt⟩ := LAT08.point_moment srcIn J hK_closed hK_sub
  obtain ⟨δ_dom, hδ_dom, hmargin⟩ := LAT03.tiltDomain_margin b J.ordered J.inside
  obtain ⟨η, hη_pos, hη_le_dom, c₃, hc₃_pos, hdrop⟩ :=
    plane_tilt_shift_drop J hδ_dom hδ_sep hmargin
  -- Uniform CGF quadratic bounds on `[J.lo - 2 δ_dom, J.hi + 2 δ_dom]` (for `μ`) and its negation (for `ν`).
  have hord2 : J.lo - 2 * δ_dom ≤ J.hi + 2 * δ_dom := by linarith [J.ordered]
  obtain ⟨M₂μ, hM₂μ_ge1, hquadμ⟩ := cgf_quad_upper b.μ hord2 (fun t ht => (hmargin t ht).1)
  have hord2_neg : -(J.hi + 2 * δ_dom) ≤ -(J.lo - 2 * δ_dom) := by linarith [J.ordered]
  obtain ⟨M₂ν, hM₂ν_ge1, hquadν⟩ := cgf_quad_upper b.ν hord2_neg (fun t ht => by
    have hnt : -t ∈ Icc (J.lo - 2 * δ_dom) (J.hi + 2 * δ_dom) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simpa only [neg_neg] using (hmargin (-t) hnt).2)
  -- Fixed small Chernoff parameters `θμ, θν ∈ (0, δ_dom]` and common exponent `c > 0`, prefactor `C = 2`.
  let θμ : ℝ := min δ_dom (c₃ / (2 * M₂μ))
  let θν : ℝ := min δ_dom (c₃ / (2 * M₂ν))
  have hθμ_pos : 0 < θμ := lt_min hδ_dom (by positivity)
  have hθν_pos : 0 < θν := lt_min hδ_dom (by positivity)
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  let c_in : ℝ := min c_curv (Real.log 2 / (2 * C_pt))
  let c_out : ℝ := min (c₃ / 2) (min (θμ / 2) (θν / 2))
  let c : ℝ := min c_in c_out
  have hc_in_pos : 0 < c_in := lt_min hc_curv (by positivity)
  have hc_out_pos : 0 < c_out := lt_min (half_pos hc₃_pos) (lt_min (half_pos hθμ_pos) (half_pos hθν_pos))
  have hc_pos : 0 < c := lt_min hc_in_pos hc_out_pos
  have hc_le_curv : c ≤ c_curv := (min_le_left _ _).trans (min_le_left _ _)
  have hc_le_markov : c ≤ Real.log 2 / (2 * C_pt) := (min_le_left _ _).trans (min_le_right _ _)
  have hc_le_c3 : c ≤ c₃ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hc_le_θμ : c ≤ θμ / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hc_le_θν : c ≤ θν / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨2, by norm_num, c, hc_pos, fun s hs_mem hs_K₀ e src i j hij u hu => ?_⟩
  -- Step 2: Reduce to `src = (0, 0)` by translation invariance (`LAT08.measurePreserving_shiftNoise`).
  have hmp_shift := LAT08.measurePreserving_shiftNoise e src
  let E₀ : Set Noise :=
    {ω | -c * ((i : ℝ) - b.velocity s * ((i : ℝ) + (j : ℝ))) ^ 2 / ((i : ℝ) + (j : ℝ)) +
      u * ((i : ℝ) + (j : ℝ)) ^ (1 / 3 : ℝ) <
      height r ω (0, 0) (i + j) i - J.plane s (i : ℝ) (j : ℝ)}
  have hE₀_meas : MeasurableSet E₀ :=
    measurableSet_lt measurable_const ((height_meas r (0, 0) (i + j) i).sub measurable_const)
  have hpre_shift :
      {ω | -c * ((i : ℝ) - b.velocity s * ((i : ℝ) + (j : ℝ))) ^ 2 / ((i : ℝ) + (j : ℝ)) +
        u * ((i : ℝ) + (j : ℝ)) ^ (1 / 3 : ℝ) <
        height r ω src (i + j) i - J.plane s (i : ℝ) (j : ℝ)} =
      LAT08.shiftNoise src ⁻¹' E₀ := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, E₀]
    rw [LAT08.height_eq_shiftNoise]
  have hshift_eq :
      (e.law : Measure Noise).real
          {ω | -c * ((i : ℝ) - b.velocity s * ((i : ℝ) + (j : ℝ))) ^ 2 / ((i : ℝ) + (j : ℝ)) +
            u * ((i : ℝ) + (j : ℝ)) ^ (1 / 3 : ℝ) <
            height r ω src (i + j) i - J.plane s (i : ℝ) (j : ℝ)} =
        (e.law : Measure Noise).real E₀ := by
    rw [hpre_shift, measureReal_def, measureReal_def, hmp_shift.measure_preimage hE₀_meas.nullMeasurableSet]
  rw [hshift_eq]
  -- Step 3: Split according to whether `ρ = i / (i + j) ∈ K` or `ρ ∉ K`.
  let nR : ℝ := (i : ℝ) + (j : ℝ)
  have hnR_ge1 : (1 : ℝ) ≤ nR := by dsimp [nR]; exact_mod_cast hij
  have hnR_pos : 0 < nR := zero_lt_one.trans_le hnR_ge1
  have hn13_ge1 : (1 : ℝ) ≤ nR ^ (1 / 3 : ℝ) := Real.one_le_rpow hnR_ge1 (by norm_num)
  have hn13_pos : 0 < nR ^ (1 / 3 : ℝ) := zero_lt_one.trans_le hn13_ge1
  let ρ : ℝ := (i : ℝ) / nR
  by_cases hρK : ρ ∈ K
  · -- Case A: Interior cone `ρ ∈ K`. Combine `J.shape_strict_bound`, `LAT08.point_moment`, and Markov.
    by_cases hu_small : u < 2 * C_pt
    · -- Bounded thresholds `0 ≤ u < 2 C_pt`: absorbed directly into `C = 2`.
      have hcu : c * u ≤ Real.log 2 := by
        calc
          c * u ≤ (Real.log 2 / (2 * C_pt)) * u := mul_le_mul_of_nonneg_right hc_le_markov hu
          _ ≤ (Real.log 2 / (2 * C_pt)) * (2 * C_pt) :=
            mul_le_mul_of_nonneg_left hu_small.le (by positivity)
          _ = Real.log 2 := div_mul_cancel₀ _ (by positivity)
      have hexp_ge : 1 / 2 ≤ Real.exp (-c * u) := by
        have h1 : Real.exp (-Real.log 2) ≤ Real.exp (-c * u) := Real.exp_le_exp.mpr (by linarith)
        rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), ← one_div] at h1
        exact h1
      have hprob_le1 : (e.law : Measure Noise).real E₀ ≤ 1 :=
        (measureReal_mono (Set.subset_univ E₀) (measure_ne_top (e.law : Measure Noise) _)).trans_eq probReal_univ
      linarith
    · -- Large thresholds `2 C_pt ≤ u`: Markov at moment order `p = u / (2 C_pt) ≥ 1`.
      push Not at hu_small
      let p : ℝ := u / (2 * C_pt)
      have hp_ge1 : 1 ≤ p := (one_le_div (by positivity)).mpr hu_small
      have hp_pos : 0 < p := zero_lt_one.trans_le hp_ge1
      have hCp_eq : C_pt * p = u / 2 := by dsimp [p]; field_simp [hC_pt.ne']
      have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu_small
      have hcurv := hstrict s hs_mem (i : ℝ) nR hnR_pos (Ioo_subset_Icc_self (hK_sub hρK))
      have hni_eq : nR - (i : ℝ) = (j : ℝ) := by dsimp [nR]; ring
      rw [hni_eq] at hcurv
      have hcurv_c : J.shape (i : ℝ) (j : ℝ) - J.plane s (i : ℝ) (j : ℝ) ≤
          -c * ((i : ℝ) - b.velocity s * nR) ^ 2 / nR := by
        have hsq_nn : 0 ≤ ((i : ℝ) - b.velocity s * nR) ^ 2 / nR := by positivity
        have h1 : -c_curv * (((i : ℝ) - b.velocity s * nR) ^ 2 / nR) ≤
            -c * (((i : ℝ) - b.velocity s * nR) ^ 2 / nR) :=
          mul_le_mul_of_nonneg_right (by linarith) hsq_nn
        have heq1 : -c_curv * ((i : ℝ) - b.velocity s * nR) ^ 2 / nR =
            -c_curv * (((i : ℝ) - b.velocity s * nR) ^ 2 / nR) := by ring
        have heq2 : -c * ((i : ℝ) - b.velocity s * nR) ^ 2 / nR =
            -c * (((i : ℝ) - b.velocity s * nR) ^ 2 / nR) := by ring
        linarith
      -- Event inclusion: `E₀ ⊆ {(u * nR^(1/3))^p ≤ |height - J.shape|^p}`.
      let X : Noise → ℝ := fun ω => |height r ω (0, 0) (i + j) i - J.shape (i : ℝ) (j : ℝ)| ^ p
      have hE₀_sub : E₀ ⊆ {ω | (u * nR ^ (1 / 3 : ℝ)) ^ p ≤ X ω} := fun ω hω => by
        have hgt : -c * ((i : ℝ) - b.velocity s * nR) ^ 2 / nR + u * nR ^ (1 / 3 : ℝ) <
            height r ω (0, 0) (i + j) i - J.plane s (i : ℝ) (j : ℝ) := hω
        have hdiff_gt : u * nR ^ (1 / 3 : ℝ) < height r ω (0, 0) (i + j) i - J.shape (i : ℝ) (j : ℝ) := by
          linarith
        have habs_ge : u * nR ^ (1 / 3 : ℝ) ≤ |height r ω (0, 0) (i + j) i - J.shape (i : ℝ) (j : ℝ)| :=
          hdiff_gt.le.trans (le_abs_self _)
        exact Real.rpow_le_rpow (by positivity) habs_ge hp_pos.le
      obtain ⟨_, _, hX_int, hX_mom⟩ := hpt e i j hij hρK p hp_ge1
      have hX_int_bd : (∫ ω, X ω ∂(e.law : Measure Noise)) ≤ (C_pt * p * nR ^ (1 / 3 : ℝ)) ^ p := by
        have h1 := Real.rpow_le_rpow
          (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) p) _)
          hX_mom hp_pos.le
        rwa [← Real.rpow_mul (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) p),
          one_div_mul_cancel hp_pos.ne', Real.rpow_one] at h1
      have hmk := mul_meas_ge_le_integral_of_nonneg
        (ae_of_all _ fun _ => Real.rpow_nonneg (abs_nonneg _) p)
        hX_int ((u * nR ^ (1 / 3 : ℝ)) ^ p)
      have hden_pos : 0 < (u * nR ^ (1 / 3 : ℝ)) ^ p := Real.rpow_pos_of_pos (mul_pos hu_pos hn13_pos) p
      have hmeas_le : (e.law : Measure Noise).real E₀ ≤
          ((C_pt * p * nR ^ (1 / 3 : ℝ)) ^ p) / ((u * nR ^ (1 / 3 : ℝ)) ^ p) := by
        refine (measureReal_mono hE₀_sub (measure_ne_top _ _)).trans ?_
        rw [le_div_iff₀ hden_pos, mul_comm]
        exact hmk.trans hX_int_bd
      have hratio : ((C_pt * p * nR ^ (1 / 3 : ℝ)) ^ p) / ((u * nR ^ (1 / 3 : ℝ)) ^ p) =
          Real.exp (-(Real.log 2 / (2 * C_pt)) * u) := by
        rw [← Real.div_rpow (by positivity) (by positivity), hCp_eq]
        have hfrac : (u / 2 * nR ^ (1 / 3 : ℝ)) / (u * nR ^ (1 / 3 : ℝ)) = 1 / 2 := by
          field_simp [hu_pos.ne', hn13_pos.ne']
        rw [hfrac, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        congr 1
        rw [one_div, Real.log_inv]
        dsimp [p]; ring
      rw [hratio] at hmeas_le
      have hexp_le : Real.exp (-(Real.log 2 / (2 * C_pt)) * u) ≤ Real.exp (-c * u) :=
        Real.exp_le_exp.mpr (by nlinarith)
      linarith [Real.exp_pos (-c * u)]
  · -- Case B: Exterior regime `ρ ∉ K` (including both axes `i = 0` and `j = 0`).
    have hρ_Icc : ρ ∈ Icc (0 : ℝ) 1 := ⟨by dsimp [ρ]; positivity,
      (div_le_one hnR_pos).mpr (by dsimp [nR]; linarith [Nat.cast_nonneg (α := ℝ) j])⟩
    have hgap : δ_sep ≤ |ρ - b.velocity s| := hsep _ hs_K₀ ρ hρK
    obtain ⟨hs'_lu, hdrop_unit⟩ := hdrop s hs_mem ρ hρ_Icc hgap
    let s' : ℝ := s + (if b.velocity s < ρ then -1 else 1) * η
    have hs'_dom : b.TiltDomain s' :=
      hmargin s' ⟨by linarith [hs'_lu.1], by linarith [hs'_lu.2]⟩
    -- Scale the unit plane decrease to lattice coordinates `(i, j)` and apply `exterior_upper_tail`.
    have hdrop_ij : J.plane s' (i : ℝ) (j : ℝ) - J.plane s (i : ℝ) (j : ℝ) ≤ -c₃ * nR := by
      have hni : nR - (i : ℝ) = (j : ℝ) := by dsimp [nR]; ring
      have hp1 : J.plane s' (i : ℝ) (j : ℝ) = nR * J.plane s' ρ (1 - ρ) := by
        simpa only [hni, ρ] using J.plane_scale s' (i : ℝ) hnR_pos
      have hp2 : J.plane s (i : ℝ) (j : ℝ) = nR * J.plane s ρ (1 - ρ) := by
        simpa only [hni, ρ] using J.plane_scale s (i : ℝ) hnR_pos
      rw [hp1, hp2, ← mul_sub]
      calc
        nR * (J.plane s' ρ (1 - ρ) - J.plane s ρ (1 - ρ))
          ≤ nR * (-c₃) := mul_le_mul_of_nonneg_left hdrop_unit hnR_pos.le
        _ = -c₃ * nR := by ring
    have hs'_mem2 : s' ∈ Icc (J.lo - 2 * δ_dom) (J.hi + 2 * δ_dom) :=
      ⟨by linarith [hs'_lu.1], by linarith [hs'_lu.2]⟩
    have hs'_θμ_mem : s' + θμ ∈ Icc (J.lo - 2 * δ_dom) (J.hi + 2 * δ_dom) :=
      ⟨by linarith [hs'_lu.1], by linarith [hs'_lu.2, min_le_left δ_dom (c₃ / (2 * M₂μ))]⟩
    have hns'_mem2 : -s' ∈ Icc (-(J.hi + 2 * δ_dom)) (-(J.lo - 2 * δ_dom)) :=
      ⟨by linarith [hs'_lu.2], by linarith [hs'_lu.1]⟩
    have hns'_θν_mem : -s' + θν ∈ Icc (-(J.hi + 2 * δ_dom)) (-(J.lo - 2 * δ_dom)) :=
      ⟨by linarith [hs'_lu.2], by linarith [hs'_lu.1, min_le_left δ_dom (c₃ / (2 * M₂ν))]⟩
    have hns'_θν_dom : -s' + θν ∈ interior (integrableExpSet id (b.ν : Measure ℝ)) := by
      have hneg_mem : -(-s' + θν) ∈ Icc (J.lo - 2 * δ_dom) (J.hi + 2 * δ_dom) :=
        ⟨by linarith [hns'_θν_mem.2], by linarith [hns'_θν_mem.1]⟩
      simpa only [neg_neg] using (hmargin (-(-s' + θν)) hneg_mem).2
    exact exterior_upper_tail J hs_mem hs'_dom hθμ_pos hθν_pos
      (zero_lt_one.trans_le hM₂μ_ge1) (zero_lt_one.trans_le hM₂ν_ge1)
      hc₃_pos hc_le_c3 hc_le_θμ hc_le_θν (min_le_right _ _) (min_le_right _ _)
      (hmargin _ hs'_θμ_mem).1 hns'_θν_dom
      (hquadμ s' hs'_mem2 θμ hs'_θμ_mem) (hquadν (-s') hns'_mem2 θν hns'_θν_mem)
      hij hu hdrop_ij

/-- **One-point upper tail from the origin (`ksz.tex:729-733, eq:upper`)**: specialization of
`point_upper_tail_from` to `src = (0, 0)` and `u ≥ 1`. -/
theorem point_upper_tail (srcIn : IN01.Source) {b : Boundary} {r : Rule} (J : TiltWindow b r)
    {K K₀ : Set ℝ} (hK_closed : IsClosed K) (hK_sub : K ⊆ Ioo (b.velocity J.hi) (b.velocity J.lo))
    (hK₀_compact : IsCompact K₀) (hK₀_sub : K₀ ⊆ interior K) :
    ∃ C > 0, ∃ c > 0,
      ∀ s ∈ Icc J.lo J.hi, b.velocity s ∈ K₀ →
      ∀ (e : Environment) (i j : ℕ), 1 ≤ i + j →
      ∀ u : ℝ, 1 ≤ u →
        (e.law : Measure Noise).real
            {ω | -c * ((i : ℝ) - b.velocity s * ((i : ℝ) + (j : ℝ))) ^ 2 / ((i : ℝ) + (j : ℝ)) +
              u * ((i : ℝ) + (j : ℝ)) ^ (1 / 3 : ℝ) <
              height r ω (0, 0) (i + j) i - J.plane s (i : ℝ) (j : ℝ)} ≤
          C * Real.exp (-c * u) := by
  obtain ⟨C, hC, c, hc, hmain⟩ := point_upper_tail_from srcIn J hK_closed hK_sub hK₀_compact hK₀_sub
  exact ⟨C, hC, c, hc, fun s hs hsK₀ e i j hij u hu =>
    hmain s hs hsK₀ e (0, 0) i j hij u (zero_le_one.trans hu)⟩

/-- Layer-coordinate version of `point_upper_tail_from` for every `n ≥ 1` and `0 ≤ i ≤ n`
(including both axes `i = 0` and `i = n`). -/
theorem point_upper_tail_nat (srcIn : IN01.Source) {b : Boundary} {r : Rule} (J : TiltWindow b r)
    {K K₀ : Set ℝ} (hK_closed : IsClosed K) (hK_sub : K ⊆ Ioo (b.velocity J.hi) (b.velocity J.lo))
    (hK₀_compact : IsCompact K₀) (hK₀_sub : K₀ ⊆ interior K) :
    ∃ C > 0, ∃ c > 0,
      ∀ s ∈ Icc J.lo J.hi, b.velocity s ∈ K₀ →
      ∀ (e : Environment) (src : Site) (n i : ℕ), 1 ≤ n → i ≤ n →
      ∀ u : ℝ, 1 ≤ u →
        (e.law : Measure Noise).real
            {ω | -c * ((i : ℝ) - b.velocity s * (n : ℝ)) ^ 2 / (n : ℝ) +
              u * (n : ℝ) ^ (1 / 3 : ℝ) <
              height r ω src n i - J.plane s (i : ℝ) ((n - i : ℕ) : ℝ)} ≤
          C * Real.exp (-c * u) := by
  obtain ⟨C, hC, c, hc, hmain⟩ := point_upper_tail_from srcIn J hK_closed hK_sub hK₀_compact hK₀_sub
  refine ⟨C, hC, c, hc, fun s hs hsK₀ e src n i hn hin u hu => ?_⟩
  have hsum : i + (n - i) = n := Nat.add_sub_of_le hin
  have hcast : (i : ℝ) + ((n - i : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hsum
  have h := hmain s hs hsK₀ e src i (n - i) (by omega) u (zero_le_one.trans hu)
  simpa only [hsum, hcast] using h

/-- **Full Proposition `prop:point` (`ksz.tex:723-734`)**: combines the interior `L^p` point
estimate `(eq:point)` (`LAT08.point_moment`) and the all-direction upper tail `(eq:upper)`
(`point_upper_tail`) in one statement. -/
theorem prop_point (srcIn : IN01.Source) {b : Boundary} {r : Rule} (J : TiltWindow b r)
    {K K₀ : Set ℝ} (hK_closed : IsClosed K) (hK_sub : K ⊆ Ioo (b.velocity J.hi) (b.velocity J.lo))
    (hK₀_compact : IsCompact K₀) (hK₀_sub : K₀ ⊆ interior K) :
    (∃ C > 0,
      ∀ (e : Environment) (i j : ℕ), 1 ≤ i + j →
        (i : ℝ) / ((i : ℝ) + (j : ℝ)) ∈ K →
        ∀ p : ℝ, 1 ≤ p →
          let centered := fun ω : Noise =>
            height r ω (0, 0) (i + j) i - J.shape (i : ℝ) (j : ℝ)
          MemLp centered (ENNReal.ofReal p) (e.law : Measure Noise) ∧
          eLpNorm centered (ENNReal.ofReal p) (e.law : Measure Noise) ≤
            ENNReal.ofReal (C * p * ((i : ℝ) + (j : ℝ)) ^ (1 / 3 : ℝ)) ∧
          Integrable (fun ω => |centered ω| ^ p) (e.law : Measure Noise) ∧
          (∫ ω, |centered ω| ^ p ∂(e.law : Measure Noise)) ^ (1 / p) ≤
            C * p * ((i : ℝ) + (j : ℝ)) ^ (1 / 3 : ℝ)) ∧
    (∃ C > 0, ∃ c > 0,
      ∀ s ∈ Icc J.lo J.hi, b.velocity s ∈ K₀ →
      ∀ (e : Environment) (i j : ℕ), 1 ≤ i + j →
      ∀ u : ℝ, 1 ≤ u →
        (e.law : Measure Noise).real
            {ω | -c * ((i : ℝ) - b.velocity s * ((i : ℝ) + (j : ℝ))) ^ 2 / ((i : ℝ) + (j : ℝ)) +
              u * ((i : ℝ) + (j : ℝ)) ^ (1 / 3 : ℝ) <
              height r ω (0, 0) (i + j) i - J.plane s (i : ℝ) (j : ℝ)} ≤
          C * Real.exp (-c * u)) :=
  ⟨LAT08.point_moment srcIn J hK_closed hK_sub,
    point_upper_tail srcIn J hK_closed hK_sub hK₀_compact hK₀_sub⟩

end KSZ.Work.LAT09

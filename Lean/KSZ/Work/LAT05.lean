import KSZ.Velocity

/-!
# Shape on a compact tilt interval

This is the deterministic shape calculation in §4.1 of the KSZ paper.
For a boundary and rule satisfying PC, see `exists_around_zero` for the window,
`shape_min` for the envelope, `shape_tangent_bound` for the late cut
and `shape_strict_bound` for the uniform loss in characteristic directions.
The local estimate `cubic_tangent` gives the Taylor remainder used in §4.3.

The minimizer is defined by inverting the decreasing velocity at the
clamped direction. Two supporting planes give a global quadratic estimate,
so differentiability holds even where the minimizer reaches an endpoint.
-/

open Set Filter Topology
noncomputable section
namespace KSZ.Model

/-- A nonempty compact interval of admissible opposite tilts. -/
structure TiltWindow (b : Boundary) (r : Rule) where
  pc : b.PC r
  lo : ℝ
  hi : ℝ
  ordered : lo ≤ hi
  inside : ∀ t ∈ Icc lo hi, b.TiltDomain t

namespace TiltWindow
variable {b : Boundary} {r : Rule} (J : TiltWindow b r) {t : ℝ}

/-- Spatial slope of the tilted plane. -/
def slope (_J : TiltWindow b r) (s : ℝ) : ℝ :=
  tiltMoment b.μ 1 s - tiltMoment b.ν 1 (-s)

theorem slope_hasDerivAt (ht : b.TiltDomain t) : HasDerivAt J.slope (b.tilt ht).S t := by
  have hd := (tiltMean_hasDerivAt (μ := b.μ) ht.1).sub
    ((tiltMean_hasDerivAt (μ := b.ν) ht.2).comp t (hasDerivAt_neg' t))
  rw [mul_neg_one, sub_neg_eq_add] at hd
  exact hd

/-! ### Uniform bounds on the tilt window -/

private theorem positive_bounds {f : ℝ → ℝ} (hc : ContinuousOn f (Icc J.lo J.hi))
    (hpos : ∀ s ∈ Icc J.lo J.hi, 0 < f s) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ s ∈ Icc J.lo J.hi, c ≤ f s ∧ f s ≤ C := by
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr J.ordered) hc
  obtain ⟨y, hy, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr J.ordered) hc
  exact ⟨f x, f y, hpos x hx, hpos y hy, fun _ hs => ⟨hmin hs, hmax hs⟩⟩

private theorem analyticAt_tiltVar {μ : MeasureTheory.ProbabilityMeasure ℝ} {s : ℝ}
    (hs : s ∈ interior (ProbabilityTheory.integrableExpSet id (μ : MeasureTheory.Measure ℝ))) :
    AnalyticAt ℝ (tiltVar μ) s := by
  have hc := (ProbabilityTheory.analyticAt_cgf hs).deriv.deriv
  apply hc.congr
  filter_upwards [isOpen_interior.eventually_mem hs] with z hz
  simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using (tiltVar_eq_cgf (μ := μ) hz).symm

private theorem velocity_analytic (ht : b.TiltDomain t) : AnalyticAt ℝ b.velocity t := by
  have ha := analyticAt_tiltVar (μ := b.μ) ht.1
  have hb := (analyticAt_tiltVar (μ := b.ν) ht.2).comp
    (show AnalyticAt ℝ (fun x : ℝ => -x) t from analyticAt_id.neg)
  exact hb.div (ha.add hb) (b.tilt ht).S_pos.ne'

private theorem slope_analytic (ht : b.TiltDomain t) : AnalyticAt ℝ J.slope t := by
  have ha := (ProbabilityTheory.analyticAt_cgf ht.1).deriv
  have hb := (ProbabilityTheory.analyticAt_cgf ht.2).deriv.comp
    (show AnalyticAt ℝ (fun x : ℝ => -x) t from analyticAt_id.neg)
  apply (ha.sub hb).congr
  filter_upwards [isOpen_interior.eventually_mem ht.1,
    continuousAt_id.neg.eventually (isOpen_interior.eventually_mem ht.2)] with z hz hz'
  exact (congrArg₂ (· - ·) (tiltMean_eq_cgf (μ := b.μ) hz)
    (tiltMean_eq_cgf (μ := b.ν) hz')).symm

theorem velocity_bounds :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ s ∈ Icc J.lo J.hi,
      c ≤ -deriv b.velocity s ∧ -deriv b.velocity s ≤ C := by
  apply J.positive_bounds (f := fun s => -deriv b.velocity s)
  · exact fun s hs =>
      (velocity_analytic (J.inside s hs)).deriv.continuousAt.neg.continuousWithinAt
  · intro s hs
    exact neg_pos.mpr (J.pc.velocity_deriv_neg (J.inside s hs))

theorem slope_bounds :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ s ∈ Icc J.lo J.hi,
      c ≤ deriv J.slope s ∧ deriv J.slope s ≤ C := by
  apply J.positive_bounds (f := deriv J.slope)
  · exact fun s hs => (J.slope_analytic (J.inside s hs)).deriv.continuousAt.continuousWithinAt
  · intro s hs
    rw [(J.slope_hasDerivAt (J.inside s hs)).deriv]
    exact (b.tilt (J.inside s hs)).S_pos

/-! ### The clamped inverse velocity -/

/-- Characteristic directions fill the closed interval with these endpoints. -/
theorem velocity_mem {s : ℝ} (hs : s ∈ Icc J.lo J.hi) :
    b.velocity s ∈ Icc (b.velocity J.hi) (b.velocity J.lo) := by
  have ha := J.pc.velocity_strictAntiOn.antitoneOn
  have ht := J.inside s hs
  exact ⟨ha ht (J.inside _ (right_mem_Icc.mpr J.ordered)) hs.2,
    ha (J.inside _ (left_mem_Icc.mpr J.ordered)) ht hs.1⟩

theorem velocity_mem_open (ht : t ∈ Ioo J.lo J.hi) :
    b.velocity t ∈ Ioo (b.velocity J.hi) (b.velocity J.lo) := by
  have ha := J.pc.velocity_strictAntiOn
  have hd := J.inside t (Ioo_subset_Icc_self ht)
  exact ⟨ha hd (J.inside _ (right_mem_Icc.mpr J.ordered)) ht.2,
    ha (J.inside _ (left_mem_Icc.mpr J.ordered)) hd ht.1⟩

/-- The window required in §4.1 exists for every PC model. -/
theorem exists_around_zero (h : b.PC r) :
    ∃ W : TiltWindow b r, 0 ∈ Ioo W.lo W.hi ∧
      b.v ∈ Ioo (b.velocity W.hi) (b.velocity W.lo) := by
  have ht : {s | b.TiltDomain s} ∈ 𝓝 (0 : ℝ) := b.tiltDomain_nhds
  obtain ⟨ε, hε, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ht
  rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hsub
  let W : TiltWindow b r := ⟨h, -ε, ε, by linarith, fun _ hs => hsub hs⟩
  have hz : (0 : ℝ) ∈ Ioo W.lo W.hi := ⟨neg_neg_of_pos hε, hε⟩
  exact ⟨W, hz, by simpa using W.velocity_mem_open hz⟩

theorem velocity_order : b.velocity J.hi ≤ b.velocity J.lo :=
  (J.velocity_mem (left_mem_Icc.mpr J.ordered)).1

private theorem covers (ρ : ℝ) :
    ∃ s ∈ Icc J.lo J.hi,
      b.velocity s = (projIcc _ _ J.velocity_order ρ : ℝ) := by
  have hc : ContinuousOn b.velocity (Icc J.lo J.hi) :=
    fun s hs => (b.velocity_hasDerivAt (J.inside _ hs)).continuousAt.continuousWithinAt
  exact intermediate_value_Icc' J.ordered hc (projIcc _ _ J.velocity_order ρ).property

/-- Inverse velocity extended constantly beyond both ends of its range. -/
def tilt (ρ : ℝ) : ℝ := (J.covers ρ).choose

theorem tilt_mem (ρ : ℝ) : J.tilt ρ ∈ Icc J.lo J.hi :=
  (J.covers ρ).choose_spec.1

theorem velocity_tilt (ρ : ℝ) :
    b.velocity (J.tilt ρ) = (projIcc _ _ J.velocity_order ρ : ℝ) :=
  (J.covers ρ).choose_spec.2

theorem velocity_tilt_of_mem {ρ : ℝ} (h : ρ ∈ Icc (b.velocity J.hi) (b.velocity J.lo)) :
    b.velocity (J.tilt ρ) = ρ := by
  rw [J.velocity_tilt, projIcc_of_mem _ h]

theorem tilt_velocity (ht : t ∈ Icc J.lo J.hi) : J.tilt (b.velocity t) = t :=
  J.pc.velocity_strictAntiOn.injOn (J.inside _ (J.tilt_mem _)) (J.inside _ ht)
    (J.velocity_tilt_of_mem (J.velocity_mem ht))

theorem tilt_of_le {ρ : ℝ} (h : ρ ≤ b.velocity J.hi) : J.tilt ρ = J.hi := by
  apply J.pc.velocity_strictAntiOn.injOn (J.inside _ (J.tilt_mem _))
    (J.inside _ (right_mem_Icc.mpr J.ordered))
  rw [J.velocity_tilt, projIcc_of_le_left _ h]

theorem tilt_of_ge {ρ : ℝ} (h : b.velocity J.lo ≤ ρ) : J.tilt ρ = J.lo := by
  apply J.pc.velocity_strictAntiOn.injOn (J.inside _ (J.tilt_mem _))
    (J.inside _ (left_mem_Icc.mpr J.ordered))
  rw [J.velocity_tilt, projIcc_of_right_le _ h]

private theorem secant {f : ℝ → ℝ}
    (hf : ∀ s ∈ Icc J.lo J.hi, DifferentiableAt ℝ f s)
    {x y : ℝ} (hx : x ∈ Icc J.lo J.hi) (hy : y ∈ Icc J.lo J.hi) (hxy : x < y) :
    ∃ z ∈ Icc J.lo J.hi, z ∈ Ioo x y ∧ f y - f x = deriv f z * (y - x) := by
  have hsub := Icc_subset_Icc hx.1 hy.2
  obtain ⟨z, hz, he⟩ := exists_deriv_eq_slope f hxy
    (fun s hs => (hf s (hsub hs)).continuousAt.continuousWithinAt)
    (fun s hs => (hf s (hsub (Ioo_subset_Icc_self hs))).differentiableWithinAt)
  exact ⟨z, hsub (Ioo_subset_Icc_self hz), hz, ((eq_div_iff (sub_pos.mpr hxy).ne').mp he).symm⟩

private theorem abs_secant {f : ℝ → ℝ}
    (hf : ∀ s ∈ Icc J.lo J.hi, DifferentiableAt ℝ f s)
    {x y : ℝ} (hx : x ∈ Icc J.lo J.hi) (hy : y ∈ Icc J.lo J.hi) :
    ∃ z ∈ Icc J.lo J.hi, |f x - f y| = |deriv f z| * |x - y| := by
  rcases lt_trichotomy x y with h | rfl | h
  · obtain ⟨z, hz, _, he⟩ := J.secant hf hx hy h
    exact ⟨z, hz, by rw [abs_sub_comm, he, abs_mul, abs_sub_comm y x]⟩
  · exact ⟨x, hx, by simp⟩
  · obtain ⟨z, hz, _, he⟩ := J.secant hf hy hx h
    exact ⟨z, hz, by rw [he, abs_mul]⟩

open scoped NNReal

theorem tilt_lipschitz : ∃ L : ℝ≥0, LipschitzWith L J.tilt := by
  obtain ⟨c, _, hc, _, hv⟩ := J.velocity_bounds
  refine ⟨⟨c⁻¹, (inv_pos.mpr hc).le⟩, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  simp only [Real.dist_eq]
  change _ ≤ c⁻¹ * _
  obtain ⟨s, hs, he⟩ := J.abs_secant (f := b.velocity)
    (fun t ht => (b.velocity_hasDerivAt (J.inside t ht)).differentiableAt)
    (J.tilt_mem x) (J.tilt_mem y)
  rw [← mul_le_mul_iff_right₀ hc, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  calc
    _ ≤ |deriv b.velocity s| * |J.tilt x - J.tilt y| :=
      mul_le_mul_of_nonneg_right ((hv _ hs).1.trans (neg_le_abs _)) (abs_nonneg _)
    _ = _ := he.symm
    _ ≤ |x - y| := by
      rw [J.velocity_tilt, J.velocity_tilt]
      have h := (LipschitzWith.projIcc J.velocity_order).dist_le_mul x y
      simpa only [Subtype.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] using h

theorem continuous_tilt : Continuous J.tilt :=
  J.tilt_lipschitz.choose_spec.continuous

/-! ### Minimization of the tilted plane -/

/-- The stationary plane at tilt s, in the coordinates of §1.2. -/
def plane (_J : TiltWindow b r) (s i j : ℝ) : ℝ :=
  i * tiltMoment b.μ 1 s + j * tiltMoment b.ν 1 (-s)

theorem plane_eq_cgf (ht : b.TiltDomain t) (i j : ℝ) :
    J.plane t i j =
      i * deriv (ProbabilityTheory.cgf id (b.μ : MeasureTheory.Measure ℝ)) t +
      j * deriv (ProbabilityTheory.cgf id (b.ν : MeasureTheory.Measure ℝ)) (-t) := by
  rw [plane, tiltMean_eq_cgf ht.1, tiltMean_eq_cgf ht.2]

theorem plane_eq_means (ht : b.TiltDomain t) (i j : ℝ) :
    J.plane t i j = i * meanOf (b.tilt ht).μ + j * meanOf (b.tilt ht).ν := by
  simp only [plane, tiltMoment, pow_one, meanOf]
  rfl

theorem plane_hasDerivAt (ht : b.TiltDomain t) (ρ : ℝ) :
    HasDerivAt (fun s => J.plane s ρ (1 - ρ)) ((b.tilt ht).S * (ρ - b.velocity t)) t := by
  have ha := (tiltMean_hasDerivAt (μ := b.μ) ht.1).const_mul ρ
  have hb := ((tiltMean_hasDerivAt (μ := b.ν) ht.2).comp t (hasDerivAt_neg' t)).const_mul (1 - ρ)
  refine (ha.add hb).congr_deriv ?_
  let d := b.tilt ht
  change ρ * d.A + (1 - ρ) * (d.B * -1) = d.S * (ρ - d.B / d.S)
  rw [mul_sub, mul_div_cancel₀ _ d.S_pos.ne']
  unfold Boundary.S
  ring

/-- Normalized shape, extended to every real direction. -/
def phi (ρ : ℝ) : ℝ := J.plane (J.tilt ρ) ρ (1 - ρ)

private theorem before {s ρ : ℝ} (hs : s ∈ Icc J.lo J.hi) (hlt : s < J.tilt ρ) :
    ρ < b.velocity s := by
  have hv := J.pc.velocity_strictAntiOn (J.inside s hs) (J.inside _ (J.tilt_mem ρ)) hlt
  by_cases h : b.velocity J.lo ≤ ρ
  · rw [J.tilt_of_ge h] at hlt
    exact (not_lt.mpr hs.1 hlt).elim
  rw [J.velocity_tilt, coe_projIcc, min_eq_right (not_le.mp h).le] at hv
  exact (le_max_right _ _).trans_lt hv

private theorem after {s ρ : ℝ} (hs : s ∈ Icc J.lo J.hi) (hlt : J.tilt ρ < s) :
    b.velocity s < ρ := by
  have hv := J.pc.velocity_strictAntiOn (J.inside _ (J.tilt_mem ρ)) (J.inside s hs) hlt
  by_cases h : ρ ≤ b.velocity J.hi
  · rw [J.tilt_of_le h] at hlt
    exact (not_lt.mpr hs.2 hlt).elim
  rw [J.velocity_tilt, coe_projIcc, max_eq_right (le_min J.velocity_order (not_le.mp h).le)] at hv
  exact hv.trans_le (min_le_right _ _)

/-- The clamped inverse is the unique minimizer, also at and beyond both endpoints. -/
theorem phi_lt_plane {ρ : ℝ} (ht : t ∈ Icc J.lo J.hi) (hne : t ≠ J.tilt ρ) :
    J.phi ρ < J.plane t ρ (1 - ρ) := by
  let f := fun s => J.plane s ρ (1 - ρ)
  have hf : ∀ s ∈ Icc J.lo J.hi, DifferentiableAt ℝ f s :=
    fun s hs => (J.plane_hasDerivAt (J.inside s hs) ρ).differentiableAt
  change f (J.tilt ρ) < f t
  rcases hne.lt_or_gt with h | h
  · obtain ⟨z, hz, hz', he⟩ := J.secant hf ht (J.tilt_mem ρ) h
    have hd : deriv f z < 0 := by
      rw [show deriv f z = _ from (J.plane_hasDerivAt (J.inside _ hz) ρ).deriv]
      exact mul_neg_of_pos_of_neg (Boundary.S_pos _) (sub_neg.mpr (J.before hz hz'.2))
    exact sub_neg.mp (he.trans_lt (mul_neg_of_neg_of_pos hd (sub_pos.mpr h)))
  · obtain ⟨z, hz, hz', he⟩ := J.secant hf (J.tilt_mem ρ) ht h
    have hd : 0 < deriv f z := by
      rw [show deriv f z = _ from (J.plane_hasDerivAt (J.inside _ hz) ρ).deriv]
      exact mul_pos (Boundary.S_pos _) (sub_pos.mpr (J.after hz hz'.1))
    exact sub_pos.mp ((mul_pos hd (sub_pos.mpr h)).trans_eq he.symm)

theorem phi_le_plane (ρ : ℝ) (ht : t ∈ Icc J.lo J.hi) :
    J.phi ρ ≤ J.plane t ρ (1 - ρ) := by
  by_cases he : t = J.tilt ρ
  · rw [he]; exact le_rfl
  exact (J.phi_lt_plane ht he).le

theorem phi_min (ρ : ℝ) :
    IsLeast ((fun t => J.plane t ρ (1 - ρ)) '' Icc J.lo J.hi) (J.phi ρ) := by
  refine ⟨⟨_, J.tilt_mem ρ, rfl⟩, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  exact J.phi_le_plane ρ hs

/-- The tangent at x is the tilted plane selected there, evaluated at y. -/
theorem tangent_plane (x y : ℝ) :
    J.phi x + J.slope (J.tilt x) * (y - x) = J.plane (J.tilt x) y (1 - y) := by
  unfold phi plane slope
  ring

theorem supporting (x y : ℝ) :
    J.phi y ≤ J.phi x + J.slope (J.tilt x) * (y - x) := by
  rw [J.tangent_plane]
  exact J.phi_le_plane y (J.tilt_mem x)

/-! ### Quadratic estimates and global differentiability -/

private theorem deriv_of_quadratic {f : ℝ → ℝ} {a x C : ℝ} (hC : 0 < C)
    (h : ∀ y, |f y - f x - a * (y - x)| ≤ C * (y - x)^2) : HasDerivAt f a x := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds x (div_pos hε hC)] with y hy
  rw [Metric.mem_ball, Real.dist_eq] at hy
  simp only [Real.norm_eq_abs, smul_eq_mul, mul_comm (y-x) a]
  calc
    _ ≤ C * (y - x)^2 := h y
    _ = (|y - x| * C) * |y - x| := by rw [mul_right_comm, ← sq, sq_abs]; ring
    _ ≤ ε * |y - x| := mul_le_mul_of_nonneg_right ((lt_div_iff₀ hC).mp hy).le (abs_nonneg _)

private theorem quadratic_drop {f : ℝ → ℝ} {l u c : ℝ}
    (hf : ∀ x, HasDerivAt f (deriv f x) x) (hcont : Continuous (deriv f))
    (h : ∀ x ∈ Ioo l u, deriv (deriv f) x ≤ -c ∧ DifferentiableAt ℝ (deriv f) x)
    {x y : ℝ} (hx : x ∈ Icc l u) (hy : y ∈ Icc l u) :
    f y - f x - deriv f x * (y - x) ≤ -(c/2) * (y - x)^2 := by
  let G := fun t : ℝ => f t + (c/2)*t^2
  let D := fun t : ℝ => deriv f t + c*t
  have hG (t : ℝ) : HasDerivAt G (D t) t := by
    convert (hf t).add (((hasDerivAt_id t).pow 2).const_mul (c/2)) using 1 <;>
      first | rfl | (dsimp [G, D]; ring)
  have anti : AntitoneOn D (Icc l u) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => deriv (deriv f) t + c)
      (convex_Icc l u) (hcont.add (continuous_const.mul continuous_id)).continuousOn
    · rw [interior_Icc]
      intro t ht
      have hh := ((h t ht).2.hasDerivAt.add
        ((hasDerivAt_id t).const_mul c)).hasDerivWithinAt (s := Ioo l u)
      convert hh using 1
      simp
    · rw [interior_Icc]
      intro t ht
      linarith [(h t ht).1]
  have sec {a b : ℝ} (ha : a ∈ Icc l u) (hb : b ∈ Icc l u) (hab : a < b) :
      D b * (b-a) ≤ G b-G a ∧ G b-G a ≤ D a * (b-a) := by
    obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope G D hab
      ((continuous_iff_continuousAt.mpr fun t => (hG t).continuousAt).continuousOn)
      (fun t _ => hG t)
    have hz' : z ∈ Icc l u := ⟨ha.1.trans hz.1.le, hz.2.le.trans hb.2⟩
    rw [eq_div_iff (sub_ne_zero.mpr hab.ne')] at he
    rw [← he]
    exact ⟨mul_le_mul_of_nonneg_right (anti hz' hb hz.2.le) (sub_nonneg.mpr hab.le),
      mul_le_mul_of_nonneg_right (anti ha hz' hz.1.le) (sub_nonneg.mpr hab.le)⟩
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have H := (sec hx hy hxy).2
    dsimp [G,D] at H
    linarith
  · simp
  · have H := (sec hy hx hyx).1
    dsimp [G,D] at H
    linarith

theorem slope_tilt_lipschitz : ∃ L : ℝ≥0, LipschitzWith L (J.slope ∘ J.tilt) := by
  obtain ⟨L, hL⟩ := J.tilt_lipschitz
  obtain ⟨_, C, hc, hC, hs⟩ := J.slope_bounds
  refine ⟨⟨C, hC.le⟩ * L, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  obtain ⟨s, h, he⟩ := J.abs_secant (f := J.slope)
    (fun s ht => (J.slope_hasDerivAt (J.inside s ht)).differentiableAt)
    (J.tilt_mem x) (J.tilt_mem y)
  have ht := hL.dist_le_mul x y
  simp only [Real.dist_eq] at ht
  simp only [Function.comp_apply, Real.dist_eq, he,
    abs_of_pos (hc.trans_le (hs s h).1)]
  change _ ≤ C * (L : ℝ) * |x - y|
  rw [mul_assoc C]
  exact mul_le_mul (hs s h).2 ht (abs_nonneg _) hC.le

/-- Two supporting planes control the Taylor error even if the interval of
directions crosses one or both clamping points. -/
theorem tangent_bound : ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ,
    |J.phi y - J.phi x - J.slope (J.tilt x) * (y - x)| ≤ C * (y - x)^2 := by
  obtain ⟨L, hL⟩ := J.slope_tilt_lipschitz
  refine ⟨(L : ℝ) + 1, by positivity, fun x y => ?_⟩
  have hd := hL.dist_le_mul x y
  simp only [Real.dist_eq, Function.comp_apply] at hd
  rw [abs_sub_comm x y] at hd
  have h := J.supporting x y
  rw [abs_of_nonpos (by linarith : J.phi y - J.phi x - J.slope (J.tilt x) * (y - x) ≤ 0)]
  calc
    _ ≤ (J.slope (J.tilt x) - J.slope (J.tilt y)) * (y - x) := by
      linarith [J.supporting y x]
    _ ≤ _ := le_abs_self _
    _ ≤ (L : ℝ) * |y - x| * |y - x| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hd (abs_nonneg _)
    _ = (L : ℝ) * (y - x)^2 := by rw [mul_assoc, ← sq, sq_abs]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

theorem phi_hasDerivAt (x : ℝ) : HasDerivAt J.phi (J.slope (J.tilt x)) x := by
  obtain ⟨_, hc, h⟩ := J.tangent_bound
  exact deriv_of_quadratic hc (h x)

theorem deriv_phi : deriv J.phi = J.slope ∘ J.tilt :=
  funext fun x => (J.phi_hasDerivAt x).deriv

theorem deriv_phi_eq_cgf (x : ℝ) :
    deriv J.phi x =
      deriv (ProbabilityTheory.cgf id (b.μ : MeasureTheory.Measure ℝ)) (J.tilt x) -
      deriv (ProbabilityTheory.cgf id (b.ν : MeasureTheory.Measure ℝ)) (-J.tilt x) := by
  have ht := J.inside _ (J.tilt_mem x)
  rw [J.deriv_phi, Function.comp_apply, slope, tiltMean_eq_cgf ht.1, tiltMean_eq_cgf ht.2]

theorem deriv_phi_lipschitz : ∃ L : ℝ≥0, LipschitzWith L (deriv J.phi) := by
  rw [J.deriv_phi]
  exact J.slope_tilt_lipschitz

theorem continuous_deriv_phi : Continuous (deriv J.phi) :=
  J.deriv_phi_lipschitz.choose_spec.continuous

theorem phi_contDiff : ContDiff ℝ 1 J.phi :=
  contDiff_one_iff_deriv.mpr ⟨fun x => (J.phi_hasDerivAt x).differentiableAt,
    J.continuous_deriv_phi⟩

/-! ### Curvature in characteristic directions -/

theorem tilt_hasDerivAt {ρ : ℝ}
    (hρ : ρ ∈ Ioo (b.velocity J.hi) (b.velocity J.lo)) :
    HasDerivAt J.tilt (deriv b.velocity (J.tilt ρ))⁻¹ ρ := by
  have ht := J.inside _ (J.tilt_mem ρ)
  have hv := (b.velocity_hasDerivAt ht).differentiableAt.hasDerivAt
  exact HasDerivAt.of_local_left_inverse J.continuous_tilt.continuousAt hv
    (J.pc.velocity_deriv_neg ht).ne (by
      filter_upwards [isOpen_Ioo.eventually_mem hρ] with z hz
      exact J.velocity_tilt_of_mem ⟨hz.1.le, hz.2.le⟩)

private theorem shapeSlope_hasDerivAt {ρ : ℝ}
    (hρ : ρ ∈ Ioo (b.velocity J.hi) (b.velocity J.lo)) :
    HasDerivAt (deriv J.phi) (deriv J.slope (J.tilt ρ) / deriv b.velocity (J.tilt ρ)) ρ := by
  have ht := J.inside _ (J.tilt_mem ρ)
  rw [J.deriv_phi, div_eq_mul_inv]
  exact (J.slope_hasDerivAt ht).differentiableAt.hasDerivAt.comp ρ (J.tilt_hasDerivAt hρ)

theorem differentiable_curvature {ρ : ℝ}
    (hρ : ρ ∈ Ioo (b.velocity J.hi) (b.velocity J.lo)) :
    DifferentiableAt ℝ (deriv (deriv J.phi)) ρ := by
  have ht := J.inside _ (J.tilt_mem ρ)
  have hi := (J.tilt_hasDerivAt hρ).differentiableAt
  have ha := (J.slope_analytic ht).deriv.differentiableAt.comp ρ hi
  have hv := (velocity_analytic ht).deriv.differentiableAt.comp ρ hi
  apply (ha.div hv (J.pc.velocity_deriv_neg ht).ne).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.eventually_mem hρ] with z hz
  exact (J.shapeSlope_hasDerivAt hz).deriv

/-- The clamped shape has the interior curvature of the tilted plane envelope. -/
theorem second_derivative {ρ : ℝ} (h : ρ ∈ Ioo (b.velocity J.hi) (b.velocity J.lo)) :
    HasDerivAt (deriv J.phi) (-(b.tilt (J.inside _ (J.tilt_mem ρ))).S^2 /
      (b.tilt (J.inside _ (J.tilt_mem ρ))).D) ρ := by
  have ht := J.inside _ (J.tilt_mem ρ)
  apply (J.shapeSlope_hasDerivAt h).congr_deriv
  rw [(J.slope_hasDerivAt ht).deriv, b.velocity_deriv ht]
  field_simp [(b.tilt ht).S_pos.ne', (J.pc.tilt ht).D_pos.ne']

/-- The magnitude of the interior curvature has a positive lower bound uniform in direction. -/
theorem uniform_curvature : ∃ c : ℝ, 0 < c ∧
    ∀ x ∈ Ioo (b.velocity J.hi) (b.velocity J.lo),
      deriv (deriv J.phi) x ≤ -c ∧ DifferentiableAt ℝ (deriv J.phi) x := by
  obtain ⟨a, _, ha, _, hs⟩ := J.slope_bounds
  obtain ⟨_, V, _, hV, hv⟩ := J.velocity_bounds
  refine ⟨a / V, div_pos ha hV, fun x hx => ?_⟩
  have hd := J.shapeSlope_hasDerivAt hx
  have ht := J.tilt_mem x
  have hvpos := neg_pos.mpr (J.pc.velocity_deriv_neg (J.inside _ ht))
  have hratio : a / V ≤ deriv J.slope (J.tilt x) / (-deriv b.velocity (J.tilt x)) := by
    apply (div_le_div_iff₀ hV hvpos).mpr
    exact (mul_le_mul_of_nonneg_left (hv _ ht).2 ha.le).trans
      (mul_le_mul_of_nonneg_right (hs _ ht).1 hV.le)
  rw [div_neg] at hratio
  exact ⟨hd.deriv.trans_le (le_neg.mpr hratio), hd.differentiableAt⟩

/-- Strict quadratic loss from the tangent on the entire velocity range.
Only the open interval was used for the second-derivative calculation. -/
theorem strict_tangent : ∃ c : ℝ, 0 < c ∧
    ∀ x ∈ Icc (b.velocity J.hi) (b.velocity J.lo),
    ∀ y ∈ Icc (b.velocity J.hi) (b.velocity J.lo),
      J.phi y - J.plane (J.tilt x) y (1 - y) ≤ -c * (y - x)^2 := by
  obtain ⟨c, hc, h⟩ := J.uniform_curvature
  refine ⟨c/2, half_pos hc, fun x hx y hy => ?_⟩
  have ht := quadratic_drop
    (fun z => (J.phi_hasDerivAt z).differentiableAt.hasDerivAt)
    J.continuous_deriv_phi h hx hy
  rw [← J.tangent_plane, ← sub_sub]
  rw [J.deriv_phi, Function.comp_apply] at ht
  exact ht

/-! ### Local Taylor expansion inside the characteristic range -/

private theorem cubic_error {f : ℝ → ℝ} {x : ℝ} (hf : Differentiable ℝ f)
    (h : DifferentiableAt ℝ (deriv (deriv f)) x)
    (h2 : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ (deriv f) z) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x,
      |f y - f x - deriv f x * (y - x) - deriv (deriv f) x / 2 * (y - x)^2| ≤ C * |y - x|^3 := by
  obtain ⟨C,hC,hb⟩ := h.isBigO_sub.exists_pos
  rw [Asymptotics.isBigOWith_iff] at hb
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hb.and h2)
  refine ⟨C,hC,?_⟩
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  let R := ‖y-x‖
  let S := Metric.closedBall x R
  have hS (z : ℝ) (hz : z ∈ S) : ‖z-x‖ ≤ R := by simpa [S,dist_eq_norm] using hz
  have sub : S ⊆ Metric.ball x r :=
    Metric.closedBall_subset_ball (by simpa [R, dist_eq_norm] using hy)
  have hxS : x ∈ S := Metric.mem_closedBall_self (norm_nonneg _)
  have hyS : y ∈ S := by simp [S,R,dist_eq_norm]
  let d := deriv (deriv f) x
  let g := fun z : ℝ => deriv f z - deriv f x - d*(z-x)
  let F := fun z : ℝ => f z - f x - deriv f x*(z-x) - d/2*(z-x)^2
  have hg (z : ℝ) (hz : z ∈ S) : HasDerivAt g (deriv (deriv f) z-d) z := by
    have ht := (hball (sub hz)).2.hasDerivAt
    convert (ht.sub_const (deriv f x)).sub (((hasDerivAt_id z).sub_const x).const_mul d) using 1 <;>
      first | rfl | simp
  have Dg (z : ℝ) (hz : z ∈ S) : ‖deriv (deriv f) z-d‖ ≤ C*R :=
    (hball (sub hz)).1.trans (mul_le_mul_of_nonneg_left (hS z hz) hC.le)
  have gbound (z : ℝ) (hz : z ∈ S) : ‖g z‖ ≤ C*R^2 := by
    have hm := (convex_closedBall x R).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => (hg z hz).hasDerivWithinAt) Dg hxS hz
    have hg0 : g x = 0 := by simp [g]
    rw [hg0, sub_zero] at hm
    have hC' : 0 ≤ C * R := mul_nonneg hC.le (norm_nonneg _)
    exact (hm.trans (mul_le_mul_of_nonneg_left (hS z hz) hC')).trans_eq (by ring)
  have hF (z : ℝ) : HasDerivAt F (g z) z := by
    have ht := (hasDerivAt_id z).sub_const x
    convert (((hf z).hasDerivAt.sub_const (f x)).sub (ht.const_mul (deriv f x))).sub
      ((ht.pow 2).const_mul (d/2)) using 1 <;> first | rfl | (dsimp [g]; ring)
  have hm := (convex_closedBall x R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (hF z).hasDerivWithinAt) gbound hxS hyS
  have hF0 : F x = 0 := by simp [F]
  rw [hF0, sub_zero] at hm
  calc
    _ = ‖F y‖ := rfl
    _ ≤ C*R^2 * R := hm
    _ = _ := by dsimp [R]; ring

/-- The cubic Taylor error used for the deterministic expansion in §4.3.
The constant and neighborhood may depend on the interior tilt. -/
theorem cubic_tangent (ht : t ∈ Ioo J.lo J.hi) :
    let d := b.tilt (J.inside t (Ioo_subset_Icc_self ht))
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 (b.velocity t),
      |J.phi y - J.plane t y (1 - y) + d.S^2 / (2 * d.D) * (y - b.velocity t)^2| ≤
        C * |y - b.velocity t|^3 := by
  intro d
  have hv := J.velocity_mem_open ht
  have hi := J.inside _ (Ioo_subset_Icc_self ht)
  have he : deriv (deriv J.phi) (b.velocity t) / 2 = -(d.S^2 / (2 * d.D)) := by
    rw [(J.shapeSlope_hasDerivAt hv).deriv, J.tilt_velocity (Ioo_subset_Icc_self ht),
      (J.slope_hasDerivAt hi).deriv, b.velocity_deriv hi]
    change (d.S / (-d.D / d.S)) / 2 = _
    field_simp [d.S_pos.ne', (J.pc.tilt hi).D_pos.ne']
  have hd : Differentiable ℝ J.phi := fun x => (J.phi_hasDerivAt x).differentiableAt
  obtain ⟨C, hC, h⟩ := cubic_error hd (J.differentiable_curvature hv) (by
    filter_upwards [isOpen_Ioo.eventually_mem hv] with z hz
    exact (J.second_derivative hz).differentiableAt)
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with y hy
  rw [he, neg_mul, sub_neg_eq_add, J.deriv_phi, Function.comp_apply, sub_sub,
    J.tangent_plane, J.tilt_velocity (Ioo_subset_Icc_self ht)] at hy
  exact hy

/-! ### Lattice coordinates -/

/-- Homogeneous shape in the two original lattice coordinates. -/
def shape (i j : ℝ) : ℝ := J.plane (J.tilt (i / (i + j))) i j

theorem plane_scale (s i : ℝ) {n : ℝ} (hn : 0 < n) :
    J.plane s i (n - i) = n * J.plane s (i / n) (1 - i / n) := by
  unfold plane
  field_simp

theorem shape_scale (i : ℝ) {n : ℝ} (hn : 0 < n) :
    J.shape i (n - i) = n * J.phi (i / n) := by
  rw [shape, add_sub_cancel, J.plane_scale _ i hn]
  rfl

theorem shape_unit (ρ : ℝ) : J.shape ρ (1 - ρ) = J.phi ρ := by
  simpa using J.shape_scale ρ one_pos

theorem shape_min {i j : ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j) :
    IsLeast ((fun t => J.plane t i j) '' Icc J.lo J.hi) (J.shape i j) := by
  refine ⟨⟨_, J.tilt_mem (i / (i + j)), rfl⟩, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  rcases (add_nonneg hi hj).eq_or_lt with he | hn
  · have hi0 : i = 0 := by linarith
    have hj0 : j = 0 := by linarith
    simp [shape, plane, hi0, hj0]
  have h := mul_le_mul_of_nonneg_left (J.phi_le_plane (i / (i + j)) hs) hn.le
  rw [← J.shape_scale i hn, ← J.plane_scale s i hn, add_sub_cancel_left] at h
  exact h

private theorem scale_error (i x C : ℝ) {n : ℝ} (hn : 0 < n) :
    n * (C * (i / n - x)^2) = C * (i - x * n)^2 / n := by
  field_simp

/-- Global Taylor bound for a late cut at any real station i. The direction
of the comparison plane can be outside the characteristic range. -/
theorem shape_tangent_bound : ∃ C : ℝ, 0 < C ∧ ∀ x i n : ℝ, 0 < n →
    |J.shape i (n - i) - J.plane (J.tilt x) i (n - i)| ≤ C * (i - x * n)^2 / n := by
  obtain ⟨C, hC, h⟩ := J.tangent_bound
  refine ⟨C, hC, fun x i n hn => ?_⟩
  rw [J.shape_scale i hn, J.plane_scale _ i hn, ← mul_sub, abs_mul, abs_of_pos hn,
    ← J.tangent_plane, ← sub_sub, ← scale_error i x C hn]
  exact mul_le_mul_of_nonneg_left (h x (i / n)) hn.le

/-- Uniform deterministic loss relative to any stationary plane, for a
lattice direction in the closed velocity range. -/
theorem shape_strict_bound : ∃ c : ℝ, 0 < c ∧
    ∀ s ∈ Icc J.lo J.hi, ∀ i n : ℝ, 0 < n →
    i / n ∈ Icc (b.velocity J.hi) (b.velocity J.lo) →
    J.shape i (n - i) - J.plane s i (n - i) ≤ -c * (i - b.velocity s * n)^2 / n := by
  obtain ⟨c, hc, h⟩ := J.strict_tangent
  refine ⟨c, hc, fun s hs i n hn hi => ?_⟩
  have ht := h _ (J.velocity_mem hs) _ hi
  rw [J.tilt_velocity hs] at ht
  rw [J.shape_scale i hn, J.plane_scale s i hn, ← mul_sub, ← scale_error i _ (-c) hn]
  exact mul_le_mul_of_nonneg_left ht hn.le

end TiltWindow
end KSZ.Model

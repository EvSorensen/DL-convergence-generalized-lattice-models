import KSZ.Walk
import KSZ.CutMoving
import KSZ.Curvature

/-!
# Scaling of a single increment of the pinned stationary walk

The increment over two rounded coordinates is a sum of a deterministic
number of i.i.d. differences. Its size and variance identify the
normalization in the central limit theorem.
-/

open Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace KSZ.Model.Stationary

attribute [local instance] diff_probability incoming_probability

theorem diff_mean (b : Boundary) :
    (∫ x, x ∂b.diffLaw) = meanOf b.μ - meanOf b.ν := by
  have hd : Measurable Boundary.difference := measurable_fst.sub measurable_snd
  rw [Boundary.diffLaw, integral_map hd.aemeasurable
    (show Measurable (fun x : ℝ => x) from measurable_id).aestronglyMeasurable]
  have hμ : Integrable (fun z : ℝ × ℝ => z.1) b.incoming :=
    b.hμ.integrable.comp_fst (b.ν : Measure ℝ)
  have hν : Integrable (fun z : ℝ × ℝ => z.2) b.incoming :=
    b.hν.integrable.comp_snd (b.μ : Measure ℝ)
  simp only [Boundary.difference, integral_sub hμ hν]
  unfold Boundary.incoming meanOf
  simpa only [id_eq, probReal_univ, one_smul] using
    congrArg₂ (· - ·)
      (integral_fun_fst (μ := (b.μ : Measure ℝ)) (ν := (b.ν : Measure ℝ)) (id : ℝ → ℝ))
      (integral_fun_snd (μ := (b.μ : Measure ℝ)) (ν := (b.ν : Measure ℝ)) (id : ℝ → ℝ))

theorem diff_variance (b : Boundary) : variance id b.diffLaw = b.S := by
  have hd : Measurable Boundary.difference := measurable_fst.sub measurable_snd
  have hμ : MemLp id 2 (b.μ : Measure ℝ) := by
    simpa using memLp_of_mem_interior_integrableExpSet b.hμ 2
  have hν : MemLp id 2 (b.ν : Measure ℝ) := by
    simpa using memLp_of_mem_interior_integrableExpSet b.hν 2
  rw [Boundary.diffLaw, variance_map measurable_id.aemeasurable hd.aemeasurable]
  have h := variance_add_prod hμ hν.neg
  rw [variance_neg] at h
  simpa only [Function.comp_def, id_eq, Boundary.difference, sub_eq_add_neg, Pi.neg_apply]
    using! h

theorem diff_second (b : Boundary) : MemLp id 2 b.diffLaw :=
  memLp_two_of_variance_ne_zero measurable_id.aestronglyMeasurable
    (by rw [diff_variance]; exact b.S_pos.ne')

/-- The number of increments between the two rounded stations at time zero. -/
def steps (c : Scales) (x y : ℝ) (n : ℕ) : ℕ :=
  (ri c n 0 y - ri c n 0 x).toNat

theorem zero_coord (c : Scales) (n : ℕ) (i : ℤ) :
    coord c n 0 i = (i : ℝ) / space c n := by
  simp [coord, vertexSpace, rk]

theorem steps_ratio (c : Scales) {x y : ℝ} (hxy : x ≤ y) :
    Tendsto (fun n => (steps c x y n : ℝ) / space c n) atTop (𝓝 (y-x)) := by
  refine ((coord_lim c tendsto_id 0 y).sub (coord_lim c tendsto_id 0 x)).congr' ?_
  filter_upwards with n
  have h := ri_mono c n 0 hxy
  have he : (steps c x y n : ℝ) = (ri c n 0 y : ℝ) - ri c n 0 x := by
    unfold steps
    exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr h)
  simp only [id_eq, zero_coord, he, sub_div]

theorem steps_tendsto (c : Scales) {x y : ℝ} (hxy : x < y) :
    Tendsto (steps c x y) atTop atTop := by
  have hn : Tendsto N atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hs : Tendsto (space c) atTop atTop :=
    Tendsto.const_mul_atTop c.hb
      ((tendsto_rpow_atTop (show (0:ℝ) < 2/3 by norm_num)).comp hn)
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  refine ((steps_ratio c hxy.le).pos_mul_atTop (sub_pos.mpr hxy) hs).congr' ?_
  filter_upwards with n
  have hp : 0 < space c n := mul_pos c.hb (Real.rpow_pos_of_pos (by unfold N; positivity) _)
  exact div_mul_cancel₀ _ hp.ne'

variable {b : Boundary} {r : Rule}

/-- Exact variance scaling holds before taking a limit. -/
theorem space_vertical (h : b.PC r) (n : ℕ) :
    b.S * space (b.pcScales h) n = 2 * vertical (b.pcScales h) n ^ 2 := by
  have hn : 0 < N n := by unfold N; positivity
  change b.S * (b.β * (N n) ^ (2/3:ℝ)) = 2 * (b.α * (N n) ^ (1/3:ℝ)) ^ 2
  rw [← mul_assoc, b.S_mul_β, mul_pow, ← Real.rpow_mul_natCast hn.le]
  norm_num
  ring

theorem steps_factor (h : b.PC r) {x y : ℝ} (hxy : x ≤ y) :
    let c := b.pcScales h
    Tendsto (fun n => Real.sqrt (steps c x y n) / vertical c n) atTop
      (𝓝 (Real.sqrt (2 * (y - x) / b.S))) := by
  let c := b.pcScales h
  refine (((steps_ratio c hxy).const_mul 2).div_const b.S).sqrt.congr' ?_
  filter_upwards with n
  have hs : 0 < space c n := mul_pos c.hb (Real.rpow_pos_of_pos (by unfold N; positivity) _)
  have hv : 0 < vertical c n := mul_pos c.ha (Real.rpow_pos_of_pos (by unfold N; positivity) _)
  have hp := b.S_pos
  have e : b.S * space c n = 2 * vertical c n ^ 2 := space_vertical h n
  have hi : 2 * ((steps c x y n : ℝ) / space c n) / b.S =
      (steps c x y n : ℝ) / vertical c n ^ 2 := by
    field_simp
    nlinarith [congrArg (fun z => (steps c x y n : ℝ) * z) e]
  rw [hi, Real.sqrt_div (by positivity), Real.sqrt_sq hv.le]

end KSZ.Model.Stationary

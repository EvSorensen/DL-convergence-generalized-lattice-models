import KSZ.Walk
import Mathlib.Probability.Independence.Integration

/-!
# Fourth moments of centered stationary increments

For an arbitrary finite set of stations, independence gives the exact
fourth moment of the sum. This also covers intervals crossing zero.
-/

open MeasureTheory ProbabilityTheory
noncomputable section
namespace KSZ.Model.Stationary

attribute [local instance] diff_probability incoming_probability

theorem diff_fourth (b : Boundary) : MemLp id 4 b.diffLaw := by
  have hμ : MemLp id 4 (b.μ : Measure ℝ) := by
    simpa using memLp_of_mem_interior_integrableExpSet b.hμ 4
  have hν : MemLp id 4 (b.ν : Measure ℝ) := by
    simpa using memLp_of_mem_interior_integrableExpSet b.hν 4
  have hd : Measurable Boundary.difference := measurable_fst.sub measurable_snd
  rw [Boundary.diffLaw,memLp_map_measure_iff measurable_id.aestronglyMeasurable hd.aemeasurable]
  exact (hμ.comp_measurePreserving measurePreserving_fst).sub
    (hν.comp_measurePreserving measurePreserving_snd)

namespace WalkMoment
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X Y : Ω → ℝ} {a b c d : ℝ}

structure Centered (μ : Measure Ω) (X : Ω → ℝ) (a b : ℝ) : Prop where
  meas : Measurable X
  lp : MemLp X 4 μ
  mean : (∫ w, X w ∂μ) = 0
  second : (∫ w, X w ^ 2 ∂μ) = a
  fourth : (∫ w, X w ^ 4 ∂μ) = b

theorem Centered.int (h : Centered μ X a b) {n : ℕ} (hn : n ≤ 4) :
    Integrable (fun w => X w ^ n) μ := by
  have hl : MemLp X n μ := h.lp.mono_exponent (by exact_mod_cast hn)
  apply (integrable_norm_iff (h.meas.pow_const n).aestronglyMeasurable).mp
  simpa only [norm_pow] using hl.integrable_norm_pow'

theorem Centered.add (h : Centered μ X a b) (k : Centered μ Y c d) (hi : IndepFun X Y μ) :
    Centered μ (X + Y) (a+c) (b + d + 6 * (a*c)) := by
  have hiX := h.lp.integrable (by norm_num)
  have hiY := k.lp.integrable (by norm_num)
  have hx2 := h.int (n := 2) (by decide)
  have hy2 := k.int (n := 2) (by decide)
  have hx3 := h.int (n := 3) (by decide)
  have hy3 := k.int (n := 3) (by decide)
  have hx4 := h.int (n := 4) (by decide)
  have hy4 := k.int (n := 4) (by decide)
  refine ⟨h.meas.add k.meas,h.lp.add k.lp,?_,?_,?_⟩
  · simp only [Pi.add_apply,integral_add hiX hiY,h.mean,k.mean,add_zero]
  · have hxy : Integrable (fun w => X w * Y w) μ := hi.integrable_mul hiX hiY
    have H := hi.integral_fun_mul_eq_mul_integral hiX.aestronglyMeasurable
      hiY.aestronglyMeasurable
    simp only [Pi.add_apply]
    simp_rw [show ∀ w, (X w + Y w)^2 = (X w)^2 + (Y w)^2 + 2*(X w*Y w) by
      intro w; ring]
    have i2 : Integrable (fun w => X w^2 + Y w^2) μ := hx2.add hy2
    rw [integral_add i2 (hxy.const_mul 2),integral_add hx2 hy2,integral_const_mul,
      H,h.mean,k.mean,h.second,k.second]
    ring
  · have h22 : IndepFun (fun w => X w ^ 2) (fun w => Y w ^ 2) μ :=
      hi.comp (show Measurable (fun x : ℝ => x^2) by fun_prop)
        (show Measurable (fun x : ℝ => x^2) by fun_prop)
    have h31 : IndepFun (fun w => X w ^ 3) Y μ :=
      hi.comp (show Measurable (fun x : ℝ => x^3) by fun_prop) measurable_id
    have h13 : IndepFun X (fun w => Y w ^ 3) μ :=
      hi.comp measurable_id (show Measurable (fun x : ℝ => x^3) by fun_prop)
    have H22 := h22.integral_fun_mul_eq_mul_integral hx2.aestronglyMeasurable
      hy2.aestronglyMeasurable
    have H31 := h31.integral_fun_mul_eq_mul_integral hx3.aestronglyMeasurable
      hiY.aestronglyMeasurable
    have H13 := h13.integral_fun_mul_eq_mul_integral hiX.aestronglyMeasurable
      hy3.aestronglyMeasurable
    have i22 : Integrable (fun w => X w^2 * Y w^2) μ := h22.integrable_mul hx2 hy2
    have i31 : Integrable (fun w => X w^3 * Y w) μ := h31.integrable_mul hx3 hiY
    have i13 : Integrable (fun w => X w * Y w^3) μ := h13.integrable_mul hiX hy3
    simp only [Pi.add_apply]
    simp_rw [show ∀ w, (X w + Y w)^4 = (X w)^4 + (Y w)^4 + 6*(X w^2*Y w^2) +
      4*(X w^3*Y w + X w*Y w^3) by intro w; ring]
    have i4 : Integrable (fun w => X w^4 + Y w^4) μ := hx4.add hy4
    have i42 : Integrable (fun w => X w^4 + Y w^4 + 6*(X w^2*Y w^2)) μ :=
      i4.add (i22.const_mul 6)
    have i43 : Integrable (fun w => X w^3*Y w + X w*Y w^3) μ := i31.add i13
    rw [integral_add i42 (i43.const_mul 4),
      integral_add i4 (i22.const_mul 6),integral_add hx4 hy4,integral_const_mul,
      integral_const_mul,integral_add i31 i13,H22,H31,H13,h.mean,k.mean,h.second,k.second,
      h.fourth,k.fourth]
    ring

end WalkMoment
end KSZ.Model.Stationary


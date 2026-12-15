import KSZ.LocalDerivative
import KSZ.NormalTilt

/-!
# Finite slopes with a clipped local response

Only the two adjacent Brownian increments must be independent. The last
coordinate can depend on both increments and on additional randomness.
-/

open MeasureTheory ProbabilityTheory
noncomputable section
namespace KSZ.AdjacentNormal

variable {P : SlopeLaw} {R : ℝ}

private theorem abs_exp_integrable (R c : ℝ) :
    Integrable (fun x : ℝ => Real.exp (c * |x|)) (gaussianReal 0 (2*R).toNNReal) := by
  apply ((integrable_exp_mul_gaussianReal c).add
    (integrable_exp_mul_gaussianReal (-c))).mono' (by fun_prop)
  apply ae_of_all
  intro x
  simp only [Pi.add_apply,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos hx,mul_neg,neg_mul]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

theorem moments (h : AdjacentNormal R P) (hr : 0 < R)
    (hclip : ∀ᵐ s ∂(P : Measure SlopeSample), |s.2.2| ≤ R) :
    SlopeMoments P := by
  intro c
  have hi := abs_exp_integrable R |c|
  have hz : Integrable (fun z : ℝ × ℝ =>
      Real.exp (|c| * (|z.1| + |z.2| + |R|))) (incrementPair R) := by
    simp_rw [mul_add,Real.exp_add]
    exact (hi.mul_prod hi).mul_const _
  apply (h.integrable_comp_of_integrable hz).mono' (by fun_prop)
  filter_upwards [hclip] with s hs
  simp only [Function.comp_apply,adjacent,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    Real.exp_le_exp,abs_of_pos hr]
  apply (mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)).trans
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hs) (abs_nonneg c)

theorem diagonal (h : AdjacentNormal R P) (hr : 0 < R)
    (hclip : ∀ᵐ s ∂(P : Measure SlopeSample), |s.2.2| ≤ R) (m : ℝ) :
    deriv (fun z => localTransform R P z m) (m:ℂ) =
      (∫ s, tiltWeight R m m s * (s.2.2:ℂ) ∂(P : Measure SlopeSample)) / 2 := by
  apply (h.moments hr hclip).diagonal_cancel
  intro p q
  have hn := brownTilt_integral hr (p:ℂ) (q:ℂ)
  rw [← h.map_eq,integral_map measurable_adjacent.aemeasurable
    (brownTilt_meas _ _ _).aestronglyMeasurable] at hn
  simpa only [tiltWeight,Complex.ofReal_zero,mul_zero,zero_div,add_zero,
    brownTilt,adjacent] using hn

end KSZ.AdjacentNormal


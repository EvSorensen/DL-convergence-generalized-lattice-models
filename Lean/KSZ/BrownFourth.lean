import KSZ.NormalTilt
import KSZ.RadiusComparison

/-!
# Fourth moments under the common Brownian tilt

The real change of measure which computes the fourth moment has
parameters four times the real parts of the two complex slopes.
-/
open MeasureTheory Filter
noncomputable section
namespace KSZ

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {P : SlopeLaw}
variable {R c C r : ℝ} {p q : ℂ}

theorem FourthBound.transport {X : Type*} [MeasurableSpace X] {P : Measure X}
    {f : X → ℂ} {x : Ω → X} (hf : FourthBound P f C) (hx : MeasurePreserving x Q P) :
    FourthBound Q (f ∘ x) C := by
  refine ⟨hf.meas.comp hx.measurable,hf.nonneg,(hx.integrable_comp hf.integrable.aestronglyMeasurable).mpr hf.integrable,?_⟩
  have he : (∫ w, ‖f (x w)‖^4 ∂Q) = ∫ z, ‖f z‖^4 ∂P := by
    rw [← hx.map_eq]
    exact (integral_map hx.measurable.aemeasurable
      (hf.meas.norm.pow_const (4:ℕ)).aestronglyMeasurable).symm
  exact he.le.trans hf.bound

private def fourthCost (R : ℝ) (p q : ℂ) :=
  R*(3*p.re^2 + p.im^2 + 3*q.re^2 + q.im^2)

private theorem fourth_eq (R : ℝ) (p q : ℂ) (s : ℝ × ℝ) :
    (↑(‖brownTilt R p q s‖^4) : ℂ) =
      (Real.exp (fourthCost R p q) : ℂ) * brownTilt R (4*p.re) (4*q.re) s := by
  unfold brownTilt fourthCost
  rw [Complex.norm_exp,← Real.exp_nat_mul,Complex.ofReal_exp,Complex.ofReal_exp,
    ← Complex.exp_add]
  congr 1
  apply Complex.ext <;> simp [Complex.div_ofNat_re,Complex.div_ofNat_im,pow_two]
  ring

private theorem fourth_cost_le (hR : 0 ≤ R) (hp : ‖p‖ < r) (hq : ‖q‖ < r)
    (hc : 3*r^2 ≤ c) : fourthCost (2*R) p q ≤ 4*(c*R) := by
  have hr : 0 < r := (norm_nonneg _).trans_lt hp
  have h (x : ℂ) (hx : ‖x‖ < r) : 3*x.re^2 + x.im^2 ≤ 3*r^2 := by
    have he := Complex.sq_norm x
    rw [Complex.normSq_apply] at he
    nlinarith [sq_nonneg x.im,norm_nonneg x]
  unfold fourthCost
  rw [show 4*(c*R) = 2*R*(2*c) by ring]
  exact mul_le_mul_of_nonneg_left (by linarith [h p hp,h q hq]) (by positivity)

theorem brown_fourth (hR : 0 < R) (hp : ‖p‖ < r) (hq : ‖q‖ < r)
    (hc : 3*r^2 ≤ c) :
    FourthBound (incrementPair (2*R)) (brownTilt (2*R) p q) (Real.exp (c*R)) := by
  have he : (∫ z, ‖brownTilt (2*R) p q z‖^4 ∂incrementPair (2*R)) =
      Real.exp (fourthCost (2*R) p q) := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    simp_rw [fourth_eq]
    rw [integral_const_mul,brownTilt_integral (by positivity : 0 < 2*R),mul_one]
  refine ⟨brownTilt_meas _ _ _,(Real.exp_pos _).le,
    ?_,?_⟩
  · by_contra hn
    exact (Real.exp_pos _).ne' (he.symm.trans (integral_undef hn))
  rw [he,← Real.exp_nat_mul,Real.exp_le_exp]
  push_cast
  exact fourth_cost_le hR.le hp hq hc

end KSZ

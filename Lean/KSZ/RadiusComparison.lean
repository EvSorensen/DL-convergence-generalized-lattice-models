import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Comparing two finite transforms under a common tilt

Two applications of Cauchy–Schwarz keep the square root of the
probability of disagreement. Neither the tilt nor either exponential
needs to be independent of the exceptional event.
-/
open MeasureTheory Set Filter
noncomputable section
namespace KSZ

variable {Ω : Type*} [MeasurableSpace Ω]

/-- An explicit bound on the fourth moment, including its finiteness. -/
structure FourthBound (P : Measure Ω) (f : Ω → ℂ) (F : ℝ) : Prop where
  meas : Measurable f
  nonneg : 0 ≤ F
  integrable : Integrable (fun w => ‖f w‖^4) P
  bound : (∫ w, ‖f w‖^4 ∂P) ≤ F^4

variable {P : Measure Ω} {z f g : Ω → ℂ} {Z F G : ℝ}

private theorem real_cs {a b : Ω → ℝ} (ha : MemLp a 2 P) (hb : MemLp b 2 P)
    (ha' : ∀ w, 0 ≤ a w) (hb' : ∀ w, 0 ≤ b w) :
    (∫ w, a w * b w ∂P) ≤
      Real.sqrt (∫ w, (a w)^2 ∂P) * Real.sqrt (∫ w, (b w)^2 ∂P) := by
  have hc : Real.HolderConjugate 2 2 := by rw [Real.holderConjugate_iff]; norm_num
  have hi := integral_mul_le_Lp_mul_Lq_of_nonneg hc
    (show 0 ≤ᵐ[P] a from ae_of_all _ ha') (show 0 ≤ᵐ[P] b from ae_of_all _ hb')
    (by simpa using ha) (by simpa using hb)
  simpa only [Real.rpow_two,Real.sqrt_eq_rpow] using hi

namespace FourthBound

private theorem sq_mem (hf : FourthBound P f F) :
    MemLp (fun w => ‖f w‖^2) 2 P := by
  apply (memLp_two_iff_integrable_sq (hf.meas.norm.pow_const (2 : ℕ)).aestronglyMeasurable).mpr
  simpa only [← pow_mul, show 2*2 = (4:ℕ) from rfl] using hf.integrable

theorem mul_mem (hz : FourthBound P z Z) (hf : FourthBound P f F) :
    MemLp (fun w => z w * f w) 2 P := by
  apply (memLp_two_iff_integrable_sq_norm (hz.meas.mul hf.meas).aestronglyMeasurable).mpr
  simp only [Pi.mul_apply,norm_mul,mul_pow]
  exact hz.sq_mem.integrable_mul hf.sq_mem

theorem mul_bound (hz : FourthBound P z Z) (hf : FourthBound P f F) :
    (∫ w, ‖z w * f w‖^2 ∂P) ≤ (Z*F)^2 := by
  simp only [norm_mul,mul_pow]
  have hi := real_cs hz.sq_mem hf.sq_mem (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
  refine hi.trans (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) (sq_nonneg _))
  · apply Real.sqrt_le_iff.mpr
    exact ⟨sq_nonneg _, by simpa only [← pow_mul, show 2*2 = (4:ℕ) from rfl] using hz.bound⟩
  · apply Real.sqrt_le_iff.mpr
    exact ⟨sq_nonneg _, by simpa only [← pow_mul, show 2*2 = (4:ℕ) from rfl] using hf.bound⟩

variable [IsProbabilityMeasure P]

theorem integrable_mul (hz : FourthBound P z Z) (hf : FourthBound P f F) :
    Integrable (fun w => z w * f w) P :=
  (hz.mul_mem hf).integrable (by norm_num)

/-- Cost of discarding an event from a single transform. -/
theorem restricted_mul (hz : FourthBound P z Z) (hf : FourthBound P f F)
    {E : Set Ω} (hE : MeasurableSet E) :
    ‖∫ w, E.indicator (fun y => z y * f y) w ∂P‖ ≤ Z * F * Real.sqrt (P.real E) := by
  let H := E.indicator (fun _ => (1:ℝ))
  have hh : MemLp H 2 P := (memLp_const 1).indicator hE.nullMeasurableSet
  have he (w : Ω) : ‖E.indicator (fun y => z y * f y) w‖ = ‖z w * f w‖ * H w := by
    by_cases h : w ∈ E <;> simp [H,h]
  have he' (w : Ω) : (H w)^2 = H w := by by_cases h : w ∈ E <;> simp [H,h]
  have hh' : (∫ w, H w ∂P) = P.real E := integral_indicator_one hE
  refine (norm_integral_le_integral_norm _).trans ?_
  simp_rw [he]
  refine (real_cs (hz.mul_mem hf).norm hh (fun _ => norm_nonneg _)
    (fun w => indicator_nonneg (fun _ _ => zero_le_one) w)).trans ?_
  simp_rw [he',hh']
  exact mul_le_mul_of_nonneg_right
    (Real.sqrt_le_iff.mpr ⟨mul_nonneg hz.nonneg hf.nonneg,hz.mul_bound hf⟩) (Real.sqrt_nonneg _)

end FourthBound

/-- Compare two radii on the same probability space. The exceptional
set can be an arbitrary set with the indicated outer probability. -/
theorem radius_comparison [IsProbabilityMeasure P]
    (hz : FourthBound P z Z) (hf : FourthBound P f F) (hg : FourthBound P g G)
    {E : Set Ω} {e : ℝ} (he : P.real E ≤ e) (h : ∀ w ∉ E, f w = g w) :
    ‖(∫ w, z w * f w ∂P) - ∫ w, z w * g w ∂P‖ ≤ Z * (F + G) * Real.sqrt e := by
  let A := toMeasurable P E
  have ha : MeasurableSet A := measurableSet_toMeasurable _ _
  have hs : P.real A ≤ e := by
    unfold A
    rw [measureReal_def, measure_toMeasurable]
    exact he
  have hd (w : Ω) : z w * f w - z w * g w =
      A.indicator (fun y => z y * f y) w - A.indicator (fun y => z y * g y) w := by
    by_cases hw : w ∈ A
    · simp [hw]
    · have hw' : w ∉ E := fun hm => hw (subset_toMeasurable _ _ hm)
      simp [hw,h w hw']
  have hi := hz.integrable_mul hf
  have hj := hz.integrable_mul hg
  rw [← integral_sub hi hj]
  simp_rw [hd]
  rw [integral_sub (hi.indicator ha) (hj.indicator ha)]
  refine (norm_sub_le _ _).trans ((add_le_add
    (hz.restricted_mul hf ha) (hz.restricted_mul hg ha)).trans ?_)
  rw [← add_mul, ← mul_add]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs)
    (mul_nonneg hz.nonneg (add_nonneg hf.nonneg hg.nonneg))

end KSZ


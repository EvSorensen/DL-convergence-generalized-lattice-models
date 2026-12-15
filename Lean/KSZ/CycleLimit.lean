import KSZ.RadiusComparison
import KSZ.LocalTransform
import Mathlib.Probability.Independence.Integration

/-!
# Passing coupled moments to the real cycle identities

At each radius the full and localized measurements are compared on one
probability space. A different coupling may be used for every radius.
Only the localized factors need to be independent. Dependence between
the full factors is allowed throughout.
-/
open MeasureTheory ProbabilityTheory Filter Topology Set
noncomputable section
namespace KSZ

/-- A coupling of two measurements with uniformly bounded fourth moments.
The cost e is an upper bound on their probability of disagreement. -/
def ApproxMoment (x y : ℂ) (C e : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P ∧
    ∃ f g : Ω → ℂ, FourthBound P f C ∧ FourthBound P g C ∧
      x = (∫ w, f w ∂P) ∧ y = (∫ w, g w ∂P) ∧ P.real {w | f w ≠ g w} ≤ e

namespace FourthBound

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f g : Ω → ℂ} {F G : ℝ}

theorem one (P : Measure Ω) [IsProbabilityMeasure P] :
    FourthBound P (fun _ => 1) 1 := by
  refine ⟨measurable_const,zero_le_one,integrable_const _,?_⟩
  simp

theorem mono (hf : FourthBound P f F) (h : F ≤ G) : FourthBound P f G :=
  ⟨hf.meas, hf.nonneg.trans h, hf.integrable,
    hf.bound.trans (pow_le_pow_left₀ hf.nonneg h 4)⟩

/-- Independence allows multiplication of the fourth norm bounds. -/
theorem indep_mul (hf : FourthBound P f F) (hg : FourthBound P g G)
    (hi : IndepFun f g P) : FourthBound P (fun w => f w * g w) (F*G) := by
  have hm : Measurable (fun z : ℂ => ‖z‖^4) := measurable_id.norm.pow_const (4:ℕ)
  have hi' : IndepFun (fun w => ‖f w‖^4) (fun w => ‖g w‖^4) P := hi.comp hm hm
  refine ⟨hf.meas.mul hg.meas, mul_nonneg hf.nonneg hg.nonneg, ?_, ?_⟩
  · simp only [norm_mul,mul_pow]
    exact hi'.integrable_mul hf.integrable hg.integrable
  · simp only [norm_mul,mul_pow]
    rw [hi'.integral_fun_mul_eq_mul_integral hf.integrable.aestronglyMeasurable
      hg.integrable.aestronglyMeasurable]
    exact mul_le_mul hf.bound hg.bound (integral_nonneg fun _ => by positivity)
      (by positivity)

end FourthBound

namespace ApproxMoment

variable {x y : ℂ} {C e : ℝ}

/-- A quantitative bound that also applies to a coupled single-site mean. -/
theorem bound (h : ApproxMoment x y C e) :
    ‖x-y‖ ≤ (C+C) * Real.sqrt e := by
  obtain ⟨Ω,inst,P,hP,f,g,hf,hg,rfl,rfl,he⟩ := h
  have hi := radius_comparison (FourthBound.one P) hf hg he (fun _ hn => not_ne_iff.mp hn)
  simpa only [one_mul] using hi

theorem tendsto {x : ℕ → ℂ} {y : ℂ} {C : ℝ} {e : ℕ → ℝ}
    (h : ∀ n, ApproxMoment (x n) y C (e n)) (he : Tendsto e atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 y) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => (h n).bound) ?_
  simpa using (he.sqrt.const_mul (C+C))

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {f₁ f₂ f₃ g₁ g₂ g₃ : Ω → ℂ} {x₁ x₂ x₃ : ℂ} {A₁ A₂ A₃ : ℝ}

/-- A common witness for the localized and full expectations. -/
theorem of_coupling {f g : Ω → ℂ} (hf : FourthBound P f C) (hg : FourthBound P g C)
    (hx : (∫ w, f w ∂P) = x) (hy : (∫ w, g w ∂P) = y)
    (he : P.real {w | f w ≠ g w} ≤ e) : ApproxMoment x y C e :=
  ⟨Ω, inferInstance, P, inferInstance, f, g, hf, hg, hx.symm, hy.symm, he⟩

private theorem product_error {u v : ℝ}
    (h₁ : P.real {w | f₁ w ≠ g₁ w} ≤ u) (h₂ : P.real {w | f₂ w ≠ g₂ w} ≤ v) :
    P.real {w | f₁ w * f₂ w ≠ g₁ w * g₂ w} ≤ u + v := by
  have hs : {w | f₁ w * f₂ w ≠ g₁ w * g₂ w} ⊆
      {w | f₁ w ≠ g₁ w} ∪ {w | f₂ w ≠ g₂ w} := by
    intro w hw
    by_cases ha : f₁ w = g₁ w
    · exact Or.inr (fun hb => hw (congrArg₂ (· * ·) ha hb))
    · exact Or.inl ha
  exact (measureReal_mono hs).trans ((measureReal_union_le _ _).trans (add_le_add h₁ h₂))

/-- The two-site cycle. The full product has expectation one by the
stationary input comparison, with no independence hypothesis on g. -/
theorem cycle₂ (hf₁ : FourthBound P f₁ A₁) (hf₂ : FourthBound P f₂ A₂)
    (hc : A₁*A₂ ≤ C) (hg : FourthBound P (fun w => g₁ w * g₂ w) C)
    (hi : IndepFun f₁ f₂ P)
    (hx₁ : (∫ w, f₁ w ∂P) = x₁) (hx₂ : (∫ w, f₂ w ∂P) = x₂)
    (hy : (∫ w, g₁ w * g₂ w ∂P) = 1)
    (he₁ : P.real {w | f₁ w ≠ g₁ w} ≤ e) (he₂ : P.real {w | f₂ w ≠ g₂ w} ≤ e) :
    ApproxMoment (x₁*x₂) 1 C (e+e) := by
  refine of_coupling ((hf₁.indep_mul hf₂ hi).mono hc) hg ?_ hy (product_error he₁ he₂)
  rw [hi.integral_fun_mul_eq_mul_integral hf₁.meas.aestronglyMeasurable
    hf₂.meas.aestronglyMeasurable, hx₁, hx₂]

/-- The three-site cycle needs independence of the first reading from
the remaining product and of the two remaining readings from each other. -/
theorem cycle₃ (hf₁ : FourthBound P f₁ A₁) (hf₂ : FourthBound P f₂ A₂)
    (hf₃ : FourthBound P f₃ A₃) (hc : A₁*A₂*A₃ ≤ C)
    (hg : FourthBound P (fun w => g₁ w * g₂ w * g₃ w) C)
    (hi : IndepFun f₁ (fun w => f₂ w * f₃ w) P) (hj : IndepFun f₂ f₃ P)
    (hx₁ : (∫ w, f₁ w ∂P) = x₁) (hx₂ : (∫ w, f₂ w ∂P) = x₂)
    (hx₃ : (∫ w, f₃ w ∂P) = x₃) (hy : (∫ w, g₁ w * g₂ w * g₃ w ∂P) = 1)
    (he₁ : P.real {w | f₁ w ≠ g₁ w} ≤ e) (he₂ : P.real {w | f₂ w ≠ g₂ w} ≤ e)
    (he₃ : P.real {w | f₃ w ≠ g₃ w} ≤ e) :
    ApproxMoment (x₁*x₂*x₃) 1 C (e+e+e) := by
  have h₂₃ := hf₂.indep_mul hf₃ hj
  have hfull : FourthBound P (fun w => f₁ w * f₂ w * f₃ w) C := by
    simp_rw [mul_assoc] at hc ⊢
    exact (hf₁.indep_mul h₂₃ hi).mono hc
  refine of_coupling hfull hg ?_ hy (product_error (product_error he₁ he₂) he₃)
  simp_rw [mul_assoc]
  rw [hi.integral_fun_mul_eq_mul_integral hf₁.meas.aestronglyMeasurable
    h₂₃.meas.aestronglyMeasurable,
    hj.integral_fun_mul_eq_mul_integral hf₂.meas.aestronglyMeasurable
      hf₃.meas.aestronglyMeasurable, hx₁, hx₂, hx₃]

end ApproxMoment
end KSZ


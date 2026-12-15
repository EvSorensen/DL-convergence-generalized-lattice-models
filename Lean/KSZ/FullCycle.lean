import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Full cycle expectations under a change of measure

Under the base law, the vector of adjacent output increments has the
same law as the input increments. The common log normalizer cancels
when dividing their exponential weights. The resulting ratio has
expectation one under the tilted input law, even when the individual
response factors are dependent.
-/

open MeasureTheory
noncomputable section
namespace KSZ

/-- The input weight changes the base probability to `P`. Multiplication
by `D` gives an output weight with the same law under the base probability. -/
def BalancedTilt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (D : Ω → ℂ) : Prop :=
  ∃ (ν : Measure Ω), IsProbabilityMeasure ν ∧ ∃ H : Ω → ℝ,
    (∀ᵐ w ∂ν, 0 ≤ H w) ∧ Integrable H ν ∧ (∫ w, H w ∂ν) = 1 ∧
    P = ν.withDensity (fun w => ENNReal.ofReal (H w)) ∧
    ν.map (fun w => (H w : ℂ) * D w) = ν.map (fun w => (H w : ℂ))

namespace BalancedTilt
variable {Ω : Type*} [MeasurableSpace Ω] {P ν : Measure Ω} {D : Ω → ℂ}

theorem integral (h : BalancedTilt P D) (hm : Measurable D) : (∫ w, D w ∂P) = 1 := by
  obtain ⟨ν,_,H,hn,hi,he,hP,hlaw⟩ := h
  have hH : AEMeasurable (fun w => (H w : ℂ)) ν :=
    Complex.measurable_ofReal.comp_aemeasurable hi.aemeasurable
  rw [hP,integral_withDensity_eq_integral_toReal_smul₀ hi.aemeasurable.ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) D]
  calc
    _ = ∫ w, (H w : ℂ) * D w ∂ν := by
      apply integral_congr_ae
      filter_upwards [hn] with w hw
      rw [ENNReal.toReal_ofReal hw,Complex.real_smul]
    _ = ∫ z, z ∂ν.map (fun w => (H w : ℂ) * D w) :=
      (integral_map (hH.mul hm.aemeasurable)
        (f := fun z : ℂ => z) measurable_id.aestronglyMeasurable).symm
    _ = ∫ w, (H w : ℂ) ∂ν := by
      rw [hlaw]
      exact integral_map hH (f := fun z : ℂ => z) measurable_id.aestronglyMeasurable
    _ = 1 := by rw [integral_complex_ofReal,he,Complex.ofReal_one]

variable [IsProbabilityMeasure P] [IsProbabilityMeasure ν]

/-- Transfer a common exponential statistic through equality in law.
The normalization and integrability of the input density follow from
the fact that the tilted measure is a probability. -/
theorem of_statistic {E : Type*} [MeasurableSpace E] {X Y : Ω → E}
    (hx : Measurable X) (hy : Measurable Y) (hxy : ν.map X = ν.map Y)
    {ℓ : E → ℝ} (hℓ : Measurable ℓ)
    (hp : P = ν.withDensity (fun w => ENNReal.ofReal (Real.exp (ℓ (X w)))))
    (hd : ∀ᵐ w ∂ν, D w = Complex.exp ((ℓ (Y w) - ℓ (X w) : ℝ) : ℂ)) :
    BalancedTilt P D := by
  let H : Ω → ℝ := fun w => Real.exp (ℓ (X w))
  have hm : Measurable H := (hℓ.comp hx).exp
  have he : (∫ w, H w ∂ν) = 1 := by
    have ht : (∫ _w, (1:ℝ) ∂P) = 1 := by simp
    rw [hp,integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))] at ht
    simpa only [H,ENNReal.toReal_ofReal (Real.exp_pos _).le,smul_eq_mul,mul_one] using ht
  have hi : Integrable H ν := by
    by_contra hi
    rw [integral_undef hi] at he
    exact zero_ne_one he
  refine ⟨ν,inferInstance,H,ae_of_all _ (fun _ => (Real.exp_pos _).le),hi,he,hp,?_⟩
  let g : E → ℂ := fun x => (Real.exp (ℓ x) : ℂ)
  have hg : Measurable g := Complex.measurable_ofReal.comp hℓ.exp
  calc
    _ = ν.map (g ∘ Y) := by
      apply Measure.map_congr
      filter_upwards [hd] with w hw
      simp only [Function.comp_apply,H,g,hw,← Complex.ofReal_exp,← Complex.ofReal_mul,
        ← Real.exp_add,add_sub_cancel]
    _ = ν.map (g ∘ X) := by rw [← Measure.map_map hg hy,← hxy,Measure.map_map hg hx]
    _ = _ := rfl

/-- One exponential response at a transition between two real slopes. -/
def factor (p q x y : ℝ) : ℂ := Complex.exp (((p:ℂ)-q)*((y:ℂ)-x)/2)

/-- With slopes `p,q,p`, the exponent on the only input increment is
`(q-p)/2`. Here `c` is the log normalizer. -/
theorem cycle₂ {X₁ X₂ Y₁ Y₂ : Ω → ℝ} (p q c : ℝ)
    (hx : Measurable (fun w => X₂ w - X₁ w)) (hy : Measurable (fun w => Y₂ w - Y₁ w))
    (hxy : ν.map (fun w => X₂ w - X₁ w) = ν.map (fun w => Y₂ w - Y₁ w))
    (hp : P = ν.withDensity (fun w => ENNReal.ofReal
      (Real.exp ((q-p)*(X₂ w - X₁ w)/2 - c)))) :
    BalancedTilt P (fun w =>
      factor p q (X₁ w) (Y₁ w) * factor q p (X₂ w) (Y₂ w)) := by
  apply of_statistic hx hy hxy (ℓ := fun x => (q-p)*x/2 - c) (by fun_prop) hp
  filter_upwards with w
  unfold factor
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- With slopes `p,q,r,p`, the two successive input increments carry
slopes `(q-p)/2` and `(r-p)/2`. Only their joint law is compared. -/
theorem cycle₃ {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Ω → ℝ} (p q r c : ℝ)
    (hx : Measurable (fun w => (X₂ w - X₁ w, X₃ w - X₂ w)))
    (hy : Measurable (fun w => (Y₂ w - Y₁ w, Y₃ w - Y₂ w)))
    (hxy : ν.map (fun w => (X₂ w - X₁ w, X₃ w - X₂ w)) =
           ν.map (fun w => (Y₂ w - Y₁ w, Y₃ w - Y₂ w)))
    (hp : P = ν.withDensity (fun w => ENNReal.ofReal
      (Real.exp ((q-p)*(X₂ w - X₁ w)/2 + (r-p)*(X₃ w - X₂ w)/2 - c)))) :
    BalancedTilt P (fun w => factor p q (X₁ w) (Y₁ w) *
      factor q r (X₂ w) (Y₂ w) * factor r p (X₃ w) (Y₃ w)) := by
  apply of_statistic hx hy hxy (ℓ := fun x => (q-p)*x.1/2 + (r-p)*x.2/2 - c)
    (by fun_prop) hp
  filter_upwards with w
  unfold factor
  rw [← Complex.exp_add,← Complex.exp_add]
  congr 1
  push_cast
  ring

end BalancedTilt
end KSZ


import KSZ.SwitchExceptions
import KSZ.StripLaw

/-!
# Marginal control for the switching procedure

Only the actual forward output has to preserve the Brownian increment
law. A localized output inherits the two-point bound up to the two
single-site coupling errors.
-/
open MeasureTheory Set
noncomputable section
namespace KSZ
variable {W : ProfileLaw} {σ : ProbabilityMeasure ℝ} {μ : Law} {δ : ℝ}

namespace Trial

def centered (t : Trial W μ δ) (p : LocalSample) : Profile :=
  ⟨fun x => t.Y p x - t.Y p 0, (t.Y p).continuous.sub continuous_const⟩

theorem centered_meas (t : Trial W μ δ) : Measurable t.centered :=
  ContinuousMap.measurable_iff_eval.mpr fun x =>
    ((ContinuousMap.measurable_eval x).comp t.meas).sub
      ((ContinuousMap.measurable_eval (0:ℝ)).comp t.meas)

def Forward (t : Trial W μ δ) : Prop :=
  (Window.inputLaw W μ).map t.centered = (W : Measure Profile)

theorem Forward.preserving {t : Trial W μ δ} (h : t.Forward) :
    MeasurePreserving t.centered (Window.inputLaw W μ) (W : Measure Profile) :=
  ⟨t.centered_meas,h⟩

end Trial

namespace Window

/-- The change estimate is on the original independent sample.
Only the agreement estimate uses the coupling. -/
structure LocalErrors (d : Window W σ) (t : Trial W μ δ) (c : Copies W μ)
    (F : Finset ℝ) (m : ℕ) : Prop where
  agree : ∀ x ∈ F, (c.law : Measure LocalizedSample).real
    {w | w.2 (d.physical x) ≠ t.Y w.1 (d.physical x)} ≤ ((m:ℝ)^1100)⁻¹
  change : ∀ x ∈ F, (inputLaw W μ).real
    {p | d.η/10 < |t.Y p (d.physical x) - p.1 (d.physical x)|} ≤ ((m:ℝ)^1100)⁻¹

private theorem increment_law {P : Measure LocalizedSample} {f : LocalizedSample → Profile}
    (hp : MeasurePreserving f P (W : Measure Profile)) (x y r : ℝ) :
    P.real {w | r < |f w x - f w y|} =
      (W : Measure Profile).real {B | r < |B x - B y|} := by
  have hm : MeasurableSet {B : Profile | r < |B x - B y|} :=
    measurableSet_lt measurable_const
      (continuous_abs.measurable.comp
        ((ContinuousMap.measurable_eval x).sub (ContinuousMap.measurable_eval y)))
  exact congrArg ENNReal.toReal (hp.measure_preimage hm.nullMeasurableSet)

private theorem marginal_budget {m : ℕ} (hm : 4 ≤ m) :
    let ε := ((m:ℝ)^1100)⁻¹
    (ε+ε)+ε ≤ ((m:ℝ)^1000)⁻¹ := by
  intro ε
  have h4 : (4:ℝ) ≤ m := by exact_mod_cast hm
  have hp : 0 < (m:ℝ) := by linarith
  have hb : 3 ≤ (m:ℝ)^100 := by
    refine le_trans (by linarith : (3:ℝ) ≤ m) ?_
    exact le_self_pow₀ (by linarith) (by decide)
  calc
    _ = 3*ε := by ring
    _ ≤ (m:ℝ)^100 * ε := mul_le_mul_of_nonneg_right hb (by unfold ε; positivity)
    _ = _ := by unfold ε; field_simp

variable {d : Window W σ} {t : Trial W μ δ} {c : Copies W μ} {F : Finset ℝ} {m : ℕ}

theorem LocalErrors.exceptions (h : d.LocalErrors t c F m) (hf : t.Forward)
    (hp : d.pin = d.P.a - d.step/2) (hm : 4 ≤ m)
    (hB : ∀ x y : ℝ, |x-y| ≤ d.step →
      (W : Measure Profile).real {B | d.η/10 < |B x - B y|} ≤ ((m:ℝ)^1100)⁻¹) :
    d.Exceptions t c F m := by
  let P := (c.law : Measure LocalizedSample)
  let ε := ((m:ℝ)^1100)⁻¹
  let E (x : ℝ) : Set LocalizedSample :=
    {w | w.2 (d.physical x) ≠ t.Y w.1 (d.physical x)}
  have he : 0 ≤ ε := by unfold ε; positivity
  have h₃ : ε + ε + ε ≤ ((m:ℝ)^1000)⁻¹ := marginal_budget hm
  have h₂ : ε + ε ≤ ((m:ℝ)^1000)⁻¹ := (le_add_of_nonneg_right he).trans h₃
  have h₁ : ε ≤ ((m:ℝ)^1000)⁻¹ := (le_add_of_nonneg_right he).trans h₂
  have hin (x y : ℝ) (hxy : |x-y| ≤ d.step) :
      P.real {w | d.η/10 < |w.1.1 x - w.1.1 y|} ≤ ((m:ℝ)^1000)⁻¹ :=
    (increment_law c.input_preserving x y _).le.trans ((hB x y hxy).trans h₁)
  refine ⟨hin d.P.a d.pin ?_,fun x hx => (h.agree x hx).trans h₁,?_,
    fun x _ y _ hxy => hin _ _ hxy,?_⟩
  · have hs := d.P.hw.trans_le d.rough
    rw [hp,abs_le]
    constructor <;> linarith
  · intro x hx
    let a := d.physical x
    let G : Set LocalSample := {p | d.η/10 < |t.Y p a - p.1 a|}
    have hmG : MeasurableSet G := measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (((ContinuousMap.measurable_eval a).comp t.meas).sub
        ((ContinuousMap.measurable_eval a).comp measurable_fst)))
    have hG : P.real (Prod.fst ⁻¹' G) = (inputLaw W μ).real G :=
      congrArg ENNReal.toReal (c.base.measure_preimage hmG.nullMeasurableSet)
    have hs : {w : LocalizedSample | d.η/10 < |w.2 a - w.1.1 a|} ⊆ E x ∪ Prod.fst ⁻¹' G := by
      intro w hw
      by_cases ha : w.2 a = t.Y w.1 a
      · right
        change d.η/10 < |t.Y w.1 a - w.1.1 a|
        rw [← ha]
        exact hw
      · exact Or.inl ha
    exact (measureReal_mono (μ := P) hs).trans ((measureReal_union_le _ _).trans
      ((add_le_add (h.agree x hx) (hG.le.trans (h.change x hx))).trans h₂))
  · intro x hx y hy hxy
    let a := d.physical x
    let b := d.physical y
    let G : Set LocalizedSample := {w | d.η/10 < |t.Y w.1 a - t.Y w.1 b|}
    have hG : P.real G ≤ ε := by
      have hh := increment_law (hf.preserving.comp c.base) a b (d.η/10)
      simp only [Function.comp_apply,Trial.centered,ContinuousMap.coe_mk,
        sub_sub_sub_cancel_right] at hh
      exact hh.le.trans (hB a b hxy)
    have hs : {w : LocalizedSample | d.η/10 < |w.2 a - w.2 b|} ⊆ E x ∪ E y ∪ G := by
      intro w hw
      by_cases ha : w.2 a = t.Y w.1 a
      · by_cases hb : w.2 b = t.Y w.1 b
        · right
          change d.η/10 < |t.Y w.1 a - t.Y w.1 b|
          rw [← ha,← hb]
          exact hw
        · exact Or.inl (Or.inr hb)
      · exact Or.inl (Or.inl ha)
    have hE : P.real (E x ∪ E y) ≤ ε + ε :=
      (measureReal_union_le _ _).trans (add_le_add (h.agree x hx) (h.agree y hy))
    exact (measureReal_mono (μ := P) hs).trans ((measureReal_union_le _ _).trans
      ((add_le_add hE hG).trans h₃))

end Window
end KSZ

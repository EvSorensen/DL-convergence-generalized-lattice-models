import KSZ.Doubling
import KSZ.SwitchMarginal

/-!
# From a one-site response estimate to switching errors

A clipped response with a uniform exponential moment controls the
localized change. The change of the true evolution is then bounded by
adding its disagreement probability. This argument only needs the
individual site marginals of the coupling.
-/
open MeasureTheory Filter Set
noncomputable section
namespace KSZ

theorem ResponseWindow.exp_integrable {R r C : ℝ} {A : SlopeLaw}
    (h : ResponseWindow R r C A) (hr : 0 ≤ r) :
    Integrable (expResponse r) (A : Measure SlopeSample) := by
  refine (integrable_const (Real.exp (4*r*R))).mono' ?_ ?_
  · unfold expResponse
    fun_prop
  filter_upwards [h.clip] with s hs
  rw [expResponse,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_left hs (by positivity)

/-- Uniform one-site exponential tail at an arbitrary height. -/
theorem ResponseWindow.tail {R r C : ℝ} {A : SlopeLaw}
    (h : ResponseWindow R r C A) (hr : 0 ≤ r) (u : ℝ) :
    (A : Measure SlopeSample).real {s | u < |s.2.2|} ≤ C^4 * Real.exp (-(4*r*u)) := by
  let k := Real.exp (4*r*u)
  have hs : {s : SlopeSample | u < |s.2.2|} ⊆ {s | k ≤ expResponse r s} :=
    fun _ ha => Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (le_of_lt ha) (by positivity))
  have hm := mul_meas_ge_le_integral_of_nonneg
    (show 0 ≤ᵐ[(A : Measure SlopeSample)] expResponse r from
      ae_of_all _ fun _ => (Real.exp_pos _).le) (h.exp_integrable hr) k
  rw [Real.exp_neg, ← div_eq_mul_inv]
  refine (measureReal_mono hs).trans ((le_div_iff₀ (Real.exp_pos _)).mpr ?_)
  rw [mul_comm]
  exact hm.trans h.moment

namespace Window
variable {W : ProfileLaw} {σ : ProbabilityMeasure ℝ} {μ : Law}
  {d : Window W σ} {c : Copies W μ} {δ K r C : ℝ} {A : SlopeLaw}

theorem Paper.response_tail (hd : d.Paper δ K) (hδ : 0 < δ) (hr : 0 < r)
    (hw : ResponseWindow (slopeRadius δ) r C A)
    {x : ℝ} (hx : d.sampleLaw c δ x = A) :
    (c.law : Measure LocalizedSample).real
      {w | d.η/10 < |w.2 (d.physical x) - w.1.1 (d.physical x)|} ≤
        C^4 * Real.exp (-(4*r/5)*slopeRadius δ) := by
  let H := {s : SlopeSample | slopeRadius δ/5 < |s.2.2|}
  have hm : MeasurableSet H := measurableSet_lt measurable_const
    (continuous_abs.measurable.comp measurable_snd.snd)
  have hp : MeasurePreserving (d.slopeSample δ x) (c.law : Measure LocalizedSample)
      (A : Measure SlopeSample) := by
    rw [← hx]
    exact ⟨d.slopeSample_meas _ _,rfl⟩
  have he : (c.law : Measure LocalizedSample).real (d.slopeSample δ x ⁻¹' H) =
      (A : Measure SlopeSample).real H :=
    congrArg ENNReal.toReal (hp.measure_preimage hm.nullMeasurableSet)
  have hs : {w : LocalizedSample |
      d.η/10 < |w.2 (d.physical x) - w.1.1 (d.physical x)|} ⊆ d.slopeSample δ x ⁻¹' H := by
    intro w hw'
    have hρ := Real.rpow_pos_of_pos hδ (1/3:ℝ)
    change slopeRadius δ/5 < |(w.2 (d.physical x) - w.1.1 (d.physical x)) / δ ^ (1/3:ℝ)|
    rw [abs_div,abs_of_pos hρ,lt_div_iff₀ hρ]
    change d.η/10 < |w.2 (d.physical x) - w.1.1 (d.physical x)| at hw'
    rw [hd.eta] at hw'
    unfold slopeRadius
    linarith only [hw']
  refine (measureReal_mono hs).trans (he.le.trans ?_)
  rw [show -(4*r/5)*slopeRadius δ = -(4*r*(slopeRadius δ/5)) by ring]
  exact hw.tail hr.le _

private theorem true_change {T : Trial W μ δ} {x e f : ℝ}
    (he : (c.law : Measure LocalizedSample).real
      {w | w.2 (d.physical x) ≠ T.Y w.1 (d.physical x)} ≤ e)
    (hf : (c.law : Measure LocalizedSample).real
      {w | d.η/10 < |w.2 (d.physical x) - w.1.1 (d.physical x)|} ≤ f) :
    (inputLaw W μ).real {p | d.η/10 < |T.Y p (d.physical x) - p.1 (d.physical x)|} ≤
      e + f := by
  let a := d.physical x
  let G : Set LocalSample := {p | d.η/10 < |T.Y p a - p.1 a|}
  have hm : MeasurableSet G := measurableSet_lt measurable_const
    (continuous_abs.measurable.comp (((ContinuousMap.measurable_eval a).comp T.meas).sub
      ((ContinuousMap.measurable_eval a).comp measurable_fst)))
  have heq : (c.law : Measure LocalizedSample).real (Prod.fst ⁻¹' G) = (inputLaw W μ).real G :=
    congrArg ENNReal.toReal (c.base.measure_preimage hm.nullMeasurableSet)
  have hs : Prod.fst ⁻¹' G ⊆ {w : LocalizedSample | w.2 a ≠ T.Y w.1 a} ∪
      {w | d.η/10 < |w.2 a - w.1.1 a|} := by
    intro w hw
    by_cases hh : w.2 a = T.Y w.1 a
    · right
      change d.η/10 < |w.2 a - w.1.1 a|
      rw [hh]
      exact hw
    · exact Or.inl hh
  exact heq.symm.le.trans ((measureReal_mono hs).trans
    ((measureReal_union_le _ _).trans (add_le_add he hf)))

/-- At the paper radius both the disagreement probability and the
one-site change tail have room for the polynomial union bound. -/
theorem eventually_localErrors {t r C : ℝ} (ht : 0 < t) (hr : 0 < r) :
    ∀ᶠ m : ℕ in atTop, ∀ {W : ProfileLaw} {σ : ProbabilityMeasure ℝ} {μ : Law}
      {d : Window W σ} {K : ℝ} {T : Trial W μ (t/(m:ℝ)^36)} {c : Copies W μ}
      {F : Finset ℝ} {A : SlopeLaw},
      let δ := t / (m:ℝ)^36
      d.Paper δ K → ResponseWindow (slopeRadius δ) r C A →
      (∀ x ∈ F, d.sampleLaw c δ x = A) →
      (∀ x ∈ F, (c.law : Measure LocalizedSample).real
        {w | w.2 (d.physical x) ≠ T.Y w.1 (d.physical x)} ≤ slopeError (slopeRadius δ) r C) →
      d.LocalErrors T c F m := by
  filter_upwards [eventually_gt_atTop 0,
    radius_power ht (show 0 < 4*(3*r^2) by positivity) (2*C^2) 1100,
    radius_power ht (show 0 < 4*r/5 by positivity) (2*C^4) 1100]
    with m hm he hf W σ μ d K T c F A δ hd hw hs hag
  have hδ : 0 < δ := by unfold δ; positivity
  let ε := ((m:ℝ)^1100)⁻¹
  have he' : slopeError (slopeRadius δ) r C ≤ ε/2 := by
    unfold slopeError δ ε
    rw [neg_mul (4:ℝ) (3*r^2)]
    linarith only [he]
  have hf' : C^4 * Real.exp (-(4*r/5)*slopeRadius δ) ≤ ε/2 := by
    unfold δ ε
    linarith only [hf]
  refine ⟨fun x hx => (hag x hx).trans (he'.trans (half_le_self (by unfold ε; positivity))), ?_⟩
  intro x hx
  exact (true_change ((hag x hx).trans he') ((hd.response_tail hδ hr hw (hs x hx)).trans hf')).trans_eq
    (add_halves ε)

end Window
end KSZ


import KSZ.FrequencySplit
import KSZ.Convolution

/-!
# From weighted connector densities to joint tests

Truncation costs the two endpoint tail probabilities. For each fixed
pair of endpoints the joint test is a measurable test of the middle
vector, so the remaining cost is bounded by area times the uniform
density error. No regularity of the joint test in the endpoints is used.
-/

open MeasureTheory Set
noncomputable section
namespace KSZ.Endpoints
open Window

variable {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {f : Ω → OutputVector} {M N : Residual} {v R e : ℝ} {g : OutputVector → ℝ}

private def truncate (R : ℝ) (g : OutputVector → ℝ) : OutputVector → ℝ :=
  (ends ⁻¹' square R).indicator g

private theorem truncate_unit (R : ℝ) (hg : UnitTest g) : UnitTest (truncate R g) := by
  refine ⟨hg.meas.indicator ((square_measurable R).preimage ends_meas),?_⟩
  intro y
  unfold truncate
  by_cases hy : y ∈ ends ⁻¹' square R
  · rw [indicator_of_mem hy]
    exact hg.range _
  · rw [indicator_of_notMem hy]
    exact ⟨le_rfl,zero_le_one⟩

private theorem truncate_error (P : Measure Ω) [IsProbabilityMeasure P] (R : ℝ)
    (hf : Measurable f) (hg : UnitTest g) :
    |(∫ w, g (f w) ∂P) - (∫ w, truncate R g (f w) ∂P)| ≤
      P.real {w | ends (f w) ∉ square R} := by
  let E := {w | ends (f w) ∉ square R}
  have hE : MeasurableSet E := (square_measurable R).compl.preimage (ends_meas.comp hf)
  have hi (k : OutputVector → ℝ) (hk : UnitTest k) : Integrable (fun w => k (f w)) P :=
    UnitTest.int ⟨hk.meas.comp hf,fun w => hk.range (f w)⟩ P
  have h₁ := hi g hg
  have h₂ := hi _ (truncate_unit R hg)
  rw [← integral_sub h₁ h₂,← integral_indicator_one hE]
  refine abs_integral_le_integral_abs.trans ?_
  refine integral_mono ((h₁.sub h₂).abs) ((UnitTest.indicator hE).int P) ?_
  intro w
  simp only [truncate]
  by_cases hw : ends (f w) ∈ square R
  · have h₃ : f w ∈ ends ⁻¹' square R := hw
    have h₄ : w ∉ E := fun hn => hn hw
    rw [indicator_of_mem h₃,indicator_of_notMem h₄,sub_self,abs_zero]
  · have h₃ : f w ∉ ends ⁻¹' square R := hw
    have h₄ : w ∈ E := hw
    rw [indicator_of_notMem h₃,indicator_of_mem h₄,sub_zero,abs_of_nonneg (hg.range _).1]
    exact (hg.range _).2

private theorem smooth_outside (M : Residual) (v : ℝ) (g : OutputVector → ℝ)
    {p : Plane} (hp : p ∉ square R) : smooth M v (truncate R g) p = 0 := by
  have hz (z : Middle) : truncate R g (join p z) = 0 :=
    indicator_of_notMem (show join p z ∉ ends ⁻¹' square R from hp) _
  simp [smooth,weighted,sectionTest,hz]

/-- Comparison on a square of arbitrary positive radius. Only tests of
the middle vector with the endpoints held fixed enter the hypothesis. -/
theorem smooth_box_bound (hr : 0 < R) (hf : Measurable f)
    (h : Smooth P f v M) (h' : Smooth Q f v N)
    (hw : ∀ ψ : Middle → ℝ, UnitTest ψ → ∀ p ∈ square R,
      |weighted M v ψ p - weighted N v ψ p| ≤ e)
    (hg : UnitTest g) :
    |(∫ w, g (f w) ∂P) - (∫ w, g (f w) ∂Q)| ≤
      P.real {w | ends (f w) ∉ square R} + (2*R)^2 * e +
      Q.real {w | ends (f w) ∉ square R} := by
  have hk := truncate_unit R hg
  have ha := truncate_error P R hf hg
  have hb := truncate_error Q R hf hg
  rw [abs_sub_comm] at hb
  refine (abs_sub_le _ (∫ w, truncate R g (f w) ∂Q) _).trans (add_le_add ?_ hb)
  refine (abs_sub_le _ (∫ w, truncate R g (f w) ∂P) _).trans (add_le_add ha ?_)
  have hM := smooth_integrable M v hk
  have hN := smooth_integrable N v hk
  rw [h.integral hk,h'.integral hk,← integral_sub hM hN]
  refine abs_integral_le_integral_abs.trans ?_
  have hI : Integrable ((square R).indicator (fun _ => e)) :=
    (integrable_indicator_iff (square_measurable R)).mpr
      (integrableOn_const (by unfold square; exact measure_Icc_lt_top.ne))
  calc
    _ ≤ ∫ p, (square R).indicator (fun _ => e) p := by
      apply integral_mono (hM.sub hN).abs hI
      intro p
      simp only [Pi.sub_apply]
      by_cases hp : p ∈ square R
      · rw [indicator_of_mem hp]
        exact hw _ (section_unit hk p) p hp
      · rw [indicator_of_notMem hp,smooth_outside M _ _ hp,smooth_outside N _ _ hp,
          sub_self,abs_zero]
    _ = _ := by rw [integral_indicator_const _ (square_measurable R),smul_eq_mul,volume_square hr]

private theorem endpoint_budget {m : ℝ} (hm : 4 ≤ m) :
    (m^200)⁻¹ + (2*1)^2 * (m^190)⁻¹ + (m^200)⁻¹ ≤ (m^140)⁻¹ := by
  have h1 : 1 ≤ m := by linarith
  have hp : 0 < m := by linarith
  have h50 : 6 ≤ m^50 := by
    have h₂ : 6 ≤ m^2 := by nlinarith
    exact h₂.trans (pow_le_pow_right₀ h1 (by decide))
  have hi := one_div_le_one_div_of_le (by positivity : 0 < m^190)
    (pow_le_pow_right₀ h1 (by decide : 190 ≤ 200))
  rw [one_div,one_div] at hi
  calc
    _ ≤ 6 * (m^190)⁻¹ := by linarith
    _ ≤ m^50 * (m^190)⁻¹ := mul_le_mul_of_nonneg_right h50 (by positivity)
    _ = _ := by field_simp

theorem smooth_compare {m : ℕ} (hm : 4 ≤ m) (hf : Measurable f)
    (h : Smooth P f v M) (h' : Smooth Q f v N)
    (ht : P.real {w | ends (f w) ∉ square 1} ≤ ((m:ℝ)^200)⁻¹)
    (ht' : Q.real {w | ends (f w) ∉ square 1} ≤ ((m:ℝ)^200)⁻¹)
    (hw : ∀ ψ : Middle → ℝ, UnitTest ψ → ∀ p : Plane,
      |weighted M v ψ p - weighted N v ψ p| ≤ ((m:ℝ)^190)⁻¹)
    {g : OutputVector → ℝ} (hg : UnitTest g) :
    |(∫ w, g (f w) ∂P) - (∫ w, g (f w) ∂Q)| ≤ ((m:ℝ)^140)⁻¹ := by
  have hb := smooth_box_bound (show (0:ℝ) < 1 by norm_num) hf h h'
    (fun ψ hψ p _ => hw ψ hψ p) hg
  exact hb.trans ((add_le_add (add_le_add ht le_rfl) ht').trans
    (endpoint_budget (by exact_mod_cast hm)))

end KSZ.Endpoints


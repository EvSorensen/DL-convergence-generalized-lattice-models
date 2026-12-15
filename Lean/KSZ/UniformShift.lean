import KSZ.Window

/-!
# A compactly supported vertical shift

Normalized Lebesgue measure on the symmetric interval gives a shift with
interval constant 1/(2ε), independently of all other comparison data.
-/

open MeasureTheory Set
noncomputable section
namespace KSZ

theorem shift_exists {ε : ℝ} (he : 0 < ε) :
    ∃ σ : ProbabilityMeasure ℝ, (∀ᵐ s ∂(σ : Measure ℝ), |s| ≤ ε) ∧
      ∃ c : ℝ, 0 ≤ c ∧ Cell.IntervalBound (σ : Measure ℝ) c := by
  let I := Icc (-ε) ε
  let len := (volume : Measure ℝ) I
  have hlen : len = ENNReal.ofReal (2*ε) := by
    unfold len I
    rw [Real.volume_Icc, sub_neg_eq_add, two_mul]
  have hn : len ≠ 0 := by rw [hlen]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have ht : len ≠ ⊤ := by rw [hlen]; exact ENNReal.ofReal_ne_top
  let P : Measure ℝ := len⁻¹ • volume.restrict I
  have hp : IsProbabilityMeasure P := by
    constructor
    rw [show P = len⁻¹ • volume.restrict I from rfl, smul_apply,
      Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hn ht
  refine ⟨⟨P, hp⟩, ?_, (2*ε)⁻¹, by positivity, ?_⟩
  · change ∀ᵐ s ∂P, |s| ≤ ε
    rw [ae_iff]
    have hempty : {s : ℝ | ¬ |s| ≤ ε} ∩ I = ∅ := by
      exact eq_empty_of_forall_notMem fun _ h => h.1 (abs_le.mpr h.2)
    have hm : MeasurableSet {s : ℝ | ¬ |s| ≤ ε} :=
      (measurableSet_le continuous_abs.measurable measurable_const).compl
    unfold P
    rw [smul_apply, Measure.restrict_apply hm, hempty, measure_empty, smul_zero]
  · intro a b hab
    change P.real (Icc a b) ≤ _
    rw [measureReal_def, show P = len⁻¹ • volume.restrict I from rfl, smul_apply,
      smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, hlen,
      ENNReal.toReal_ofReal (by positivity), Measure.restrict_apply measurableSet_Icc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h := measureReal_mono (μ := (volume : Measure ℝ))
      (inter_subset_left (s := Icc a b) (t := I)) measure_Icc_lt_top.ne
    rw [Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr hab)] at h
    exact h

end KSZ

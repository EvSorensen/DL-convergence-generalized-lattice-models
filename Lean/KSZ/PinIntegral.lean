import KSZ.Window

/-!
# Integrating finite tests at the exterior pin

For fixed barriers and a fixed vertical shift we can choose a mesh
depending on the upper barrier. The external height is a Lebesgue
integration variable. No conditioning on a Brownian height occurs.
-/
open Set MeasureTheory Filter
noncomputable section
namespace KSZ.Window
variable {W : ProfileLaw} {σ : ProbabilityMeasure ℝ} {μ ν : Law} {δ : ℝ}
variable (d : Window W σ)

def band := Icc (-d.radius) d.radius
def pinMeasure := (volume : Measure ℝ).restrict d.band

instance : IsFiniteMeasure d.pinMeasure :=
  isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne

theorem size : d.pinMeasure.real univ = 2*d.radius := by
  unfold pinMeasure band
  rw [measureReal_restrict_apply MeasurableSet.univ, univ_inter, Real.volume_real_Icc]
  exact (max_eq_left (by linarith [d.rpos] : 0 ≤ d.radius - -d.radius)).trans (by ring)

abbrev inputLaw (W : ProfileLaw) (μ : Law) : Measure LocalSample :=
  (inputs W μ : Measure LocalSample)

def accepted (t : Trial W μ δ) (S : Set ℝ) (L U : Profile) (s : ℝ) :
    Set (LocalSample × ℝ) :=
  {p | p.2 ∈ Passes.external S L U p.1.1 (t.Y p.1) s d.pin}

theorem accepted_measurable (t : Trial W μ δ) (S : Set ℝ) (L U : Profile) (s : ℝ) :
    MeasurableSet (d.accepted t S L U s) :=
  Passes.measurable S measurable_const measurable_const measurable_fst.fst
    (t.meas.comp measurable_fst) measurable_const
    (measurable_snd.sub ((ContinuousMap.measurable_eval _).comp measurable_fst.fst))

def clipped (t : Trial W μ δ) (S : Set ℝ) (L U : Profile) (s : ℝ) (ω : LocalSample) :=
  d.pinMeasure.real (Passes.external S L U ω.1 (t.Y ω) s d.pin)

def prob (t : Trial W μ δ) (S : Set ℝ) (L U : Profile) (s z : ℝ) :=
  (inputLaw W μ).real {ω | z ∈ Passes.external S L U ω.1 (t.Y ω) s d.pin}

theorem clipped_integrable (t : Trial W μ δ) (S : Set ℝ) (L U : Profile) (s : ℝ) :
    Integrable (d.clipped t S L U s) (inputLaw W μ) := by
  have hm : Measurable (d.clipped t S L U s) :=
    (measurable_measure_prodMk_left (ν := d.pinMeasure)
      (d.accepted_measurable t S L U s)).ennreal_toReal
  refine (integrable_const (d.pinMeasure.real univ)).mono' hm.aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ d.clipped t S L U s ω from measureReal_nonneg)]
  exact measureReal_mono (subset_univ _)

theorem prob_integrable (t : Trial W μ δ) (S : Set ℝ) (L U : Profile) (s : ℝ) :
    Integrable (d.prob t S L U s) d.pinMeasure := by
  have hm : Measurable (d.prob t S L U s) :=
    (measurable_measure_prodMk_right (μ := inputLaw W μ)
      (d.accepted_measurable t S L U s)).ennreal_toReal
  refine (integrable_const 1).mono' hm.aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ d.prob t S L U s z from measureReal_nonneg)]
  exact measureReal_le_one

theorem pin_integral (t : Trial W μ δ) (S : Set ℝ) (L U : Profile) (s : ℝ) :
    (∫ ω, d.clipped t S L U s ω ∂inputLaw W μ) = ∫ z, d.prob t S L U s z ∂d.pinMeasure := by
  have h := d.accepted_measurable t S L U s
  let P := inputLaw W μ
  calc
    _ = (P.prod d.pinMeasure).real (d.accepted t S L U s) := by
      rw [measureReal_def,Measure.prod_apply h]
      exact integral_toReal (measurable_measure_prodMk_left h).aemeasurable
        (ae_of_all _ fun _ => measure_lt_top _ _)
    _ = _ := by
      rw [measureReal_def,Measure.prod_apply_symm h]
      exact (integral_toReal (measurable_measure_prodMk_right h).aemeasurable
        (ae_of_all _ fun _ => measure_lt_top _ _)).symm

theorem pin_comparison (t : Trial W μ δ) (u : Trial W ν δ)
    (S : Set ℝ) (L U : Profile) (s : ℝ) {e : ℝ}
    (h : ∀ z, |d.prob t S L U s z - d.prob u S L U s z| ≤ e) :
    |(∫ ω, d.clipped t S L U s ω ∂inputLaw W μ) -
     (∫ ω, d.clipped u S L U s ω ∂inputLaw W ν)| ≤ 2*d.radius*e := by
  rw [d.pin_integral,d.pin_integral,← integral_sub (d.prob_integrable _ _ _ _ _)
    (d.prob_integrable _ _ _ _ _)]
  refine abs_integral_le_integral_abs.trans ?_
  have h₁ := integral_mono ((d.prob_integrable t S L U s).sub
    (d.prob_integrable u S L U s)).abs (integrable_const e) h
  simpa only [integral_const,smul_eq_mul,d.size,Pi.sub_apply] using h₁

theorem clipped_bound (t : Trial W μ δ) (S : Set ℝ) (L U : Profile) (s : ℝ)
    (ω : LocalSample) :
    0 ≤ d.clipped t S L U s ω ∧ d.clipped t S L U s ω ≤ 2*d.radius :=
  ⟨measureReal_nonneg,(measureReal_mono (subset_univ _)).trans_eq d.size⟩

theorem clipped_eq (t : Trial W μ δ) (S : Set ℝ) (L U : Profile) (s : ℝ)
    (ω : LocalSample) (h0 : 0 ∈ S)
    (h : ∀ c ∈ passes {0} L U ω.1 (t.Y ω) s, |c + ω.1 d.pin| ≤ d.radius) :
    d.clipped t S L U s ω = pinLength S L U ω.1 (t.Y ω) s := by
  have hm : MeasurableSet (Passes.external S L U ω.1 (t.Y ω) s d.pin) :=
    (Passes.closed _ _ _ _ _ _).measurableSet.preimage (measurable_id.sub measurable_const)
  have hs : Passes.external S L U ω.1 (t.Y ω) s d.pin ⊆ d.band := by
    intro c hc
    have hh := h (c-ω.1 d.pin) (Passes.mono (singleton_subset_iff.mpr h0) hc)
    rw [sub_add_cancel] at hh
    exact abs_le.mp hh
  unfold clipped pinMeasure
  rw [measureReal_restrict_apply hm,inter_eq_self_of_subset_left hs]
  exact Passes.external_length d.pin

end KSZ.Window

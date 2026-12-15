import KSZ.CellData

/-!
# Pin intervals for a spatial test

The absolute height is integrated with Lebesgue measure. The full
line, a compact comparison window and finite sets use the same event.
A mesh only needs to approximate the upper barrier from below.
-/
open MeasureTheory Set
noncomputable section
namespace KSZ

def passes (S : Set ℝ) (L U B Y : Profile) (s : ℝ) : Set ℝ :=
  {c | ∀ x ∈ S, L x + s ≤ B x + c ∧ Y x + c ≤ U x}

def pinLength (S : Set ℝ) (L U B Y : Profile) (s : ℝ) : ℝ :=
  volume.real (passes S L U B Y s)

namespace Passes
variable {S J : Set ℝ} {L U B Y : Profile} {s : ℝ}

theorem closed (S : Set ℝ) (L U B Y : Profile) (s : ℝ) :
    IsClosed (passes S L U B Y s) := by
  simp only [passes,ofPred_forall,ofPred_and]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    IsClosed.inter (isClosed_le continuous_const (continuous_const.add continuous_id))
      (isClosed_le (continuous_const.add continuous_id) continuous_const)

theorem mono (h : S ⊆ J) : passes J L U B Y s ⊆ passes S L U B Y s :=
  fun _ hc x hx => hc x (h hx)

theorem subset (h : 0 ∈ S) : passes S L U B Y s ⊆
    Icc (L 0 + s - B 0) (U 0 - Y 0) := by
  intro c hc
  exact ⟨by linarith [(hc 0 h).1],by linarith [(hc 0 h).2]⟩

theorem compact (h : 0 ∈ S) : IsCompact (passes S L U B Y s) :=
  isCompact_Icc.of_isClosed_subset (closed _ _ _ _ _ _) (subset h)

theorem finite (h : 0 ∈ S) : volume (passes S L U B Y s) ≠ ⊤ :=
  (compact h).measure_lt_top.ne

theorem nonneg : 0 ≤ pinLength S L U B Y s := measureReal_nonneg

theorem bound (h : 0 ∈ S) : pinLength S L U B Y s ≤
    |L 0| + |U 0| + |B 0| + |Y 0| + |s| := by
  refine (measureReal_mono (subset h) measure_Icc_lt_top.ne).trans ?_
  rw [Real.volume_real_Icc]
  apply max_le
  · linarith [le_abs_self (U 0),neg_le_abs (Y 0),neg_le_abs (L 0),
      neg_le_abs s,le_abs_self (B 0)]
  · positivity

/-- An upper minimizer and the two oscillation estimates suffice.
The upper barrier may have any modulus of continuity. -/
theorem discretize {ε : ℝ} (hε : 0 ≤ ε) (h0 : 0 ∈ S) (hsub : S ⊆ J)
    (h : ∀ z ∈ J, ∃ y ∈ S, U y ≤ U z ∧ L z - L y ≤ ε ∧ B y - B z ≤ ε ∧ Y z - Y y ≤ ε) :
    |pinLength J L U B Y s - pinLength S L U B Y s| ≤ 4*ε := by
  have hmono : pinLength J L U B Y s ≤ pinLength S L U B Y s :=
    measureReal_mono (mono hsub) (finite h0)
  rw [abs_of_nonpos (sub_nonpos.mpr hmono)]
  by_cases hn : (passes S L U B Y s).Nonempty
  · obtain ⟨a,ha,hmin⟩ := (compact h0).exists_isMinOn hn continuous_id.continuousOn
    obtain ⟨b,hb,hmax⟩ := (compact h0).exists_isMaxOn hn continuous_id.continuousOn
    have hi : passes S L U B Y s ⊆ Icc a b := fun _ hc => ⟨hmin hc,hmax hc⟩
    have hj : Icc (a+2*ε) (b-2*ε) ⊆ passes J L U B Y s := by
      intro c hc z hz
      obtain ⟨y,hy,hu,hl,hB,hY⟩ := h z hz
      exact ⟨by linarith [(ha y hy).1,hc.1],by linarith [(hb y hy).2,hc.2]⟩
    have h₁ : pinLength S L U B Y s ≤ max (b-a) 0 :=
      (measureReal_mono hi measure_Icc_lt_top.ne).trans_eq Real.volume_real_Icc
    have h₂ : max (b-2*ε-(a+2*ε)) 0 ≤ pinLength J L U B Y s :=
      Real.volume_real_Icc.symm.trans_le (measureReal_mono hj (finite (hsub h0)))
    have hab : a ≤ b := hmin hb
    rw [max_eq_left (sub_nonneg.mpr hab)] at h₁
    linarith [le_max_left (b-2*ε-(a+2*ε)) (0:ℝ)]
  · have he : pinLength S L U B Y s = 0 := by
      simp [pinLength,not_nonempty_iff_eq_empty.mp hn]
    linarith [show 0 ≤ pinLength J L U B Y s from nonneg]

/-- Translate every sample's interval by its own height at the exterior pin. -/
def external (S : Set ℝ) (L U B Y : Profile) (s x : ℝ) : Set ℝ :=
  (fun t => t - B x) ⁻¹' passes S L U B Y s

theorem external_length (x : ℝ) :
    volume.real (external S L U B Y s x) = pinLength S L U B Y s := by
  unfold Measure.real pinLength external
  exact congrArg ENNReal.toReal ((measurePreserving_sub_right volume (B x)).measure_preimage
    (closed _ _ _ _ _ _).measurableSet.nullMeasurableSet)

/-- Joint measurability uses closed test sets, even when S is uncountable. -/
theorem measurable {Ω : Type*} [MeasurableSpace Ω] (S : Set ℝ)
    {L U B Y : Ω → Profile} {s c : Ω → ℝ}
    (hl : Measurable L) (hu : Measurable U) (hb : Measurable B)
    (hy : Measurable Y) (hs : Measurable s) (hc : Measurable c) :
    MeasurableSet {ω | c ω ∈ passes S (L ω) (U ω) (B ω) (Y ω) (s ω)} := by
  let E : Set (Profile × Profile × Profile × Profile × ℝ × ℝ) :=
    {p | p.2.2.2.2.2 ∈ passes S p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1}
  have he : IsClosed E := by
    simp only [E,passes,mem_ofPred_eq]
    simp only [ofPred_forall,ofPred_and]
    apply isClosed_iInter
    intro x
    apply isClosed_iInter
    intro _
    exact (isClosed_le (((continuous_eval_const x).comp continuous_fst).add
        continuous_snd.snd.snd.snd.fst)
      (((continuous_eval_const x).comp continuous_snd.snd.fst).add
        continuous_snd.snd.snd.snd.snd)).inter
      (isClosed_le (((continuous_eval_const x).comp continuous_snd.snd.snd.fst).add
        continuous_snd.snd.snd.snd.snd)
        ((continuous_eval_const x).comp continuous_snd.fst))
  exact he.measurableSet.preimage (hl.prodMk (hu.prodMk (hb.prodMk (hy.prodMk (hs.prodMk hc)))))

theorem measurable_length {Ω : Type*} [MeasurableSpace Ω] (S : Set ℝ)
    {L U B Y : Ω → Profile} {s : Ω → ℝ}
    (hl : Measurable L) (hu : Measurable U) (hb : Measurable B)
    (hy : Measurable Y) (hs : Measurable s) :
    Measurable (fun ω => pinLength S (L ω) (U ω) (B ω) (Y ω) (s ω)) :=
  (measurable_measure_prodMk_left (ν := (volume : Measure ℝ))
    (measurable S (hl.comp measurable_fst) (hu.comp measurable_fst)
      (hb.comp measurable_fst) (hy.comp measurable_fst) (hs.comp measurable_fst)
      measurable_snd)).ennreal_toReal

end Passes
end KSZ

import KSZ.Counting
import KSZ.Reflection

/-!
# Local comparisons and the lower-contact probability

Both localization steps compare increments on a unit window. A density
on the underlying comparison space handles the change of input law,
so the density need not be recoverable from the two restricted profiles.
Hölder's inequality is applied only between the two localization steps.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace KSZ

def lowEvent (x η : ℝ) : Set PairSample :=
  {p | ∀ z ∈ Icc (x-1) (x+1), p.1 z - p.1 x - (p.2 z - p.2 x) ≤ 13*η}

theorem lowEvent_measurable (x η : ℝ) : MeasurableSet (lowEvent x η) := by
  have hc (t : ℝ) : Continuous (fun p : Profile => p t) := continuous_eval_const t
  have hclosed : IsClosed (lowEvent x η) := by
    simp only [lowEvent, ofPred_forall]
    exact isClosed_iInter fun z => isClosed_iInter fun _ =>
      isClosed_le ((((hc z).sub (hc x)).comp continuous_fst).sub
        (((hc z).sub (hc x)).comp continuous_snd)) continuous_const
  exact hclosed.measurableSet

/-- The profiles may have unrelated additive constants. -/
def AgreeOnWindow (x : ℝ) (p q : PairSample) : Prop :=
  ∀ z ∈ Icc (x-1) (x+1),
    p.1 z - p.1 x = q.1 z - q.1 x ∧ p.2 z - p.2 x = q.2 z - q.2 x

def WindowEvent (x : ℝ) (A : Set PairSample) : Prop :=
  ∀ p q, AgreeOnWindow x p q → (p ∈ A ↔ q ∈ A)

theorem lowEvent_window (x η : ℝ) : WindowEvent x (lowEvent x η) := by
  intro p q h
  constructor
  · intro hp z hz
    rw [← (h z hz).1, ← (h z hz).2]
    exact hp z hz
  · intro hq z hz
    rw [(h z hz).1, (h z hz).2]
    exact hq z hz

/-- Four observations on a common probability space. The first and last
have the original and Brownian product laws. The middle observations
use restricted starts with and without drift, respectively. -/
structure TransferComparison {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (W L : ProfileLaw) (x H e : ℝ) where
  actual : Ω → PairSample
  restricted : Ω → PairSample
  driftFree : Ω → PairSample
  brownian : Ω → PairSample
  actual_meas : Measurable actual
  restricted_meas : Measurable restricted
  driftFree_meas : Measurable driftFree
  brownian_meas : Measurable brownian
  actual_law : P.map actual = (L : Measure Profile).prod (W : Measure Profile)
  brownian_law : P.map brownian = (W : Measure Profile).prod (W : Measure Profile)
  localize : P.real {ω | ¬ AgreeOnWindow x (actual ω) (restricted ω)} ≤ e
  restore : P.real {ω | ¬ AgreeOnWindow x (driftFree ω) (brownian ω)} ≤ e
  weight : Ω → ℝ
  nonneg : 0 ≤ᵐ[P] weight
  lp : MemLp weight (ENNReal.ofReal 6) P
  norm : (∫ ω, weight ω ^ (6:ℝ) ∂P) ^ (1/6:ℝ) ≤ H
  change : ∀ A : Set PairSample, MeasurableSet A → WindowEvent x A →
    P.real (restricted ⁻¹' A) ≤ ∫ ω in driftFree ⁻¹' A, weight ω ∂P

structure Transfer (W L : ProfileLaw) (x H e : ℝ) : Prop where
  comparison : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω),
    IsProbabilityMeasure P ∧ Nonempty (TransferComparison P W L x H e)

namespace Transfer

variable {W L : ProfileLaw} {x H e : ℝ}

private theorem localize {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f g : Ω → PairSample} {A : Set PairSample}
    (h : P.real {ω | ¬ AgreeOnWindow x (f ω) (g ω)} ≤ e) (ha : WindowEvent x A) :
    P.real (f ⁻¹' A) ≤ e + P.real (g ⁻¹' A) := by
  have hu : f ⁻¹' A ⊆ {ω | ¬ AgreeOnWindow x (f ω) (g ω)} ∪ (g ⁻¹' A) := by
    intro ω hω
    by_cases hw : AgreeOnWindow x (f ω) (g ω)
    · exact Or.inr ((ha _ _ hw).mp hω)
    · exact Or.inl hw
  exact (measureReal_mono hu).trans
    ((measureReal_union_le _ _).trans (add_le_add h le_rfl))

private theorem holder {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (d : TransferComparison P W L x H e)
    {A : Set PairSample} (hm : MeasurableSet A) (ha : WindowEvent x A) :
    P.real (d.restricted ⁻¹' A) ≤ H * (P.real (d.driftFree ⁻¹' A)) ^ (5/6:ℝ) := by
  let B := d.driftFree ⁻¹' A
  let g := B.indicator (fun _ => (1:ℝ))
  have hB : MeasurableSet B := d.driftFree_meas hm
  have hc : Real.HolderConjugate 6 (6/5) := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hg : 0 ≤ᵐ[P] g := ae_of_all _ fun ω => indicator_nonneg (fun _ _ => zero_le_one) ω
  have hl := integral_mul_le_Lp_mul_Lq_of_nonneg hc d.nonneg hg d.lp
    ((memLp_const 1).indicator hB.nullMeasurableSet)
  have hprod : (fun ω => d.weight ω * g ω) = B.indicator d.weight := by
    funext ω
    by_cases hω : ω ∈ B <;> simp [g, hω]
  have hpow : (fun ω => (g ω) ^ (6/5:ℝ)) = g := by
    funext ω
    by_cases hω : ω ∈ B <;> simp [g, hω, Real.zero_rpow]
  have he : (∫ ω, g ω ∂P) = P.real B := integral_indicator_one hB
  rw [hprod, integral_indicator hB, hpow, he, show (1/(6/5):ℝ) = 5/6 by norm_num] at hl
  exact (d.change A hm ha).trans (hl.trans
    (mul_le_mul_of_nonneg_right d.norm (Real.rpow_nonneg measureReal_nonneg _)))

theorem nonneg (h : Transfer W L x H e) : 0 ≤ H ∧ 0 ≤ e := by
  obtain ⟨Ω, mΩ, P, hp, ⟨d⟩⟩ := h.comparison
  have hpow : 0 ≤ᵐ[P] fun ω => d.weight ω ^ (6:ℝ) := by
    filter_upwards [d.nonneg] with ω hω
    exact Real.rpow_nonneg hω _
  exact ⟨(Real.rpow_nonneg (integral_nonneg_of_ae hpow) _).trans d.norm,
    measureReal_nonneg.trans d.localize⟩

/-- The first error is paid under the actual law, while the second error
is paid under the drift-free law, inside the Hölder power. -/
theorem event (h : Transfer W L x H e) {A : Set PairSample}
    (hm : MeasurableSet A) (ha : WindowEvent x A) :
    ((L : Measure Profile).prod (W : Measure Profile)).real A ≤ e +
      H * (((W : Measure Profile).prod (W : Measure Profile)).real A + e) ^ (5/6:ℝ) := by
  obtain ⟨Ω, mΩ, P, hp, ⟨d⟩⟩ := h.comparison
  have h₁ := localize d.localize ha
  have h₂ := localize d.restore ha
  have h₃ := holder d hm ha
  have he (g : Ω → PairSample) (hg : Measurable g) :
      (P.map g).real A = P.real (g ⁻¹' A) := by
    rw [measureReal_def, Measure.map_apply hg hm, measureReal_def]
  rw [← d.actual_law, ← d.brownian_law, he _ d.actual_meas, he _ d.brownian_meas]
  refine h₁.trans (add_le_add le_rfl (h₃.trans (mul_le_mul_of_nonneg_left ?_ h.nonneg.1)))
  rw [add_comm] at h₂
  exact Real.rpow_le_rpow measureReal_nonneg h₂ (by norm_num)

theorem low (h : Transfer W L x H e) (hw : TwoSided W) {η : ℝ} (hη : 0 ≤ η) :
    ((L : Measure Profile).prod (W : Measure Profile)).real (lowEvent x η) ≤
      e + H * (reflectionConstant * η^2 + e) ^ (5/6:ℝ) := by
  refine (h.event (lowEvent_measurable x η) (lowEvent_window x η)).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (add_nonneg measureReal_nonneg h.nonneg.2)
      (add_le_add (hw.reflection_difference x hη) le_rfl) (by norm_num)) h.nonneg.1)

end Transfer
end KSZ

import KSZ.BarrierBalance
import KSZ.WindowError
import KSZ.WindowStep

/-!
# Averaging a pin-length test over the independent shift

The change of sign in the upper barrier uses the prescribed law of
minus V. The contact estimate includes every failure of separation,
including failure of the modulus condition on the lower barrier.
-/
open MeasureTheory Set
noncomputable section
namespace KSZ.Window

variable {W L V : ProfileLaw} {σ : ProbabilityMeasure ℝ} {μ : Law} {δ a m : ℝ}
variable (d : Window W σ) (t : Trial W μ δ)

/-- Fubini after moving the sign into the upper barrier law. -/
theorem value_eq (h : d.ErrorControl t a) (hl : d.L = L)
    (hu : MeasurePreserving (fun b : Profile => -b) (V : Measure Profile) (d.U : Measure Profile)) :
    d.value t = ∫ s, t.test L V s ∂(σ : Measure ℝ) := by
  let P := (L : Measure Profile).prod (V : Measure Profile)
  let B := inputLaw W μ
  let S := (σ : Measure ℝ)
  let f := fun p : ((Profile × Profile) × LocalSample) × ℝ =>
    ((p.1.1.1,-p.1.1.2),p.1.2,p.2)
  have hb : MeasurePreserving (fun p : Profile × Profile => (p.1,-p.2)) P d.barriers := by
    unfold barriers
    rw [hl]
    exact (MeasurePreserving.id (L : Measure Profile)).prod hu
  have hp : MeasurePreserving f ((P.prod B).prod S) (d.law μ) :=
    (hb.prod (MeasurePreserving.id (B.prod S))).comp (measurePreserving_prodAssoc P B S)
  have hf : Measurable (full t) :=
    Passes.measurable_length univ measurable_fst.fst measurable_fst.snd
      measurable_snd.fst.fst (t.meas.comp measurable_snd.fst) measurable_snd.snd
  have hi := (hp.integrable_comp hf.aestronglyMeasurable).mpr h.full_integrable
  exact (Bridge.transport hp hf).symm.trans (integral_prod_symm _ hi)

/-- The non-separated samples form an open set in the product topology. -/
theorem near_open :
    IsOpen {p : WindowSample | ¬ d.separated p.1.1 p.1.2 p.2.2} := by
  suffices hc : IsClosed {p : WindowSample | d.separated p.1.1 p.1.2 p.2.2} from hc.isOpen_compl
  have hl (x : ℝ) : Continuous fun p : WindowSample => p.1.1 x :=
    (continuous_eval_const x).comp continuous_fst.fst
  have hu (x : ℝ) : Continuous fun p : WindowSample => p.1.2 x :=
    (continuous_eval_const x).comp continuous_fst.snd
  simp only [separated, varies, ofPred_forall, ofPred_and]
  refine IsClosed.inter ?_ ?_
  · exact isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_iInter fun y => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_le ((hl x).sub (hl y)).abs continuous_const
  · exact isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_le (((hl x).add continuous_snd.snd).add continuous_const) (hu x)

/-- Total admissible pin length on non-separated samples, including the
exceptional contribution. The estimate is for the original product law. -/
theorem near_contact (h : d.ErrorControl t a) (sc : d.Scaled m)
    (hl : d.Localized m) (hm : 1 ≤ m) :
    m^38 * (∫ p, {q : WindowSample | ¬ d.separated q.1.1 q.1.2 q.2.2}.indicator
      (full t) p ∂d.law μ) ≤ 3 + m^38 * a := by
  have hi := h.full_integrable.indicator d.near_open.measurableSet
  have hb := integral_mono hi h.budget_integrable (by
    intro p
    by_cases hp : ¬ d.separated p.1.1 p.1.2 p.2.2
    · rw [indicator_of_mem hp]
      exact h.near p hp
    · rw [indicator_of_notMem hp]
      exact add_nonneg (d.total_nonneg t p) (h.loss_pos p))
  refine (mul_le_mul_of_nonneg_left (hb.trans h.budget_le) (pow_nonneg
    (zero_le_one.trans hm) 38)).trans ?_
  rw [mul_add]
  exact add_le_add (d.family t sc hl |>.bound hm) le_rfl

end KSZ.Window


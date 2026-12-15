import KSZ.FiniteWindows

/-!
# Two-barrier events in rational observations

An independent pair of profiles supplies lower bounds for the signed
input and output. The second profile is the negative of the upper barrier.
-/
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace KSZ.Probe

def level (p : Profile × Profile) : Index → ℝ :=
  Sum.elim (fun x : ℚ => p.1 x) (fun y : ℚ => p.2 y)

def order (p : Profile × Profile) : Set (Index → ℝ) :=
  {v | ∀ i, level p i ≤ v i}

theorem order_meas (p : Profile × Profile) : MeasurableSet (order p) := by
  simp only [order,ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)

theorem level_meas (i : Index) : Measurable (fun p => level p i) := by
  cases i with
  | inl x => exact (ContinuousMap.measurable_eval (x:ℝ)).comp measurable_fst
  | inr y => exact (ContinuousMap.measurable_eval (y:ℝ)).comp measurable_snd

def mixture (W : ProfileLaw) (μ : Law) (q : Times) (d : Test W) : ℝ≥0∞ :=
  ∫⁻ p : Profile × Profile, free W μ q (order p) ∂((d.L : Measure Profile).prod (d.V : Measure Profile))

end KSZ.Probe

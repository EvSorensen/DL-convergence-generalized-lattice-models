module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.Distributions.Uniform

/-! # The uniform PMF interface for the particle-process proof

Mathlib 4.35 provided PMF.uniformOfFintype with point mass 1 / card.
Mathlib 4.36 uses a measure on a finite set. Retain a PMF so that
the TASEP proofs can also use PMF.integral_eq_sum.
-/

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace PMF

def kszUniform (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ => (Fintype.card α : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _))

theorem kszUniform_apply {α : Type*} [Fintype α] [Nonempty α] (a : α) :
    kszUniform α a = (Fintype.card α : ℝ≥0∞)⁻¹ := rfl

theorem kszUniform_singleton {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (a : α) :
    (kszUniform α).toMeasure {a} =
      Measure.uniformOfFinset (Finset.univ : Finset α) {a} := by
  classical
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), kszUniform_apply,
    Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ a), Finset.card_univ]

end PMF
end
end

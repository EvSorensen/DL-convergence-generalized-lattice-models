import KSZUnconditional.Resample

/-! # Waiting for finitely many independent clocks

Restricting all the clocks in a finite set to exceed s gives exactly
the exponential survival factor times the law of a fresh array with s
added back on those coordinates.
-/

open MeasureTheory Set KSZ.Model.Exponential
open scoped ENNReal Classical
noncomputable section
namespace KSZ.Unconditional.Clocks

local instance : IsProbabilityMeasure (expMeasure 1) := exp_probability zero_lt_one
variable {α : Type}

def shift (S : Finset α) (s : ℝ) (w : α → ℝ) (i : α) : ℝ :=
  w i + if i ∈ S then s else 0

def after (S : Finset α) (s : ℝ) : Set (α → ℝ) :=
  {w | ∀ i ∈ S, s < w i}

theorem shift_meas (S : Finset α) (s : ℝ) : Measurable (shift S s) :=
  Measurable.of_eval fun i => (measurable_pi_apply i).add_const _

theorem after_meas (S : Finset α) (s : ℝ) : MeasurableSet (after S s) := by
  have he : after S s = Set.pi (↑S) (fun _ => Ioi s) := rfl
  exact he.symm ▸ MeasurableSet.pi S.countable_toSet (fun i _ => measurableSet_Ioi)

private theorem one (i : α) {s : ℝ} (hs : 0 ≤ s) :
    (law α).restrict {w | s < w i} =
      survival s • (law α).map (shift {i} s) := by
  have h : MeasurableSet {w : α → ℝ | s < w i} :=
    measurableSet_lt measurable_const (measurable_pi_apply _)
  have hpre : put i ⁻¹' {w | s < w i} = (Ioi s) ×ˢ univ := by
    ext p
    simp [put]
  have he : put i ∘ Prod.map (fun x : ℝ => x+s) (id : (α → ℝ) → (α → ℝ)) =
      shift {i} s ∘ put i := by
    funext p j
    by_cases h : j = i <;> simp [h,put,shift]
  have hm : Measurable (fun x : ℝ => x+s) := by fun_prop
  have hp := hm.prodMap (measurable_id (α := α → ℝ))
  rw [← (refresh i).map_eq, Measure.restrict_map (measurable_put i) h, hpre,
    ← Measure.restrict_prod_eq_prod_univ, memoryless hs, Measure.prod_smul_left,
    Measure.map_smul, show ((expMeasure 1).map (fun x => x+s)).prod (law α) =
      ((expMeasure 1).prod (law α)).map (Prod.map (fun x => x+s) id) by
        simpa using Measure.map_prod_map (expMeasure 1) (law α) hm measurable_id,
    Measure.map_map (measurable_put i) hp, he,
    Measure.map_map (shift_meas {i} s) (measurable_put i)]
  exact (measurable_put i).aemeasurable

theorem restrict_after (S : Finset α) {s : ℝ} (hs : 0 ≤ s) :
    (law α).restrict (after S s) =
      survival s ^ S.card • (law α).map (shift S s) := by
  induction S using Finset.induction_on with
  | empty =>
    have he : shift (∅ : Finset α) s = id := by ext; simp [shift]
    simp [he,after]
  | @insert i S hi ih =>
    have he : after (insert i S) s = after S s ∩ {w : α → ℝ | s < w i} := by
      ext; simp [after,and_comm]
    have hp : shift {i} s ⁻¹' after S s = after S s := by
      have hj (j : α) (h : j ∈ S) : j ≠ i := fun e => hi (e ▸ h)
      ext w
      simp only [after,mem_preimage,mem_ofPred_eq]
      exact forall_congr' fun j => forall_congr' fun h => by simp [shift,hj j h]
    have hf : shift {i} s ∘ shift S s = shift (insert i S) s := by
      funext w j
      by_cases h : j = i <;> simp [h,shift,hi]
    rw [he, ← Measure.restrict_restrict (after_meas S s), one i hs,
      Measure.restrict_smul, Measure.restrict_map (shift_meas {i} s) (after_meas S s),
      hp, ih, Measure.map_smul, Measure.map_map (shift_meas _ _) (shift_meas _ _), hf,
      smul_smul, Finset.card_insert_of_notMem hi, pow_succ']
    exact (shift_meas _ _).aemeasurable

end KSZ.Unconditional.Clocks

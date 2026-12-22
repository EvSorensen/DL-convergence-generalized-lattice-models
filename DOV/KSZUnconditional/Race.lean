import KSZUnconditional.Shift

/-! # The first of finitely many rate-one clocks

Choose the minimum, disintegrate over its value, and restart the other
clocks. There is no conditioning on a zero-probability event.
-/

open MeasureTheory Set KSZ.Model.Exponential
open scoped ENNReal Classical
noncomputable section
namespace KSZ.Unconditional.Clocks

local instance : IsProbabilityMeasure (expMeasure 1) := exp_probability zero_lt_one

variable {α : Type}

theorem positive : ∀ᵐ x ∂expMeasure 1, 0 < x := by
  rw [ae_iff]
  change expMeasure 1 {x | ¬ 0 < x} = 0
  simp only [not_lt]
  exact (exp_Iic zero_lt_one 0).trans (by simp)

theorem positive_field [Countable α] : ∀ᵐ w ∂law α, ∀ i, 0 < w i := by
  refine ae_all_iff.mpr fun i => ?_
  exact (measurePreserving_eval_infinitePi (fun _ : α => expMeasure 1) i).quasiMeasurePreserving.ae
    positive

private theorem distinct {i j : α} (h : i ≠ j) :
    ∀ᵐ w ∂law α, w i ≠ w j := by
  rw [ae_iff]
  simp only [not_not]
  have he : MeasurableSet {w : α → ℝ | w i = w j} :=
    measurableSet_eq_fun (measurable_pi_apply _) (measurable_pi_apply _)
  have hm := (measurable_put i) he
  rw [← (refresh i).map_eq, Measure.map_apply (measurable_put i) he, Measure.prod_apply_symm hm]
  refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans (by simp)
  filter_upwards with w
  have ha : expMeasure 1 {w j} = 0 := by
    unfold expMeasure
    rw [withDensity_apply _ (measurableSet_singleton _)]
    have hz : (volume.restrict (Ioi (0:ℝ))) {w j} = 0 := measure_singleton _
    rw [Measure.restrict_eq_zero.mpr hz,lintegral_zero_measure]
  change expMeasure 1 {x | put i (x,w) i = put i (x,w) j} = 0
  simp only [put, ite_eq_right h.symm]
  exact ha

def Wins (S : Finset α) (i : α) : Set (α → ℝ) :=
  {w | ∀ j ∈ S.erase i, w i < w j}

theorem wins_meas (S : Finset α) (i : α) : MeasurableSet (Wins S i) := by
  unfold Wins
  simp only [ofPred_forall]
  exact MeasurableSet.biInter (S.erase i).countable_toSet fun _ _ =>
    measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)

theorem split [Countable α] {S : Finset α} (hs : S.Nonempty)
    {E : Set (α → ℝ)} (hE : MeasurableSet E) :
    law α E = ∑ i ∈ S, law α (Wins S i ∩ E) := by
  have he : E =ᵐ[law α] ⋃ i ∈ S, Wins S i ∩ E := by
    have hd : ∀ᵐ w ∂law α, ∀ i j : α, i ≠ j → w i ≠ w j := by
      refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
      by_cases h : i = j
      · exact ae_of_all _ fun _ hne => (hne h).elim
      · exact (distinct h).mono fun _ hw _ => hw
    filter_upwards [hd] with w hw
    simp only [mem_iUnion,mem_inter_iff]
    refine ⟨fun h => ?_,fun ⟨_,_,_,h⟩ => h⟩
    obtain ⟨i,hi,hmin⟩ := S.exists_min_image w hs
    refine ⟨i,hi,?_,h⟩
    intro j hj
    obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
    exact lt_of_le_of_ne (hmin j hj) (hw i j hne.symm)
  rw [measure_congr he]
  apply measure_biUnion_finset
  · intro i hi j hj hne
    apply Set.disjoint_left.mpr
    rintro w ⟨h,_⟩ ⟨k,_⟩
    exact (h j (Finset.mem_erase.mpr ⟨hne.symm,hj⟩)).not_ge
      (k i (Finset.mem_erase.mpr ⟨hne,hi⟩)).le
  · exact fun i _ => (wins_meas S i).inter hE

theorem winner (S : Finset α) (i : α) {E : Set (α → ℝ)} (hE : MeasurableSet E) :
    law α (Wins S i ∩ E) = ∫⁻ s, survival s ^ (S.erase i).card *
      law α {w | put i (s,shift (S.erase i) s w) ∈ E} ∂expMeasure 1 := by
  have hm := (wins_meas S i).inter hE
  conv_lhs =>
    rw [← (refresh i).map_eq,Measure.map_apply (measurable_put i) hm,
      Measure.prod_apply (measurable_put i hm)]
  refine lintegral_congr_ae (positive.mono fun s hs => ?_)
  let P (w : α → ℝ) := put i (s,w)
  have hp : Measurable P := (measurable_put i).comp measurable_prodMk_left
  have he : Prod.mk s ⁻¹' (put i ⁻¹' (Wins S i ∩ E)) =
      (P ⁻¹' E) ∩ after (S.erase i) s := by
    ext w
    have e : put i (s,w) ∈ Wins S i ↔ w ∈ after (S.erase i) s := by
      refine forall_congr' fun j => forall_congr' fun hj => ?_
      simp [put,(Finset.mem_erase.mp hj).1]
    exact ⟨fun h => ⟨h.2,e.mp h.1⟩,fun h => ⟨e.mpr h.2,h.1⟩⟩
  dsimp only
  rw [he, ← Measure.restrict_apply (hp hE), restrict_after _ hs.le,smul_apply,
    smul_eq_mul,Measure.map_apply (shift_meas _ _) (hp hE)]
  rfl

end KSZ.Unconditional.Clocks

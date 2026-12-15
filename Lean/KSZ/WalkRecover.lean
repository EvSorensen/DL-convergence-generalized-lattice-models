import KSZ.BrownianDifference
import Mathlib.Data.Finset.Sort

/-!
# Recovering pinned profiles from increments

Adjoin zero to the finite evaluation set and use consecutive gaps in
its increasing enumeration. Taking cumulative sums and subtracting the
value at the rank of zero recovers every requested coordinate.
-/
open MeasureTheory
noncomputable section
namespace KSZ.Model.Stationary

private def partialSum {n : ℕ} (u : Fin n → ℝ) (i : Fin (n+1)) : ℝ :=
  ∑ k ∈ Finset.range i.val, if h : k < n then u ⟨k,h⟩ else 0

private lemma partialSum_meas {n : ℕ} (i : Fin (n+1)) :
    Measurable (fun u : Fin n → ℝ => partialSum u i) := by
  unfold partialSum
  apply Finset.measurable_sum
  intro k _
  by_cases h : k < n
  · simp only [dite_eq_left h]
    exact measurable_pi_apply _
  · simp only [dite_eq_right h]
    exact measurable_const

private lemma partialSum_diff {n : ℕ} (v : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    partialSum (fun j : Fin n => v j.succ - v j.castSucc) i = v i - v 0 := by
  induction i using Fin.induction with
  | zero => simp [partialSum]
  | succ i ih =>
    simp only [partialSum, Fin.val_succ, Fin.val_castSucc, Finset.sum_range_succ,
      dite_eq_left i.isLt, Fin.eta] at ih ⊢
    linarith

/-- A pinned continuous profile law is determined by its joint laws on
finite disjoint families of nondegenerate increments. -/
theorem profile_eq_of_increments {P Q : ProfileLaw}
    (hp : ∀ᵐ f ∂(P : Measure Profile), f 0 = 0)
    (hq : ∀ᵐ f ∂(Q : Measure Profile), f 0 = 0)
    (h : ∀ (ι : Type) [Fintype ι] (x y : ι → ℝ), (∀ i, x i < y i) →
      (∀ i j, i ≠ j → y i ≤ x j ∨ y j ≤ x i) →
      (P : Measure Profile).map (fun f i => f (y i) - f (x i)) =
      (Q : Measure Profile).map (fun f i => f (y i) - f (x i))) :
    P = Q := by
  apply ProbabilityMeasure.toMeasure_injective
  apply KSZ.profile_ext
  intro I
  let J := insert (0 : ℝ) I
  have hzero : 0 ∈ J := Finset.mem_insert_self _ _
  let n := J.card - 1
  have hn : J.card = n + 1 := by
    have hh := Finset.card_pos.mpr (show J.Nonempty from ⟨0,hzero⟩)
    unfold n
    omega
  let e := J.orderIsoOfFin hn
  let x (i : Fin n) : ℝ := e i.castSucc
  let y (i : Fin n) : ℝ := e i.succ
  have hxy (i : Fin n) : x i < y i := e.strictMono Fin.castSucc_lt_succ
  have hdis (i j : Fin n) (hne : i ≠ j) : y i ≤ x j ∨ y j ≤ x i := by
    rcases lt_or_gt_of_ne hne with hij | hij
    · exact Or.inl (e.monotone (show i.succ ≤ j.castSucc from hij))
    · exact Or.inr (e.monotone (show j.succ ≤ i.castSucc from hij))
  let D (f : Profile) (i : Fin n) := f (y i) - f (x i)
  have hd : Measurable D := Measurable.of_eval fun i =>
    (ContinuousMap.measurable_eval (y i)).sub (ContinuousMap.measurable_eval (x i))
  let z := e.symm ⟨0, hzero⟩
  let a (i : I) := e.symm ⟨i.val, Finset.mem_insert_of_mem i.property⟩
  let recover (u : Fin n → ℝ) (i : I) := partialSum u (a i) - partialSum u z
  have hr : Measurable recover := Measurable.of_eval fun i =>
    (partialSum_meas (a i)).sub (partialSum_meas z)
  have he (f : Profile) (hf : f 0 = 0) : (recover ∘ D) f = fun i : I => f i := by
    funext i
    have hh (j : Fin (n+1)) : partialSum (D f) j = f (e j) - f (e 0) :=
      partialSum_diff (fun k => f (e k)) j
    simp only [Function.comp_apply, recover, hh, a, z, OrderIso.apply_symm_apply, hf]
    ring
  have heq : (P : Measure Profile).map D = (Q : Measure Profile).map D :=
    h (Fin n) x y hxy hdis
  calc
    _ = (P : Measure Profile).map (recover ∘ D) :=
      Measure.map_congr (hp.mono fun f hf => (he f hf).symm)
    _ = (Q : Measure Profile).map (recover ∘ D) := by
      rw [← Measure.map_map hr hd, heq, Measure.map_map hr hd]
    _ = _ := Measure.map_congr (hq.mono he)

end KSZ.Model.Stationary


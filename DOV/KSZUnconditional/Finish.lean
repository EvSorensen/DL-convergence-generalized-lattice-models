import KSZUnconditional.Tasks
import KSZUnconditional.Race

/-! # A first-jump formula for exponential last passage

All currently available tasks have running clocks. Additional clocks
are allowed outside the task set. They encode blocked or irrelevant
attempts, which consume time while leaving the remaining set unchanged.
-/

open MeasureTheory Set KSZ.Model.Exponential
open scoped ENNReal Classical
noncomputable section
namespace KSZ.Unconditional.Tasks

open Clocks
variable {α : Type} [PartialOrder α] {D S : Finset α}

theorem done_congr {w v : α → ℝ} (hv : ∀ i ∈ D, w i = v i) (t : ℝ) :
    Done D w t ↔ Done D v t := by
  have he (A : Finset α) (ha : A ⊆ D) : ∑ i ∈ A, w i = ∑ i ∈ A, v i :=
    Finset.sum_congr rfl fun i hi => hv i (ha hi)
  exact ⟨fun h A hA hc => (he A hA).symm.trans_le (h A hA hc),
    fun h A hA hc => (he A hA).trans_le (h A hA hc)⟩

private theorem restart (hd : D.Nonempty) (hr : ∀ i ∈ D, Ready D i ↔ i ∈ S)
    {i : α} (hi : i ∈ S) {s : ℝ} (hs : 0 ≤ s) {w : α → ℝ} (hw : ∀ j, 0 < w j) (t : ℝ) :
    Done D (put i (s,shift (S.erase i) s w)) t ↔ Done (D.erase i) w (t-s) := by
  let v := put i (0,w)
  have hn : ∀ j ∈ D, 0 ≤ v j := by
    intro j _
    by_cases h : j = i
    · simp [v,put,h]
    · simpa [v,put,h] using (hw j).le
  have hz : v i = 0 := by simp [v,put]
  have he (j : α) (hj : j ∈ D) :
        put i (s,shift (S.erase i) s w) j = delay D s v j := by
      by_cases h : j = i
      · subst j
        simp [delay,put,hz,(hr _ hj).mpr hi]
      · simp [delay,put,v,h,shift,hr _ hj]
  rw [done_congr he, done_delay hd hs hn, done_erase hz]
  exact done_congr (fun j hj => by simp [v,put,(Finset.mem_erase.mp hj).1]) _

variable [Countable α]

theorem done_meas (D : Finset α) (t : ℝ) : MeasurableSet {w | Done D w t} := by
  simp only [Done,ofPred_forall]
  refine MeasurableSet.iInter fun A => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => measurableSet_le ?_ measurable_const
  exact Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply _

def cdf (D : Finset α) (t : ℝ) : ℝ≥0∞ := law α {w | Done D w t}

/-- The time argument may be negative. The empty chain makes the CDF
zero in that case even if no tasks remain. -/
theorem first_jump (hd : D.Nonempty) (hr : ∀ i ∈ D, Ready D i ↔ i ∈ S)
    (hne : S.Nonempty) (t : ℝ) :
    cdf D t = ∑ i ∈ S, ∫⁻ s, survival s ^ (S.erase i).card *
        cdf (D.erase i) (t-s) ∂expMeasure 1 := by
  unfold cdf
  rw [Clocks.split hne (done_meas _ _)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [winner _ _ (done_meas _ _)]
  refine lintegral_congr_ae (positive.mono fun s hs => ?_)
  dsimp only
  apply congrArg (survival s ^ (S.erase i).card * ·)
  exact measure_congr (positive_field.mono fun w hw => restart hd hr hi hs.le hw t)

end KSZ.Unconditional.Tasks

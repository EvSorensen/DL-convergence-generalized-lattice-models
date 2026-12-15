import KSZ.WalkReverseStep

/-!
# Moving the pin at the beginning and end of a block

A block with arbitrary final displacement j can be preceded by a
step with displacement zero or followed by a step with displacement
one. In the latter case the last independent mark array must be read
relative to station j.
-/

open MeasureTheory
noncomputable section
namespace KSZ.Model.Stationary

theorem evolve_meas (r : Rule) (n : ℕ) :
    Measurable (fun w : Layer × (Fin n → Layer) => evolve r n w.1 w.2) := by
  induction n with
  | zero => exact measurable_fst
  | succ n ih =>
    have hm : Measurable (fun w : Layer × (Fin (n+1) → Layer) => (w.1,w.2 0)) :=
      measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)
    have ht : Measurable (fun w : Layer × (Fin (n+1) → Layer) =>
        fun i : Fin n => w.2 i.succ) :=
      Measurable.of_eval fun i => (measurable_pi_apply i.succ).comp measurable_snd
    exact ih.comp (((advance_meas r).comp hm).prodMk ht)

namespace Reversal
attribute [local instance] diff_probability

abbrev fresh (n : ℕ) := Measure.pi fun _ : Fin n => iid ℤ Boundary.uniform

def block (r : Rule) (n : ℕ) (j : ℤ) : Stage (Fin n → Layer) := fun w =>
  let H := evolve r n (pinned w.1) w.2
  (shift j (increments H), H j)

theorem block_meas (r : Rule) (n : ℕ) (j : ℤ) : Measurable (block r n j) := by
  have hm : Measurable (fun w : Layer × (Fin n → Layer) => (pinned w.1,w.2)) :=
    (pinned_meas.comp measurable_fst).prodMk measurable_snd
  have he := (evolve_meas r n).comp hm
  exact ((shift_meas j).comp (increments_meas.comp he)).prodMk
    ((measurable_pi_apply j).comp he)

def front (n : ℕ) (V : Fin (n+1) → Layer) : Layer × (Fin n → Layer) :=
  (V 0, fun i => V i.succ)

def back (n : ℕ) (j : ℤ) (V : Fin (n+1) → Layer) : (Fin n → Layer) × Layer :=
  (fun i => V i.castSucc, shift j (V (Fin.last n)))

theorem front_law (n : ℕ) :
    MeasurePreserving (front n) (fresh (n+1)) ((iid ℤ Boundary.uniform).prod (fresh n)) := by
  have he := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => iid ℤ Boundary.uniform) 0
  exact he

theorem back_law (n : ℕ) (j : ℤ) :
    MeasurePreserving (back n j) (fresh (n+1)) ((fresh n).prod (iid ℤ Boundary.uniform)) := by
  let P := iid ℤ Boundary.uniform
  have hs : MeasurePreserving (shift j) P P :=
    ⟨shift_meas j, Measure.map_infinitePi_infinitePi_of_inj (P := fun _ => Boundary.uniform)
      (show Function.Injective (fun i : ℤ => j+i) from fun _ _ h => add_left_cancel h)⟩
  have he := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => P) (Fin.last n)
  have h := ((MeasurePreserving.id (fresh n)).prod hs).comp
    (Measure.measurePreserving_swap.comp he)
  have hh : back n j =
      Prod.map id (shift j) ∘ Prod.swap ∘
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Layer) (Fin.last n) := by
    funext V
    apply Prod.ext
    · funext i
      change V i.castSucc = V ((Fin.last n).succAbove i)
      rw [Fin.succAbove_last_apply]
    · rfl
  rw [hh]
  exact h

private theorem advance_const (r : Rule) (f U : Layer) (a : ℝ) :
    advance r (fun i => f i - a) U = fun i => advance r f U i - a := by
  funext i
  simp only [advance, sub_sub_sub_cancel_right]
  ring

private theorem evolve_const (r : Rule) (n : ℕ) (f : Layer) (U : Fin n → Layer) (a : ℝ) :
    evolve r n (fun i => f i - a) U = fun i => evolve r n f U i - a := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [evolve,advance_const,ih]
    rfl

private theorem last_step (r : Rule) (n : ℕ) (f : Layer) (U : Fin (n+1) → Layer) :
    evolve r (n+1) f U =
      advance r (evolve r n f (fun j => U j.castSucc)) (U (Fin.last n)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    exact ih (advance r f (U 0)) (fun j => U j.succ)

private theorem unpin (r : Rule) (n : ℕ) (j : ℤ) (f : Layer) (U : Fin n → Layer) :
    block r n j (increments f,U) =
      (shift j (increments (evolve r n f U)), evolve r n f U j - f 0) := by
  have hp : pinned (increments f) = fun i => f i - f 0 := funext (pinned_increments f)
  simp only [block,hp,evolve_const]
  apply Prod.ext
  · funext i
    exact sub_sub_sub_cancel_right _ _ _
  · rfl

private theorem shifted_step (r : Rule) (j : ℤ) (f U : Layer) :
    step r 1 (shift j (increments f),shift j U) =
      (shift (j+1) (increments (advance r f U)), advance r f U (j+1) - f j) := by
  have h : advance r (pinned (shift j (increments f))) (shift j U) =
      fun i => advance r f U (j+i) - f j := by
    funext i
    simp only [advance,pinned_shift_increments,shift,sub_sub_sub_cancel_right,add_sub_assoc]
    ring
  unfold step
  dsimp only
  rw [h]
  apply Prod.ext
  · funext i
    simp only [shift,increments,sub_sub_sub_cancel_right,add_sub_assoc,add_assoc]
  · rfl

theorem block_front (r : Rule) (n : ℕ) (j : ℤ) :
    block r (n+1) j = chain (step r 0) (block r n j) ∘ Prod.map id (front n) := by
  have hs (A : Layer) : shift 0 A = A := funext fun i => by simp [shift]
  funext w
  let f := advance r (pinned w.1) (w.2 0)
  let U := fun i : Fin n => w.2 i.succ
  change (shift j (increments (evolve r n f U)), evolve r n f U j) =
    ((block r n j (shift 0 (increments f),U)).1,
      f 0 + (block r n j (shift 0 (increments f),U)).2)
  rw [hs,unpin]
  simp only [add_sub_cancel]

theorem block_back (r : Rule) (n : ℕ) (j : ℤ) :
    block r (n+1) (j+1) = chain (block r n j) (step r 1) ∘ Prod.map id (back n j) := by
  funext w
  let f := evolve r n (pinned w.1) (fun i => w.2 i.castSucc)
  let U := w.2 (Fin.last n)
  change (shift (j+1) (increments (evolve r (n+1) (pinned w.1) w.2)),
    evolve r (n+1) (pinned w.1) w.2 (j+1)) =
    ((step r 1 (shift j (increments f),shift j U)).1,
      f j + (step r 1 (shift j (increments f),shift j U)).2)
  rw [last_step,shifted_step]
  simp only [f,U,add_sub_cancel]

end Reversal
end KSZ.Model.Stationary

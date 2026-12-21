import KSZUnconditional.Finish
import KSZUnconditional.Renewal

/-!
# Encoding a label process by a partially ordered set

Each label has one clock, with the clocks that matter before the next
jump exactly the minimal elements. The clock of a blocked label can be
placed anywhere outside the task set.
-/

open MeasureTheory Set
open scoped ENNReal Classical
noncomputable section
namespace KSZ.Unconditional.Tasks

open Clocks
variable {α Y : Type} [PartialOrder α] {N : ℕ}

structure Encoding (step : Y → Fin (N+1) → Y) (D : Y → Finset α) where
  clock : Y → Fin (N+1) → α
  inj : ∀ y, Function.Injective (clock y)
  active : ∀ y a, a ∈ D y → (Ready (D y) a ↔ ∃ i, clock y i = a)
  next : ∀ y i, D (step y i) = (D y).erase (clock y i)

variable [Countable α] {step : Y → Fin (N+1) → Y} {D : Y → Finset α}

theorem Encoding.recurs (h : Encoding step D) :
    Recurs step (fun y => D y = ∅) (fun y => cdf (D y)) := by
  refine ⟨fun y t => prob_le_one, ?_, ?_, ?_⟩
  · intro y t ht
    have he : {w | Done (D y) w t} = ∅ := by
      apply eq_empty_of_forall_notMem
      intro w hw
      have h0 := hw ∅ (Finset.empty_subset _) (by simp [Chain])
      rw [Finset.sum_empty] at h0
      exact ht.not_ge h0
    simp [cdf,he]
  · intro y hy t ht
    have he : {w | Done (D y) w t} = univ := by
      apply eq_univ_of_forall
      intro w A ha _
      rw [hy,Finset.subset_empty] at ha
      simpa only [ha,Finset.sum_empty] using ht
    simp [cdf,he]
  · intro y hy t _
    let S := Finset.univ.image (h.clock y)
    have hs : S.Nonempty := Finset.univ_nonempty.image _
    have hc : S.card = N+1 := by
      rw [Finset.card_image_of_injective _ (h.inj y),Finset.card_univ,Fintype.card_fin]
    have hr (a : α) (ha : a ∈ D y) : Ready (D y) a ↔ a ∈ S := by
      simp [h.active y a ha,S]
    dsimp only
    rw [first_jump (Finset.nonempty_iff_ne_empty.mpr hy) hr hs]
    unfold S
    rw [Finset.sum_image (h.inj y).injOn]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hsize : (S.erase (h.clock y i)).card = N := by
      rw [Finset.card_erase_of_mem (Finset.mem_image_of_mem _ hi),hc,Nat.add_sub_cancel]
    unfold S at hsize
    rw [hsize, h.next]
    rfl

end KSZ.Unconditional.Tasks

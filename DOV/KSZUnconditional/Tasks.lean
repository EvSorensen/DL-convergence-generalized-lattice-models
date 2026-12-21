import KSZ.ExponentialRule

/-!
# Last passage through a finite set of tasks

Tasks are partially ordered. Each task may start as soon as all its
predecessors have finished. The completion time is bounded by t precisely
when every chain has total duration at most t. Adding the same waiting
time to every currently available task adds that waiting time once to
the completion time.
-/

open Finset
open scoped Classical BigOperators
noncomputable section
namespace KSZ.Unconditional.Tasks

variable {α : Type} [PartialOrder α]

def Chain (A : Finset α) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≤ y ∨ y ≤ x

def Ready (D : Finset α) (x : α) : Prop :=
  x ∈ D ∧ ∀ y ∈ D, y ≤ x → x = y

def Done (D : Finset α) (w : α → ℝ) (t : ℝ) : Prop :=
  ∀ A : Finset α, A ⊆ D → Chain A → ∑ x ∈ A, w x ≤ t

def delay (D : Finset α) (s : ℝ) (w : α → ℝ) (x : α) : ℝ :=
  w x + if Ready D x then s else 0

variable {D A : Finset α} {s t : ℝ} {w : α → ℝ}

theorem done_erase {x : α} (h : w x = 0) :
    Done D w t ↔ Done (D.erase x) w t := by
  constructor
  · exact fun hd B hb => hd B (hb.trans (erase_subset _ _))
  intro hd B hb hc
  have ha : B.erase x ⊆ D.erase x := Finset.erase_subset_erase x hb
  have he : ∑ y ∈ B.erase x, w y = ∑ y ∈ B, w y := by
    by_cases hx : x ∈ B
    · simpa only [h,add_zero] using Finset.sum_erase_add _ w hx
    · rw [erase_eq_of_notMem hx]
  rw [← he]
  exact hd _ ha fun i hi j hj =>
    hc i (mem_of_mem_erase hi) j (mem_of_mem_erase hj)

private theorem delay_sum (hc : Chain A) {x : α} (hx : x ∈ A) (hr : Ready D x) :
    ∑ y ∈ A, delay D s w y = (∑ y ∈ A, w y) + s := by
  unfold delay
  rw [Finset.sum_add_distrib, Finset.sum_eq_single_of_mem x hx (f := fun y =>
    if Ready D y then s else 0), ite_eq_left hr]
  intro y hy hne
  apply ite_eq_right
  intro h
  rcases hc x hx y hy with e | e
  · exact hne (h.2 x hr.1 e)
  · exact hne (hr.2 y h.1 e).symm

private theorem first (h : A.Nonempty) (hc : Chain A) : ∃ x ∈ A, ∀ y ∈ A, x ≤ y := by
  induction A using Finset.induction_on with
  | empty => exact False.elim (not_nonempty_empty h)
  | @insert a A ha ih =>
    by_cases hA : A.Nonempty
    · obtain ⟨x,hx,hy⟩ := ih hA fun i hi j hj => hc i (mem_insert_of_mem hi) j
        (mem_insert_of_mem hj)
      rcases hc a (mem_insert_self _ _) x (mem_insert_of_mem hx) with e | e
      · refine ⟨a,mem_insert_self _ _,fun y h => ?_⟩
        rcases mem_insert.mp h with rfl | h
        · exact le_rfl
        · exact e.trans (hy y h)
      · refine ⟨x,mem_insert_of_mem hx,fun y h => ?_⟩
        rcases mem_insert.mp h with rfl | h
        · exact e
        · exact hy y h
    · rw [not_nonempty_iff_eq_empty.mp hA]
      simp

private theorem at_start (hd : D.Nonempty) (ha : A ⊆ D) (hc : Chain A) :
    ∃ x, Ready D x ∧ ∀ y ∈ A, x ≤ y := by
  obtain ⟨v,hv,hv'⟩ : ∃ v ∈ D, ∀ y ∈ A, v ≤ y := by
    by_cases h : A.Nonempty
    · obtain ⟨v,hv,hh⟩ := first h hc
      exact ⟨v,ha hv,hh⟩
    · obtain ⟨v,hv⟩ := hd
      exact ⟨v,hv,fun y hy => (h ⟨y,hy⟩).elim⟩
  let B := D.filter (· ≤ v)
  have hb : B.Nonempty := ⟨v,mem_filter.mpr ⟨hv,le_rfl⟩⟩
  obtain ⟨x,hx,hmin⟩ := B.exists_min_image (fun z => (D.filter (· ≤ z)).card) hb
  obtain ⟨hxD,hxv⟩ := mem_filter.mp hx
  refine ⟨x,⟨hxD,?_⟩,fun y hy => hxv.trans (hv' y hy)⟩
  intro y hy hyx
  have hsub : D.filter (· ≤ y) ⊆ D.filter (· ≤ x) := by
    intro z hz
    exact mem_filter.mpr ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2.trans hyx⟩
  have he := eq_of_subset_of_card_le hsub (hmin y (mem_filter.mpr ⟨hy,hyx.trans hxv⟩))
  have hm : x ∈ D.filter (· ≤ y) := he.symm ▸ (mem_filter.mpr ⟨hxD,le_rfl⟩ :
    x ∈ D.filter (· ≤ x))
  exact le_antisymm (mem_filter.mp hm).2 hyx

theorem done_delay (hd : D.Nonempty) (hs : 0 ≤ s) (hw : ∀ x ∈ D, 0 ≤ w x) :
    Done D (delay D s w) t ↔ Done D w (t-s) := by
  constructor
  · intro ht A ha hc
    obtain ⟨x,hx,h⟩ := at_start hd ha hc
    have ho : Chain (insert x A) := by
      intro i hi j hj
      rcases mem_insert.mp hi with hix | hi'
      · subst i
        rcases mem_insert.mp hj with hjx | hj'
        · exact .inl (le_of_eq hjx.symm)
        · exact .inl (h _ hj')
      rcases mem_insert.mp hj with hjx | hj'
      · subst j
        exact .inr (h _ hi')
      · exact hc _ hi' _ hj'
    have hf := ht (insert x A) (insert_subset hx.1 ha) ho
    rw [delay_sum ho (mem_insert_self _ _) hx] at hf
    refine le_sub_iff_add_le.mpr (le_trans ?_ hf)
    refine add_le_add_left ?_ _
    by_cases ha' : x ∈ A
    · rw [insert_eq_of_mem ha']
    · rw [sum_insert ha']
      exact le_add_of_nonneg_left (hw x hx.1)
  · intro ht A ha hc
    by_cases hx : ∃ x ∈ A, Ready D x
    · obtain ⟨x,hx,hr⟩ := hx
      rw [delay_sum hc hx hr]
      exact le_sub_iff_add_le.mp (ht A ha hc)
    · have he : ∀ x ∈ A, delay D s w x = w x := by
        intro x hh
        simp [delay,show ¬ Ready D x from fun h => hx ⟨x,hh,h⟩]
      rw [sum_congr rfl he]
      exact (ht A ha hc).trans (sub_le_self _ hs)

end KSZ.Unconditional.Tasks

import KSZUnconditional.Tasks
import KSZ.Work.REF04
import Mathlib.Data.Int.Interval

/-! # Last passage on a rectangle

The order is coordinatewise. Nonnegative durations let us append the
upper corner to any chain. The preceding part must fit in one of the
two predecessor rectangles. This gives exactly the source-charged
recursive height already used for exponential reversal.
-/

open KSZ.Model KSZ.Model.Exponential KSZ.Work.REF04
open Finset
noncomputable section
namespace KSZ.Unconditional.Tasks

variable {p q : Site} {D A : Finset Site} {w : Site → ℝ} {t : ℝ}

theorem Done.subset {B : Finset Site} (h : Done D w t) (hb : B ⊆ D) : Done B w t :=
  fun C hc => h C (hc.trans hb)

private theorem endpoint (hc : Chain A) (ha : A.Nonempty) :
    ∃ m ∈ A, ∀ x ∈ A, x ≤ m := by
  obtain ⟨m,hm,h⟩ := A.exists_max_image (fun z => z.1+z.2) ha
  refine ⟨m,hm,fun x hx => ?_⟩
  rcases hc x hx m hm with he | he
  · exact he
  have hl := h x hx
  have hi := he.1
  have hj := he.2
  exact ⟨by omega,by omega⟩

private theorem startpoint (hc : Chain A) (ha : A.Nonempty) :
    ∃ m ∈ A, ∀ x ∈ A, m ≤ x := by
  obtain ⟨m,hm,h⟩ := A.exists_min_image (fun z => z.1+z.2) ha
  refine ⟨m,hm,fun x hx => ?_⟩
  rcases hc m hm x hx with he | he
  · exact he
  have hl := h x hx
  have hi := he.1
  have hj := he.2
  exact ⟨by omega,by omega⟩

theorem done_corners {P Q : Finset Site}
    (hd : ∀ x, x ∈ D ↔ (∃ p ∈ P, p ≤ x) ∧ (∃ q ∈ Q, x ≤ q)) (ht : 0 ≤ t) :
    Done D w t ↔ ∀ p ∈ P, ∀ q ∈ Q, Done (Icc p q) w t := by
  constructor
  · intro h p hp q hq
    apply h.subset
    intro x hx
    exact (hd x).mpr ⟨⟨p,hp,(mem_Icc.mp hx).1⟩,q,hq,(mem_Icc.mp hx).2⟩
  intro h B hb hc
  rcases B.eq_empty_or_nonempty with rfl | hh
  · simpa using ht
  obtain ⟨a,ha,hmin⟩ := startpoint hc hh
  obtain ⟨b,hb',hmax⟩ := endpoint hc hh
  obtain ⟨p,hp,hle⟩ := ((hd a).mp (hb ha)).1
  obtain ⟨q,hq,hge⟩ := ((hd b).mp (hb hb')).2
  exact h p hp q hq B (fun x hx => mem_Icc.mpr
    ⟨hle.trans (hmin x hx),(hmax x hx).trans hge⟩) hc

private theorem peel (hpq : p ≤ q) (hw : 0 ≤ w q) :
    Done (Icc p q) w t ↔ Done (Ico p q) w (t - w q) := by
  constructor
  · intro h B hb hc
    have hl {x} (hx : x ∈ B) := mem_Ico.mp (hb hx)
    have hsub : insert q B ⊆ Icc p q :=
      insert_subset (mem_Icc.mpr ⟨hpq,le_rfl⟩)
        fun _ hx => mem_Icc.mpr ⟨(hl hx).1,(hl hx).2.le⟩
    have ho : Chain (insert q B) := by
      intro i hi j hj
      rcases mem_insert.mp hi with h | hi'
      · subst i
        rcases mem_insert.mp hj with e | hj'
        · exact .inr e.le
        · exact .inr (hl hj').2.le
      rcases mem_insert.mp hj with e | hj'
      · subst j
        exact .inl (hl hi').2.le
      · exact hc _ hi' _ hj'
    have hn : q ∉ B := fun e => lt_irrefl _ (hl e).2
    have ht := h _ hsub ho
    rw [sum_insert hn, add_comm] at ht
    exact le_sub_iff_add_le.mpr ht
  · intro h B hb hc
    have hsub : B.erase q ⊆ Ico p q := by
      intro x hx
      obtain ⟨hne,hx⟩ := mem_erase.mp hx
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp (hb hx)
      exact mem_Ico.mpr ⟨h₁,lt_of_le_of_ne h₂ hne⟩
    have ht := h _ hsub (fun _ hi _ hj => hc _ (mem_of_mem_erase hi) _ (mem_of_mem_erase hj))
    by_cases he : q ∈ B
    · rw [← sum_erase_add _ _ he]
      exact le_sub_iff_add_le.mp ht
    rw [erase_eq_of_notMem he] at ht
    exact ht.trans (sub_le_self _ hw)

private theorem predecessors (hpq : p ≤ q) (hne : p ≠ q) :
    Done (Ico p q) w t ↔
      (p.1 < q.1 → Done (Icc p (q.1-1,q.2)) w t) ∧
      (p.2 < q.2 → Done (Icc p (q.1,q.2-1)) w t) := by
  obtain ⟨hp,hq⟩ := hpq
  constructor
  · intro h
    constructor <;> intro _ <;> apply h.subset <;> intro x hx <;>
      obtain ⟨h₁,h₂,h₃⟩ := mem_Icc.mp hx <;>
      refine mem_Ico.mpr ⟨h₁,lt_of_le_of_ne ⟨?_,?_⟩ (fun he => ?_)⟩ <;>
      simp only at * <;> first | omega | (subst x; omega)
  rintro ⟨h₁,h₂⟩ B hb hc
  obtain ⟨m,hm,hmax⟩ : ∃ m ∈ Ico p q, ∀ x ∈ B, x ≤ m := by
    rcases B.eq_empty_or_nonempty with rfl | hh
    · exact ⟨p,mem_Ico.mpr ⟨le_rfl,lt_of_le_of_ne ⟨hp,hq⟩ hne⟩,by simp⟩
    obtain ⟨m,hm,hl⟩ := endpoint hc hh
    exact ⟨m,hb hm,hl⟩
  obtain ⟨⟨h₃,h₄⟩,hlt⟩ := mem_Ico.mp hm
  obtain ⟨h₅,h₆⟩ := hlt.le
  have hm' := mt Prod.ext_iff.mpr hlt.ne
  by_cases he : m.1 < q.1
  · have hl : m ≤ (q.1-1,q.2) := ⟨by dsimp;omega,h₆⟩
    exact h₁ (h₃.trans_lt he) B (fun x hx =>
      mem_Icc.mpr ⟨(mem_Ico.mp (hb hx)).1,(hmax x hx).trans hl⟩) hc
  · have hl : m ≤ (q.1,q.2-1) := ⟨h₅,by dsimp;omega⟩
    exact h₂ (by omega) B (fun x hx =>
      mem_Icc.mpr ⟨(mem_Ico.mp (hb hx)).1,(hmax x hx).trans hl⟩) hc

theorem done_rectangle {p q : Site} (ω : Noise) (hw : ∀ x, 0 ≤ mark (ω x)) (hpq : p ≤ q) (t : ℝ) :
    Done (Icc p q) (fun x => mark (ω x)) t ↔ bothHeight ω p q ≤ t := by
  rw [peel hpq (hw q)]
  by_cases h : p = q
  · subst q
    rw [bothHeight_self,Ico_self]
    constructor
    · intro hd
      have ht := hd ∅ (Finset.empty_subset _) (by simp [Chain])
      rw [Finset.sum_empty] at ht
      exact sub_nonneg.mp ht
    · intro ht A ha _
      rw [Finset.subset_empty] at ha
      rw [ha,Finset.sum_empty]
      exact sub_nonneg.mpr ht
  rw [predecessors hpq h,bothHeight_step_target ω hpq h,← le_sub_iff_add_le]
  have hx := hpq.1
  have hy := hpq.2
  have hn := mt Prod.ext_iff.mpr h
  split_ifs with h₁ h₂
  · have he : p.2 < q.2 := by omega
    simp only [h₁,lt_self_iff_false,false_implies,true_and,he,forall_const]
    exact done_rectangle (p := p) (q := (q.1,q.2-1)) ω hw ⟨hx,by omega⟩ _
  · have he : p.1 < q.1 := by omega
    simp only [h₂,lt_self_iff_false,false_implies,and_true,he,forall_const]
    exact done_rectangle (p := p) (q := (q.1-1,q.2)) ω hw ⟨by omega,hy⟩ _
  · have he : p.1 < q.1 := by omega
    have hf : p.2 < q.2 := by omega
    rw [max_le_iff]
    simp only [he,hf,forall_const]
    exact and_congr (done_rectangle (p := p) (q := (q.1-1,q.2)) ω hw ⟨by omega,hy⟩ _)
      (done_rectangle (p := p) (q := (q.1,q.2-1)) ω hw ⟨hx,by omega⟩ _)
termination_by (q.1-p.1 + (q.2-p.2)).toNat
decreasing_by all_goals omega

end KSZ.Unconditional.Tasks

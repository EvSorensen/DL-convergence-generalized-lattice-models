import KSZUnconditional.LawRectangle

/-! # Reading the initial frontier row by row -/

open MeasureTheory KSZ.Model KSZ.Work.REF04
open scoped NNReal Classical
noncomputable section
namespace KSZ.Unconditional.Particles
open KPZDirectedLandscape.TASEP

variable {n : ℕ} {I J : Type} [Fintype I] [Fintype J]

def goalSite (j : Fin n) (z : ℤ) : Site := (z + j.val,j.val)

theorem frontier_probability (e : Environment) (t : ℝ≥0) (y : Config n)
    (j : J → Fin n) (z : J → ℤ) (p : I → Site) (hn : 0 < n)
    (hp : ∀ i, 0 ≤ (p i).2)
    (hrow : ∀ (k : Fin n) (a : ℤ), y.val k < a ↔ ∃ i, p i ≤ goalSite k a)
    (hf : ∀ i l, p i ≤ goalSite (j l) (z l)) :
    law t y {u | ∀ l, z l ≤ u.val (j l)} =
      (e.law : Measure Noise) {ω | ∀ i l, bothHeight ω (p i) (goalSite (j l) (z l)) ≤ t} := by
  cases n with
  | zero => omega
  | succ N =>
    let P := Finset.univ.image p
    let Q := targets j z
    have hq (x : Site) (hx : x ∈ Q) : ∃ l, goalSite (j l) (z l) = x := by
      obtain ⟨l,_,hl⟩ := Finset.mem_image.mp hx
      exact ⟨l,hl⟩
    have hd (x : Site) : x ∈ tasks Q y ↔ (∃ a ∈ P, a ≤ x) ∧ (∃ b ∈ Q, x ≤ b) := by
      rw [mem_tasks]
      constructor
      · rintro ⟨⟨k,hk,ha⟩,h⟩
        unfold col at ha
        obtain ⟨i,hi⟩ := (hrow k (x.1 - x.2)).mp (by omega)
        refine ⟨⟨p i,Finset.mem_image_of_mem p (Finset.mem_univ i),?_⟩,h⟩
        simpa [goalSite, ← hk] using hi
      · rintro ⟨⟨a,ha,hax⟩,b,hb,hxb⟩
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨l,rfl⟩ := hq b hb
        have hlo := (hp i).trans hax.2
        have hhi : x.2 ≤ ((j l).val : ℤ) := hxb.2
        let k : Fin (N+1) := ⟨x.2.toNat, by omega⟩
        have hk : x.2 = (k.val : ℤ) := by simp [k,hlo]
        have hw := (hrow k (x.1 - x.2)).mpr ⟨i, by simpa [goalSite, ← hk] using hax⟩
        exact ⟨⟨k,hk,by unfold col;omega⟩,_,hb,hxb⟩
    have hfeas : ∀ a ∈ P, ∀ b ∈ Q, a ≤ b := by
      intro a ha b hb
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨l,rfl⟩ := hq b hb
      exact hf i l
    rw [joint_last_passage e t y j z P hd hfeas]
    congr 1
    ext ω
    simp [P,targets,goalSite]

end KSZ.Unconditional.Particles

import KSZUnconditional.ParticleLaw
import KSZUnconditional.ParticleTasks

/-! # Exact joint probability of particle thresholds -/

open MeasureTheory
open scoped NNReal Classical
noncomputable section
namespace KSZ.Unconditional.Particles
open KPZDirectedLandscape.TASEP

variable {N : ℕ} {J : Type} [Fintype J]

def targets (j : J → Fin (N+1)) (z : J → ℤ) : Finset (ℤ × ℤ) :=
  Finset.univ.image fun k => (z k + (j k).val, (j k).val)

theorem tasks_empty (j : J → Fin (N+1)) (z : J → ℤ) (y : Config (N+1)) :
    tasks (targets j z) y = ∅ ↔ ∀ k, z k ≤ y.val (j k) := by
  constructor
  · intro h k
    by_contra! hlt
    let p : ℤ × ℤ := (z k + (j k).val, (j k).val)
    have hp : p ∈ targets j z := Finset.mem_image_of_mem _ (Finset.mem_univ k)
    have hm : p ∈ tasks (targets j z) y := by
      exact mem_tasks.mpr ⟨⟨j k,rfl,by simp [p,col,hlt]⟩,p,hp,le_rfl⟩
    simp [h] at hm
  · intro h
    apply Finset.eq_empty_of_forall_notMem
    intro p hp
    obtain ⟨⟨i,hi,hc⟩,q,hq,hpq⟩ := mem_tasks.mp hp
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hq
    have hi' : p.2 ≤ ((j k).val : ℤ) := hpq.2
    have hx : p.1 ≤ z k + (j k).val := hpq.1
    have hcol := col_anti y (show i ≤ j k by omega)
    have hz := h k
    unfold col at hcol hc
    omega

theorem joint_probability (t : ℝ≥0) (y : Config (N+1)) (j : J → Fin (N+1))
    (z : J → ℤ) :
    law t y {u | ∀ k, z k ≤ u.val (j k)} = Tasks.cdf (tasks (targets j z) y) t := by
  have he : {u : Config (N+1) | ∀ k, z k ≤ u.val (j k)} =
      {u | tasks (targets j z) u = ∅} := Set.ext fun u => (tasks_empty j z u).symm
  rw [he]
  exact encoded_law (encoding _) t y

end KSZ.Unconditional.Particles

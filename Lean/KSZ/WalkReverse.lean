import KSZ.WalkReverseBlock
import KSZ.StationaryGrid

/-!
# Reversal of a stationary slab of even duration

For equal edge laws, the input and output gradient arrays, after the
deterministic recentering at the middle station, may be exchanged and
negated without changing their joint law with the absolute height gain.
Only conditional resampling and the product structure of the noise
are used. No asymptotic estimate enters this identity.
-/

open MeasureTheory
noncomputable section
namespace KSZ.Model.Stationary

attribute [local instance] diff_probability
variable {b : Boundary} {r : Rule}

namespace Reversal

private theorem empty_dual (r : Rule) (hs : b.μ = b.ν) :
    Dual (iid ℤ b.diffLaw) (fresh 0) (block r 0 0) (block r 0 0) := by
  have hsum : record (block r 0 0) =
      (fun w : Layer × (Fin 0 → Layer) => (w.1,w.1,(0:ℝ))) := by
    funext w
    have hz (A : Layer) : shift 0 A = A := funext fun i => by simp [shift]
    simp [record, block, evolve, hz, increments_pinned, pinned_zero]
  have hn := (neg_law hs).prod (MeasurePreserving.id (fresh 0))
  have hm := record_meas (block_meas r 0 0)
  unfold Dual
  refine (congrArg (Measure.map (record (block r 0 0))) hn.map_eq.symm).trans ?_
  rw [Measure.map_map hm hn.measurable,hsum]
  rfl

/-- Prepending a zero-displacement step to the forward evolution
appends a unit-displacement step to its reverse. -/
theorem Dual.extend (h : b.ConditionalQuantile r) (hs : b.μ = b.ν)
    {n : ℕ} {i j : ℤ} (hd : Dual (iid ℤ b.diffLaw) (fresh n) (block r n i) (block r n j)) :
    Dual (iid ℤ b.diffLaw) (fresh (n+1)) (block r (n+1) i) (block r (n+1) (j+1)) := by
  have hf := (MeasurePreserving.id (iid ℤ b.diffLaw)).prod (front_law n)
  have hb := (MeasurePreserving.id (iid ℤ b.diffLaw)).prod (back_law n j)
  have hf' := record_meas (chain_meas (step_meas r 0) (block_meas r n i))
  have hb' := turn_meas.comp (record_meas (chain_meas (block_meas r n j) (step_meas r 1)))
  have he := (step_dual h hs).chain_law hd (step_meas r 0) (step_meas r 1)
    (block_meas r n i) (block_meas r n j) (neg_law hs)
  have h₁ := Measure.map_map (μ := (iid ℤ b.diffLaw).prod (fresh (n+1))) hf' hf.measurable
  have h₂ := Measure.map_map (μ := (iid ℤ b.diffLaw).prod (fresh (n+1))) hb' hb.measurable
  rw [hf.map_eq] at h₁
  rw [hb.map_eq] at h₂
  unfold Dual
  rw [block_front r n i, block_back r n j]
  exact h₁.symm.trans (he.trans h₂)

theorem even_dual (h : b.ConditionalQuantile r) (hs : b.μ = b.ν) (m : ℕ) :
    Dual (iid ℤ b.diffLaw) (fresh (2*m)) (block r (2*m) m) (block r (2*m) m) := by
  induction m with
  | zero =>
    simp only [Nat.cast_zero]
    exact empty_dual r hs
  | succ m ih =>
    have h₁ := ih.extend h hs
    have h₂ := h₁.symm (block_meas _ _ _) (block_meas _ _ _)
    rw [Nat.mul_succ, Nat.cast_succ]
    exact h₂.extend h hs

end Reversal

theorem H_meas (r : Rule) (k : ℤ) (t : ℕ) :
    Measurable (fun w : Layer × Noise => H r w k t) := by
  have hi : Measurable (innovations k t) :=
    Measurable.of_eval fun _ => Measurable.of_eval fun _ => measurable_pi_apply _
  exact (evolve_meas r t).comp ((pinned_meas.comp measurable_fst).prodMk
    (hi.comp measurable_snd))

theorem triple_meas (r : Rule) (k : ℤ) (t : ℕ) (j : ℤ) :
    Measurable (fun w : Layer × Noise =>
      (w.1, shift j (increments (H r w k t)), H r w k t j)) :=
  measurable_fst.prodMk (((shift_meas j).comp (increments_meas.comp (H_meas r k t))).prodMk
    ((measurable_pi_apply j).comp (H_meas r k t)))

open Reversal in
/-- Exact joint reversal, including the gain of the height at station m
from the initial pin at station zero, on the full environment space. -/
theorem stationary_reverse (e : Environment) (h : b.ConditionalQuantile r)
    (hs : b.μ = b.ν) (k : ℤ) (m : ℕ) :
    let P := (iid ℤ b.diffLaw).prod (e.law : Measure Noise)
    P.map (fun w => (w.1, shift m (increments (H r w k (2*m))), H r w k (2*m) m)) =
    P.map (fun w => (-shift m (increments (H r w k (2*m))), -w.1, H r w k (2*m) m)) := by
  have hi := (MeasurePreserving.id (iid ℤ b.diffLaw)).prod (innovations_law e k (2*m))
  have he := record_meas (block_meas r (2*m) m)
  have h₁ := Measure.map_map (μ := (iid ℤ b.diffLaw).prod (e.law : Measure Noise)) he hi.measurable
  have h₂ := Measure.map_map (μ := (iid ℤ b.diffLaw).prod (e.law : Measure Noise))
    (turn_meas.comp he) hi.measurable
  rw [hi.map_eq] at h₁ h₂
  have hd := even_dual h hs m
  unfold Dual at hd
  exact h₁.symm.trans (hd.trans h₂)

end KSZ.Model.Stationary

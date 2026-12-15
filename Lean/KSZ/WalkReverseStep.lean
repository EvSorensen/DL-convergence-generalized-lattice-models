import KSZ.WalkReversePair

/-!
# One-step stationary reversal

At each site write X for the gain from the left parent and Z for the
gain from the right parent. Conditional resampling gives independent
arrays of all the X and Z values. For equal marginals, replacing them
by Z at the preceding site and X at the same site preserves this law.
The gain at displacement zero is exactly the reversed gain at one.
-/

open MeasureTheory
noncomputable section
namespace KSZ.Model.Stationary

theorem shift_meas (j : ℤ) : Measurable (shift j) :=
  Measurable.of_eval fun i => measurable_pi_apply (j+i)

theorem increments_meas : Measurable increments :=
  Measurable.of_eval fun i => (measurable_pi_apply i).sub (measurable_pi_apply (i-1))

theorem advance_meas (r : Rule) : Measurable (fun p : Layer × Layer => advance r p.1 p.2) := by
  apply Measurable.of_eval
  intro i
  have hp : Measurable (fun p : Layer × Layer => (p.2 i,increments p.1 i)) :=
    ((measurable_pi_apply i).comp measurable_snd).prodMk
      (((measurable_pi_apply i).comp increments_meas).comp measurable_fst)
  have hs : Measurable (fun p : Layer × Layer => p.1 (i-1)) :=
    (measurable_pi_apply (i-1)).comp measurable_fst
  exact hs.add (r.hθ.comp hp)

namespace Reversal
attribute [local instance] diff_probability

scoped instance markProbability : IsProbabilityMeasure Boundary.uniform where
  measure_univ := by
    rw [Boundary.uniform, Measure.restrict_apply_univ, Real.volume_Ioo]
    simp

variable {b : Boundary} {r : Rule}

theorem neg_law (hs : b.μ = b.ν) :
    MeasurePreserving (fun A : Layer => -A) (iid ℤ b.diffLaw) (iid ℤ b.diffLaw) := by
  have hs' : MeasurePreserving Prod.swap b.incoming b.incoming := by
    unfold Boundary.incoming
    rw [hs]
    exact Measure.measurePreserving_swap
  have hd : Measurable Boundary.difference := measurable_fst.sub measurable_snd
  have hneg : Measurable (fun z : ℝ => -z) := measurable_id.neg
  have hμ : b.diffLaw.map (fun z => -z) = b.diffLaw := by
    rw [Boundary.diffLaw, Measure.map_map hneg hd]
    nth_rw 2 [← hs'.map_eq]
    rw [Measure.map_map hd hs'.measurable]
    congr 1
    funext p
    simp [Boundary.difference]
  have he := Measure.infinitePi_map_pi (fun _ : ℤ => b.diffLaw)
    (f := fun _ z => -z) (fun _ => hneg)
  rw [hμ] at he
  exact ⟨measurable_id.neg, he⟩

def step (r : Rule) (j : ℤ) : Stage Layer := fun w =>
  let H := advance r (pinned w.1) w.2
  (shift j (increments H), H j)

theorem step_meas (r : Rule) (j : ℤ) : Measurable (step r j) := by
  have h := (advance_meas r).comp ((pinned_meas.comp measurable_fst).prodMk measurable_snd)
  exact ((shift_meas j).comp (increments_meas.comp h)).prodMk ((measurable_pi_apply j).comp h)

private def edges (r : Rule) (w : Layer × Layer) : Layer × Layer :=
  ((fun i => r.θ (w.2 i) (w.1 i)), (fun i => r.θ (w.2 i) (w.1 i) - w.1 i))

private def readEdges (j : ℤ) (v : Layer × Layer) : Record :=
  (fun i => v.1 i - v.2 i, fun i => v.1 (j+i) - v.2 (j+i-1),
    if j = 0 then v.2 0 else v.1 1)

private theorem read_meas (j : ℤ) : Measurable (readEdges j) := by
  unfold readEdges
  by_cases h : j = 0 <;> simp only [h, ite_true, ite_false] <;> fun_prop

private theorem read_step (r : Rule) {j : ℤ} (hj : j = 0 ∨ j = 1) :
    record (step r j) = readEdges j ∘ edges r := by
  funext w
  apply Prod.ext
  · funext i
    change w.1 i = r.θ _ _ - (r.θ _ _ - w.1 i)
    ring
  apply Prod.ext
  · funext i
    have he : increments (advance r (pinned w.1) w.2) (j+i) = update r (w.1,w.2) (j+i) := by
      have hh := gradient_update r (pinned w.1) w.2 (j+i)
      change update r (increments (pinned w.1), w.2) (j+i) = _ at hh
      rw [increments_pinned] at hh
      exact hh.symm
    exact he
  · change advance r (pinned w.1) w.2 j =
      if j = 0 then r.θ (w.2 0) (w.1 0) - w.1 0 else r.θ (w.2 1) (w.1 1)
    unfold advance
    rw [pinned_step]
    rcases hj with rfl | rfl
    · have h₀ := pinned_step w.1 0
      rw [pinned_zero] at h₀
      rw [ite_eq_left rfl]
      linarith
    · simp [pinned_zero]

private def exchange (v : Layer × Layer) : Layer × Layer :=
  (fun i => v.2 (i-1), v.1)

private theorem exchange_law (hs : b.μ = b.ν) :
    let Q := (iid ℤ (b.μ : Measure ℝ)).prod (iid ℤ (b.ν : Measure ℝ))
    MeasurePreserving exchange Q Q := by
  dsimp only
  rw [hs]
  let Q := iid ℤ (b.ν : Measure ℝ)
  have hr : MeasurePreserving (fun A : Layer => fun i => A (i-1)) Q Q :=
    ⟨Measurable.of_eval fun i => measurable_pi_apply _,
      Measure.map_infinitePi_infinitePi_of_inj (P := fun _ => (b.ν : Measure ℝ))
        (show Function.Injective (fun i : ℤ => i-1) from fun _ _ h => sub_left_inj.mp h)⟩
  exact (hr.prod (MeasurePreserving.id Q)).comp Measure.measurePreserving_swap

private theorem read_exchange : readEdges 0 = turn ∘ readEdges 1 ∘ exchange := by
  funext v
  apply Prod.ext
  · funext i
    simp [readEdges, turn, exchange]
  apply Prod.ext
  · funext i
    simp [readEdges, turn, exchange]
  · simp [readEdges, turn, exchange]

theorem step_dual (h : b.ConditionalQuantile r) (hs : b.μ = b.ν) :
    Dual (iid ℤ b.diffLaw) (iid ℤ Boundary.uniform) (step r 0) (step r 1) := by
  have he : MeasurePreserving (edges r)
      ((iid ℤ b.diffLaw).prod (iid ℤ Boundary.uniform))
      ((iid ℤ (b.μ : Measure ℝ)).prod (iid ℤ (b.ν : Measure ℝ))) := edge_arrays ℤ h
  have hr := exchange_law hs
  unfold Dual
  rw [read_step r (Or.inl rfl), read_step r (Or.inr rfl), read_exchange]
  have hm := turn_meas.comp (read_meas 1)
  exact ((Measure.map_map hm (hr.comp he).measurable).symm.trans
    (congrArg (Measure.map (turn ∘ readEdges 1)) ((hr.comp he).map_eq.trans he.map_eq.symm))).trans
      (Measure.map_map hm he.measurable)

end Reversal
end KSZ.Model.Stationary

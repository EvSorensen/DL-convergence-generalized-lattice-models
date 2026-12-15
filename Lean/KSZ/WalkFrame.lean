import KSZ.WalkOutput
import KSZ.StationaryGrid
import KSZ.Monge
import KSZ.WalkTrap

/-!
# Stationary comparisons in the recentered lattice coordinates

Pinning the output subtracts the same height from all output stations.
Restoring this height gives exactly the two comparisons in a frame.
-/
open MeasureTheory
noncomputable section
namespace KSZ.Model.Stationary

def evolved (r : Rule) (c : Scales) (p : Times) (n : ℕ) :=
  outputWalk r c n (rk n p.s) (rk n p.t - rk n p.s).toNat (ri c n p.t 0)

theorem recent_eq (c : Scales) (n : ℕ) (t : ℝ) (i : ℤ) :
    recent c n t i = ((i - ri c n t 0 : ℤ) : ℝ) / space c n := by
  unfold recent coord vertexSpace
  rw [← sub_div, sub_sub_sub_cancel_right, Int.cast_sub]

theorem evolved_at (r : Rule) (c : Scales) (p : Times) (n : ℕ)
    (w : Layer × Noise) (i : ℤ) :
    let t := (rk n p.t - rk n p.s).toNat
    let u := scaled c n t (H r w (rk n p.s) t)
    evolved r c p n w (recent c n p.t i) + u (ri c n p.t 0) = u i := by
  intro t u
  rw [evolved, recent_eq, outputWalk_at, add_sub_cancel, Int.cast_sub]
  unfold u scaled H t
  ring

private theorem walk_initial (c : Scales) (p : Times) (hs : p.s = 0) (n : ℕ)
    (A : Layer) (i : ℤ) :
    walk c n A (coord c n p.s i) = scaled c n 0 (pinned A) i := by
  have he : coord c n p.s i = i / space c n := by simp [coord, vertexSpace, rk, hs]
  rw [he, walk_at, scaled, Nat.cast_zero]
  ring

/-- The same event supports all the comparisons on every nonempty time slab. -/
theorem actual_frames (e : Environment) {b : Boundary} {r : Rule}
    (h : b.PC r) (p : Times) (hs : p.s = 0) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᵐ w ∂((iid ℤ b.diffLaw).prod (e.law : Measure Noise)),
      ∀ n : ℕ, rk n p.s < rk n p.t →
        WalkFrame r (b.pcScales h) γ p n w.2 (walk (b.pcScales h) n w.1)
          (evolved r (b.pcScales h) p n w) := by
  obtain ⟨γ, hg, hgrid⟩ := stationary_grid e h
  refine ⟨γ, hg.pos, ?_⟩
  filter_upwards [hgrid, Measure.quasiMeasurePreserving_snd.ae (grid_monge b r e h)]
    with w hstat hm
  intro n hn
  let c := b.pcScales h
  let k := rk n p.s
  let l := rk n p.t
  let t := (l-k).toNat
  have he : k + (t:ℤ) = l := by
    change k < l at hn
    unfold t
    omega
  constructor
  · exact fun i j a d => hm n k i j l a d
  · refine ⟨scaled c n t (H r w k t) (ri c n p.t 0), fun d => ?_⟩
    have hf := hstat n k t d
    dsimp only at hf
    rw [he] at hf
    have hd := evolved_at r c p n w d
    dsimp only at hd
    constructor
    · intro i hi hz
      have hj : i ∈ Finset.Icc (d-(t:ℤ)) d := by
        rw [Finset.mem_Icc]
        change k-i ≤ l-d at hz
        omega
      rw [walk_initial c p hs, hd]
      exact hf.1 i hj
    · obtain ⟨j, hj, hu⟩ := hf.2
      rw [Finset.mem_Icc] at hj
      refine ⟨j, hj.2, show k-j ≤ l-d by omega, ?_⟩
      rw [walk_initial c p hs, hd]
      exact hu

end KSZ.Model.Stationary


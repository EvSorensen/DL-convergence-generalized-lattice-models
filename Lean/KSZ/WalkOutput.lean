import KSZ.Walk

/-!
# Recentered stationary output profiles

After any number of updates, pinning the output at any deterministic
station and subtracting its equilibrium slope gives the very same
interpolated profile law as on the initial layer.
-/

open MeasureTheory
noncomputable section
namespace KSZ.Model.Stationary

attribute [local instance] diff_probability

def shift (j : ℤ) (A : Layer) : Layer := fun i => A (j+i)

theorem shift_law (b : Boundary) (j : ℤ) :
    MeasurePreserving (shift j) (iid ℤ b.diffLaw) (iid ℤ b.diffLaw) :=
  ⟨Measurable.of_eval (fun i => measurable_pi_apply (j+i)),
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ => b.diffLaw)
      (show Function.Injective (fun i : ℤ => j+i) from fun _ _ h => add_left_cancel h)⟩

theorem pinned_shift_increments (H : Layer) (j i : ℤ) :
    pinned (shift j (increments H)) i = H (j+i) - H j := by
  have he : shift j (increments H) = increments (shift j H) := by
    funext a
    simp only [shift,increments,add_sub_assoc]
  rw [he,pinned_increments]
  simp only [shift,add_zero]

/-- Pin the evolved height at station j on layer k+t. -/
def outputWalk (r : Rule) (c : Scales) (n : ℕ) (k : ℤ) (t : ℕ) (j : ℤ)
    (p : Layer × Noise) : Profile :=
  walk c n (shift j (increments (evolve r t (pinned p.1) (innovations k t p.2))))

theorem outputWalk_at (r : Rule) (c : Scales) (n : ℕ) (k : ℤ) (t : ℕ) (j : ℤ)
    (p : Layer × Noise) (i : ℤ) :
    outputWalk r c n k t j p (i / space c n) =
      (evolve r t (pinned p.1) (innovations k t p.2) (j+i) -
        evolve r t (pinned p.1) (innovations k t p.2) j -
        (c.mx-c.my)*i) / vertical c n := by
  rw [outputWalk,walk_at,pinned_shift_increments]

theorem outputWalk_law {r : Rule} {b : Boundary} (e : Environment)
    (h : b.ConditionalQuantile r) (c : Scales) (n : ℕ) (k : ℤ) (t : ℕ) (j : ℤ) :
    MeasurePreserving (outputWalk r c n k t j)
      ((iid ℤ b.diffLaw).prod (e.law : Measure Noise)) (walkLaw b c n : Measure Profile) :=
  (walk_law b c n).comp ((shift_law b j).comp (stationary_heights e h k t))

end KSZ.Model.Stationary


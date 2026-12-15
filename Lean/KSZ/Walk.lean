import KSZ.Stationary

/-!
# Centered stationary walks as continuous profiles

Interpolate the centered, pinned height at station i at the spatial
coordinate i / space. Differences between any two vertices are sums
of the centered input increments, also when the interval crosses zero.
-/

open MeasureTheory
noncomputable section
namespace KSZ.Model.Stationary

attribute [local instance] diff_probability

theorem pinned_eval_meas (i : ℤ) : Measurable (fun A : Layer => pinned A i) := by
  unfold pinned
  fun_prop

theorem pinned_meas : Measurable pinned :=
  Measurable.of_eval pinned_eval_meas

theorem pinned_step (A : Layer) (i : ℤ) :
    pinned A i - pinned A (i-1) = A i :=
  congrFun (increments_pinned A) i

theorem pinned_sub (A : Layer) {i j : ℤ} (hij : i ≤ j) :
    pinned A j - pinned A i = ∑ k ∈ Finset.Ioc i j, A k := by
  induction j, hij using Int.leInduction with
  | base => simp
  | succ j h ih =>
    have hI : Finset.Ioc i (j+1) = insert (j+1) (Finset.Ioc i j) := by
      ext a
      simp only [Finset.mem_insert,Finset.mem_Ioc]
      omega
    have hs := pinned_step A (j+1)
    rw [add_sub_cancel_right] at hs
    rw [hI,Finset.sum_insert (by simp),← ih,← hs]
    ring

/-- Pinning integrates a gradient back to the original height up to
its value at zero. -/
theorem pinned_increments (H : Layer) (i : ℤ) :
    pinned (increments H) i = H i - H 0 := by
  induction i with
  | zero => simp [pinned_zero]
  | succ i ih =>
    have hs := pinned_step (increments H) (i+1)
    simp only [increments,add_sub_cancel_right] at hs
    linarith
  | pred i ih =>
    have hs := pinned_step (increments H) (-i)
    simp only [increments] at hs
    linarith

def centered (c : Scales) (A : Layer) : Layer := fun i => A i - (c.mx-c.my)

theorem pinned_centered (c : Scales) (A : Layer) (i : ℤ) :
    pinned (centered c A) i = pinned A i - (c.mx-c.my)*i := by
  let H : Layer := fun j => pinned A j - (c.mx-c.my)*j
  have he : increments H = centered c A := by
    funext j
    change pinned A j - (c.mx-c.my)*j - (pinned A (j-1) - (c.mx-c.my)*((j-1:ℤ):ℝ)) =
      A j - (c.mx-c.my)
    rw [← pinned_step A j]
    push_cast
    ring
  rw [← he,pinned_increments]
  simp [H,pinned_zero]

/-- Scale the centered pinned walk and interpolate linearly between
neighboring stations. -/
def walk (c : Scales) (n : ℕ) (A : Layer) : Profile :=
  ⟨fun x => lin (fun i => (pinned A i - (c.mx-c.my)*i) / vertical c n)
      (space c n * x),
    lin_cont (fun _ => continuous_const) (continuous_const.mul continuous_id)⟩

theorem walk_meas (c : Scales) (n : ℕ) : Measurable (walk c n) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro x
  exact lin_meas (f := fun i A => (pinned A i - (c.mx-c.my)*i) / vertical c n)
    (fun i => ((pinned_eval_meas i).sub measurable_const).div_const _) _

theorem walk_at (c : Scales) (n : ℕ) (A : Layer) (i : ℤ) :
    walk c n A (i / space c n) = (pinned A i - (c.mx-c.my)*i) / vertical c n := by
  have hs : 0 < space c n :=
    mul_pos c.hb (Real.rpow_pos_of_pos (by unfold N; positivity) _)
  simp only [walk,ContinuousMap.coe_mk,mul_div_cancel₀ _ hs.ne',lin_at]

theorem walk_zero (c : Scales) (n : ℕ) (A : Layer) : walk c n A 0 = 0 := by
  simpa [pinned_zero] using walk_at c n A 0

theorem walk_sub (c : Scales) (n : ℕ) (A : Layer) {i j : ℤ} (hij : i ≤ j) :
    walk c n A (j / space c n) - walk c n A (i / space c n) =
      (∑ k ∈ Finset.Ioc i j, (A k - (c.mx-c.my))) / vertical c n := by
  rw [walk_at,walk_at,← pinned_centered,← pinned_centered,← sub_div,pinned_sub _ hij]
  rfl

def walkLaw (b : Boundary) (c : Scales) (n : ℕ) : ProfileLaw :=
  ⟨(iid ℤ b.diffLaw).map (walk c n),
    (Measure.isProbabilityMeasure_map_iff (walk_meas c n).aemeasurable).mpr inferInstance⟩

theorem walk_law (b : Boundary) (c : Scales) (n : ℕ) :
    MeasurePreserving (walk c n) (iid ℤ b.diffLaw) (walkLaw b c n : Measure Profile) :=
  ⟨walk_meas c n, rfl⟩

end KSZ.Model.Stationary


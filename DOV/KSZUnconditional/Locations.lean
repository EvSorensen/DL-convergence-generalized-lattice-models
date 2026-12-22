import KSZUnconditional.Rounding

/-!
# Location limits for the entire finite array

After removing the common padding, each source is at time tending to
zero. The target time tends to the prescribed positive time. Neither
assertion requires any control on the random last-passage field.
-/

open Filter Topology KSZ.Model KSZ.Work.REF04
noncomputable section
namespace KSZ.Unconditional.Particles
open KPZDirectedLandscape.TASEP

theorem error_zero : Tendsto (fun n => 2 / unitHeight n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop unit_top

theorem time_limit {p : ℕ → Site} {s a : ℝ}
    (h : Tendsto (fun n => adjustment n s (p n)) atTop (𝓝 a)) :
    Tendsto (fun n => (mesh n (p n)).2) atTop (𝓝 s) := by
  have ht : Tendsto (fun n => s - width n * adjustment n s (p n)) atTop (𝓝 s) := by
    simpa only [zero_mul,sub_zero] using (width_zero.mul h).const_sub s
  refine ht.congr fun n => ?_
  change s - width n * adjustment n s (p n) = layer (p n) / N n
  rw [← unit_N, adjustment]
  have hn := scale_pos n
  have hu := unit_pos n
  field_simp
  ring

private theorem space_limit {p : ℕ → Site} {x : ℝ}
    (h : ∀ n, (p n).1 - (p n).2 = ⌊2 * x / width n⌋) :
    Tendsto (fun n => (mesh n (p n)).1) atTop (𝓝 x) := by
  have hl : Tendsto (fun n => x - width n / 2) atTop (𝓝 x) := by
    simpa only [zero_div, sub_zero] using (width_zero.div_const 2).const_sub x
  refine hl.squeeze tendsto_const_nhds ?_ ?_ <;> intro n <;> dsimp only <;> rw [mesh_x,h]
  · have h₁ := (div_lt_iff₀ (width_pos n)).mp (Int.lt_floor_add_one (2*x / width n))
    linarith only [h₁]
  · have h₂ := (le_div_iff₀ (width_pos n)).mp (Int.floor_le (2*x / width n))
    linarith only [h₂]

variable {k : ℕ} (h : PackedWedge k)

theorem peak_height_limit (i : Fin (k+1)) :
    Tendsto (fun n => adjustment n 0 (fromPeak h n i)) atTop (𝓝 (h.height i)) := by
  have hl : Tendsto (fun n => h.height i - 2 / unitHeight n) atTop (𝓝 (h.height i)) := by
    simpa using error_zero.const_sub (h.height i)
  exact hl.squeeze tendsto_const_nhds (fun n => (peak_bounds h n i).1)
    (fun n => (peak_bounds h n i).2)

theorem observation_height_limit (t : Positive) (x a : ℝ) :
    Tendsto (fun n => adjustment n t.val (toObservation h n t x a)) atTop (𝓝 a) := by
  have hr : Tendsto (fun n => a + 2 / unitHeight n) atTop (𝓝 a) := by
    simpa using error_zero.const_add a
  exact tendsto_const_nhds.squeeze hr (fun n => (arrival_bounds h n t x a).1)
    (fun n => (arrival_bounds h n t x a).2)

theorem peak_limit (i : Fin (k+1)) :
    Tendsto (fun n => (mesh n (fromPeak h n i)).swap) atTop
      (𝓝 (0, h.time 0 - h.time i)) := by
  refine (time_limit (peak_height_limit h i)).prodMk_nhds (space_limit ?_)
  intro n
  change _ = latticePeak h (spacing n) i
  simp only [fromPeak,source,diag,Prod.fst_sub,Prod.snd_sub,sub_sub_sub_cancel_right]
  exact start_space h (spacing n) i

theorem observation_limit (t : Positive) (x a : ℝ) :
    Tendsto (fun n => (mesh n (toObservation h n t x a)).swap) atTop
      (𝓝 (t.val,x + h.time 0)) := by
  refine (time_limit (observation_height_limit h t x a)).prodMk_nhds (space_limit ?_)
  intro n
  change _ = latticeObservation h (spacing n) x
  simp [toObservation,target,diag,finish]

end KSZ.Unconditional.Particles

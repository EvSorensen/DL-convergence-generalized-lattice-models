import KSZUnconditional.Locations

/-! # Feasibility of all pairs and the packed height event -/

open Filter Topology MeasureTheory KSZ.Model KSZ.Work.REF04
noncomputable section
namespace KSZ.Unconditional.Particles
open KPZDirectedLandscape.TASEP

private theorem plus (n : ℕ) (p : Site) :
    (mesh n p).2 + 2 / unitHeight n * (mesh n p).1 = 2 * p.1 / N n := by
  rw [mesh_x, ← unit_N]
  change layer p / N n + _ = _
  have h := scale_pos n
  have hu := unit_pos n
  unfold layer
  push_cast
  field_simp
  ring

private theorem minus (n : ℕ) (p : Site) :
    (mesh n p).2 - 2 / unitHeight n * (mesh n p).1 = 2 * p.2 / N n := by
  rw [mesh_x, ← unit_N]
  change layer p / N n - _ = _
  have h := scale_pos n
  have hu := unit_pos n
  unfold layer
  push_cast
  field_simp
  ring

theorem causal {p q : ℕ → Site} {s t x y : ℝ} (hst : s < t)
    (hp : Tendsto (fun n => (mesh n (p n)).swap) atTop (𝓝 (s,x)))
    (hq : Tendsto (fun n => (mesh n (q n)).swap) atTop (𝓝 (t,y))) :
    ∀ᶠ n in atTop, p n ≤ q n ∧ (mesh n (p n)).2 < (mesh n (q n)).2 := by
  have hp₁ : Tendsto (fun n => (mesh n (p n)).2) atTop (𝓝 s) := hp.fst_nhds
  have hp₂ : Tendsto (fun n => 2 / unitHeight n * (mesh n (p n)).1) atTop (𝓝 0) := by
    have h := error_zero.mul hp.snd_nhds
    rw [zero_mul] at h
    exact h
  have hq₁ : Tendsto (fun n => (mesh n (q n)).2) atTop (𝓝 t) := hq.fst_nhds
  have hq₂ : Tendsto (fun n => 2 / unitHeight n * (mesh n (q n)).1) atTop (𝓝 0) := by
    have h := error_zero.mul hq.snd_nhds
    rw [zero_mul] at h
    exact h
  filter_upwards [hp₁.eventually_lt hq₁ hst,
    (hp₁.add hp₂).eventually_lt (hq₁.add hq₂) (by simpa using hst),
    (hp₁.sub hp₂).eventually_lt (hq₁.sub hq₂) (by simpa using hst)] with n ht h₁ h₂
  rw [plus,plus,div_lt_div_iff_of_pos_right (scale_pos n), mul_lt_mul_iff_right₀ (by norm_num : (0:ℝ)<2)] at h₁
  rw [minus,minus,div_lt_div_iff_of_pos_right (scale_pos n), mul_lt_mul_iff_right₀ (by norm_num : (0:ℝ)<2)] at h₂
  exact ⟨⟨by exact_mod_cast h₁.le,by exact_mod_cast h₂.le⟩,ht⟩

variable {k m : ℕ} (h : PackedWedge k) (t : Positive) (ξ a : Fin m → ℝ)

theorem all_pairs :
    ∀ᶠ n in atTop, ∀ i l, fromPeak h n i ≤ toObservation h n t (ξ l) (a l) ∧
      (mesh n (fromPeak h n i)).2 < (mesh n (toObservation h n t (ξ l) (a l))).2 :=
  eventually_all.mpr fun i => eventually_all.mpr fun l =>
    causal t.property (peak_limit h i) (observation_limit h t (ξ l) (a l))

theorem finite_event (e : Environment) (hξ : Function.Injective ξ) :
    ∀ᶠ n in atTop, packedCdf h (spacing n) t ξ a =
      (e.law : Measure Noise).real {ω | ∀ i l,
        bothHeight ω (fromPeak h n i) (toObservation h n t (ξ l) (a l)) ≤ 2 * N n * t.val} := by
  filter_upwards [spacing_limit.eventually (packed_labels_eventually h t ξ a hξ),
    all_pairs h t ξ a] with n hj hf
  obtain ⟨j,hj⟩ := hj
  rw [← physical_time n t]
  exact translated_probability h (spacing n) e t ξ a j hj (fun i l => (hf i l).1)

end KSZ.Unconditional.Particles

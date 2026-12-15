import KSZ.Scales

/-!
# Geometry of the conditional quantiles

Convexity in exponential coordinates gives an exact criterion for equality
in the midpoint inequality in the original coordinates. We then obtain convexity
on the full support interval by a maximum principle on every line segment.
-/

noncomputable section
namespace KSZ.Model.Boundary

variable {b : Boundary} {r : Rule} {u v w : ℝ}

/-- In exponential coordinates, put the chord at the geometric mean of
its abscissae. Writing q and p for the ratios of square roots of
abscissae and ordinates, respectively, leaves the factor (p-1)(q-p). -/
private theorem midpoint_strict (h : b.PC r) (hu : u ∈ Set.Ioo (0:ℝ) 1)
    (hv : v ∈ b.I) (hw : w ∈ b.I) (hlo : r.θ u v < r.θ u w)
    (hhi : r.θ u w - r.θ u v < w-v) :
    2 * r.θ u ((v+w)/2) < r.θ u v + r.θ u w := by
  obtain ⟨γ, hγ, hc⟩ := h.convex
  let J := (fun z => Real.exp (γ*z)) '' b.I
  let F := fun z => Real.exp (γ * r.θ u (Real.log z / γ))
  have hF : ConvexOn ℝ J F := (hc u hu).2
  have hval (z : ℝ) : F (Real.exp (γ*z)) = Real.exp (γ * r.θ u z) := by
    unfold F
    rw [Real.log_exp, mul_div_cancel_left₀ _ hγ.ne']
  let p := Real.exp (γ * ((r.θ u w - r.θ u v)/2))
  let q := Real.exp (γ * ((w-v)/2))
  have hp : 1 < p := Real.one_lt_exp_iff.mpr (mul_pos hγ (by linarith))
  have hpq : p < q := Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (by linarith) hγ)
  have hq : 0 < q := Real.exp_pos _
  have hd : 0 < q + 1 := by positivity
  have hsum : q/(q+1) + 1/(q+1) = 1 := by
    rw [← add_div, div_self hd.ne']
  have chord := hF.2 (show Real.exp (γ*v) ∈ J from ⟨v, hv, rfl⟩)
    (show Real.exp (γ*w) ∈ J from ⟨w, hw, rfl⟩)
    (div_pos hq hd).le (div_pos one_pos hd).le hsum
  simp only [smul_eq_mul] at chord
  have halves (a d : ℝ) :
      Real.exp (γ * ((a+d)/2)) = Real.exp (γ*a) * Real.exp (γ*((d-a)/2)) ∧
      Real.exp (γ*d) = Real.exp (γ*a) * Real.exp (γ*((d-a)/2)) * Real.exp (γ*((d-a)/2)) := by
    constructor <;> simp only [← Real.exp_add] <;> congr 1 <;> ring
  have hmid : q/(q+1) * Real.exp (γ*v) + 1/(q+1) * Real.exp (γ*w) =
      Real.exp (γ * ((v+w)/2)) := by
    rw [(halves v w).1, (halves v w).2]
    change _ + _ * (Real.exp (γ*v) * q * q) = Real.exp (γ*v) * q
    field_simp
    ring
  rw [hmid, hval, hval, hval] at chord
  have he : Real.exp (γ * r.θ u ((v+w)/2)) <
      Real.exp (γ * ((r.θ u v + r.θ u w)/2)) := by
    refine chord.trans_lt ?_
    obtain ⟨hm, hw'⟩ := halves (r.θ u v) (r.θ u w)
    rw [hm, hw', div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_lt_iff₀ hd]
    linarith only [mul_pos (Real.exp_pos (γ * r.θ u v))
      (mul_pos (sub_pos.mpr hp) (sub_pos.mpr hpq))]
  have hm := (mul_lt_mul_iff_right₀ hγ).mp (Real.exp_lt_exp.mp he)
  linarith

private theorem midpoint_ordered (h : b.PC r) (hu : u ∈ Set.Ioo (0:ℝ) 1)
    (hv : v ∈ b.I) (hw : w ∈ b.I) (hvw : v ≤ w) :
    2 * r.θ u ((v+w)/2) ≤ r.θ u v + r.θ u w ∧
    (2 * r.θ u ((v+w)/2) = r.θ u v + r.θ u w ↔
      r.θ u v = r.θ u w ∨ r.θ u v - v = r.θ u w - w) := by
  have hv' : v ≤ (v+w)/2 := by linarith
  have hw' : (v+w)/2 ≤ w := by linarith
  have hm := h.interval.out hv hw ⟨hv', hw'⟩
  have hleft := h.monoLip u hu _ hv _ hm hv'
  have hright := h.monoLip u hu _ hm _ hw hw'
  obtain ⟨ha, hd⟩ := h.monoLip u hu _ hv _ hw hvw
  rcases (sub_nonneg.mp ha).eq_or_lt with h0 | h0
  · have he : 2 * r.θ u ((v+w)/2) = r.θ u v + r.θ u w := by linarith
    exact ⟨he.le, fun _ => Or.inl h0, fun _ => he⟩
  rcases hd.eq_or_lt with h1 | h1
  · have he : 2 * r.θ u ((v+w)/2) = r.θ u v + r.θ u w := by linarith
    exact ⟨he.le, fun _ => Or.inr (by linarith), fun _ => he⟩
  have hs := midpoint_strict h hu hv hw h0 h1
  exact ⟨hs.le, fun he => (hs.ne he).elim, fun ho => by rcases ho with he | he <;> linarith⟩

theorem PC.midpoint_le (h : b.PC r) (hu : u ∈ Set.Ioo (0:ℝ) 1)
    (hv : v ∈ b.I) (hw : w ∈ b.I) :
    2 * r.θ u ((v+w)/2) ≤ r.θ u v + r.θ u w := by
  rcases le_total v w with hle | hle
  · exact (midpoint_ordered h hu hv hw hle).1
  · rw [add_comm v w, add_comm (r.θ u v)]
    exact (midpoint_ordered h hu hw hv hle).1

/-- Equality holds precisely when the endpoint slope is zero or one
(including the coincident-endpoint case). -/
theorem PC.midpoint_eq_iff (h : b.PC r) (hu : u ∈ Set.Ioo (0:ℝ) 1)
    (hv : v ∈ b.I) (hw : w ∈ b.I) :
    2 * r.θ u ((v+w)/2) = r.θ u v + r.θ u w ↔
      r.θ u v = r.θ u w ∨ r.θ u v - v = r.θ u w - w := by
  rcases le_total v w with hle | hle
  · exact (midpoint_ordered h hu hv hw hle).2
  · rw [add_comm v w, add_comm (r.θ u v), (midpoint_ordered h hu hw hv hle).2]
    exact or_congr eq_comm eq_comm

theorem PC.continuousOn (h : b.PC r) (hu : u ∈ Set.Ioo (0:ℝ) 1) :
    ContinuousOn (r.θ u) b.I := by
  apply LipschitzOnWith.continuousOn (K := 1)
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  rcases le_total x y with hle | hle
  · obtain ⟨ha, hd⟩ := h.monoLip u hu _ hx _ hy hle
    rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg ha, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hd
  · obtain ⟨ha, hd⟩ := h.monoLip u hu _ hy _ hx hle
    rw [abs_of_nonneg ha, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hd

/-- The maximum of a continuous midpoint-convex function on [0,1]
vanishing at the endpoints is nonpositive. A maximizer is the midpoint
of a segment with one endpoint at 0 or 1. -/
private theorem midpoint_max {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 1))
    (h₀ : g 0 = 0) (h₁ : g 1 = 0)
    (hm : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1, 2 * g ((x+y)/2) ≤ g x + g y) :
    ∀ x ∈ Set.Icc (0:ℝ) 1, g x ≤ 0 := by
  obtain ⟨t, ht, ht'⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) hg
  have hmax := isMaxOn_iff.mp ht'
  intro x hx
  refine (hmax x hx).trans ?_
  rcases le_total (2*t) 1 with hlo | hhi
  · have hmem : 2*t ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [ht.1], hlo⟩
    have h := hm 0 (Set.left_mem_Icc.mpr zero_le_one) _ hmem
    rw [show (0 + 2*t)/2 = t by ring, h₀] at h
    linarith [hmax _ hmem]
  · have hmem : 2*t - 1 ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
    have h := hm 1 (Set.right_mem_Icc.mpr zero_le_one) _ hmem
    rw [show (1 + (2*t - 1))/2 = t by ring, h₁] at h
    linarith [hmax _ hmem]

/-- Ordinary convexity of the conditional quantile follows from PC. -/
theorem PC.convexOn (h : b.PC r) (hu : u ∈ Set.Ioo (0:ℝ) 1) :
    ConvexOn ℝ b.I (r.θ u) := by
  have hc : Convex ℝ b.I := h.interval.convex
  refine ⟨hc, ?_⟩
  intro x hx y hy a d ha hd had
  let p := fun t : ℝ => t*x + (1-t)*y
  let g := fun t : ℝ => r.θ u (p t) - (t * r.θ u x + (1-t) * r.θ u y)
  have hp : Set.MapsTo p (Set.Icc 0 1) b.I := by
    intro t ht
    exact hc hx hy ht.1 (sub_nonneg.mpr ht.2) (by ring)
  have hg : ContinuousOn g (Set.Icc 0 1) := by
    have hp' : Continuous p := by unfold p; fun_prop
    exact ((h.continuousOn hu).comp hp'.continuousOn hp).sub (by fun_prop)
  have hm (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      2 * g ((s+t)/2) ≤ g s + g t := by
    unfold g
    rw [show p ((s+t)/2) = (p s + p t)/2 by unfold p; ring]
    linarith only [h.midpoint_le hu (hp hs) (hp ht)]
  have hle := midpoint_max hg (by simp [g, p]) (by simp [g, p]) hm a ⟨ha, by linarith⟩
  simp only [smul_eq_mul, show d = 1-a by linarith]
  exact sub_nonpos.mp hle

end KSZ.Model.Boundary

import KSZ.Model

/-!
Rounding first the layer, then the station in the moving frame.
The formulas apply to negative times and negative initial positions.
-/

open Filter Topology
noncomputable section
namespace KSZ.Model

def rk (n : ℕ) (t : ℝ) : ℤ := ⌊N n * t⌋

def ri (c : Scales) (n : ℕ) (t x : ℝ) : ℤ := ⌊station c n (rk n t) x⌋

def loc (c : Scales) (n : ℕ) (t x : ℝ) : ℝ × ℝ :=
  ((rk n t : ℝ) / N n, ((ri c n t x : ℝ) - c.v * rk n t) / space c n)

private lemma npos (n : ℕ) : 0 < N n := by unfold N; positivity

private lemma spos (c : Scales) (n : ℕ) : 0 < space c n :=
  mul_pos c.hb (Real.rpow_pos_of_pos (npos n) _)

private lemma nlim : Tendsto N atTop atTop :=
  tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop

private lemma slim (c : Scales) : Tendsto (space c) atTop atTop :=
  Tendsto.const_mul_atTop c.hb
    ((tendsto_rpow_atTop (show (0:ℝ) < 2/3 by norm_num)).comp nlim)

/-- The error from a floor has size less than one even when the origin
of the spatial mesh depends on the time rounding. -/
private lemma floor_lim {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hta : Tendsto a atTop atTop)
    (b : ℕ → ℝ) (x : ℝ) :
    Tendsto (fun n => ((⌊b n + a n * x⌋ : ℝ) - b n) / a n) atTop (𝓝 x) := by
  have hl : Tendsto (fun n => x - 1 / a n) atTop (𝓝 x) := by
    simpa only [Pi.inv_apply, one_div, sub_zero] using
      (tendsto_const_nhds (x := x)).sub hta.inv_tendsto_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds ?_ ?_
  · intro n
    apply (le_div_iff₀ (ha n)).mpr
    rw [sub_mul, one_div_mul_cancel (ha n).ne']
    linarith [Int.lt_floor_add_one (b n + a n*x)]
  · intro n
    apply (div_le_iff₀ (ha n)).mpr
    linarith [Int.floor_le (b n + a n*x)]

theorem loc_lim (c : Scales) (t x : ℝ) :
    Tendsto (fun n => loc c n t x) atTop (𝓝 (t,x)) := by
  have ht : Tendsto (fun n => (rk n t : ℝ) / N n) atTop (𝓝 t) := by
    simpa only [zero_add, sub_zero, rk] using floor_lim npos nlim (fun _ => 0) t
  exact ht.prodMk_nhds (floor_lim (spos c) (slim c) (fun n => c.v * rk n t) x)

/-- Transverse fluctuations have smaller order than a macroscopic layer gap. -/
theorem space_ratio (c : Scales) :
    Tendsto (fun n => space c n / N n) atTop (𝓝 0) := by
  have h := ((tendsto_rpow_neg_atTop (show (0:ℝ) < 1/3 by norm_num)).comp
    nlim).const_mul c.β
  rw [mul_zero] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  change c.β * (N n) ^ (-(1/3) : ℝ) = c.β * (N n)^(2/3 : ℝ) / N n
  rw [show -(1/3 : ℝ) = (2/3 : ℝ)-1 by norm_num, Real.rpow_sub (npos n),
    Real.rpow_one, mul_div_assoc]

/-- Uniformly on bounded space windows with a fixed time separation,
all interpolation vertices are reachable. The distance-one tests include
both neighbors in each coordinate, at their own moving spatial origins. -/
theorem feasible_window (c : Scales) {b : ℝ} (hb : 0 < b) (R : ℝ) :
    ∀ᶠ n in atTop, ∀ s t x y : ℝ, b ≤ t-s → |x| ≤ R → |y| ≤ R →
      ∀ k l i j : ℤ, |(k : ℝ) - N n * s| ≤ 1 → |(l : ℝ) - N n * t| ≤ 1 →
        |(i : ℝ) - station c n k x| ≤ 1 → |(j : ℝ) - station c n l y| ≤ 1 →
        k < l ∧ i ≤ j ∧ k-i ≤ l-j := by
  have hlim : Tendsto (fun n => (2 * R * space c n + 4) / N n) atTop (𝓝 0) := by
    have h := ((space_ratio c).const_mul (2*R)).add (nlim.inv_tendsto_atTop.const_mul 4)
    simpa only [Pi.inv_apply, add_mul, div_eq_mul_inv, mul_assoc,
      mul_zero, zero_add] using h
  have h₁ := hlim.eventually_lt_const (mul_pos c.hv.1 hb)
  have h₂ := hlim.eventually_lt_const (mul_pos (sub_pos.mpr c.hv.2) hb)
  filter_upwards [h₁,h₂] with n h₁ h₂ s t x y hst hx hy k l i j hk hl hi hj
  have hg : b * N n - 2 ≤ (l : ℝ) - k := by
    linarith [(abs_le.mp hk).2, (abs_le.mp hl).1, mul_le_mul_of_nonneg_left hst (npos n).le]
  have hsep : (i : ℝ) - j ≤ c.v*((k : ℝ)-l) + 2 * R * space c n + 2 := by
    unfold station at hi hj
    linarith [(abs_le.mp hi).2, (abs_le.mp hj).1,
      mul_le_mul_of_nonneg_left (abs_le.mp hx).2 (spos c n).le,
      mul_le_mul_of_nonneg_left (abs_le.mp hy).1 (spos c n).le]
  have hsep' : (j : ℝ) - i ≤ c.v*((l : ℝ)-k) + 2 * R * space c n + 2 := by
    unfold station at hi hj
    linarith [(abs_le.mp hj).2, (abs_le.mp hi).1,
      mul_le_mul_of_nonneg_left (abs_le.mp hy).2 (spos c n).le,
      mul_le_mul_of_nonneg_left (abs_le.mp hx).1 (spos c n).le]
  have hij : (i : ℝ) < j := by
    linarith [mul_le_mul_of_nonneg_left hg c.hv.1.le,
      (div_lt_iff₀ (npos n)).mp h₁, c.hv.2]
  have hv : (k : ℝ) - i < (l : ℝ) - j := by
    linarith [mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr c.hv.2.le),
      (div_lt_iff₀ (npos n)).mp h₂, c.hv.1]
  have hkl : (k : ℝ) < l := by linarith
  exact_mod_cast (show (k : ℝ) < l ∧ (i : ℝ) ≤ j ∧ (k : ℝ) - i ≤ (l : ℝ) - j from
    ⟨hkl,hij.le,hv.le⟩)

private lemma floor_error (z : ℝ) : |(⌊z⌋ : ℝ)-z| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [Int.lt_floor_add_one z, Int.floor_le z]

theorem feasible (c : Scales) {s t : ℝ} (h : s < t) (x y : ℝ) :
    ∀ᶠ n in atTop, rk n s < rk n t ∧ ri c n s x ≤ ri c n t y ∧
      rk n s - ri c n s x ≤ rk n t - ri c n t y := by
  filter_upwards [feasible_window c (sub_pos.mpr h) (max |x| |y|)] with n hn
  exact hn s t x y le_rfl (le_max_left _ _) (le_max_right _ _)
    (rk n s) (rk n t) (ri c n s x) (ri c n t y)
    (floor_error _) (floor_error _) (floor_error _) (floor_error _)

end KSZ.Model

import KSZ.Scales
import KSZ.Velocity
import KSZ.Curvature
import KSZ.Round
import KSZ.Work.LAT05
import KSZ.Work.LAT11

/-!
# Sharp compact parabolic estimate and fixed-cut refinement (§4.3, `LAT-13`)

Proves the sharp compact estimate `eq:sharp` and the two-fixed-cuts refinement of Lemma
`lem:scaled` (`ksz.tex:893-916, 935-969`) for the actual lattice `Model.grid`, canonical
scales `b.pcScales h`, and scale `N n = (n : ℝ) + 1`:

1. **Deterministic unit-parabola expansion (`shape_parabola_slab`, `shape_parabola_scaled`)**:
   combines `TiltWindow.cubic_tangent` at tilt `0` with the second identity of
   `Boundary.normalized` (`b.S^2 * c.β^2 / (2 * b.D * c.α) = 1`) to prove that the parabolic
   coefficient of `-(y - x)^2 / h` is **exactly `1`**, with explicit deterministic `O(m^(-1/3))`
   (or `O(|y - x|^3 / (h^2 * N^(1/3)))`) remainder.

2. **Fixed-cut refinement (`slab_fixed_cut_sharp`, `fixed_cut_slab_unit`, `fixed_cut_sharp`,
   `fixed_cut_rounded_sharp`)**: tilts directly between the centers of two spatial intervals of
   width `O(m^(2/3))` at two fixed (or rounded) time cuts so both intervals fit one `LAT11.box`
   with absolute box constants. Yields `|M_N + (y - x)^2 / h| ≤ C a h^(1/3) + o(1)` off
   probability `C exp(-c a)` with no logarithms and constants `C, c` independent of the cuts,
   interval locations, duration `h`, and slack `δ`. Exports both the slab-normalized unit-interval
   version (matching `CMP07.GridBoxes`) and the `ksz.tex:911-915` scaled-cut version.

3. **Sharp compact estimate (`compact_sharp`, `compact_sharp_origin`)**: uses a dyadic duration
   cover `m = 2^q` (`H = m / N`) with spatial cells of width `H^(2/3)` and temporal cells of width
   `H / (16 * (1 + R)) * min 1 (H^(2/3))`, retilting each valid cell pair at its center via
   `v_σ = v + β N^(-1/3) (y' - x') / (t' - s')`. Proves eventual feasibility and simultaneous
   control `|M_N + (y - x)^2 / h| ≤ C_T h^(1/3) (a + log₊(1/h) + log(2 + R)) + rem n` with
   deterministic `rem n → 0` uniform in endpoints and `C_T, c` independent of `R, ε` (and `c`
   independent of `T`). Exports the `[-1, 1]` origin-window specialization with unit slack
   (matching `CMP02.CompactSharp`).
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal Classical
open KSZ.Model KSZ.Work.LAT10 KSZ.Work.LAT11

noncomputable section

namespace KSZ.Work.LAT13

/-! ## Section 1: Tilt-zero identities and exact deterministic parabolic Taylor expansion -/

private theorem npos (n : ℕ) : 0 < N n := by unfold N; positivity

private theorem nlim : Tendsto N atTop atTop :=
  tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop

private theorem measure_le_ofReal_of_measureReal_le {μ : Measure Noise} [IsProbabilityMeasure μ]
    {A : Set Noise} {B : ℝ} (h : μ.real A ≤ B) :
    μ A ≤ ENNReal.ofReal B := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ A)]
  exact ENNReal.ofReal_le_ofReal (by simpa only [measureReal_def] using h)

private theorem tilt_zero_eq {b : Boundary} (h0 : b.TiltDomain 0) :
    b.tilt h0 = b := by
  cases b
  simp only [Boundary.tilt, neg_zero]
  congr 1 <;> exact Subtype.ext (expTilt_zero _)

/-- Inside a `TiltWindow` containing a symmetric interval `[-δ, δ] ⊆ Ioo J.lo J.hi`, any velocity
within `η_vel` of `b.v` has its unique inverse tilt `J.tilt v_σ ∈ Icc (-δ) δ` with
`b.velocity (J.tilt v_σ) = v_σ`. -/
private theorem exists_vel_radius {b : Boundary} {r : Rule} (J : TiltWindow b r) {δ : ℝ}
    (hδ : 0 < δ) (hδ_sub : Icc (-δ) δ ⊆ Ioo J.lo J.hi) :
    ∃ η_vel > 0, ∀ v_σ : ℝ, |v_σ - b.v| ≤ η_vel →
      J.tilt v_σ ∈ Icc (-δ) δ ∧ b.velocity (J.tilt v_σ) = v_σ := by
  have hanti := J.pc.velocity_strictAntiOn
  have h0_mem : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith only [hδ], by linarith only [hδ]⟩
  have hdom_neg : b.TiltDomain (-δ) := J.inside _ (Ioo_subset_Icc_self (hδ_sub (left_mem_Icc.mpr (by linarith only [hδ]))))
  have hdom_pos : b.TiltDomain δ := J.inside _ (Ioo_subset_Icc_self (hδ_sub (right_mem_Icc.mpr (by linarith only [hδ]))))
  have hdom_0 : b.TiltDomain 0 := J.inside _ (Ioo_subset_Icc_self (hδ_sub h0_mem))
  have hv_pos_lt : b.velocity δ < b.v := by
    rw [← b.velocity_zero]
    exact hanti hdom_0 hdom_pos hδ
  have hv_lt_neg : b.v < b.velocity (-δ) := by
    rw [← b.velocity_zero]
    exact hanti hdom_neg hdom_0 (neg_lt_zero.mpr hδ)
  let η_vel : ℝ := min (b.v - b.velocity δ) (b.velocity (-δ) - b.v)
  have hη_pos : 0 < η_vel := lt_min (sub_pos.mpr hv_pos_lt) (sub_pos.mpr hv_lt_neg)
  refine ⟨η_vel, hη_pos, fun v_σ hv => ?_⟩
  have hv_lo : b.velocity δ ≤ v_σ := by
    have h1 := (abs_le.mp hv).1
    have h2 : η_vel ≤ b.v - b.velocity δ := min_le_left _ _
    linarith only [h1, h2]
  have hv_hi : v_σ ≤ b.velocity (-δ) := by
    have h1 := (abs_le.mp hv).2
    have h2 : η_vel ≤ b.velocity (-δ) - b.v := min_le_right _ _
    linarith only [h1, h2]
  have hv_hi_J : b.velocity J.hi ≤ b.velocity δ :=
    (J.velocity_mem (Ioo_subset_Icc_self (hδ_sub (right_mem_Icc.mpr (by linarith only [hδ]))))).1
  have hv_lo_J : b.velocity (-δ) ≤ b.velocity J.lo :=
    (J.velocity_mem (Ioo_subset_Icc_self (hδ_sub (left_mem_Icc.mpr (by linarith only [hδ]))))).2
  have hv_in : v_σ ∈ Icc (b.velocity J.hi) (b.velocity J.lo) :=
    ⟨hv_hi_J.trans hv_lo, hv_hi.trans hv_lo_J⟩
  have hveq : b.velocity (J.tilt v_σ) = v_σ := J.velocity_tilt_of_mem hv_in
  have hdom_s : b.TiltDomain (J.tilt v_σ) := J.inside _ (J.tilt_mem v_σ)
  have hs_lo : -δ ≤ J.tilt v_σ := by
    by_contra hlt
    have := hanti hdom_s hdom_neg (not_le.mp hlt)
    linarith only [this, hveq, hv_hi]
  have hs_hi : J.tilt v_σ ≤ δ := by
    by_contra hlt
    have := hanti hdom_pos hdom_s (not_le.mp hlt)
    linarith only [this, hveq, hv_lo]
  exact ⟨⟨hs_lo, hs_hi⟩, hveq⟩

/-- **Deterministic unit-parabola expansion in slab units**: for any `TiltWindow` around `0`
and canonical scales `c = b.pcScales J.pc`, there exist `C_cub > 0` and `r_cub > 0` such that
whenever `m > 0`, `x_slab, y_slab` are the moving-frame coordinates in slab units
`c.β * m^(2/3)`, and `|dx / m - b.v| < r_cub`,
`|(J.shape dx (m - dx) - J.plane 0 dx (m - dx)) / (c.α * m^(1/3)) + (x_slab - y_slab)^2| ≤
  (C_cub * c.β^3 / c.α) * |y_slab - x_slab|^3 / m^(1/3)`.
The coefficient of `(x_slab - y_slab)^2` is exactly `1` by `Boundary.normalized`. -/
theorem shape_parabola_slab {b : Boundary} {r : Rule} (J : TiltWindow b r)
    (h0 : 0 ∈ Ioo J.lo J.hi) :
    let c := b.pcScales J.pc
    ∃ C_cub > 0, ∃ r_cub > 0,
      ∀ (k i l j : ℤ), k < l →
        let m : ℝ := (l : ℝ) - (k : ℝ)
        let dx : ℝ := (j : ℝ) - (i : ℝ)
        let x_slab : ℝ := ((i : ℝ) - c.v * (k : ℝ)) / (c.β * m ^ (2 / 3 : ℝ))
        let y_slab : ℝ := ((j : ℝ) - c.v * (l : ℝ)) / (c.β * m ^ (2 / 3 : ℝ))
        |dx / m - b.v| < r_cub →
        |(J.shape dx (m - dx) - J.plane 0 dx (m - dx)) / (c.α * m ^ (1 / 3 : ℝ)) +
            (x_slab - y_slab) ^ 2| ≤
          (C_cub * c.β ^ 3 / c.α) * |y_slab - x_slab| ^ 3 / m ^ (1 / 3 : ℝ) := by
  intro c
  obtain ⟨C_cub, hC_cub, h_ev⟩ := J.cubic_tangent h0
  rw [b.velocity_zero] at h_ev
  obtain ⟨r_cub, hr_cub, hball⟩ := Metric.mem_nhds_iff.mp h_ev
  have hd_eq : b.tilt (J.inside 0 (Ioo_subset_Icc_self h0)) = b := tilt_zero_eq _
  have hnorm : b.S ^ 2 * c.β ^ 2 / (2 * b.D * c.α) = 1 :=
    (b.normalized J.pc.C3_pos 0 0).2.1
  refine ⟨C_cub, hC_cub, r_cub, hr_cub, fun k i l j hkl => ?_⟩
  intro m dx x_slab y_slab hρ_close
  have hm_pos : 0 < m := by
    have : (k : ℝ) < (l : ℝ) := by exact_mod_cast hkl
    dsimp [m]; linarith only [this]
  have hm13_pos : 0 < m ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hm_pos _
  have hm23_pos : 0 < m ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hm_pos _
  have hαm_pos : 0 < c.α * m ^ (1 / 3 : ℝ) := mul_pos c.ha hm13_pos
  have hβm_pos : 0 < c.β * m ^ (2 / 3 : ℝ) := mul_pos c.hb hm23_pos
  have hcub := hball (by simpa [Metric.mem_ball, Real.dist_eq] using hρ_close)
  rw [hd_eq] at hcub
  -- Express `dx / m - b.v` in terms of `y_slab - x_slab`.
  have hρ_sub : dx / m - b.v = c.β * (y_slab - x_slab) / m ^ (1 / 3 : ℝ) := by
    have hnum : dx - b.v * m = (y_slab - x_slab) * (c.β * m ^ (2 / 3 : ℝ)) := by
      have hx : ((i : ℝ) - c.v * (k : ℝ)) = x_slab * (c.β * m ^ (2 / 3 : ℝ)) :=
        (div_eq_iff hβm_pos.ne').mp rfl
      have hy : ((j : ℝ) - c.v * (l : ℝ)) = y_slab * (c.β * m ^ (2 / 3 : ℝ)) :=
        (div_eq_iff hβm_pos.ne').mp rfl
      have hv_eq : c.v = b.v := rfl
      dsimp [m, dx]; rw [← hv_eq]
      linarith only [hx, hy]
    have hm_split : m ^ (2 / 3 : ℝ) * m ^ (1 / 3 : ℝ) = m := by
      rw [← Real.rpow_add hm_pos]; norm_num
    calc
      dx / m - b.v = (dx - b.v * m) / m := by field_simp [hm_pos.ne']
      _ = (y_slab - x_slab) * (c.β * m ^ (2 / 3 : ℝ)) / m := by rw [hnum]
      _ = c.β * (y_slab - x_slab) / m ^ (1 / 3 : ℝ) := by
        rw [div_eq_div_iff hm_pos.ne' hm13_pos.ne']
        calc
          (y_slab - x_slab) * (c.β * m ^ (2 / 3 : ℝ)) * m ^ (1 / 3 : ℝ)
              = c.β * (y_slab - x_slab) * (m ^ (2 / 3 : ℝ) * m ^ (1 / 3 : ℝ)) := by ring
          _ = c.β * (y_slab - x_slab) * m := by rw [hm_split]
  -- Exact quadratic coefficient identity: `m / (c.α * m^(1/3)) * (S^2/(2D)) * (dx/m - b.v)^2 = (x_slab - y_slab)^2`.
  have hquad_eq :
      m / (c.α * m ^ (1 / 3 : ℝ)) * (b.S ^ 2 / (2 * b.D) * (dx / m - b.v) ^ 2) =
        (x_slab - y_slab) ^ 2 := by
    rw [hρ_sub]
    have hm_pow : (m ^ (1 / 3 : ℝ)) ^ 3 = m := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]; norm_num
    have hD_pos : 0 < b.D := b.D_pos J.pc.C3_pos
    have h1 : m / (c.α * m ^ (1 / 3 : ℝ)) *
        (b.S ^ 2 / (2 * b.D) * (c.β * (y_slab - x_slab) / m ^ (1 / 3 : ℝ)) ^ 2) =
        (b.S ^ 2 * c.β ^ 2 / (2 * b.D * c.α)) * (m / (m ^ (1 / 3 : ℝ)) ^ 3) * (x_slab - y_slab) ^ 2 := by
      field_simp [hm13_pos.ne', hD_pos.ne', c.ha.ne']
      ring
    rw [h1, hnorm, hm_pow, div_self hm_pos.ne', one_mul, one_mul]
  -- Scale `hcub` by `m / (c.α * m^(1/3))`.
  have hscale_pos : 0 < m / (c.α * m ^ (1 / 3 : ℝ)) := div_pos hm_pos hαm_pos
  have hscaled := mul_le_mul_of_nonneg_left hcub hscale_pos.le
  rw [← abs_of_pos hscale_pos, ← abs_mul, abs_of_pos hscale_pos] at hscaled
  have hlhs :
      m / (c.α * m ^ (1 / 3 : ℝ)) *
          (J.phi (dx / m) - J.plane 0 (dx / m) (1 - dx / m) + b.S ^ 2 / (2 * b.D) * (dx / m - b.v) ^ 2) =
        (J.shape dx (m - dx) - J.plane 0 dx (m - dx)) / (c.α * m ^ (1 / 3 : ℝ)) +
          (x_slab - y_slab) ^ 2 := by
    rw [mul_add, hquad_eq, J.shape_scale dx hm_pos, J.plane_scale 0 dx hm_pos]
    field_simp [hαm_pos.ne']
  have hrhs :
      m / (c.α * m ^ (1 / 3 : ℝ)) * (C_cub * |dx / m - b.v| ^ 3) =
        (C_cub * c.β ^ 3 / c.α) * |y_slab - x_slab| ^ 3 / m ^ (1 / 3 : ℝ) := by
    rw [hρ_sub, abs_div, abs_mul, abs_of_pos c.hb, abs_of_pos hm13_pos]
    have hm_pow : (m ^ (1 / 3 : ℝ)) ^ 3 = m := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]; norm_num
    calc
      m / (c.α * m ^ (1 / 3 : ℝ)) * (C_cub * (c.β * |y_slab - x_slab| / m ^ (1 / 3 : ℝ)) ^ 3)
          = (C_cub * c.β ^ 3 / c.α) * |y_slab - x_slab| ^ 3 / m ^ (1 / 3 : ℝ) *
              (m / (m ^ (1 / 3 : ℝ)) ^ 3) := by
        field_simp [c.ha.ne', hm13_pos.ne']
      _ = (C_cub * c.β ^ 3 / c.α) * |y_slab - x_slab| ^ 3 / m ^ (1 / 3 : ℝ) := by
        rw [hm_pow, div_self hm_pos.ne', mul_one]
  rw [hlhs, hrhs] at hscaled
  exact hscaled

/-- **Deterministic unit-parabola expansion in `N`-scaled grid units**:
for `c = b.pcScales J.pc`, `n : ℕ`, `k < l`, `h_dur = (l - k) / N n`,
`x = (i - c.v * k) / space c n`, `y = (j - c.v * l) / space c n`, whenever `|dx / m - b.v| < r_cub`,
`|(J.shape dx dy - J.plane 0 dx dy) / vertical c n + (y - x)^2 / h_dur| ≤
  (C_cub * c.β^3 / c.α) * |y - x|^3 / (h_dur^2 * (N n)^(1/3))`. -/
theorem shape_parabola_scaled {b : Boundary} {r : Rule} (J : TiltWindow b r)
    (h0 : 0 ∈ Ioo J.lo J.hi) :
    let c := b.pcScales J.pc
    ∃ C_cub > 0, ∃ r_cub > 0,
      ∀ (n : ℕ) (k i l j : ℤ), k < l →
        let m : ℝ := (l : ℝ) - (k : ℝ)
        let dx : ℝ := (j : ℝ) - (i : ℝ)
        let h_dur : ℝ := m / N n
        let x : ℝ := ((i : ℝ) - c.v * (k : ℝ)) / space c n
        let y : ℝ := ((j : ℝ) - c.v * (l : ℝ)) / space c n
        |dx / m - b.v| < r_cub →
        |(J.shape dx (m - dx) - J.plane 0 dx (m - dx)) / vertical c n +
            (y - x) ^ 2 / h_dur| ≤
          (C_cub * c.β ^ 3 / c.α) * |y - x| ^ 3 / (h_dur ^ 2 * (N n) ^ (1 / 3 : ℝ)) := by
  intro c
  obtain ⟨C_cub, hC_cub, r_cub, hr_cub, hslab⟩ := shape_parabola_slab J h0
  refine ⟨C_cub, hC_cub, r_cub, hr_cub, fun n k i l j hkl => ?_⟩
  intro m dx h_dur x y hρ_close
  have hn_pos : 0 < N n := npos n
  have hm_pos : 0 < m := by
    have : (k : ℝ) < (l : ℝ) := by exact_mod_cast hkl
    dsimp [m]; linarith only [this]
  have hh_pos : 0 < h_dur := div_pos hm_pos hn_pos
  have hh13_pos : 0 < h_dur ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hh_pos _
  have hh23_pos : 0 < h_dur ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hh_pos _
  have hN13_pos : 0 < (N n) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hn_pos _
  have hm13_pos : 0 < m ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hm_pos _
  have hm23_pos : 0 < m ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hm_pos _
  have hN23_pos : 0 < (N n) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hn_pos _
  let x_slab : ℝ := ((i : ℝ) - c.v * (k : ℝ)) / (c.β * m ^ (2 / 3 : ℝ))
  let y_slab : ℝ := ((j : ℝ) - c.v * (l : ℝ)) / (c.β * m ^ (2 / 3 : ℝ))
  have hbd := mul_le_mul_of_nonneg_left (hslab k i l j hkl hρ_close) hh13_pos.le
  rw [← abs_of_pos hh13_pos, ← abs_mul, abs_of_pos hh13_pos] at hbd
  have hα_rel : h_dur ^ (1 / 3 : ℝ) / (c.α * m ^ (1 / 3 : ℝ)) = 1 / vertical c n := by
    unfold vertical
    have hh13 : h_dur ^ (1 / 3 : ℝ) = m ^ (1 / 3 : ℝ) / (N n) ^ (1 / 3 : ℝ) :=
      Real.div_rpow hm_pos.le hn_pos.le _
    rw [hh13]; field_simp [c.ha.ne', hm13_pos.ne', hN13_pos.ne']
  have hxy_rel : y_slab - x_slab = (y - x) / h_dur ^ (2 / 3 : ℝ) := by
    have hsp : space c n = c.β * (N n) ^ (2 / 3 : ℝ) := rfl
    have hh23 : h_dur ^ (2 / 3 : ℝ) = m ^ (2 / 3 : ℝ) / (N n) ^ (2 / 3 : ℝ) :=
      Real.div_rpow hm_pos.le hn_pos.le _
    dsimp [x_slab, y_slab, x, y]
    rw [hsp, hh23]
    field_simp [c.hb.ne', hm23_pos.ne', hN23_pos.ne']
  have hhh : (h_dur ^ (2 / 3 : ℝ)) ^ 2 = h_dur * h_dur ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hh_pos.le,
      ← Real.rpow_one_add' hh_pos.le (by norm_num)]
    norm_num
  have hhh3 : (h_dur ^ (2 / 3 : ℝ)) ^ 3 = h_dur ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hh_pos.le, ← Real.rpow_natCast]
    norm_num
  have hlhs :
      h_dur ^ (1 / 3 : ℝ) *
          ((J.shape dx (m - dx) - J.plane 0 dx (m - dx)) / (c.α * m ^ (1 / 3 : ℝ)) +
            (x_slab - y_slab) ^ 2) =
        (J.shape dx (m - dx) - J.plane 0 dx (m - dx)) / vertical c n + (y - x) ^ 2 / h_dur := by
    rw [mul_add, mul_div_left_comm, hα_rel, mul_one_div,
      show (x_slab - y_slab) ^ 2 = (y_slab - x_slab) ^ 2 by ring, hxy_rel, div_pow, hhh]
    field_simp [hh_pos.ne', hh13_pos.ne']
  have hrhs :
      h_dur ^ (1 / 3 : ℝ) *
          ((C_cub * c.β ^ 3 / c.α) * |y_slab - x_slab| ^ 3 / m ^ (1 / 3 : ℝ)) =
        (C_cub * c.β ^ 3 / c.α) * |y - x| ^ 3 / (h_dur ^ 2 * (N n) ^ (1 / 3 : ℝ)) := by
    rw [hxy_rel, abs_div, abs_of_pos hh23_pos, div_pow, hhh3]
    have hh13 : h_dur ^ (1 / 3 : ℝ) = m ^ (1 / 3 : ℝ) / (N n) ^ (1 / 3 : ℝ) :=
      Real.div_rpow hm_pos.le hn_pos.le _
    rw [hh13]
    field_simp [c.ha.ne', hm13_pos.ne', hN13_pos.ne', hh_pos.ne']
  rw [hlhs, hrhs] at hbd
  exact hbd

/-! ## Section 2: Fixed-cut refinement (slab-normalized and scaled versions) -/

/-- **Finite-`m` slab-unit fixed-cut sharp estimate**: for any `IN01.Source` and `h : b.PC r`,
there exist uniform constants `C > 0`, `c_exp > 0`, `C_rem > 0`, `η > 0` (independent of
environment, layers `k < l`, spatial origins `u, v`, and `a ≥ 1`) such that for any two lattice
layers `k < l` (`m = l - k ≥ 1`) and any spatial origins `u, v : ℝ` satisfying
`(b.pcScales h).β * (|v - u| + 2) / m^(1/3) < η`, outside an event of probability at most
`C * exp (-c_exp * a)`, every feasible pair `(k, i), (l, j)` with slab coordinates in
`[u, u + 2]` and `[v, v + 2]` satisfies
`|centeredHeight J 0 ω k i l j / (c.α * m^(1/3)) + (x_slab - y_slab)^2| ≤
  C * a + C_rem * (|v - u| + 2)^3 / m^(1/3)`. -/
theorem slab_fixed_cut_sharp (srcIn : IN01.Source) {b : Boundary} {r : Rule} (h : b.PC r) :
    let c := b.pcScales h
    ∃ (J : TiltWindow b r) (C c_exp C_rem η : ℝ),
      0 ∈ Ioo J.lo J.hi ∧ 0 < C ∧ 0 < c_exp ∧ 0 < C_rem ∧ 0 < η ∧
      ∀ (e : Environment) (k l : ℤ) (u v a : ℝ), k < l → 1 ≤ a →
        let m : ℝ := (l : ℝ) - (k : ℝ)
        c.β * (|v - u| + 2) / m ^ (1 / 3 : ℝ) < η →
        (e.law : Measure Noise).real
            {ω | ∃ i j : ℤ,
              Feasible k i l j ∧
              ((i : ℝ) - c.v * (k : ℝ)) / (c.β * m ^ (2 / 3 : ℝ)) ∈ Icc u (u + 2) ∧
              ((j : ℝ) - c.v * (l : ℝ)) / (c.β * m ^ (2 / 3 : ℝ)) ∈ Icc v (v + 2) ∧
              C * a + C_rem * (|v - u| + 2) ^ 3 / m ^ (1 / 3 : ℝ) <
                |centeredHeight J 0 ω k i l j / (c.α * m ^ (1 / 3 : ℝ)) +
                  (((i : ℝ) - c.v * (k : ℝ)) / (c.β * m ^ (2 / 3 : ℝ)) -
                    ((j : ℝ) - c.v * (l : ℝ)) / (c.β * m ^ (2 / 3 : ℝ))) ^ 2|} ≤
          C * Real.exp (-c_exp * a) := by
  intro c
  let C_box : ℝ := max 1 (2 * c.β)
  have hC_box : 0 < C_box := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨J, δ, C_b, c_b, h0, hδ, hδ_sub, hC_b, hc_b, hbox⟩ :=
    LAT11.box_around_zero srcIn h (c₀ := 1) (C₀ := C_box) zero_lt_one hC_box
  obtain ⟨η_vel, hη_vel, hvel⟩ := exists_vel_radius J hδ hδ_sub
  obtain ⟨C_tan, hC_tan, htan⟩ := J.shape_tangent_bound
  obtain ⟨C_cub, hC_cub, r_cub, hr_cub, hparab⟩ := shape_parabola_slab J h0
  let C : ℝ := max C_b (C_b / c.α + 4 * C_tan * c.β ^ 2 / c.α)
  let C_rem : ℝ := C_cub * c.β ^ 3 / c.α
  let η : ℝ := min η_vel r_cub
  have hC_pos : 0 < C := lt_of_lt_of_le hC_b (le_max_left _ _)
  have hC_rem_pos : 0 < C_rem := by dsimp [C_rem]; exact div_pos (mul_pos hC_cub (pow_pos c.hb 3)) c.ha
  have hη_pos : 0 < η := lt_min hη_vel hr_cub
  refine ⟨J, C, c_b, C_rem, η, h0, hC_pos, hc_b, hC_rem_pos, hη_pos,
    fun e k l u v a hkl ha => ?_⟩
  intro m hη_small
  have hm_ge1 : (1 : ℝ) ≤ m := by
    have : (k : ℝ) + 1 ≤ (l : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ l)
    dsimp [m]; linarith only [this]
  have hm_pos : 0 < m := zero_lt_one.trans_le hm_ge1
  have hm13_pos : 0 < m ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hm_pos _
  have hm23_pos : 0 < m ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hm_pos _
  have hαm_pos : 0 < c.α * m ^ (1 / 3 : ℝ) := mul_pos c.ha hm13_pos
  have hβm_pos : 0 < c.β * m ^ (2 / 3 : ℝ) := mul_pos c.hb hm23_pos
  -- Direct retilting between the centers of `[u, u+2]` and `[v, v+2]`.
  let v_σ : ℝ := c.v + c.β * (v - u) / m ^ (1 / 3 : ℝ)
  have hv_close : |v_σ - b.v| ≤ η_vel := by
    have hv_eq : c.v = b.v := rfl
    have h1 : |v_σ - b.v| = c.β * |v - u| / m ^ (1 / 3 : ℝ) := by
      dsimp [v_σ]; rw [hv_eq, add_sub_cancel_left, abs_div, abs_mul, abs_of_pos c.hb,
        abs_of_pos hm13_pos]
    have h2 : c.β * |v - u| / m ^ (1 / 3 : ℝ) ≤ c.β * (|v - u| + 2) / m ^ (1 / 3 : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only) c.hb.le) hm13_pos.le
    exact (h1.le.trans h2).trans (hη_small.le.trans (min_le_left _ _))
  obtain ⟨hσ_mem, hσ_vel⟩ := hvel v_σ hv_close
  let σ : ℝ := J.tilt v_σ
  let w₀ : ℝ := c.β * m ^ (2 / 3 : ℝ) * u - (v_σ - c.v) * (k : ℝ)
  let E_box : Set Noise :=
    {ω | ∃ k' i' l' j' : ℤ,
      InBox (b.velocity σ) (k : ℝ) w₀ (C_box * m) (C_box * m ^ (2 / 3 : ℝ)) k' i' ∧
      InBox (b.velocity σ) (k : ℝ) w₀ (C_box * m) (C_box * m ^ (2 / 3 : ℝ)) l' j' ∧
      Feasible k' i' l' j' ∧
      1 * m ≤ (l' : ℝ) - (k' : ℝ) ∧
      C_b * a * m ^ (1 / 3 : ℝ) < |centeredHeight J σ ω k' i' l' j'|}
  have hP_box : (e.law : Measure Noise).real E_box ≤ C_b * Real.exp (-c_b * a) :=
    hbox σ hσ_mem e (k : ℝ) w₀ m a hm_ge1 ha
  have hP_box' : (e.law : Measure Noise).real E_box ≤ C * Real.exp (-c_b * a) :=
    hP_box.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans hP_box'
  intro ω hω
  rcases hω with ⟨i, j, hfeas, hx_mem, hy_mem, hbad⟩
  let x_slab : ℝ := ((i : ℝ) - c.v * (k : ℝ)) / (c.β * m ^ (2 / 3 : ℝ))
  let y_slab : ℝ := ((j : ℝ) - c.v * (l : ℝ)) / (c.β * m ^ (2 / 3 : ℝ))
  -- Verify both endpoints lie in the single tilted moving box of widths `C_box * m`, `C_box * m^(2/3)`.
  have hm_split : m ^ (2 / 3 : ℝ) * m ^ (1 / 3 : ℝ) = m := by
    rw [← Real.rpow_add hm_pos]; norm_num
  have hshift_m : (v_σ - c.v) * m = c.β * m ^ (2 / 3 : ℝ) * (v - u) := by
    dsimp [v_σ]
    rw [add_sub_cancel_left, div_mul_eq_mul_div, div_eq_iff hm13_pos.ne']
    calc
      c.β * (v - u) * m = c.β * (v - u) * (m ^ (2 / 3 : ℝ) * m ^ (1 / 3 : ℝ)) := by rw [hm_split]
      _ = c.β * m ^ (2 / 3 : ℝ) * (v - u) * m ^ (1 / 3 : ℝ) := by ring
  have hwi : movingPos v_σ k i = w₀ + c.β * m ^ (2 / 3 : ℝ) * (x_slab - u) := by
    have hix : (i : ℝ) - c.v * (k : ℝ) = x_slab * (c.β * m ^ (2 / 3 : ℝ)) :=
      (div_eq_iff hβm_pos.ne').mp rfl
    unfold movingPos; dsimp [w₀]; linarith only [hix]
  have hwj : movingPos v_σ l j = w₀ + c.β * m ^ (2 / 3 : ℝ) * (y_slab - v) := by
    have hjy : (j : ℝ) - c.v * (l : ℝ) = y_slab * (c.β * m ^ (2 / 3 : ℝ)) :=
      (div_eq_iff hβm_pos.ne').mp rfl
    have hlk : (l : ℝ) = (k : ℝ) + m := by dsimp [m]; ring
    unfold movingPos; dsimp [w₀]
    rw [hlk]
    nlinarith only [hjy, hshift_m]
  have h2β_le : 2 * c.β ≤ C_box := le_max_right _ _
  have h1_le : (1 : ℝ) ≤ C_box := le_max_left _ _
  have hbox_k : InBox (b.velocity σ) (k : ℝ) w₀ (C_box * m) (C_box * m ^ (2 / 3 : ℝ)) k i := by
    rw [hσ_vel]
    refine ⟨⟨le_rfl, by nlinarith only [h1_le, hm_pos]⟩, ?_⟩
    rw [hwi]
    refine ⟨by nlinarith only [hx_mem.1, hβm_pos], ?_⟩
    have h1 : c.β * m ^ (2 / 3 : ℝ) * (x_slab - u) ≤ (2 * c.β) * m ^ (2 / 3 : ℝ) := by
      nlinarith only [hx_mem.2, hβm_pos]
    have h2 : (2 * c.β) * m ^ (2 / 3 : ℝ) ≤ C_box * m ^ (2 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_right h2β_le hm23_pos.le
    linarith only [h1, h2]
  have hbox_l : InBox (b.velocity σ) (k : ℝ) w₀ (C_box * m) (C_box * m ^ (2 / 3 : ℝ)) l j := by
    rw [hσ_vel]
    refine ⟨⟨by dsimp [m] at hm_pos; linarith only [hm_pos], ?_⟩, ?_⟩
    · have : (l : ℝ) - (k : ℝ) ≤ C_box * m := by dsimp [m]; nlinarith only [h1_le, hm_pos]
      linarith only [this]
    · rw [hwj]
      refine ⟨by nlinarith only [hy_mem.1, hβm_pos], ?_⟩
      have h1 : c.β * m ^ (2 / 3 : ℝ) * (y_slab - v) ≤ (2 * c.β) * m ^ (2 / 3 : ℝ) := by
        nlinarith only [hy_mem.2, hβm_pos]
      have h2 : (2 * c.β) * m ^ (2 / 3 : ℝ) ≤ C_box * m ^ (2 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_right h2β_le hm23_pos.le
      linarith only [h1, h2]
  -- If `ω ∉ E_box`, the three-term decomposition contradicts `hbad`.
  by_contra hnot
  have hfluc : |centeredHeight J σ ω k i l j| ≤ C_b * a * m ^ (1 / 3 : ℝ) := by
    by_contra hgt
    exact hnot ⟨k, i, l, j, hbox_k, hbox_l, hfeas, by dsimp [m]; linarith only, not_le.mp hgt⟩
  have hfluc_div : |centeredHeight J σ ω k i l j / (c.α * m ^ (1 / 3 : ℝ))| ≤ (C_b / c.α) * a := by
    rw [abs_div, abs_of_pos hαm_pos, div_le_iff₀ hαm_pos]
    calc
      |centeredHeight J σ ω k i l j| ≤ C_b * a * m ^ (1 / 3 : ℝ) := hfluc
      _ = (C_b / c.α) * a * (c.α * m ^ (1 / 3 : ℝ)) := by field_simp [c.ha.ne']
  -- Term 2: tangent error `|J.plane σ - J.shape| / (c.α * m^(1/3))`.
  let dx : ℝ := (j : ℝ) - (i : ℝ)
  have hdy_eq : ((l - j - (k - i) : ℤ) : ℝ) = m - dx := by
    dsimp [m, dx]; push_cast; ring
  have hdx_sub : dx - v_σ * m = c.β * m ^ (2 / 3 : ℝ) * ((y_slab - v) - (x_slab - u)) := by
    have : dx - v_σ * m = movingPos v_σ l j - movingPos v_σ k i := by
      unfold movingPos; dsimp [m, dx]; ring
    rw [this, hwi, hwj]; ring
  have hdx_abs : |dx - v_σ * m| ≤ 2 * c.β * m ^ (2 / 3 : ℝ) := by
    rw [hdx_sub, abs_mul, abs_of_pos hβm_pos]
    have hdiff : |(y_slab - v) - (x_slab - u)| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith only [hx_mem.1, hx_mem.2, hy_mem.1, hy_mem.2]
    nlinarith only [hdiff, hβm_pos]
  have htan_bd : |J.shape dx (m - dx) - J.plane σ dx (m - dx)| ≤ 4 * C_tan * c.β ^ 2 * m ^ (1 / 3 : ℝ) := by
    have h1 := htan v_σ dx m hm_pos
    have hsq : (dx - v_σ * m) ^ 2 ≤ (2 * c.β * m ^ (2 / 3 : ℝ)) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hdx_abs 2
    have hpow : (m ^ (2 / 3 : ℝ)) ^ 2 / m = m ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le,
        ← Real.rpow_sub_one hm_pos.ne']
      norm_num
    have h2 : C_tan * (dx - v_σ * m) ^ 2 / m ≤ 4 * C_tan * c.β ^ 2 * m ^ (1 / 3 : ℝ) := by
      calc
        C_tan * (dx - v_σ * m) ^ 2 / m
            ≤ C_tan * (2 * c.β * m ^ (2 / 3 : ℝ)) ^ 2 / m :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hC_tan.le) hm_pos.le
        _ = 4 * C_tan * c.β ^ 2 * ((m ^ (2 / 3 : ℝ)) ^ 2 / m) := by ring
        _ = 4 * C_tan * c.β ^ 2 * m ^ (1 / 3 : ℝ) := by rw [hpow]
    exact h1.trans h2
  have htan_div :
      |(J.plane σ dx (m - dx) - J.shape dx (m - dx)) / (c.α * m ^ (1 / 3 : ℝ))| ≤
        (4 * C_tan * c.β ^ 2 / c.α) * a := by
    rw [abs_div, abs_of_pos hαm_pos, abs_sub_comm, div_le_iff₀ hαm_pos]
    have h1 : 4 * C_tan * c.β ^ 2 * m ^ (1 / 3 : ℝ) ≤
        (4 * C_tan * c.β ^ 2 / c.α) * a * (c.α * m ^ (1 / 3 : ℝ)) := by
      have : (4 * C_tan * c.β ^ 2 / c.α) * a * (c.α * m ^ (1 / 3 : ℝ)) =
          4 * C_tan * c.β ^ 2 * m ^ (1 / 3 : ℝ) * a := by field_simp [c.ha.ne']
      rw [this]
      exact le_mul_of_one_le_right (by positivity) ha
    exact htan_bd.trans h1
  -- Term 3: deterministic cubic Taylor error at tilt `0`.
  have hyx_bd : |y_slab - x_slab| ≤ |v - u| + 2 := by
    have h1 : (y_slab - x_slab) = (v - u) + ((y_slab - v) - (x_slab - u)) := by ring
    rw [h1]
    refine (abs_add_le _ _).trans ?_
    have h2 : |(y_slab - v) - (x_slab - u)| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith only [hx_mem.1, hx_mem.2, hy_mem.1, hy_mem.2]
    linarith only [h2]
  have hρ_close : |dx / m - b.v| < r_cub := by
    have hρ_sub : dx / m - b.v = c.β * (y_slab - x_slab) / m ^ (1 / 3 : ℝ) := by
      have hnum : dx - b.v * m = (y_slab - x_slab) * (c.β * m ^ (2 / 3 : ℝ)) := by
        have hx : ((i : ℝ) - c.v * (k : ℝ)) = x_slab * (c.β * m ^ (2 / 3 : ℝ)) :=
          (div_eq_iff hβm_pos.ne').mp rfl
        have hy : ((j : ℝ) - c.v * (l : ℝ)) = y_slab * (c.β * m ^ (2 / 3 : ℝ)) :=
          (div_eq_iff hβm_pos.ne').mp rfl
        have hv_eq : c.v = b.v := rfl
        dsimp [m, dx]; rw [← hv_eq]; linarith only [hx, hy]
      calc
        dx / m - b.v = (dx - b.v * m) / m := by field_simp [hm_pos.ne']
        _ = (y_slab - x_slab) * (c.β * m ^ (2 / 3 : ℝ)) / m := by rw [hnum]
        _ = c.β * (y_slab - x_slab) / m ^ (1 / 3 : ℝ) := by
          rw [div_eq_div_iff hm_pos.ne' hm13_pos.ne']
          calc
            (y_slab - x_slab) * (c.β * m ^ (2 / 3 : ℝ)) * m ^ (1 / 3 : ℝ)
                = c.β * (y_slab - x_slab) * (m ^ (2 / 3 : ℝ) * m ^ (1 / 3 : ℝ)) := by ring
            _ = c.β * (y_slab - x_slab) * m := by rw [hm_split]
    rw [hρ_sub, abs_div, abs_mul, abs_of_pos c.hb, abs_of_pos hm13_pos]
    have hle : c.β * |y_slab - x_slab| / m ^ (1 / 3 : ℝ) ≤
        c.β * (|v - u| + 2) / m ^ (1 / 3 : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hyx_bd c.hb.le) hm13_pos.le
    exact (hle.trans_lt hη_small).trans_le (min_le_right _ _)
  have hcub_bd :
      |(J.shape dx (m - dx) - J.plane 0 dx (m - dx)) / (c.α * m ^ (1 / 3 : ℝ)) +
          (x_slab - y_slab) ^ 2| ≤
        C_rem * (|v - u| + 2) ^ 3 / m ^ (1 / 3 : ℝ) := by
    have h1 := hparab k i l j hkl hρ_close
    have hpow : |y_slab - x_slab| ^ 3 ≤ (|v - u| + 2) ^ 3 :=
      pow_le_pow_left₀ (abs_nonneg _) hyx_bd 3
    have h2 : C_rem * |y_slab - x_slab| ^ 3 / m ^ (1 / 3 : ℝ) ≤
        C_rem * (|v - u| + 2) ^ 3 / m ^ (1 / 3 : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC_rem_pos.le) hm13_pos.le
    exact h1.trans h2
  -- Combine all three terms by the telescoping identity.
  have htele :
      centeredHeight J 0 ω k i l j / (c.α * m ^ (1 / 3 : ℝ)) + (x_slab - y_slab) ^ 2 =
        centeredHeight J σ ω k i l j / (c.α * m ^ (1 / 3 : ℝ)) +
        (J.plane σ dx (m - dx) - J.shape dx (m - dx)) / (c.α * m ^ (1 / 3 : ℝ)) +
        ((J.shape dx (m - dx) - J.plane 0 dx (m - dx)) / (c.α * m ^ (1 / 3 : ℝ)) +
          (x_slab - y_slab) ^ 2) := by
    unfold centeredHeight
    have hdx_cast : ((j - i : ℤ) : ℝ) = dx := by dsimp [dx]; push_cast; ring
    rw [hdx_cast, hdy_eq]
    field_simp [hαm_pos.ne']
    ring
  have htot :
      |centeredHeight J 0 ω k i l j / (c.α * m ^ (1 / 3 : ℝ)) + (x_slab - y_slab) ^ 2| ≤
        C * a + C_rem * (|v - u| + 2) ^ 3 / m ^ (1 / 3 : ℝ) := by
    rw [htele]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    have hC_ge : (C_b / c.α + 4 * C_tan * c.β ^ 2 / c.α) * a ≤ C * a :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    linarith only [hfluc_div, htan_div, hcub_bd, hC_ge]
  change C * a + C_rem * (|v - u| + 2) ^ 3 / m ^ (1 / 3 : ℝ) <
    |centeredHeight J 0 ω k i l j / (c.α * m ^ (1 / 3 : ℝ)) + (x_slab - y_slab) ^ 2| at hbad
  linarith only [htot, hbad]

/-- **Slab-normalized fixed-cut unit-interval estimate (matching `CMP07.GridBoxes`)**:
constants `C > 0, c_exp > 0` are uniform over environments `e`, positive durations `h_dur > 0`,
arbitrary real interval origins `u, v`, thresholds `a ≥ 1`, and positive slacks `δ > 0`.
The eventual threshold on `n` may depend on `h_dur, u, v, δ` (and not even on `e` or `a`). -/
theorem fixed_cut_slab_unit (srcIn : IN01.Source) {b : Boundary} {r : Rule} (h : b.PC r) :
    let c := b.pcScales h
    ∃ C > 0, ∃ c_exp > 0,
      ∀ (e : Environment) (h_dur u v a : ℝ), 0 < h_dur → 1 ≤ a → ∀ δ : ℝ, 0 < δ →
        ∀ᶠ n : ℕ in atTop,
          let H : ℤ := rk n h_dur
          (e.law : Measure Noise)
            {ω | ∃ i j : ℤ,
              i ≤ j ∧ -i ≤ H - j ∧
              ((i : ℝ) / (c.β * (H : ℝ) ^ (2 / 3 : ℝ))) ∈ Icc u (u + 1) ∧
              (((j : ℝ) - c.v * (H : ℝ)) / (c.β * (H : ℝ) ^ (2 / 3 : ℝ))) ∈ Icc v (v + 1) ∧
              C * a + δ <
                |(((H : ℝ) / N n) ^ (-(1 / 3 : ℝ))) * grid r c n ω 0 i H j +
                  (((i : ℝ) / (c.β * (H : ℝ) ^ (2 / 3 : ℝ))) -
                    (((j : ℝ) - c.v * (H : ℝ)) / (c.β * (H : ℝ) ^ (2 / 3 : ℝ)))) ^ 2|} ≤
            ENNReal.ofReal (C * Real.exp (-c_exp * a)) := by
  intro c
  obtain ⟨J, C, c_exp, C_rem, η, _, hC, hc_exp, hC_rem, hη, hslab⟩ :=
    slab_fixed_cut_sharp srcIn h
  refine ⟨C, hC, c_exp, hc_exp, fun e h_dur u v a hh_dur ha δ hδ => ?_⟩
  have hH_atTop : Tendsto (fun n : ℕ => (rk n h_dur : ℝ)) atTop atTop := by
    have h1 : Tendsto (fun n : ℕ => N n * h_dur - 1) atTop atTop :=
      tendsto_atTop_add_const_right _ (-1) (nlim.atTop_mul_const hh_dur)
    exact tendsto_atTop_mono (fun n => by unfold rk; linarith only [Int.lt_floor_add_one (N n * h_dur)]) h1
  have hH13_atTop : Tendsto (fun n : ℕ => (rk n h_dur : ℝ) ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hH_atTop
  have hH_gt0 : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < (rk n h_dur : ℝ) :=
    hH_atTop.eventually_gt_atTop 0
  have hH_η : ∀ᶠ n : ℕ in atTop,
      c.β * (|v - u| + 2) / (rk n h_dur : ℝ) ^ (1 / 3 : ℝ) < η := by
    have hlim : Tendsto (fun n : ℕ => c.β * (|v - u| + 2) / (rk n h_dur : ℝ) ^ (1 / 3 : ℝ))
        atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero, Pi.inv_apply] using
        (hH13_atTop.inv_tendsto_atTop).const_mul (c.β * (|v - u| + 2))
    exact hlim.eventually_lt_const hη
  have hH_δ : ∀ᶠ n : ℕ in atTop,
      C_rem * (|v - u| + 2) ^ 3 / (rk n h_dur : ℝ) ^ (1 / 3 : ℝ) ≤ δ := by
    have hlim : Tendsto (fun n : ℕ => C_rem * (|v - u| + 2) ^ 3 / (rk n h_dur : ℝ) ^ (1 / 3 : ℝ))
        atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero, Pi.inv_apply] using
        (hH13_atTop.inv_tendsto_atTop).const_mul (C_rem * (|v - u| + 2) ^ 3)
    exact (hlim.eventually_lt_const hδ).mono fun _ hlt => hlt.le
  filter_upwards [hH_gt0, hH_η, hH_δ] with n hH0 hη_n hδ_n
  let H : ℤ := rk n h_dur
  have hH_pos : (0 : ℤ) < H := by exact_mod_cast hH0
  have hH_rpos : (0 : ℝ) < (H : ℝ) := hH0
  have hm_eq : (H : ℝ) - ((0 : ℤ) : ℝ) = (H : ℝ) := by simp
  have hη_n' : c.β * (|v - u| + 2) / ((H : ℝ) - ((0 : ℤ) : ℝ)) ^ (1 / 3 : ℝ) < η := by
    simpa only [hm_eq] using hη_n
  have hreal_bd := hslab e 0 H u v a hH_pos ha hη_n'
  apply measure_le_ofReal_of_measureReal_le
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans hreal_bd
  intro ω hω
  rcases hω with ⟨i, j, hij, hvy, hi_mem, hj_mem, hgt⟩
  have hfeas : Feasible 0 i H j := ⟨hij, by omega⟩
  have hgrid_eq :
      (((H : ℝ) / N n) ^ (-(1 / 3 : ℝ))) * grid r c n ω 0 i H j =
        centeredHeight J 0 ω 0 i H j / (c.α * (H : ℝ) ^ (1 / 3 : ℝ)) := by
    have hgrid := centeredHeight_zero_eq_grid_mul J n ω hfeas
    have hv_pos : 0 < vertical c n := mul_pos c.ha (Real.rpow_pos_of_pos (npos n) _)
    have hH13_pos : 0 < (H : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hH_rpos _
    have hN13_pos : 0 < (N n) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (npos n) _
    have hpow : ((H : ℝ) / N n) ^ (-(1 / 3 : ℝ)) = (N n) ^ (1 / 3 : ℝ) / (H : ℝ) ^ (1 / 3 : ℝ) := by
      rw [Real.rpow_neg (div_nonneg hH_rpos.le (npos n).le), Real.div_rpow hH_rpos.le (npos n).le,
        inv_div]
    have hgrid_div : grid r c n ω 0 i H j = centeredHeight J 0 ω 0 i H j / vertical c n :=
      eq_div_of_mul_eq hv_pos.ne' (by rw [mul_comm]; exact hgrid.symm)
    rw [hpow, hgrid_div]
    unfold vertical
    field_simp [c.ha.ne', hH13_pos.ne', hN13_pos.ne']
  refine ⟨i, j, hfeas, ?_, ?_, ?_⟩
  · simp only [Int.cast_zero, mul_zero, sub_zero]
    exact ⟨hi_mem.1, by linarith only [hi_mem.2]⟩
  · simp only [Int.cast_zero, sub_zero]
    exact ⟨hj_mem.1, by linarith only [hj_mem.2]⟩
  · simp only [Int.cast_zero, mul_zero, sub_zero]
    rw [← hgrid_eq]
    linarith only [hgt, hδ_n]

/-- **Two-fixed-cuts refinement of `eq:sharp` (`ksz.tex:911-915`)**:
for any fixed scaled time cuts `s < t` (`h_t = t - s > 0`), spatial origins `x₀, y₀`, and any
layer rounding sequences `k_n, l_n : ℕ → ℤ` within `1` of `N n * s, N n * t`, there exists a
deterministic remainder `rem : ℕ → ℝ` tending to `0` such that eventually in `n`:
1. Every pair `(k_n n, i), (l_n n, j)` in `[x₀, x₀ + h_t^(2/3)] × [y₀, y₀ + h_t^(2/3)]` is feasible;
2. Off probability `≤ C * exp (-c_exp * a)` (with `C, c_exp` independent of `e, s, t, x₀, y₀, k_n, l_n, a`),
   `|grid r c n ω (k_n n) i (l_n n) j + (y - x)^2 / h_n| ≤ C * a * h_n^(1/3) + rem n`
   where `h_n = ((l_n n : ℝ) - (k_n n : ℝ)) / N n` is the actual rounded duration. -/
theorem fixed_cut_sharp (srcIn : IN01.Source) {b : Boundary} {r : Rule} (h : b.PC r) :
    let c := b.pcScales h
    ∃ C > 0, ∃ c_exp > 0,
      ∀ (s t x₀ y₀ : ℝ), s < t →
      ∀ (k_n l_n : ℕ → ℤ),
        (∀ n, |(k_n n : ℝ) - N n * s| ≤ 1) →
        (∀ n, |(l_n n : ℝ) - N n * t| ≤ 1) →
        ∃ rem : ℕ → ℝ, Tendsto rem atTop (𝓝 0) ∧
          ∀ᶠ n : ℕ in atTop,
            let h_t : ℝ := t - s
            let h_n : ℝ := ((l_n n : ℝ) - (k_n n : ℝ)) / N n
            (∀ i j : ℤ,
              ((i : ℝ) - c.v * (k_n n : ℝ)) / space c n ∈ Icc x₀ (x₀ + h_t ^ (2 / 3 : ℝ)) →
              ((j : ℝ) - c.v * (l_n n : ℝ)) / space c n ∈ Icc y₀ (y₀ + h_t ^ (2 / 3 : ℝ)) →
              k_n n < l_n n ∧ Feasible (k_n n) i (l_n n) j) ∧
            ∀ (e : Environment) (a : ℝ), 1 ≤ a →
              (e.law : Measure Noise).real
                  {ω | ∃ i j : ℤ,
                    ((i : ℝ) - c.v * (k_n n : ℝ)) / space c n ∈ Icc x₀ (x₀ + h_t ^ (2 / 3 : ℝ)) ∧
                    ((j : ℝ) - c.v * (l_n n : ℝ)) / space c n ∈ Icc y₀ (y₀ + h_t ^ (2 / 3 : ℝ)) ∧
                    C * a * h_n ^ (1 / 3 : ℝ) + rem n <
                      |grid r c n ω (k_n n) i (l_n n) j +
                        ((((j : ℝ) - c.v * (l_n n : ℝ)) / space c n -
                          ((i : ℝ) - c.v * (k_n n : ℝ)) / space c n) ^ 2) / h_n|} ≤
                C * Real.exp (-c_exp * a) := by
  intro c
  obtain ⟨J, C, c_exp, C_rem, η, _, hC, hc_exp, hC_rem, hη, hslab⟩ :=
    slab_fixed_cut_sharp srcIn h
  refine ⟨C, hC, c_exp, hc_exp, fun s t x₀ y₀ hst k_n l_n hk_err hl_err => ?_⟩
  let h_t : ℝ := t - s
  have hh_t : 0 < h_t := sub_pos.mpr hst
  let M_uv : ℝ := 2 * |y₀ - x₀| / h_t ^ (2 / 3 : ℝ) + 2
  have hM_uv_pos : 0 < M_uv := by dsimp [M_uv]; positivity
  let rem : ℕ → ℝ := fun n => C_rem * M_uv ^ 3 / (N n) ^ (1 / 3 : ℝ)
  have hrem_lim : Tendsto rem atTop (𝓝 0) := by
    have hN13 : Tendsto (fun n => (N n) ^ (1 / 3 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp nlim
    simpa only [rem, div_eq_mul_inv, mul_zero, Pi.inv_apply] using
      hN13.inv_tendsto_atTop.const_mul (C_rem * M_uv ^ 3)
  refine ⟨rem, hrem_lim, ?_⟩
  -- Eventual feasibility via `Model.feasible_window`.
  let R_sp : ℝ := max (|x₀| + h_t ^ (2 / 3 : ℝ)) (|y₀| + h_t ^ (2 / 3 : ℝ))
  have hfeas_ev := feasible_window c hh_t R_sp
  -- Eventual bounds on `h_n = (l_n - k_n) / N n` and `m_n = l_n - k_n`.
  have hhn_lim : Tendsto (fun n => ((l_n n : ℝ) - (k_n n : ℝ)) / N n) atTop (𝓝 h_t) := by
    have herr : Tendsto (fun n => 2 / N n) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero, Pi.inv_apply] using nlim.inv_tendsto_atTop.const_mul 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using (tendsto_const_nhds (x := h_t)).sub herr)
      (by simpa using (tendsto_const_nhds (x := h_t)).add herr) ?_ ?_
    · intro n
      have h1 := (abs_le.mp (hk_err n)).2
      have h2 := (abs_le.mp (hl_err n)).1
      rw [le_div_iff₀ (npos n)]
      have : (h_t - 2 / N n) * N n = h_t * N n - 2 := by field_simp [(npos n).ne']
      rw [this]; dsimp [h_t]; linarith only [h1, h2]
    · intro n
      have h1 := (abs_le.mp (hk_err n)).1
      have h2 := (abs_le.mp (hl_err n)).2
      rw [div_le_iff₀ (npos n)]
      have : (h_t + 2 / N n) * N n = h_t * N n + 2 := by field_simp [(npos n).ne']
      rw [this]; dsimp [h_t]; linarith only [h1, h2]
  have hhn_lo : ∀ᶠ n in atTop, h_t / 2 < ((l_n n : ℝ) - (k_n n : ℝ)) / N n :=
    hhn_lim.eventually_const_lt (half_lt_self hh_t)
  have hhn_hi : ∀ᶠ n in atTop, ((l_n n : ℝ) - (k_n n : ℝ)) / N n < 2 * h_t :=
    hhn_lim.eventually_lt_const (lt_two_mul_self hh_t)
  have hm_atTop : Tendsto (fun n => (l_n n : ℝ) - (k_n n : ℝ)) atTop atTop := by
    have h1 : Tendsto (fun n => h_t * N n - 2) atTop atTop :=
      tendsto_atTop_add_const_right _ (-2) (nlim.const_mul_atTop hh_t)
    refine tendsto_atTop_mono (fun n => ?_) h1
    have h1' := (abs_le.mp (hk_err n)).2
    have h2' := (abs_le.mp (hl_err n)).1
    dsimp [h_t]; linarith only [h1', h2']
  have hm_gt0 : ∀ᶠ n in atTop, (0 : ℝ) < (l_n n : ℝ) - (k_n n : ℝ) :=
    hm_atTop.eventually_gt_atTop 0
  have hm_η : ∀ᶠ n in atTop,
      c.β * M_uv / ((l_n n : ℝ) - (k_n n : ℝ)) ^ (1 / 3 : ℝ) < η := by
    have h13 : Tendsto (fun n => ((l_n n : ℝ) - (k_n n : ℝ)) ^ (1 / 3 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hm_atTop
    have hlim : Tendsto (fun n => c.β * M_uv / ((l_n n : ℝ) - (k_n n : ℝ)) ^ (1 / 3 : ℝ))
        atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero, Pi.inv_apply] using h13.inv_tendsto_atTop.const_mul (c.β * M_uv)
    exact hlim.eventually_lt_const hη
  filter_upwards [hfeas_ev, hhn_lo, hhn_hi, hm_gt0, hm_η] with n hfeas_n hlo hhi hm0 hη_n
  intro h_t' h_n
  have hht_eq : h_t' = h_t := rfl
  have hm_pos : 0 < (l_n n : ℝ) - (k_n n : ℝ) := hm0
  have hkl : k_n n < l_n n := by
    have : (k_n n : ℝ) < (l_n n : ℝ) := by linarith only [hm_pos]
    exact_mod_cast this
  have hsp_pos : 0 < space c n := mul_pos c.hb (Real.rpow_pos_of_pos (npos n) _)
  have hfeas_all : ∀ i j : ℤ,
      ((i : ℝ) - c.v * (k_n n : ℝ)) / space c n ∈ Icc x₀ (x₀ + h_t' ^ (2 / 3 : ℝ)) →
      ((j : ℝ) - c.v * (l_n n : ℝ)) / space c n ∈ Icc y₀ (y₀ + h_t' ^ (2 / 3 : ℝ)) →
      k_n n < l_n n ∧ Feasible (k_n n) i (l_n n) j := by
    intro i j hi hj
    let x : ℝ := ((i : ℝ) - c.v * (k_n n : ℝ)) / space c n
    let y : ℝ := ((j : ℝ) - c.v * (l_n n : ℝ)) / space c n
    have hxR : |x| ≤ R_sp := by
      have h1 : |x| ≤ |x₀| + h_t ^ (2 / 3 : ℝ) := by
        rw [abs_le]
        have hx0 := abs_le.mp (le_refl |x₀|)
        have hp : 0 ≤ h_t ^ (2 / 3 : ℝ) := Real.rpow_nonneg hh_t.le _
        constructor <;> linarith only [hi.1, hi.2, hx0.1, hx0.2, hp]
      exact h1.trans (le_max_left _ _)
    have hyR : |y| ≤ R_sp := by
      have h1 : |y| ≤ |y₀| + h_t ^ (2 / 3 : ℝ) := by
        rw [abs_le]
        have hy0 := abs_le.mp (le_refl |y₀|)
        have hp : 0 ≤ h_t ^ (2 / 3 : ℝ) := Real.rpow_nonneg hh_t.le _
        constructor <;> linarith only [hj.1, hj.2, hy0.1, hy0.2, hp]
      exact h1.trans (le_max_right _ _)
    have hi_st : |(i : ℝ) - station c n (k_n n) x| ≤ 1 := by
      have : (i : ℝ) - station c n (k_n n) x = 0 := by
        unfold station; dsimp [x]; field_simp [hsp_pos.ne']; ring
      rw [this, abs_zero]; norm_num
    have hj_st : |(j : ℝ) - station c n (l_n n) y| ≤ 1 := by
      have : (j : ℝ) - station c n (l_n n) y = 0 := by
        unfold station; dsimp [y]; field_simp [hsp_pos.ne']; ring
      rw [this, abs_zero]; norm_num
    have hfw := hfeas_n s t x y le_rfl hxR hyR (k_n n) (l_n n) i j (hk_err n) (hl_err n) hi_st hj_st
    exact ⟨hfw.1, ⟨hfw.2.1, hfw.2.2⟩⟩
  refine ⟨hfeas_all, fun e a ha => ?_⟩
  have hhn_pos : 0 < h_n := div_pos hm_pos (npos n)
  have hhn23_pos : 0 < h_n ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hhn_pos _
  have hhn13_pos : 0 < h_n ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hhn_pos _
  let u : ℝ := x₀ / h_n ^ (2 / 3 : ℝ)
  let v : ℝ := y₀ / h_n ^ (2 / 3 : ℝ)
  -- Check `|v - u| + 2 ≤ M_uv`.
  have huv_le : |v - u| + 2 ≤ M_uv := by
    have hpow_le : (h_t / 2) ^ (2 / 3 : ℝ) ≤ h_n ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hlo.le (by norm_num)
    have h2_le : h_t ^ (2 / 3 : ℝ) / 2 ≤ (h_t / 2) ^ (2 / 3 : ℝ) := by
      rw [Real.div_rpow hh_t.le (by norm_num)]
      have : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (2 / 3 : ℝ) ≤ 1)
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg hh_t.le _) (by positivity) this
    have hden : h_t ^ (2 / 3 : ℝ) / 2 ≤ h_n ^ (2 / 3 : ℝ) := h2_le.trans hpow_le
    have hvu : |v - u| = |y₀ - x₀| / h_n ^ (2 / 3 : ℝ) := by
      dsimp [u, v]; rw [← sub_div, abs_div, abs_of_pos hhn23_pos]
    have h1 : |y₀ - x₀| / h_n ^ (2 / 3 : ℝ) ≤ |y₀ - x₀| / (h_t ^ (2 / 3 : ℝ) / 2) :=
      div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden
    have h2 : |y₀ - x₀| / (h_t ^ (2 / 3 : ℝ) / 2) = 2 * |y₀ - x₀| / h_t ^ (2 / 3 : ℝ) := by ring
    dsimp [M_uv]; linarith only [hvu, h1, h2]
  have hm13_pos : 0 < ((l_n n : ℝ) - (k_n n : ℝ)) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hm_pos _
  have hη_uv : c.β * (|v - u| + 2) / ((l_n n : ℝ) - (k_n n : ℝ)) ^ (1 / 3 : ℝ) < η := by
    have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left huv_le c.hb.le) hm13_pos.le
    exact h1.trans_lt hη_n
  have hslab_bd := hslab e (k_n n) (l_n n) u v a hkl ha hη_uv
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans hslab_bd
  intro ω hω
  rcases hω with ⟨i, j, hi_mem, hj_mem, hbad⟩
  have hfeas := (hfeas_all i j hi_mem hj_mem).2
  let m : ℝ := (l_n n : ℝ) - (k_n n : ℝ)
  have hm23_pos : 0 < m ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hm_pos _
  have hN23_pos : 0 < (N n) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos (npos n) _
  have hN13_pos : 0 < (N n) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (npos n) _
  -- Relate `x` and `x_slab` (`x = h_n^(2/3) * x_slab`).
  have hratio_le2 : h_t ^ (2 / 3 : ℝ) / h_n ^ (2 / 3 : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hhn23_pos]
    have hpow_le : (h_t / 2) ^ (2 / 3 : ℝ) ≤ h_n ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hlo.le (by norm_num)
    have h2_le : h_t ^ (2 / 3 : ℝ) / 2 ≤ (h_t / 2) ^ (2 / 3 : ℝ) := by
      rw [Real.div_rpow hh_t.le (by norm_num)]
      have : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (2 / 3 : ℝ) ≤ 1)
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg hh_t.le _) (by positivity) this
    linarith only [h2_le.trans hpow_le]
  have hx_eq : ((i : ℝ) - c.v * (k_n n : ℝ)) / (c.β * m ^ (2 / 3 : ℝ)) =
      (((i : ℝ) - c.v * (k_n n : ℝ)) / space c n) / h_n ^ (2 / 3 : ℝ) := by
    have hsp : space c n = c.β * (N n) ^ (2 / 3 : ℝ) := rfl
    have hh23 : h_n ^ (2 / 3 : ℝ) = m ^ (2 / 3 : ℝ) / (N n) ^ (2 / 3 : ℝ) :=
      Real.div_rpow hm_pos.le (npos n).le _
    rw [hsp, hh23]; field_simp [c.hb.ne', hm23_pos.ne', hN23_pos.ne']
  have hy_eq : ((j : ℝ) - c.v * (l_n n : ℝ)) / (c.β * m ^ (2 / 3 : ℝ)) =
      (((j : ℝ) - c.v * (l_n n : ℝ)) / space c n) / h_n ^ (2 / 3 : ℝ) := by
    have hsp : space c n = c.β * (N n) ^ (2 / 3 : ℝ) := rfl
    have hh23 : h_n ^ (2 / 3 : ℝ) = m ^ (2 / 3 : ℝ) / (N n) ^ (2 / 3 : ℝ) :=
      Real.div_rpow hm_pos.le (npos n).le _
    rw [hsp, hh23]; field_simp [c.hb.ne', hm23_pos.ne', hN23_pos.ne']
  have hx_slab_mem : ((i : ℝ) - c.v * (k_n n : ℝ)) / (c.β * m ^ (2 / 3 : ℝ)) ∈ Icc u (u + 2) := by
    rw [hx_eq]
    refine ⟨div_le_div_of_nonneg_right hi_mem.1 hhn23_pos.le, ?_⟩
    have h1 := div_le_div_of_nonneg_right hi_mem.2 hhn23_pos.le
    rw [add_div] at h1
    dsimp [u]; linarith only [h1, hratio_le2]
  have hy_slab_mem : ((j : ℝ) - c.v * (l_n n : ℝ)) / (c.β * m ^ (2 / 3 : ℝ)) ∈ Icc v (v + 2) := by
    rw [hy_eq]
    refine ⟨div_le_div_of_nonneg_right hj_mem.1 hhn23_pos.le, ?_⟩
    have h1 := div_le_div_of_nonneg_right hj_mem.2 hhn23_pos.le
    rw [add_div] at h1
    dsimp [v]; linarith only [h1, hratio_le2]
  refine ⟨i, j, hfeas, hx_slab_mem, hy_slab_mem, ?_⟩
  -- Divide `hbad` by `h_n^(1/3) > 0`.
  have hgrid_eq :
      grid r c n ω (k_n n) i (l_n n) j +
          ((((j : ℝ) - c.v * (l_n n : ℝ)) / space c n -
            ((i : ℝ) - c.v * (k_n n : ℝ)) / space c n) ^ 2) / h_n =
        h_n ^ (1 / 3 : ℝ) *
          (centeredHeight J 0 ω (k_n n) i (l_n n) j / (c.α * m ^ (1 / 3 : ℝ)) +
            (((i : ℝ) - c.v * (k_n n : ℝ)) / (c.β * m ^ (2 / 3 : ℝ)) -
              ((j : ℝ) - c.v * (l_n n : ℝ)) / (c.β * m ^ (2 / 3 : ℝ))) ^ 2) := by
    have hgrid := centeredHeight_zero_eq_grid_mul J n ω hfeas
    have hv_pos : 0 < vertical c n := mul_pos c.ha hN13_pos
    have hgrid_div : grid r c n ω (k_n n) i (l_n n) j =
        centeredHeight J 0 ω (k_n n) i (l_n n) j / (c.α * (N n) ^ (1 / 3 : ℝ)) :=
      eq_div_of_mul_eq hv_pos.ne' (by rw [mul_comm]; exact hgrid.symm)
    have hh13 : h_n ^ (1 / 3 : ℝ) = m ^ (1 / 3 : ℝ) / (N n) ^ (1 / 3 : ℝ) :=
      Real.div_rpow hm_pos.le (npos n).le _
    have hhh : (h_n ^ (2 / 3 : ℝ)) ^ 2 = h_n * h_n ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hhn_pos.le,
        ← Real.rpow_one_add' hhn_pos.le (by norm_num)]
      norm_num
    rw [hgrid_div, hx_eq, hy_eq, mul_add]
    congr 1
    · have hm13_ne : m ^ (1 / 3 : ℝ) ≠ 0 := hm13_pos.ne'
      rw [hh13]; field_simp [c.ha.ne', hm13_ne, hN13_pos.ne']
    · rw [← sub_div _ _ (h_n ^ (2 / 3 : ℝ)), div_pow, hhh]
      field_simp [hhn_pos.ne', hhn13_pos.ne', hsp_pos.ne']
      ring
  rw [hgrid_eq, abs_mul, abs_of_pos hhn13_pos] at hbad
  have hrem_rel :
      h_n ^ (1 / 3 : ℝ) * (C_rem * (|v - u| + 2) ^ 3 / m ^ (1 / 3 : ℝ)) ≤ rem n := by
    have hh13 : h_n ^ (1 / 3 : ℝ) = m ^ (1 / 3 : ℝ) / (N n) ^ (1 / 3 : ℝ) :=
      Real.div_rpow hm_pos.le (npos n).le _
    have hsimp : h_n ^ (1 / 3 : ℝ) * (C_rem * (|v - u| + 2) ^ 3 / m ^ (1 / 3 : ℝ)) =
        C_rem * (|v - u| + 2) ^ 3 / (N n) ^ (1 / 3 : ℝ) := by
      rw [hh13]; field_simp [hm13_pos.ne', hN13_pos.ne']; exact div_self hm13_pos.ne'
    rw [hsimp]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) huv_le 3) hC_rem.le) hN13_pos.le
  have hstrict :
      h_n ^ (1 / 3 : ℝ) * (C * a + C_rem * (|v - u| + 2) ^ 3 / m ^ (1 / 3 : ℝ)) <
        h_n ^ (1 / 3 : ℝ) *
          |centeredHeight J 0 ω (k_n n) i (l_n n) j / (c.α * m ^ (1 / 3 : ℝ)) +
            (((i : ℝ) - c.v * (k_n n : ℝ)) / (c.β * m ^ (2 / 3 : ℝ)) -
              ((j : ℝ) - c.v * (l_n n : ℝ)) / (c.β * m ^ (2 / 3 : ℝ))) ^ 2| := by
    rw [mul_add]
    linarith only [hbad, hrem_rel, show h_n ^ (1 / 3 : ℝ) * (C * a) = C * a * h_n ^ (1 / 3 : ℝ) by ring]
  exact lt_of_mul_lt_mul_left hstrict hhn13_pos.le

/-- Canonical `rk n s, rk n t` specialization of `fixed_cut_sharp`. -/
theorem fixed_cut_rounded_sharp (srcIn : IN01.Source) {b : Boundary} {r : Rule} (h : b.PC r) :
    let c := b.pcScales h
    ∃ C > 0, ∃ c_exp > 0,
      ∀ (s t x₀ y₀ : ℝ), s < t →
        ∃ rem : ℕ → ℝ, Tendsto rem atTop (𝓝 0) ∧
          ∀ᶠ n : ℕ in atTop,
            let h_t : ℝ := t - s
            let h_n : ℝ := ((rk n t : ℝ) - (rk n s : ℝ)) / N n
            (∀ i j : ℤ,
              ((i : ℝ) - c.v * (rk n s : ℝ)) / space c n ∈ Icc x₀ (x₀ + h_t ^ (2 / 3 : ℝ)) →
              ((j : ℝ) - c.v * (rk n t : ℝ)) / space c n ∈ Icc y₀ (y₀ + h_t ^ (2 / 3 : ℝ)) →
              rk n s < rk n t ∧ Feasible (rk n s) i (rk n t) j) ∧
            ∀ (e : Environment) (a : ℝ), 1 ≤ a →
              (e.law : Measure Noise).real
                  {ω | ∃ i j : ℤ,
                    ((i : ℝ) - c.v * (rk n s : ℝ)) / space c n ∈ Icc x₀ (x₀ + h_t ^ (2 / 3 : ℝ)) ∧
                    ((j : ℝ) - c.v * (rk n t : ℝ)) / space c n ∈ Icc y₀ (y₀ + h_t ^ (2 / 3 : ℝ)) ∧
                    C * a * h_n ^ (1 / 3 : ℝ) + rem n <
                      |grid r c n ω (rk n s) i (rk n t) j +
                        ((((j : ℝ) - c.v * (rk n t : ℝ)) / space c n -
                          ((i : ℝ) - c.v * (rk n s : ℝ)) / space c n) ^ 2) / h_n|} ≤
                C * Real.exp (-c_exp * a) := by
  intro c
  obtain ⟨C, hC, c_exp, hc_exp, hfix⟩ := fixed_cut_sharp srcIn h
  refine ⟨C, hC, c_exp, hc_exp, fun s t x₀ y₀ hst => hfix s t x₀ y₀ hst
    (fun n => rk n s) (fun n => rk n t) (fun n => ?_) (fun n => ?_)⟩
  · rw [abs_le]; unfold rk; constructor <;> linarith only [Int.lt_floor_add_one (N n * s), Int.floor_le (N n * s)]
  · rw [abs_le]; unfold rk; constructor <;> linarith only [Int.lt_floor_add_one (N n * t), Int.floor_le (N n * t)]

/-! ## Section 3: Dyadic cell cover helpers for compact `eq:sharp` -/

/-- Temporal cell mesh width `δ_t = H / (16 * (1 + R)) * min 1 (H^(2/3))` from `ksz.tex:939`. -/
private def dtMesh (R H : ℝ) : ℝ :=
  H / (16 * (1 + R)) * min 1 (H ^ (2 / 3 : ℝ))

private theorem dtMesh_pos {R H : ℝ} (hR : 1 ≤ R) (hH : 0 < H) : 0 < dtMesh R H := by
  unfold dtMesh
  exact mul_pos (div_pos hH (by linarith only [hR]))
    (lt_min zero_lt_one (Real.rpow_pos_of_pos hH _))

private theorem dtMesh_le_div32 {R H : ℝ} (hR : 1 ≤ R) (hH : 0 < H) : dtMesh R H ≤ H / 32 := by
  unfold dtMesh
  have h1 : min 1 (H ^ (2 / 3 : ℝ)) ≤ 1 := min_le_left _ _
  have h2 : H / (16 * (1 + R)) ≤ H / 32 :=
    div_le_div_of_nonneg_left hH.le (by norm_num) (by linarith only [hR])
  nlinarith only [h1, h2, hH, hR, div_pos hH (show (0 : ℝ) < 16 * (1 + R) by linarith only [hR])]

private theorem inv_rpow23_le {H : ℝ} (hH : 0 < H) : H ^ (-(2 / 3 : ℝ)) ≤ 1 + 1 / H := by
  rcases le_or_gt 1 H with h1 | h1
  · have : H ^ (-(2 / 3 : ℝ)) ≤ 1 := by
      simpa only [Real.rpow_zero] using
        Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : -(2 / 3 : ℝ) ≤ 0)
    linarith only [this, div_nonneg zero_le_one hH.le]
  · have : H ^ (-(2 / 3 : ℝ)) ≤ H ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hH h1.le (by norm_num : -(1 : ℝ) ≤ -(2 / 3 : ℝ))
    rw [Real.rpow_neg_one, ← one_div] at this
    linarith only [this]

private theorem H_div_dtMesh_le {R H : ℝ} (hR : 1 ≤ R) (hH : 0 < H) :
    H / dtMesh R H ≤ 16 * (1 + R) * (2 + 1 / H) := by
  unfold dtMesh
  have hR_pos : 0 < 16 * (1 + R) := by linarith only [hR]
  have hm_pos : 0 < min 1 (H ^ (2 / 3 : ℝ)) := lt_min zero_lt_one (Real.rpow_pos_of_pos hH _)
  have hsimp : H / (H / (16 * (1 + R)) * min 1 (H ^ (2 / 3 : ℝ))) =
      16 * (1 + R) / min 1 (H ^ (2 / 3 : ℝ)) := by
    field_simp [hH.ne', hR_pos.ne', hm_pos.ne']
  rw [hsimp]
  have hinv : 1 / min 1 (H ^ (2 / 3 : ℝ)) ≤ 2 + 1 / H := by
    rcases le_total 1 (H ^ (2 / 3 : ℝ)) with hle | hle
    · rw [min_eq_left hle, div_one]; linarith only [div_nonneg zero_le_one hH.le]
    · rw [min_eq_right hle, one_div, ← Real.rpow_neg hH.le]
      linarith only [inv_rpow23_le hH]
  calc
    16 * (1 + R) / min 1 (H ^ (2 / 3 : ℝ))
        = 16 * (1 + R) * (1 / min 1 (H ^ (2 / 3 : ℝ))) := by ring
    _ ≤ 16 * (1 + R) * (2 + 1 / H) := mul_le_mul_of_nonneg_left hinv hR_pos.le

private theorem card_Icc_symm_le (U : ℤ) (hU : 0 ≤ U) :
    ((Finset.Icc (-U) U).card : ℝ) = 2 * (U : ℝ) + 1 := by
  rw [Int.card_Icc]
  have hnn : 0 ≤ U + 1 - -U := by omega
  have hcast : (((U + 1 - -U).toNat : ℕ) : ℤ) = U + 1 - -U := Int.toNat_of_nonneg hnn
  have : (((U + 1 - -U).toNat : ℕ) : ℝ) = ((U + 1 - -U : ℤ) : ℝ) := by exact_mod_cast hcast
  rw [this]; push_cast; ring

private theorem card_Icc_nonneg_le (D : ℤ) (hD : 0 ≤ D) :
    ((Finset.Icc (0 : ℤ) D).card : ℝ) = (D : ℝ) + 1 := by
  rw [Int.card_Icc]
  have hnn : 0 ≤ D + 1 - 0 := by omega
  have hcast : (((D + 1 - 0).toNat : ℕ) : ℤ) = D + 1 - 0 := Int.toNat_of_nonneg hnn
  have : (((D + 1 - 0).toNat : ℕ) : ℝ) = ((D + 1 - 0 : ℤ) : ℝ) := by exact_mod_cast hcast
  rw [this]; push_cast; ring

/-- Valid cell quadruples `(us, d_t, ux, uy)` at dyadic scale `H`:
`us` is the start-time cell index, `d_t = ut - us` is the relative end-time cell index, and
`ux, uy` are the spatial cell indices. -/
private def validCells (T R H : ℝ) : Finset (ℤ × ℤ × ℤ × ℤ) :=
  let δ_t : ℝ := dtMesh R H
  let δ_x : ℝ := H ^ (2 / 3 : ℝ)
  let U_t : ℤ := ⌊T / δ_t⌋ + 1
  let D_t : ℤ := ⌊3 * H / δ_t⌋ + 1
  let U_x : ℤ := ⌊R / δ_x⌋ + 1
  ((Finset.Icc (-U_t) U_t) ×ˢ (Finset.Icc (0 : ℤ) D_t) ×ˢ
    (Finset.Icc (-U_x) U_x) ×ˢ (Finset.Icc (-U_x) U_x)).filter fun p =>
      H / 2 ≤ (p.2.1 : ℝ) * δ_t ∧ (p.2.1 : ℝ) * δ_t ≤ 3 * H ∧
      |((p.2.2.1 : ℝ) + 1 / 2) * δ_x| ≤ R + δ_x ∧
      |((p.2.2.2 : ℝ) + 1 / 2) * δ_x| ≤ R + δ_x

private theorem card_validCells_le {T R H : ℝ} (hT : 1 ≤ T) (hR : 1 ≤ R) (hH : 0 < H) :
    ((validCells T R H).card : ℝ) ≤ 15750 * T * (2 + R) ^ 4 * (2 + 1 / H) ^ 5 := by
  let δ_t : ℝ := dtMesh R H
  let δ_x : ℝ := H ^ (2 / 3 : ℝ)
  let U_t : ℤ := ⌊T / δ_t⌋ + 1
  let D_t : ℤ := ⌊3 * H / δ_t⌋ + 1
  let U_x : ℤ := ⌊R / δ_x⌋ + 1
  have hδt : 0 < δ_t := dtMesh_pos hR hH
  have hδx : 0 < δ_x := Real.rpow_pos_of_pos hH _
  have hUt_nn : 0 ≤ U_t := by
    have : (0 : ℤ) ≤ ⌊T / δ_t⌋ := Int.floor_nonneg.mpr (div_nonneg (by positivity) hδt.le)
    dsimp [U_t]; omega
  have hDt_nn : 0 ≤ D_t := by
    have : (0 : ℤ) ≤ ⌊3 * H / δ_t⌋ := Int.floor_nonneg.mpr (div_nonneg (by positivity) hδt.le)
    dsimp [D_t]; omega
  have hUx_nn : 0 ≤ U_x := by
    have : (0 : ℤ) ≤ ⌊R / δ_x⌋ := Int.floor_nonneg.mpr (div_nonneg (by positivity) hδx.le)
    dsimp [U_x]; omega
  have hHdt : H / δ_t ≤ 16 * (1 + R) * (2 + 1 / H) := H_div_dtMesh_le hR hH
  have h1dt : 1 / δ_t ≤ 16 * (1 + R) * (2 + 1 / H) ^ 2 := by
    have h1 : 1 / δ_t = (1 / H) * (H / δ_t) := by field_simp [hH.ne', hδt.ne']
    have h2 : 1 / H ≤ 2 + 1 / H := by linarith only
    have h3 : 0 < 2 + 1 / H := by positivity
    rw [h1]
    calc
      1 / H * (H / δ_t) ≤ (2 + 1 / H) * (16 * (1 + R) * (2 + 1 / H)) :=
        mul_le_mul h2 hHdt (by positivity) h3.le
      _ = 16 * (1 + R) * (2 + 1 / H) ^ 2 := by ring
  have hinv23 : 1 / δ_x ≤ 2 + 1 / H := by
    dsimp [δ_x]; rw [one_div, ← Real.rpow_neg hH.le]
    linarith only [inv_rpow23_le hH]
  have hR_le : 1 + R ≤ 2 + R := by linarith only
  have h2R_ge1 : (1 : ℝ) ≤ 2 + R := by linarith only [hR]
  have h2H_ge1 : (1 : ℝ) ≤ 2 + 1 / H := by linarith only [div_nonneg zero_le_one hH.le]
  have hUt_bd : ((Finset.Icc (-U_t) U_t).card : ℝ) ≤ 35 * T * (2 + R) * (2 + 1 / H) ^ 2 := by
    rw [card_Icc_symm_le U_t hUt_nn]
    have hf : (U_t : ℝ) ≤ T / δ_t + 1 := by dsimp [U_t]; push_cast; linarith only [Int.floor_le (T / δ_t)]
    have hTdt : T / δ_t = T * (1 / δ_t) := by ring
    have h1 : 2 * (T / δ_t) ≤ 32 * T * (2 + R) * (2 + 1 / H) ^ 2 := by
      rw [hTdt]
      have := mul_le_mul_of_nonneg_left h1dt (by positivity : (0 : ℝ) ≤ 2 * T)
      have h2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hR_le (by positivity : (0 : ℝ) ≤ 32 * T)) (sq_nonneg (2 + 1 / H))
      linarith only [this, h2]
    have h3 : (3 : ℝ) ≤ 3 * T * (2 + R) * (2 + 1 / H) ^ 2 := by
      have : (1 : ℝ) ≤ T * (2 + R) * (2 + 1 / H) ^ 2 :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hT h2R_ge1)
          (one_le_pow₀ h2H_ge1)
      linarith only [this]
    linarith only [hf, h1, h3]
  have hDt_bd : ((Finset.Icc (0 : ℤ) D_t).card : ℝ) ≤ 50 * (2 + R) * (2 + 1 / H) := by
    rw [card_Icc_nonneg_le D_t hDt_nn]
    have hf : (D_t : ℝ) ≤ 3 * H / δ_t + 1 := by dsimp [D_t]; push_cast; linarith only [Int.floor_le (3 * H / δ_t)]
    have h1 : 3 * (H / δ_t) ≤ 48 * (2 + R) * (2 + 1 / H) := by
      have := mul_le_mul_of_nonneg_left hHdt (by norm_num : (0 : ℝ) ≤ 3)
      have h2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hR_le (by norm_num : (0 : ℝ) ≤ 48)) (by positivity : 0 ≤ 2 + 1 / H)
      linarith only [this, h2]
    have h3 : (2 : ℝ) ≤ 2 * (2 + R) * (2 + 1 / H) := by nlinarith only [h2R_ge1, h2H_ge1]
    have h3H : 3 * H / δ_t = 3 * (H / δ_t) := by ring
    linarith only [hf, h1, h3, h3H]
  have hUx_bd : ((Finset.Icc (-U_x) U_x).card : ℝ) ≤ 3 * (2 + R) * (2 + 1 / H) := by
    rw [card_Icc_symm_le U_x hUx_nn]
    have hf : (U_x : ℝ) ≤ R / δ_x + 1 := by dsimp [U_x]; push_cast; linarith only [Int.floor_le (R / δ_x)]
    have h1 : 2 * (R / δ_x) ≤ 2 * (2 + R) * (2 + 1 / H) := by
      have : R / δ_x = R * (1 / δ_x) := by ring
      rw [this]
      have ha : R * (1 / δ_x) ≤ (2 + R) * (2 + 1 / H) :=
        mul_le_mul (by linarith only) hinv23 (by positivity) (by positivity)
      linarith only [ha]
    have h3 : (3 : ℝ) ≤ 1 * (2 + R) * (2 + 1 / H) := by nlinarith only [hR, h2H_ge1]
    linarith only [hf, h1, h3]
  have hfilt : ((validCells T R H).card : ℝ) ≤
      (((Finset.Icc (-U_t) U_t) ×ˢ (Finset.Icc (0 : ℤ) D_t) ×ˢ
        (Finset.Icc (-U_x) U_x) ×ˢ (Finset.Icc (-U_x) U_x)).card : ℝ) := by
    exact_mod_cast Finset.card_filter_le _ _
  simp only [Finset.card_product, Nat.cast_mul] at hfilt
  have hmul :
      ((Finset.Icc (-U_t) U_t).card : ℝ) *
        (((Finset.Icc (0 : ℤ) D_t).card : ℝ) *
          (((Finset.Icc (-U_x) U_x).card : ℝ) * ((Finset.Icc (-U_x) U_x).card : ℝ))) ≤
      (35 * T * (2 + R) * (2 + 1 / H) ^ 2) *
        ((50 * (2 + R) * (2 + 1 / H)) *
          ((3 * (2 + R) * (2 + 1 / H)) * (3 * (2 + R) * (2 + 1 / H)))) := by
    gcongr
  have heq :
      (35 * T * (2 + R) * (2 + 1 / H) ^ 2) *
        ((50 * (2 + R) * (2 + 1 / H)) *
          ((3 * (2 + R) * (2 + 1 / H)) * (3 * (2 + R) * (2 + 1 / H)))) =
      15750 * T * (2 + R) ^ 4 * (2 + 1 / H) ^ 5 := by ring
  exact hfilt.trans (hmul.trans_eq heq)

/-- Uniform dyadic sum `∑_{q ∈ Q_set} ((2 + 1 / H_q)^2)⁻¹ ≤ 3 * T` for `H_q = 2^q / N n ≤ 2 * T`. -/
private theorem dyadic_sum_le {T : ℝ} (hT : 1 ≤ T) (n : ℕ) (Q_set : Finset ℕ)
    (hQ_ub : ∀ q ∈ Q_set, (2 : ℝ) ^ q / N n ≤ 2 * T) :
    ∑ q ∈ Q_set, ((2 + 1 / ((2 : ℝ) ^ q / N n)) ^ 2)⁻¹ ≤ 3 * T := by
  have hn_pos : 0 < N n := npos n
  rw [← Finset.sum_filter_add_sum_filter_not Q_set (fun q => (2 : ℝ) ^ q < N n)]
  let Q_lo := Q_set.filter (fun q => (2 : ℝ) ^ q < N n)
  let Q_hi := Q_set.filter (fun q => ¬ (2 : ℝ) ^ q < N n)
  -- Part 1: `H_q < 1`, bounded geometrically by `2`.
  have hlo : ∑ q ∈ Q_lo, ((2 + 1 / ((2 : ℝ) ^ q / N n)) ^ 2)⁻¹ ≤ 2 := by
    let K : ℕ := Nat.log 2 (n + 1)
    have hsub : Q_lo ⊆ Finset.range (K + 1) := by
      intro q hq
      have hlt : (2 : ℝ) ^ q < N n := (Finset.mem_filter.mp hq).2
      have hlt_nat : 2 ^ q < n + 1 := by
        have : ((2 ^ q : ℕ) : ℝ) < ((n + 1 : ℕ) : ℝ) := by
          simpa [N, Nat.cast_pow, Nat.cast_add] using hlt
        exact_mod_cast this
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by norm_num) hlt_nat.le))
    have hterm : ∀ q ∈ Q_lo, ((2 + 1 / ((2 : ℝ) ^ q / N n)) ^ 2)⁻¹ ≤ (2 : ℝ) ^ q / N n := by
      intro q hq
      have hlt : (2 : ℝ) ^ q < N n := (Finset.mem_filter.mp hq).2
      have hHq_pos : 0 < (2 : ℝ) ^ q / N n := by positivity
      have hHq_le1 : (2 : ℝ) ^ q / N n ≤ 1 := (div_le_one hn_pos).mpr hlt.le
      have hge : 1 / ((2 : ℝ) ^ q / N n) ≤ 2 + 1 / ((2 : ℝ) ^ q / N n) := by linarith only
      have hinv : ((2 + 1 / ((2 : ℝ) ^ q / N n)) ^ 2)⁻¹ ≤ ((1 / ((2 : ℝ) ^ q / N n)) ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hge 2)
      have heq : ((1 / ((2 : ℝ) ^ q / N n)) ^ 2)⁻¹ = ((2 : ℝ) ^ q / N n) ^ 2 := by
        field_simp [hHq_pos.ne']
      rw [heq] at hinv
      exact hinv.trans (by nlinarith only [hHq_pos, hHq_le1])
    have hsum1 : ∑ q ∈ Q_lo, ((2 + 1 / ((2 : ℝ) ^ q / N n)) ^ 2)⁻¹ ≤
        ∑ q ∈ Finset.range (K + 1), (2 : ℝ) ^ q / N n :=
      (Finset.sum_le_sum hterm).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
    rw [← Finset.sum_div, geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)] at hsum1
    have hpowK : (2 : ℝ) ^ K ≤ N n := by
      have hnat : 2 ^ K ≤ n + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)
      have : ((2 ^ K : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      simpa [N, Nat.cast_pow, Nat.cast_add] using this
    have hnum : ((2 : ℝ) ^ (K + 1) - 1) / (2 - 1) ≤ 2 * N n := by
      rw [pow_succ]; linarith only [hpowK]
    exact hsum1.trans ((div_le_iff₀ hn_pos).mpr (by linarith only [hnum]))
  -- Part 2: `1 ≤ H_q ≤ 2 * T`, at most `2 * T + 1` terms each `≤ 1/4`.
  have hhi : ∑ q ∈ Q_hi, ((2 + 1 / ((2 : ℝ) ^ q / N n)) ^ 2)⁻¹ ≤ T := by
    have hterm : ∀ q ∈ Q_hi, ((2 + 1 / ((2 : ℝ) ^ q / N n)) ^ 2)⁻¹ ≤ (1 : ℝ) / 4 := by
      intro q _
      have hge : (2 : ℝ) ≤ 2 + 1 / ((2 : ℝ) ^ q / N n) := by
        have : 0 ≤ 1 / ((2 : ℝ) ^ q / N n) := by positivity
        linarith only [this]
      have h1 : ((2 + 1 / ((2 : ℝ) ^ q / N n)) ^ 2)⁻¹ ≤ ((2 : ℝ) ^ 2)⁻¹ :=
        inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) hge 2)
      linarith only [h1, show ((2 : ℝ) ^ 2)⁻¹ = 1 / 4 by norm_num]
    have hsum2 : ∑ q ∈ Q_hi, ((2 + 1 / ((2 : ℝ) ^ q / N n)) ^ 2)⁻¹ ≤ (Q_hi.card : ℝ) * (1 / 4) := by
      simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm
    have hcard : (Q_hi.card : ℝ) ≤ 2 * T + 1 := by
      by_cases hne : Q_hi.Nonempty
      · let q_min := Q_hi.min' hne
        let q_max := Q_hi.max' hne
        have hmin_mem : q_min ∈ Q_hi := Finset.min'_mem _ _
        have hmax_mem : q_max ∈ Q_hi := Finset.max'_mem _ _
        have hle_mm : q_min ≤ q_max := Finset.min'_le _ _ hmax_mem
        have hsub : Q_hi ⊆ Finset.Icc q_min q_max := fun q hq =>
          Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hq, Finset.le_max' _ _ hq⟩
        have hcard_nat : Q_hi.card ≤ q_max - q_min + 1 := by
          have hle := (Finset.card_le_card hsub).trans_eq (Nat.card_Icc q_min q_max)
          omega
        have hmin_ge : N n ≤ (2 : ℝ) ^ q_min := not_lt.mp (Finset.mem_filter.mp hmin_mem).2
        have hmax_le : (2 : ℝ) ^ q_max ≤ 2 * T * N n :=
          (div_le_iff₀ hn_pos).mp (hQ_ub q_max (Finset.mem_filter.mp hmax_mem).1)
        have hpow_diff : (2 : ℝ) ^ (q_max - q_min) ≤ 2 * T := by
          have hmul : (2 : ℝ) ^ q_min * (2 : ℝ) ^ (q_max - q_min) = (2 : ℝ) ^ q_max := by
            rw [← pow_add, Nat.add_sub_of_le hle_mm]
          have h1 : (2 : ℝ) ^ q_min * (2 : ℝ) ^ (q_max - q_min) ≤ (2 : ℝ) ^ q_min * (2 * T) := by
            nlinarith only [hmul, hmax_le, hmin_ge, hT]
          exact le_of_mul_le_mul_left h1 (by positivity)
        have hlin : ((q_max - q_min : ℕ) : ℝ) ≤ (2 : ℝ) ^ (q_max - q_min) := by
          have : q_max - q_min ≤ 2 ^ (q_max - q_min) := Nat.lt_two_pow_self.le
          exact_mod_cast this
        have hcard_r : (Q_hi.card : ℝ) ≤ ((q_max - q_min : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_nat
        linarith only [hcard_r, hlin, hpow_diff]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
        linarith only [hT]
    linarith only [hsum2, hcard, hT]
  linarith only [hlo, hhi, hT]

/-- Real-power log comparison: `Real.log (2 + 1 / H) ≤ 3 + max (Real.log (1 / h_dur)) 0`
whenever `0 < H`, `0 < h_dur`, and `h_dur < 2 * H`. -/
private theorem log_dyadic_le {H h_dur : ℝ} (hH : 0 < H) (hh : 0 < h_dur) (hlt : h_dur < 2 * H) :
    Real.log (2 + 1 / H) ≤ 3 + max (Real.log (1 / h_dur)) 0 := by
  have h1H : 1 / H ≤ 2 / h_dur := by
    rw [div_le_div_iff₀ hH hh]; linarith only [hlt]
  have hle : 2 + 1 / H ≤ 4 * max 1 (1 / h_dur) := by
    have h1 : (1 : ℝ) ≤ max 1 (1 / h_dur) := le_max_left _ _
    have h2 : 1 / h_dur ≤ max 1 (1 / h_dur) := le_max_right _ _
    linarith only [h1H, h1, h2, show 2 / h_dur = 2 * (1 / h_dur) by ring]
  have hlog : Real.log (2 + 1 / H) ≤ Real.log 4 + Real.log (max 1 (1 / h_dur)) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by positivity) hle
  have hlog4 : Real.log 4 ≤ 3 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hlog_max : Real.log (max 1 (1 / h_dur)) = max (Real.log (1 / h_dur)) 0 := by
    rcases le_total 1 (1 / h_dur) with h1 | h1
    · rw [max_eq_right h1, max_eq_left (Real.log_nonneg h1)]
    · rw [max_eq_left h1, Real.log_one, max_eq_right (Real.log_nonpos (by positivity) h1)]
  linarith only [hlog, hlog4, hlog_max]

/-- **Single-cell retilting geometry**: for a valid cell quadruple `(us, d_t, ux, uy)` at dyadic
scale `m = 2^q` (`H = m / N n`), retilting at the cell centers aligns both cells into ONE
`LAT11.box` of widths `C_box * m` and `C_box * m^(2/3)` with `C_box = max 4 (2 * c.β)`. -/
private theorem cell_retilt_inBox {c : Scales} {n : ℕ} {R H : ℝ}
    (hR : 1 ≤ R) (hH : 0 < H)
    {us d_t ux uy : ℤ}
    (hdt_lo : H / 2 ≤ (d_t : ℝ) * dtMesh R H)
    (hdt_hi : (d_t : ℝ) * dtMesh R H ≤ 3 * H)
    (hx'_bd : |((ux : ℝ) + 1 / 2) * H ^ (2 / 3 : ℝ)| ≤ R + H ^ (2 / 3 : ℝ))
    (hy'_bd : |((uy : ℝ) + 1 / 2) * H ^ (2 / 3 : ℝ)| ≤ R + H ^ (2 / 3 : ℝ))
    {k i l j : ℤ}
    (hs_cell : (us : ℝ) * dtMesh R H ≤ (k : ℝ) / N n ∧ (k : ℝ) / N n ≤ ((us : ℝ) + 1) * dtMesh R H)
    (ht_cell : ((us + d_t : ℤ) : ℝ) * dtMesh R H ≤ (l : ℝ) / N n ∧
      (l : ℝ) / N n ≤ (((us + d_t : ℤ) : ℝ) + 1) * dtMesh R H)
    (hx_cell : (ux : ℝ) * H ^ (2 / 3 : ℝ) ≤ ((i : ℝ) - c.v * (k : ℝ)) / space c n ∧
      ((i : ℝ) - c.v * (k : ℝ)) / space c n ≤ ((ux : ℝ) + 1) * H ^ (2 / 3 : ℝ))
    (hy_cell : (uy : ℝ) * H ^ (2 / 3 : ℝ) ≤ ((j : ℝ) - c.v * (l : ℝ)) / space c n ∧
      ((j : ℝ) - c.v * (l : ℝ)) / space c n ≤ ((uy : ℝ) + 1) * H ^ (2 / 3 : ℝ)) :
    let m : ℝ := H * N n
    let δ_t : ℝ := dtMesh R H
    let δ_x : ℝ := H ^ (2 / 3 : ℝ)
    let s' : ℝ := ((us : ℝ) + 1 / 2) * δ_t
    let t' : ℝ := (((us + d_t : ℤ) : ℝ) + 1 / 2) * δ_t
    let x' : ℝ := ((ux : ℝ) + 1 / 2) * δ_x
    let y' : ℝ := ((uy : ℝ) + 1 / 2) * δ_x
    let v_σ : ℝ := c.v + c.β * (N n) ^ (-(1 / 3 : ℝ)) * ((y' - x') / (t' - s'))
    let k₀ : ℝ := N n * ((us : ℝ) * δ_t)
    let w_ctr : ℝ := space c n * (x' - ((y' - x') / (t' - s')) * s')
    let C_box : ℝ := max 4 (2 * c.β)
    InBox v_σ k₀ (w_ctr - c.β * m ^ (2 / 3 : ℝ)) (C_box * m) (C_box * m ^ (2 / 3 : ℝ)) k i ∧
    InBox v_σ k₀ (w_ctr - c.β * m ^ (2 / 3 : ℝ)) (C_box * m) (C_box * m ^ (2 / 3 : ℝ)) l j ∧
    |movingPos v_σ l j - movingPos v_σ k i| ≤ 2 * c.β * m ^ (2 / 3 : ℝ) := by
  intro m δ_t δ_x s' t' x' y' v_σ k₀ w_ctr C_box
  have hn_pos : 0 < N n := npos n
  have hm_pos : 0 < m := mul_pos hH hn_pos
  have hδt_pos : 0 < δ_t := dtMesh_pos hR hH
  have hδt_le : δ_t ≤ H / 32 := dtMesh_le_div32 hR hH
  have hδx_pos : 0 < δ_x := Real.rpow_pos_of_pos hH _
  have hsp_pos : 0 < space c n := mul_pos c.hb (Real.rpow_pos_of_pos hn_pos _)
  have hts_eq : t' - s' = (d_t : ℝ) * δ_t := by dsimp [t', s']; push_cast; ring
  have hts_lo : H / 2 ≤ t' - s' := by rw [hts_eq]; exact hdt_lo
  have hts_pos : 0 < t' - s' := lt_of_lt_of_le (half_pos hH) hts_lo
  have hdt_nn : (0 : ℝ) ≤ (d_t : ℝ) := by
    have : 0 < (d_t : ℝ) * δ_t := hts_eq ▸ hts_pos
    exact (pos_of_mul_pos_left this hδt_pos.le).le
  -- Bound the slope `|(y' - x') / (t' - s')|` and its motion across `δ_t / 2`.
  have hslope_bd : |(y' - x') / (t' - s')| ≤ 4 * R / H + 4 * H ^ (-(1 / 3 : ℝ)) := by
    rw [abs_div, abs_of_pos hts_pos]
    have hnum : |y' - x'| ≤ 2 * R + 2 * δ_x := by
      have := abs_sub_le y' 0 x'
      rw [sub_zero, zero_sub, abs_neg] at this
      linarith only [this, hx'_bd, hy'_bd]
    have hdiv : |y' - x'| / (t' - s') ≤ (2 * R + 2 * δ_x) / (H / 2) :=
      div_le_div₀ (by positivity) hnum (half_pos hH) hts_lo
    have hpow : δ_x / H = H ^ (-(1 / 3 : ℝ)) := by
      dsimp [δ_x]; rw [← Real.rpow_sub_one hH.ne']; norm_num
    have hsimp : (2 * R + 2 * δ_x) / (H / 2) = 4 * R / H + 4 * (δ_x / H) := by ring
    linarith only [hdiv, hsimp, hpow]
  have hmotion : |(y' - x') / (t' - s')| * (δ_t / 2) ≤ (1 / 4) * δ_x := by
    have hmul := mul_le_mul_of_nonneg_right hslope_bd (by positivity : 0 ≤ δ_t / 2)
    have hR1 : (0 : ℝ) < 1 + R := by linarith only [hR]
    have hdt_eq : δ_t / 2 = H / (32 * (1 + R)) * min 1 δ_x := by
      dsimp [δ_t, δ_x, dtMesh]; field_simp [hR1.ne']; ring
    have hmin1 : min 1 δ_x ≤ 1 := min_le_left _ _
    have hmin2 : min 1 δ_x ≤ δ_x := min_le_right _ _
    have hmin_nn : 0 ≤ min 1 δ_x := le_min zero_le_one hδx_pos.le
    have hR_div : R / (1 + R) ≤ 1 := (div_le_one hR1).mpr (by linarith only)
    have hA : (4 * R / H) * (δ_t / 2) ≤ (1 / 8) * δ_x := by
      rw [hdt_eq]
      have h1 : (4 * R / H) * (H / (32 * (1 + R)) * min 1 δ_x) =
          (1 / 8) * (R / (1 + R)) * min 1 δ_x := by field_simp [hH.ne', hR1.ne']; ring
      rw [h1]
      nlinarith only [hR_div, hmin2, hmin_nn]
    have hB : (4 * H ^ (-(1 / 3 : ℝ))) * (δ_t / 2) ≤ (1 / 8) * δ_x := by
      rw [hdt_eq]
      have hpow : H ^ (-(1 / 3 : ℝ)) * H = δ_x := by
        dsimp [δ_x]; rw [← Real.rpow_add_one hH.ne']; norm_num
      have h1 : (4 * H ^ (-(1 / 3 : ℝ))) * (H / (32 * (1 + R)) * min 1 δ_x) =
          (1 / 8) * ((1 / (1 + R)) * min 1 δ_x) * (H ^ (-(1 / 3 : ℝ)) * H) := by
        field_simp [hR1.ne']; ring
      rw [h1, hpow]
      have h1R : 1 / (1 + R) ≤ 1 := (div_le_one hR1).mpr (by linarith only [hR])
      have hprod : (1 / (1 + R)) * min 1 δ_x ≤ 1 :=
        (mul_le_mul h1R hmin1 hmin_nn zero_le_one).trans_eq (one_mul 1)
      nlinarith only [hprod, hδx_pos]
    linarith only [hmul, hA, hB, show (4 * R / H + 4 * H ^ (-(1 / 3 : ℝ))) * (δ_t / 2) =
      (4 * R / H) * (δ_t / 2) + (4 * H ^ (-(1 / 3 : ℝ))) * (δ_t / 2) by ring]
  -- Express `movingPos v_σ - w_ctr` in scaled coordinates.
  let s_sc : ℝ := (k : ℝ) / N n
  let t_sc : ℝ := (l : ℝ) / N n
  let x : ℝ := ((i : ℝ) - c.v * (k : ℝ)) / space c n
  let y : ℝ := ((j : ℝ) - c.v * (l : ℝ)) / space c n
  have hsp_mul : c.β * (N n) ^ (-(1 / 3 : ℝ)) * N n = space c n := by
    unfold space
    rw [mul_assoc, ← Real.rpow_add_one hn_pos.ne']
    norm_num
  have hsp_δx : space c n * δ_x = c.β * m ^ (2 / 3 : ℝ) := by
    unfold space; dsimp [δ_x, m]
    rw [mul_assoc, ← Real.mul_rpow hn_pos.le hH.le, mul_comm (N n) H]
  have hwi_sub : movingPos v_σ k i - w_ctr =
      space c n * ((x - x') - ((y' - x') / (t' - s')) * (s_sc - s')) := by
    have hix : (i : ℝ) - c.v * (k : ℝ) = space c n * x := by
      dsimp [x]; field_simp [hsp_pos.ne']
    have hk_eq : (k : ℝ) = N n * s_sc := by dsimp [s_sc]; field_simp [hn_pos.ne']
    unfold movingPos; dsimp [v_σ, w_ctr]
    have hterm : (c.β * (N n) ^ (-(1 / 3 : ℝ)) * ((y' - x') / (t' - s'))) * (k : ℝ) =
        space c n * ((y' - x') / (t' - s')) * s_sc := by
      rw [hk_eq, ← hsp_mul]; ring
    linarith only [hix, hterm,
      show (i : ℝ) - (c.v + c.β * (N n) ^ (-(1 / 3 : ℝ)) * ((y' - x') / (t' - s'))) * (k : ℝ) =
        ((i : ℝ) - c.v * (k : ℝ)) -
          (c.β * (N n) ^ (-(1 / 3 : ℝ)) * ((y' - x') / (t' - s'))) * (k : ℝ) by ring]
  have hw_align : y' - ((y' - x') / (t' - s')) * t' = x' - ((y' - x') / (t' - s')) * s' := by
    field_simp [hts_pos.ne']; ring
  have hwj_sub : movingPos v_σ l j - w_ctr =
      space c n * ((y - y') - ((y' - x') / (t' - s')) * (t_sc - t')) := by
    have hjy : (j : ℝ) - c.v * (l : ℝ) = space c n * y := by
      dsimp [y]; field_simp [hsp_pos.ne']
    have hl_eq : (l : ℝ) = N n * t_sc := by dsimp [t_sc]; field_simp [hn_pos.ne']
    unfold movingPos; dsimp [v_σ, w_ctr]
    rw [← hw_align]
    have hterm : (c.β * (N n) ^ (-(1 / 3 : ℝ)) * ((y' - x') / (t' - s'))) * (l : ℝ) =
        space c n * ((y' - x') / (t' - s')) * t_sc := by
      rw [hl_eq, ← hsp_mul]; ring
    linarith only [hjy, hterm,
      show (j : ℝ) - (c.v + c.β * (N n) ^ (-(1 / 3 : ℝ)) * ((y' - x') / (t' - s'))) * (l : ℝ) =
        ((j : ℝ) - c.v * (l : ℝ)) -
          (c.β * (N n) ^ (-(1 / 3 : ℝ)) * ((y' - x') / (t' - s'))) * (l : ℝ) by ring]
  have hwi_abs : |movingPos v_σ k i - w_ctr| ≤ c.β * m ^ (2 / 3 : ℝ) := by
    rw [hwi_sub, abs_mul, abs_of_pos hsp_pos, ← hsp_δx]
    refine mul_le_mul_of_nonneg_left ?_ hsp_pos.le
    have hx_diff : |x - x'| ≤ δ_x / 2 := by
      dsimp [x, x']; rw [abs_le]; constructor <;> linarith only [hx_cell.1, hx_cell.2]
    have hs_diff : |s_sc - s'| ≤ δ_t / 2 := by
      dsimp [s_sc, s']; rw [abs_le]; constructor <;> linarith only [hs_cell.1, hs_cell.2]
    have htri := abs_sub (x - x') (((y' - x') / (t' - s')) * (s_sc - s'))
    rw [abs_mul] at htri
    have hmul2 := mul_le_mul_of_nonneg_left hs_diff (abs_nonneg ((y' - x') / (t' - s')))
    linarith only [htri, hx_diff, hmul2, hmotion, hδx_pos]
  have hwj_abs : |movingPos v_σ l j - w_ctr| ≤ c.β * m ^ (2 / 3 : ℝ) := by
    rw [hwj_sub, abs_mul, abs_of_pos hsp_pos, ← hsp_δx]
    refine mul_le_mul_of_nonneg_left ?_ hsp_pos.le
    have hy_diff : |y - y'| ≤ δ_x / 2 := by
      dsimp [y, y']; rw [abs_le]; constructor <;> linarith only [hy_cell.1, hy_cell.2]
    have ht_diff : |t_sc - t'| ≤ δ_t / 2 := by
      dsimp [t_sc, t']; rw [abs_le]; constructor <;> linarith only [ht_cell.1, ht_cell.2]
    have htri := abs_sub (y - y') (((y' - x') / (t' - s')) * (t_sc - t'))
    rw [abs_mul] at htri
    have hmul2 := mul_le_mul_of_nonneg_left ht_diff (abs_nonneg ((y' - x') / (t' - s')))
    linarith only [htri, hy_diff, hmul2, hmotion, hδx_pos]
  -- Time bounds: `k, l ∈ [k₀, k₀ + 4 * m]`.
  have h4_le : (4 : ℝ) ≤ C_box := le_max_left _ _
  have h2β_le : 2 * c.β ≤ C_box := le_max_right _ _
  have hm23_pos : 0 < m ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hm_pos _
  have hk_lo : k₀ ≤ (k : ℝ) := by
    dsimp [k₀]; have := (mul_le_mul_of_nonneg_left hs_cell.1 hn_pos.le)
    rwa [mul_div_cancel₀ _ hn_pos.ne'] at this
  have hk_hi : (k : ℝ) ≤ k₀ + C_box * m := by
    have h1 : (k : ℝ) ≤ N n * (((us : ℝ) + 1) * δ_t) := by
      have := mul_le_mul_of_nonneg_left hs_cell.2 hn_pos.le
      rwa [mul_div_cancel₀ _ hn_pos.ne'] at this
    have h2 : N n * δ_t ≤ m := by dsimp [m]; nlinarith only [hδt_le, hn_pos, hH]
    dsimp [k₀]
    nlinarith only [h1, h2, h4_le, hm_pos]
  have hl_lo : k₀ ≤ (l : ℝ) := by
    have h1 : N n * (((us + d_t : ℤ) : ℝ) * δ_t) ≤ (l : ℝ) := by
      have := mul_le_mul_of_nonneg_left ht_cell.1 hn_pos.le
      rwa [mul_div_cancel₀ _ hn_pos.ne'] at this
    dsimp [k₀]; push_cast at h1
    have hprod : 0 ≤ N n * ((d_t : ℝ) * δ_t) := mul_nonneg hn_pos.le (mul_nonneg hdt_nn hδt_pos.le)
    linarith only [h1, hprod]
  have hl_hi : (l : ℝ) ≤ k₀ + C_box * m := by
    have h1 : (l : ℝ) ≤ N n * ((((us + d_t : ℤ) : ℝ) + 1) * δ_t) := by
      have := mul_le_mul_of_nonneg_left ht_cell.2 hn_pos.le
      rwa [mul_div_cancel₀ _ hn_pos.ne'] at this
    push_cast at h1
    have h2 : N n * ((d_t : ℝ) * δ_t + δ_t) ≤ 4 * m := by
      dsimp [m]; nlinarith only [hdt_hi, hδt_le, hn_pos, hH]
    dsimp [k₀]
    nlinarith only [h1, h2, h4_le, hm_pos]
  refine ⟨⟨⟨hk_lo, hk_hi⟩, ?_⟩, ⟨⟨hl_lo, hl_hi⟩, ?_⟩, ?_⟩
  · have h := abs_le.mp hwi_abs
    have hC : 2 * c.β * m ^ (2 / 3 : ℝ) ≤ C_box * m ^ (2 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_right h2β_le hm23_pos.le
    exact ⟨by linarith only [h.1], by linarith only [h.2, hC]⟩
  · have h := abs_le.mp hwj_abs
    have hC : 2 * c.β * m ^ (2 / 3 : ℝ) ≤ C_box * m ^ (2 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_right h2β_le hm23_pos.le
    exact ⟨by linarith only [h.1], by linarith only [h.2, hC]⟩
  · have := abs_sub_le (movingPos v_σ l j) w_ctr (movingPos v_σ k i)
    rw [abs_sub_comm w_ctr] at this
    linarith only [this, hwi_abs, hwj_abs]

/-! ## Section 4: Full sharp compact estimate (`eq:sharp`) and origin-window specialization -/

/-- **Sharp compact parabolic estimate (`ksz.tex:903-910, eq:sharp`)**:
there is a universal decay constant `c_exp > 0`, and for every `T ≥ 1` a constant `C_T > 0`
(independent of `R, ε, e, n, a`), such that for every `R ≥ 1` and `ε > 0`, there is a deterministic
remainder `rem : ℕ → ℝ` tending to `0` (independent of `e, a, ω, k, i, l, j`) and eventually in `n`:
1. Every pair `(k, i), (l, j)` with `k / N n, l / N n ∈ [-T, T]`, `((l - k) / N n) ≥ ε`, and
   scaled positions `|x|, |y| ≤ R` is feasible (`k < l ∧ Feasible k i l j`);
2. For every `e : Environment` and `a ≥ 1`, outside an event of probability at most
   `C_T * exp (-c_exp * a)`, every such pair simultaneously satisfies
   `|grid r c n ω k i l j + (y - x)^2 / h| ≤ C_T * h^(1/3) * (a + log₊(1/h) + log(2 + R)) + rem n`. -/
theorem compact_sharp (srcIn : IN01.Source) {b : Boundary} {r : Rule} (h : b.PC r) :
    let c := b.pcScales h
    ∃ c_exp > 0, ∀ T : ℝ, 1 ≤ T →
      ∃ C_T > 0, ∀ R ε : ℝ, 1 ≤ R → 0 < ε →
        ∃ rem : ℕ → ℝ, Tendsto rem atTop (𝓝 0) ∧
          ∀ᶠ n : ℕ in atTop,
            (∀ k i l j : ℤ,
              -T ≤ (k : ℝ) / N n → (l : ℝ) / N n ≤ T →
              ε ≤ ((l : ℝ) - (k : ℝ)) / N n →
              |((i : ℝ) - c.v * (k : ℝ)) / space c n| ≤ R →
              |((j : ℝ) - c.v * (l : ℝ)) / space c n| ≤ R →
              k < l ∧ Feasible k i l j) ∧
            ∀ (e : Environment) (a : ℝ), 1 ≤ a →
              (e.law : Measure Noise).real
                  {ω | ∃ k i l j : ℤ,
                    -T ≤ (k : ℝ) / N n ∧ (l : ℝ) / N n ≤ T ∧
                    ε ≤ ((l : ℝ) - (k : ℝ)) / N n ∧
                    |((i : ℝ) - c.v * (k : ℝ)) / space c n| ≤ R ∧
                    |((j : ℝ) - c.v * (l : ℝ)) / space c n| ≤ R ∧
                    C_T * (((l : ℝ) - (k : ℝ)) / N n) ^ (1 / 3 : ℝ) *
                        (a + max (Real.log (1 / (((l : ℝ) - (k : ℝ)) / N n))) 0 +
                          Real.log (2 + R)) + rem n <
                      |grid r c n ω k i l j +
                        ((((j : ℝ) - c.v * (l : ℝ)) / space c n -
                          ((i : ℝ) - c.v * (k : ℝ)) / space c n) ^ 2) /
                          (((l : ℝ) - (k : ℝ)) / N n)|} ≤
                C_T * Real.exp (-c_exp * a) := by
  intro c
  let C_box : ℝ := max 4 (2 * c.β)
  have hC_box : 0 < C_box := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  obtain ⟨J, δ, C_b, c_b, h0, hδ, hδ_sub, hC_b, hc_b, hbox⟩ :=
    LAT11.box_around_zero srcIn h (c₀ := 1) (C₀ := C_box) zero_lt_one hC_box
  obtain ⟨η_vel, hη_vel, hvel⟩ := exists_vel_radius J hδ hδ_sub
  obtain ⟨C_tan, hC_tan, htan⟩ := J.shape_tangent_bound
  obtain ⟨C_cub, hC_cub, r_cub, hr_cub, hparab⟩ := shape_parabola_scaled J h0
  let M : ℝ := 7 / c_b
  have hM_pos : 0 < M := div_pos (by norm_num) hc_b
  have hcM : c_b * M = 7 := mul_div_cancel₀ 7 hc_b.ne'
  refine ⟨c_b, hc_b, fun T hT => ?_⟩
  let C_det : ℝ := (C_b / c.α) * (1 + 3 * M) + 4 * C_tan * c.β ^ 2 / c.α
  let C_prob : ℝ := 47250 * C_b * T ^ 2
  let C_T : ℝ := max C_det C_prob
  have hC_det_pos : 0 < C_det := by
    dsimp [C_det]
    exact add_pos (mul_pos (div_pos hC_b c.ha) (by positivity))
      (div_pos (mul_pos (mul_pos (by norm_num) hC_tan) (pow_pos c.hb 2)) c.ha)
  have hC_T_pos : 0 < C_T := lt_of_lt_of_le hC_det_pos (le_max_left _ _)
  refine ⟨C_T, hC_T_pos, fun R ε hR hε => ?_⟩
  let C_rem : ℝ := (C_cub * c.β ^ 3 / c.α) * (2 * R) ^ 3 / ε ^ 2
  have hC_rem_pos : 0 < C_rem := by
    dsimp [C_rem]
    exact div_pos (mul_pos (div_pos (mul_pos hC_cub (pow_pos c.hb 3)) c.ha) (by positivity)) (sq_pos_of_pos hε)
  let rem : ℕ → ℝ := fun n => C_rem / (N n) ^ (1 / 3 : ℝ)
  have hN13_atTop : Tendsto (fun n => (N n) ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp nlim
  have hrem_lim : Tendsto rem atTop (𝓝 0) := by
    simpa only [rem, div_eq_mul_inv, mul_zero, Pi.inv_apply] using hN13_atTop.inv_tendsto_atTop.const_mul C_rem
  refine ⟨rem, hrem_lim, ?_⟩
  -- Eventual feasibility and velocity/Taylor bounds on `n`.
  have hfeas_ev := feasible_window c hε R
  have hN_ge : ∀ᶠ n in atTop, 1 ≤ ε * N n :=
    (nlim.const_mul_atTop hε).eventually_ge_atTop 1
  let S_slope : ℝ := 8 * R / ε + 4 * (ε / 2) ^ (-(1 / 3 : ℝ))
  have hS_pos : 0 < S_slope := by dsimp [S_slope]; positivity
  have hN_vel : ∀ᶠ n in atTop,
      c.β * S_slope * (N n) ^ (-(1 / 3 : ℝ)) ≤ η_vel := by
    have hlim : Tendsto (fun n => c.β * S_slope * (N n) ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) := by
      have hinv : Tendsto (fun n => (N n) ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) := by
        refine hN13_atTop.inv_tendsto_atTop.congr' (Eventually.of_forall fun n => ?_)
        rw [Pi.inv_apply, ← Real.rpow_neg (npos n).le]
      simpa only [mul_zero] using hinv.const_mul (c.β * S_slope)
    exact (hlim.eventually_lt_const hη_vel).mono fun _ hlt => hlt.le
  have hN_cub : ∀ᶠ n in atTop,
      c.β * (2 * R / ε) / (N n) ^ (1 / 3 : ℝ) < r_cub := by
    have hlim : Tendsto (fun n => c.β * (2 * R / ε) / (N n) ^ (1 / 3 : ℝ)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero, Pi.inv_apply] using
        hN13_atTop.inv_tendsto_atTop.const_mul (c.β * (2 * R / ε))
    exact hlim.eventually_lt_const hr_cub
  filter_upwards [hfeas_ev, hN_ge, hN_vel, hN_cub] with n hfeas_n hεN hvel_n hcub_n
  have hn_pos : 0 < N n := npos n
  have hN13_pos : 0 < (N n) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hn_pos _
  have hsp_pos : 0 < space c n := mul_pos c.hb (Real.rpow_pos_of_pos hn_pos _)
  -- Part 1: Eventual feasibility for all eligible pairs at index `n`.
  have hfeas_all : ∀ k i l j : ℤ,
      -T ≤ (k : ℝ) / N n → (l : ℝ) / N n ≤ T →
      ε ≤ ((l : ℝ) - (k : ℝ)) / N n →
      |((i : ℝ) - c.v * (k : ℝ)) / space c n| ≤ R →
      |((j : ℝ) - c.v * (l : ℝ)) / space c n| ≤ R →
      k < l ∧ Feasible k i l j := by
    intro k i l j _ _ hgap hxR hyR
    let s_sc : ℝ := (k : ℝ) / N n
    let t_sc : ℝ := (l : ℝ) / N n
    let x : ℝ := ((i : ℝ) - c.v * (k : ℝ)) / space c n
    let y : ℝ := ((j : ℝ) - c.v * (l : ℝ)) / space c n
    have hts : ε ≤ t_sc - s_sc := by dsimp [t_sc, s_sc]; rw [← sub_div]; exact hgap
    have hk0 : |(k : ℝ) - N n * s_sc| ≤ 1 := by
      have : (k : ℝ) - N n * s_sc = 0 := by dsimp [s_sc]; field_simp [hn_pos.ne']; ring
      rw [this, abs_zero]; norm_num
    have hl0 : |(l : ℝ) - N n * t_sc| ≤ 1 := by
      have : (l : ℝ) - N n * t_sc = 0 := by dsimp [t_sc]; field_simp [hn_pos.ne']; ring
      rw [this, abs_zero]; norm_num
    have hi0 : |(i : ℝ) - station c n k x| ≤ 1 := by
      have : (i : ℝ) - station c n k x = 0 := by unfold station; dsimp [x]; field_simp [hsp_pos.ne']; ring
      rw [this, abs_zero]; norm_num
    have hj0 : |(j : ℝ) - station c n l y| ≤ 1 := by
      have : (j : ℝ) - station c n l y = 0 := by unfold station; dsimp [y]; field_simp [hsp_pos.ne']; ring
      rw [this, abs_zero]; norm_num
    have hfw := hfeas_n s_sc t_sc x y hts hxR hyR k l i j hk0 hl0 hi0 hj0
    exact ⟨hfw.1, ⟨hfw.2.1, hfw.2.2⟩⟩
  refine ⟨hfeas_all, fun e a ha => ?_⟩
  -- Part 2: Dyadic scale cover `Q_set` and valid cell quadruples `validCells T R H_q`.
  let Q_max : ℕ := Nat.log 2 (⌊2 * T * N n⌋₊ + 1)
  let Q_set : Finset ℕ :=
    (Finset.range (Q_max + 1)).filter fun q => ε / 2 < (2 : ℝ) ^ q / N n ∧ (2 : ℝ) ^ q / N n ≤ 2 * T
  let cellEvent (q : ℕ) (p : ℤ × ℤ × ℤ × ℤ) : Set Noise :=
    let m : ℝ := (2 : ℝ) ^ q
    let H : ℝ := m / N n
    let δ_t : ℝ := dtMesh R H
    let δ_x : ℝ := H ^ (2 / 3 : ℝ)
    let s' : ℝ := ((p.1 : ℝ) + 1 / 2) * δ_t
    let t' : ℝ := (((p.1 + p.2.1 : ℤ) : ℝ) + 1 / 2) * δ_t
    let x' : ℝ := ((p.2.2.1 : ℝ) + 1 / 2) * δ_x
    let y' : ℝ := ((p.2.2.2 : ℝ) + 1 / 2) * δ_x
    let v_σ : ℝ := c.v + c.β * (N n) ^ (-(1 / 3 : ℝ)) * ((y' - x') / (t' - s'))
    let σ : ℝ := J.tilt v_σ
    let k₀ : ℝ := N n * ((p.1 : ℝ) * δ_t)
    let w_ctr : ℝ := space c n * (x' - ((y' - x') / (t' - s')) * s')
    let a_q : ℝ := a + M * (Real.log (2 + R) + Real.log (2 + 1 / H))
    {ω | ∃ k i l j : ℤ,
      InBox (b.velocity σ) k₀ (w_ctr - c.β * m ^ (2 / 3 : ℝ)) (C_box * m) (C_box * m ^ (2 / 3 : ℝ)) k i ∧
      InBox (b.velocity σ) k₀ (w_ctr - c.β * m ^ (2 / 3 : ℝ)) (C_box * m) (C_box * m ^ (2 / 3 : ℝ)) l j ∧
      Feasible k i l j ∧
      1 * m ≤ (l : ℝ) - (k : ℝ) ∧
      C_b * a_q * m ^ (1 / 3 : ℝ) < |centeredHeight J σ ω k i l j|}
  let BigUnion : Set Noise :=
    ⋃ q ∈ Q_set, ⋃ p ∈ validCells T R ((2 : ℝ) ^ q / N n), cellEvent q p
  -- Helper: any valid cell at `q ∈ Q_set` has its center tilt inside `[-δ, δ]`.
  have hcell_tilt : ∀ q ∈ Q_set, ∀ p ∈ validCells T R ((2 : ℝ) ^ q / N n),
      let H : ℝ := (2 : ℝ) ^ q / N n
      let δ_t : ℝ := dtMesh R H
      let δ_x : ℝ := H ^ (2 / 3 : ℝ)
      let s' : ℝ := ((p.1 : ℝ) + 1 / 2) * δ_t
      let t' : ℝ := (((p.1 + p.2.1 : ℤ) : ℝ) + 1 / 2) * δ_t
      let x' : ℝ := ((p.2.2.1 : ℝ) + 1 / 2) * δ_x
      let y' : ℝ := ((p.2.2.2 : ℝ) + 1 / 2) * δ_x
      let v_σ : ℝ := c.v + c.β * (N n) ^ (-(1 / 3 : ℝ)) * ((y' - x') / (t' - s'))
      J.tilt v_σ ∈ Icc (-δ) δ ∧ b.velocity (J.tilt v_σ) = v_σ := by
    intro q hq p hp H δ_t δ_x s' t' x' y' v_σ
    have hH_lo : ε / 2 < H := (Finset.mem_filter.mp hq).2.1
    have hH_pos : 0 < H := lt_trans (half_pos hε) hH_lo
    have hp_cond := (Finset.mem_filter.mp hp).2
    have hts_eq : t' - s' = (p.2.1 : ℝ) * δ_t := by dsimp [t', s']; push_cast; ring
    have hts_lo : H / 2 ≤ t' - s' := by rw [hts_eq]; exact hp_cond.1
    have hts_pos : 0 < t' - s' := lt_of_lt_of_le (half_pos hH_pos) hts_lo
    have hslope : |(y' - x') / (t' - s')| ≤ S_slope := by
      rw [abs_div, abs_of_pos hts_pos]
      have hnum : |y' - x'| ≤ 2 * R + 2 * δ_x := by
        have := abs_sub_le y' 0 x'
        rw [sub_zero, zero_sub, abs_neg] at this
        linarith only [this, hp_cond.2.2.1, hp_cond.2.2.2]
      have h1 : |y' - x'| / (t' - s') ≤ (2 * R + 2 * δ_x) / (H / 2) :=
        div_le_div₀ (by positivity) hnum (half_pos hH_pos) hts_lo
      have hpow : δ_x / H = H ^ (-(1 / 3 : ℝ)) := by
        dsimp [δ_x]; rw [← Real.rpow_sub_one hH_pos.ne']; norm_num
      have hsimp : (2 * R + 2 * δ_x) / (H / 2) = 4 * R / H + 4 * H ^ (-(1 / 3 : ℝ)) := by
        rw [← hpow]; ring
      have hR_bd : 4 * R / H ≤ 8 * R / ε := by
        have := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 4 * R) (half_pos hε) hH_lo.le
        have heq : 4 * R / (ε / 2) = 8 * R / ε := by ring
        linarith only [this, heq]
      have hH_bd : H ^ (-(1 / 3 : ℝ)) ≤ (ε / 2) ^ (-(1 / 3 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (half_pos hε) hH_lo.le (by norm_num)
      dsimp [S_slope]; linarith only [h1, hsimp, hR_bd, hH_bd]
    apply hvel
    have hv_eq : c.v = b.v := rfl
    have h1 : |v_σ - b.v| = c.β * (N n) ^ (-(1 / 3 : ℝ)) * |(y' - x') / (t' - s')| := by
      dsimp [v_σ]; rw [hv_eq, add_sub_cancel_left, abs_mul, abs_mul, abs_of_pos c.hb,
        abs_of_pos (Real.rpow_pos_of_pos hn_pos _)]
    rw [h1]
    have h2 : c.β * (N n) ^ (-(1 / 3 : ℝ)) * |(y' - x') / (t' - s')| ≤
        c.β * S_slope * (N n) ^ (-(1 / 3 : ℝ)) := by
      have hfac_nn : 0 ≤ c.β * (N n) ^ (-(1 / 3 : ℝ)) :=
        mul_nonneg c.hb.le (Real.rpow_nonneg hn_pos.le (-(1 / 3 : ℝ)))
      have := mul_le_mul_of_nonneg_left hslope hfac_nn
      linarith only [this]
    exact h2.trans hvel_n
  -- Inclusion: every bad configuration lies in `BigUnion`.
  have hsub :
      {ω | ∃ k i l j : ℤ,
        -T ≤ (k : ℝ) / N n ∧ (l : ℝ) / N n ≤ T ∧
        ε ≤ ((l : ℝ) - (k : ℝ)) / N n ∧
        |((i : ℝ) - c.v * (k : ℝ)) / space c n| ≤ R ∧
        |((j : ℝ) - c.v * (l : ℝ)) / space c n| ≤ R ∧
        C_T * (((l : ℝ) - (k : ℝ)) / N n) ^ (1 / 3 : ℝ) *
            (a + max (Real.log (1 / (((l : ℝ) - (k : ℝ)) / N n))) 0 + Real.log (2 + R)) + rem n <
          |grid r c n ω k i l j +
            ((((j : ℝ) - c.v * (l : ℝ)) / space c n -
              ((i : ℝ) - c.v * (k : ℝ)) / space c n) ^ 2) /
              (((l : ℝ) - (k : ℝ)) / N n)|} ⊆ BigUnion := by
    intro ω hω
    rcases hω with ⟨k, i, l, j, hkT, hlT, hgap, hxR, hyR, hbad⟩
    obtain ⟨hkl, hfeas⟩ := hfeas_all k i l j hkT hlT hgap hxR hyR
    let h_dur : ℝ := ((l : ℝ) - (k : ℝ)) / N n
    let x : ℝ := ((i : ℝ) - c.v * (k : ℝ)) / space c n
    let y : ℝ := ((j : ℝ) - c.v * (l : ℝ)) / space c n
    let s_sc : ℝ := (k : ℝ) / N n
    let t_sc : ℝ := (l : ℝ) / N n
    -- Dyadic scale `q := Nat.log 2 (l - k).toNat`.
    have hlk_ge1 : (1 : ℝ) ≤ (l : ℝ) - (k : ℝ) := by
      have := (le_div_iff₀ hn_pos).mp hgap
      linarith only [this, hεN]
    have hlk_le_2TN : (l : ℝ) - (k : ℝ) ≤ 2 * T * N n := by
      have h1 : -(T * N n) ≤ (k : ℝ) := by
        have := (le_div_iff₀ hn_pos).mp hkT; linarith only [this]
      have h2 : (l : ℝ) ≤ T * N n := (div_le_iff₀ hn_pos).mp hlT
      linarith only [h1, h2]
    let d_nat : ℕ := (l - k).toNat
    have hd_cast : (d_nat : ℝ) = (l : ℝ) - (k : ℝ) := by
      have : ((d_nat : ℕ) : ℤ) = l - k := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    have hd_ne0 : d_nat ≠ 0 := by
      have : 0 < l - k := by omega
      dsimp [d_nat]; omega
    let q : ℕ := Nat.log 2 d_nat
    let m : ℝ := (2 : ℝ) ^ q
    let H : ℝ := m / N n
    have hm_le : m ≤ (l : ℝ) - (k : ℝ) := by
      rw [← hd_cast]
      have : 2 ^ q ≤ d_nat := Nat.pow_log_le_self 2 hd_ne0
      dsimp [m]; exact_mod_cast this
    have hlt_2m : (l : ℝ) - (k : ℝ) < 2 * m := by
      rw [← hd_cast]
      have : d_nat < 2 ^ (q + 1) := Nat.lt_pow_succ_log_self (by norm_num) d_nat
      have hcast : (d_nat : ℝ) < ((2 ^ (q + 1) : ℕ) : ℝ) := by exact_mod_cast this
      rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ] at hcast
      dsimp [m]; linarith only [hcast]
    have hH_le : H ≤ h_dur := div_le_div_of_nonneg_right hm_le hn_pos.le
    have hh_lt_2H : h_dur < 2 * H := by
      dsimp [h_dur, H]; rw [← mul_div_assoc]; exact div_lt_div_of_pos_right hlt_2m hn_pos
    have hH_lo : ε / 2 < H := by linarith only [hgap, hh_lt_2H]
    have hH_hi : H ≤ 2 * T := by
      have : h_dur ≤ 2 * T := (div_le_iff₀ hn_pos).mpr hlk_le_2TN
      exact hH_le.trans this
    have hH_pos : 0 < H := lt_trans (half_pos hε) hH_lo
    have hq_mem : q ∈ Q_set := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ?_), hH_lo, hH_hi⟩
      have hpow_le : 2 ^ q ≤ ⌊2 * T * N n⌋₊ + 1 := by
        have h1 : (2 ^ q : ℕ) ≤ d_nat := Nat.pow_log_le_self 2 hd_ne0
        have h2 : d_nat ≤ ⌊2 * T * N n⌋₊ :=
          Nat.le_floor (by rw [hd_cast]; exact hlk_le_2TN)
        omega
      exact Nat.le_log_of_pow_le (by norm_num) hpow_le
    -- Locate the cell quadruple `(us, d_t, ux, uy) ∈ validCells T R H`.
    let δ_t : ℝ := dtMesh R H
    let δ_x : ℝ := H ^ (2 / 3 : ℝ)
    have hδt_pos : 0 < δ_t := dtMesh_pos hR hH_pos
    have hδt_le : δ_t ≤ H / 32 := dtMesh_le_div32 hR hH_pos
    have hδx_pos : 0 < δ_x := Real.rpow_pos_of_pos hH_pos _
    let us : ℤ := ⌊s_sc / δ_t⌋
    let ut : ℤ := ⌊t_sc / δ_t⌋
    let d_t : ℤ := ut - us
    let ux : ℤ := ⌊x / δ_x⌋
    let uy : ℤ := ⌊y / δ_x⌋
    have hus_cell : (us : ℝ) * δ_t ≤ s_sc ∧ s_sc ≤ ((us : ℝ) + 1) * δ_t := by
      constructor
      · exact (le_div_iff₀ hδt_pos).mp (Int.floor_le (s_sc / δ_t))
      · exact ((div_lt_iff₀ hδt_pos).mp (Int.lt_floor_add_one (s_sc / δ_t))).le
    have hut_cell : (ut : ℝ) * δ_t ≤ t_sc ∧ t_sc ≤ ((ut : ℝ) + 1) * δ_t := by
      constructor
      · exact (le_div_iff₀ hδt_pos).mp (Int.floor_le (t_sc / δ_t))
      · exact ((div_lt_iff₀ hδt_pos).mp (Int.lt_floor_add_one (t_sc / δ_t))).le
    have hux_cell : (ux : ℝ) * δ_x ≤ x ∧ x ≤ ((ux : ℝ) + 1) * δ_x := by
      constructor
      · exact (le_div_iff₀ hδx_pos).mp (Int.floor_le (x / δ_x))
      · exact ((div_lt_iff₀ hδx_pos).mp (Int.lt_floor_add_one (x / δ_x))).le
    have huy_cell : (uy : ℝ) * δ_x ≤ y ∧ y ≤ ((uy : ℝ) + 1) * δ_x := by
      constructor
      · exact (le_div_iff₀ hδx_pos).mp (Int.floor_le (y / δ_x))
      · exact ((div_lt_iff₀ hδx_pos).mp (Int.lt_floor_add_one (y / δ_x))).le
    have hdt_lo : H / 2 ≤ (d_t : ℝ) * δ_t := by
      have h1 : (d_t : ℝ) * δ_t = (ut : ℝ) * δ_t - (us : ℝ) * δ_t := by dsimp [d_t]; push_cast; ring
      have hts_eq : t_sc - s_sc = h_dur := by dsimp [t_sc, s_sc, h_dur]; rw [sub_div]
      have hut_exp : ((ut : ℝ) + 1) * δ_t = (ut : ℝ) * δ_t + δ_t := by ring
      linarith only [h1, hts_eq, hH_le, hus_cell.1, hut_cell.2, hut_exp, hδt_le, hH_pos]
    have hdt_hi : (d_t : ℝ) * δ_t ≤ 3 * H := by
      have h1 : (d_t : ℝ) * δ_t = (ut : ℝ) * δ_t - (us : ℝ) * δ_t := by dsimp [d_t]; push_cast; ring
      have hts_eq : t_sc - s_sc = h_dur := by dsimp [t_sc, s_sc, h_dur]; rw [sub_div]
      have hus_exp : ((us : ℝ) + 1) * δ_t = (us : ℝ) * δ_t + δ_t := by ring
      linarith only [h1, hts_eq, hh_lt_2H, hus_cell.2, hus_exp, hut_cell.1, hδt_le, hH_pos]
    have hx'_bd : |((ux : ℝ) + 1 / 2) * δ_x| ≤ R + δ_x := by
      have h1 : |((ux : ℝ) + 1 / 2) * δ_x - x| ≤ δ_x / 2 := by
        rw [abs_le]; constructor <;> linarith only [hux_cell.1, hux_cell.2]
      have h2 := abs_sub_le (((ux : ℝ) + 1 / 2) * δ_x) x 0
      rw [sub_zero, sub_zero] at h2
      linarith only [h1, h2, hxR, hδx_pos]
    have hy'_bd : |((uy : ℝ) + 1 / 2) * δ_x| ≤ R + δ_x := by
      have h1 : |((uy : ℝ) + 1 / 2) * δ_x - y| ≤ δ_x / 2 := by
        rw [abs_le]; constructor <;> linarith only [huy_cell.1, huy_cell.2]
      have h2 := abs_sub_le (((uy : ℝ) + 1 / 2) * δ_x) y 0
      rw [sub_zero, sub_zero] at h2
      linarith only [h1, h2, hyR, hδx_pos]
    have hp_mem : (us, d_t, ux, uy) ∈ validCells T R H := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨?_,
        Finset.mem_product.mpr ⟨?_, ?_⟩⟩⟩, hdt_lo, hdt_hi, hx'_bd, hy'_bd⟩
      · refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
        · apply Int.le_floor.mpr
          have h1 : -(T / δ_t) ≤ s_sc / δ_t := by
            rw [← neg_div]; exact div_le_div_of_nonneg_right hkT hδt_pos.le
          have h2 : T / δ_t < (⌊T / δ_t⌋ : ℝ) + 1 := Int.lt_floor_add_one _
          push_cast; linarith only [h1, h2]
        · have hle : us ≤ ⌊T / δ_t⌋ := Int.floor_mono (div_le_div_of_nonneg_right
            (by have hts : (k : ℝ) ≤ (l : ℝ) := by exact_mod_cast hkl.le
                have : s_sc ≤ t_sc := div_le_div_of_nonneg_right hts hn_pos.le
                exact this.trans hlT) hδt_pos.le)
          exact hle.trans (le_add_of_nonneg_right zero_le_one)
      · refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
        · have hpos : (0 : ℝ) < (d_t : ℝ) * δ_t := lt_of_lt_of_le (half_pos hH_pos) hdt_lo
          have : (0 : ℝ) ≤ (d_t : ℝ) := (pos_of_mul_pos_left hpos hδt_pos.le).le
          exact_mod_cast this
        · have hle : d_t ≤ ⌊3 * H / δ_t⌋ := Int.le_floor.mpr ((le_div_iff₀ hδt_pos).mpr hdt_hi)
          exact hle.trans (le_add_of_nonneg_right zero_le_one)
      · refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
        · apply Int.le_floor.mpr
          have h1 : -(R / δ_x) ≤ x / δ_x := by
            rw [← neg_div]; exact div_le_div_of_nonneg_right (abs_le.mp hxR).1 hδx_pos.le
          have h2 : R / δ_x < (⌊R / δ_x⌋ : ℝ) + 1 := Int.lt_floor_add_one _
          push_cast; linarith only [h1, h2]
        · have hle : ux ≤ ⌊R / δ_x⌋ := Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp hxR).2 hδx_pos.le)
          exact hle.trans (le_add_of_nonneg_right zero_le_one)
      · refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
        · apply Int.le_floor.mpr
          have h1 : -(R / δ_x) ≤ y / δ_x := by
            rw [← neg_div]; exact div_le_div_of_nonneg_right (abs_le.mp hyR).1 hδx_pos.le
          have h2 : R / δ_x < (⌊R / δ_x⌋ : ℝ) + 1 := Int.lt_floor_add_one _
          push_cast; linarith only [h1, h2]
        · have hle : uy ≤ ⌊R / δ_x⌋ := Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp hyR).2 hδx_pos.le)
          exact hle.trans (le_add_of_nonneg_right zero_le_one)
    -- Show `ω ∈ cellEvent q (us, d_t, ux, uy)` by contradiction against the three-term error bound.
    refine Set.mem_biUnion (x := q) hq_mem (Set.mem_biUnion (x := (us, d_t, ux, uy)) hp_mem ?_)
    have hgeo := cell_retilt_inBox (c := c) (n := n) hR hH_pos hdt_lo hdt_hi hx'_bd hy'_bd
      hus_cell (by simpa only [show us + d_t = ut by dsimp [d_t]; omega] using hut_cell)
      hux_cell huy_cell
    have hHN : H * N n = m := div_mul_cancel₀ m hn_pos.ne'
    have hvel_eq := (hcell_tilt q hq_mem (us, d_t, ux, uy) hp_mem).2
    let s' : ℝ := ((us : ℝ) + 1 / 2) * δ_t
    let t' : ℝ := (((us + d_t : ℤ) : ℝ) + 1 / 2) * δ_t
    let x' : ℝ := ((ux : ℝ) + 1 / 2) * δ_x
    let y' : ℝ := ((uy : ℝ) + 1 / 2) * δ_x
    let v_σ : ℝ := c.v + c.β * (N n) ^ (-(1 / 3 : ℝ)) * ((y' - x') / (t' - s'))
    let σ : ℝ := J.tilt v_σ
    let k₀ : ℝ := N n * ((us : ℝ) * δ_t)
    let w_ctr : ℝ := space c n * (x' - ((y' - x') / (t' - s')) * s')
    let a_q : ℝ := a + M * (Real.log (2 + R) + Real.log (2 + 1 / H))
    have hbox_k : InBox (b.velocity σ) k₀ (w_ctr - c.β * m ^ (2 / 3 : ℝ)) (C_box * m) (C_box * m ^ (2 / 3 : ℝ)) k i := by
      rw [hvel_eq]; simpa only [hHN] using hgeo.1
    have hbox_l : InBox (b.velocity σ) k₀ (w_ctr - c.β * m ^ (2 / 3 : ℝ)) (C_box * m) (C_box * m ^ (2 / 3 : ℝ)) l j := by
      rw [hvel_eq]; simpa only [hHN] using hgeo.2.1
    have hdisp_v : |movingPos v_σ l j - movingPos v_σ k i| ≤ 2 * c.β * m ^ (2 / 3 : ℝ) := by
      simpa only [hHN] using hgeo.2.2
    show ω ∈ cellEvent q (us, d_t, ux, uy)
    by_contra hnot
    have hfluc : |centeredHeight J σ ω k i l j| ≤ C_b * a_q * m ^ (1 / 3 : ℝ) := by
      by_contra hgt
      exact hnot ⟨k, i, l, j, hbox_k, hbox_l, hfeas, by linarith only [hm_le], not_le.mp hgt⟩
    -- Divide all three terms by `vertical c n = c.α * (N n)^(1/3)`.
    have hv_pos : 0 < vertical c n := mul_pos c.ha hN13_pos
    have hm_pos : 0 < m := by dsimp [m]; positivity
    have hlk_pos : 0 < (l : ℝ) - (k : ℝ) := lt_of_lt_of_le hm_pos hm_le
    have hh_pos : 0 < h_dur := div_pos hlk_pos hn_pos
    have hH13_eq : m ^ (1 / 3 : ℝ) / (N n) ^ (1 / 3 : ℝ) = H ^ (1 / 3 : ℝ) :=
      (Real.div_rpow hm_pos.le hn_pos.le _).symm
    have hH13_le : H ^ (1 / 3 : ℝ) ≤ h_dur ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow hH_pos.le hH_le (by norm_num)
    have hH13_pos : 0 < H ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hH_pos _
    have hlogR_nn : 0 ≤ Real.log (2 + R) := Real.log_nonneg (by linarith only [hR])
    have hlogh_nn : 0 ≤ max (Real.log (1 / h_dur)) 0 := le_max_right _ _
    have haq_bd : a_q ≤ (1 + 3 * M) * (a + max (Real.log (1 / h_dur)) 0 + Real.log (2 + R)) := by
      have hlogH := log_dyadic_le hH_pos hh_pos hh_lt_2H
      dsimp [a_q]
      nlinarith only [hlogH, hM_pos, ha, hlogR_nn, hlogh_nn]
    have hfluc_div :
        |centeredHeight J σ ω k i l j / vertical c n| ≤
          (C_b / c.α) * (1 + 3 * M) * h_dur ^ (1 / 3 : ℝ) *
            (a + max (Real.log (1 / h_dur)) 0 + Real.log (2 + R)) := by
      rw [abs_div, abs_of_pos hv_pos]
      have h1 : |centeredHeight J σ ω k i l j| / vertical c n ≤ (C_b / c.α) * a_q * H ^ (1 / 3 : ℝ) := by
        unfold vertical
        have := div_le_div_of_nonneg_right hfluc (mul_pos c.ha hN13_pos).le
        have heq : C_b * a_q * m ^ (1 / 3 : ℝ) / (c.α * (N n) ^ (1 / 3 : ℝ)) =
            (C_b / c.α) * a_q * (m ^ (1 / 3 : ℝ) / (N n) ^ (1 / 3 : ℝ)) := by ring
        rw [heq, hH13_eq] at this
        exact this
      have h2 : (C_b / c.α) * a_q * H ^ (1 / 3 : ℝ) ≤
          (C_b / c.α) * ((1 + 3 * M) * (a + max (Real.log (1 / h_dur)) 0 + Real.log (2 + R))) *
            h_dur ^ (1 / 3 : ℝ) := by
        have hCbα : 0 ≤ C_b / c.α := (div_pos hC_b c.ha).le
        exact mul_le_mul (mul_le_mul_of_nonneg_left haq_bd hCbα) hH13_le hH13_pos.le
          (by positivity)
      linarith only [h1, h2]
    -- Term 2: tangent error `|J.plane σ - J.shape| / vertical c n`.
    let dx : ℝ := (j : ℝ) - (i : ℝ)
    let m_act : ℝ := (l : ℝ) - (k : ℝ)
    have hdy_eq : ((l - j - (k - i) : ℤ) : ℝ) = m_act - dx := by
      dsimp [m_act, dx]; push_cast; ring
    have hdx_sub : dx - v_σ * m_act = movingPos v_σ l j - movingPos v_σ k i := by
      unfold movingPos; dsimp [m_act, dx]; ring
    have htan_div :
        |(J.plane σ dx (m_act - dx) - J.shape dx (m_act - dx)) / vertical c n| ≤
          (4 * C_tan * c.β ^ 2 / c.α) * h_dur ^ (1 / 3 : ℝ) *
            (a + max (Real.log (1 / h_dur)) 0 + Real.log (2 + R)) := by
      rw [abs_div, abs_of_pos hv_pos, abs_sub_comm]
      have h1 := htan v_σ dx m_act hlk_pos
      have hsq : (dx - v_σ * m_act) ^ 2 ≤ (2 * c.β * m ^ (2 / 3 : ℝ)) ^ 2 := by
        rw [hdx_sub, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hdisp_v 2
      have hpow : (m ^ (2 / 3 : ℝ)) ^ 2 / m = m ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le, ← Real.rpow_sub_one hm_pos.ne']
        norm_num
      have h2 : C_tan * (dx - v_σ * m_act) ^ 2 / m_act ≤ 4 * C_tan * c.β ^ 2 * m ^ (1 / 3 : ℝ) := by
        calc
          C_tan * (dx - v_σ * m_act) ^ 2 / m_act
              ≤ C_tan * (2 * c.β * m ^ (2 / 3 : ℝ)) ^ 2 / m :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hsq hC_tan.le) hm_pos hm_le
          _ = 4 * C_tan * c.β ^ 2 * ((m ^ (2 / 3 : ℝ)) ^ 2 / m) := by ring
          _ = 4 * C_tan * c.β ^ 2 * m ^ (1 / 3 : ℝ) := by rw [hpow]
      have h3 : |J.shape dx (m_act - dx) - J.plane σ dx (m_act - dx)| / vertical c n ≤
          (4 * C_tan * c.β ^ 2 / c.α) * H ^ (1 / 3 : ℝ) := by
        unfold vertical
        have := div_le_div_of_nonneg_right (h1.trans h2) (mul_pos c.ha hN13_pos).le
        have heq : 4 * C_tan * c.β ^ 2 * m ^ (1 / 3 : ℝ) / (c.α * (N n) ^ (1 / 3 : ℝ)) =
            (4 * C_tan * c.β ^ 2 / c.α) * (m ^ (1 / 3 : ℝ) / (N n) ^ (1 / 3 : ℝ)) := by ring
        rw [heq, hH13_eq] at this
        exact this
      have hcoef : 0 ≤ 4 * C_tan * c.β ^ 2 / c.α :=
        div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC_tan.le) (sq_nonneg c.β)) c.ha.le
      have hfactor : 1 ≤ a + max (Real.log (1 / h_dur)) 0 + Real.log (2 + R) := by
        linarith only [ha, hlogh_nn, hlogR_nn]
      have h4 : H ^ (1 / 3 : ℝ) ≤ h_dur ^ (1 / 3 : ℝ) *
          (a + max (Real.log (1 / h_dur)) 0 + Real.log (2 + R)) := by
        nlinarith only [hH13_le, hfactor, hH13_pos]
      have h5 := mul_le_mul_of_nonneg_left h4 hcoef
      linarith only [h3, h5]
    -- Term 3: deterministic cubic Taylor error at tilt `0`.
    have hyx_le : |y - x| ≤ 2 * R := by
      have := abs_sub_le y 0 x
      rw [sub_zero, zero_sub, abs_neg] at this
      linarith only [this, hxR, hyR]
    have hρ_close : |dx / m_act - b.v| < r_cub := by
      have hρ_sub : dx / m_act - b.v = c.β * (y - x) / (h_dur * (N n) ^ (1 / 3 : ℝ)) := by
        have hnum : dx - b.v * m_act = (y - x) * space c n := by
          have hx : (i : ℝ) - c.v * (k : ℝ) = x * space c n := (div_eq_iff hsp_pos.ne').mp rfl
          have hy : (j : ℝ) - c.v * (l : ℝ) = y * space c n := (div_eq_iff hsp_pos.ne').mp rfl
          have hv_eq : c.v = b.v := rfl
          dsimp [m_act, dx]; rw [← hv_eq]; linarith only [hx, hy]
        have hN_split : (N n) ^ (2 / 3 : ℝ) * (N n) ^ (1 / 3 : ℝ) = N n := by
          rw [← Real.rpow_add hn_pos]; norm_num
        unfold space at hnum
        have hN23_pos : 0 < (N n) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hn_pos _
        have hhN : h_dur * (N n) ^ (1 / 3 : ℝ) = m_act / (N n) ^ (2 / 3 : ℝ) := by
          dsimp [h_dur, m_act]
          rw [div_mul_eq_mul_div, div_eq_div_iff hn_pos.ne' hN23_pos.ne']
          calc
            ((l : ℝ) - (k : ℝ)) * (N n) ^ (1 / 3 : ℝ) * (N n) ^ (2 / 3 : ℝ)
                = ((l : ℝ) - (k : ℝ)) * ((N n) ^ (2 / 3 : ℝ) * (N n) ^ (1 / 3 : ℝ)) := by ring
            _ = ((l : ℝ) - (k : ℝ)) * N n := by rw [hN_split]
        have hm_act_ne : m_act ≠ 0 := hlk_pos.ne'
        calc
          dx / m_act - b.v = (dx - b.v * m_act) / m_act := by field_simp [hm_act_ne]
          _ = (y - x) * (c.β * (N n) ^ (2 / 3 : ℝ)) / m_act := by rw [hnum]
          _ = c.β * (y - x) / (h_dur * (N n) ^ (1 / 3 : ℝ)) := by
            rw [hhN]; field_simp [hm_act_ne, hN23_pos.ne']
      rw [hρ_sub, abs_div, abs_mul, abs_of_pos c.hb, abs_of_pos (mul_pos hh_pos hN13_pos)]
      have h1 : c.β * |y - x| / (h_dur * (N n) ^ (1 / 3 : ℝ)) ≤
          c.β * (2 * R) / (ε * (N n) ^ (1 / 3 : ℝ)) :=
        div_le_div₀ (mul_nonneg c.hb.le (by positivity)) (mul_le_mul_of_nonneg_left hyx_le c.hb.le)
          (mul_pos hε hN13_pos) (mul_le_mul_of_nonneg_right hgap hN13_pos.le)
      have h2 : c.β * (2 * R) / (ε * (N n) ^ (1 / 3 : ℝ)) =
          c.β * (2 * R / ε) / (N n) ^ (1 / 3 : ℝ) := by ring
      linarith only [h1, h2, hcub_n]
    have hcub_bd :
        |(J.shape dx (m_act - dx) - J.plane 0 dx (m_act - dx)) / vertical c n +
            (y - x) ^ 2 / h_dur| ≤ rem n := by
      have h1 := hparab n k i l j hkl hρ_close
      have hpow : |y - x| ^ 3 ≤ (2 * R) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hyx_le 3
      have hsq : ε ^ 2 ≤ h_dur ^ 2 := pow_le_pow_left₀ hε.le hgap 2
      have hcub_coef : 0 ≤ C_cub * c.β ^ 3 / c.α :=
        div_nonneg (mul_nonneg hC_cub.le (pow_nonneg c.hb.le 3)) c.ha.le
      have h2 : (C_cub * c.β ^ 3 / c.α) * |y - x| ^ 3 / (h_dur ^ 2 * (N n) ^ (1 / 3 : ℝ)) ≤
          (C_cub * c.β ^ 3 / c.α) * (2 * R) ^ 3 / (ε ^ 2 * (N n) ^ (1 / 3 : ℝ)) :=
        div_le_div₀ (mul_nonneg hcub_coef (by positivity))
          (mul_le_mul_of_nonneg_left hpow hcub_coef)
          (mul_pos (sq_pos_of_pos hε) hN13_pos)
          (mul_le_mul_of_nonneg_right hsq hN13_pos.le)
      have h3 : (C_cub * c.β ^ 3 / c.α) * (2 * R) ^ 3 / (ε ^ 2 * (N n) ^ (1 / 3 : ℝ)) = rem n := by
        dsimp [rem, C_rem]; ring
      exact h1.trans (h2.trans_eq h3)
    -- Combine by telescoping.
    have htele :
        grid r c n ω k i l j + (y - x) ^ 2 / h_dur =
          centeredHeight J σ ω k i l j / vertical c n +
          (J.plane σ dx (m_act - dx) - J.shape dx (m_act - dx)) / vertical c n +
          ((J.shape dx (m_act - dx) - J.plane 0 dx (m_act - dx)) / vertical c n +
            (y - x) ^ 2 / h_dur) := by
      have hgrid := centeredHeight_zero_eq_grid_mul J n ω hfeas
      have hgrid_div : grid r c n ω k i l j = centeredHeight J 0 ω k i l j / vertical c n :=
        eq_div_of_mul_eq hv_pos.ne' (by rw [mul_comm]; exact hgrid.symm)
      rw [hgrid_div]
      unfold centeredHeight
      have hdx_cast : ((j - i : ℤ) : ℝ) = dx := by dsimp [dx]; push_cast; ring
      rw [hdx_cast, hdy_eq]
      field_simp [hv_pos.ne']
      ring
    have htot :
        |grid r c n ω k i l j + (y - x) ^ 2 / h_dur| ≤
          C_T * h_dur ^ (1 / 3 : ℝ) *
            (a + max (Real.log (1 / h_dur)) 0 + Real.log (2 + R)) + rem n := by
      rw [htele]
      refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
      have hC_ge : C_det * h_dur ^ (1 / 3 : ℝ) *
          (a + max (Real.log (1 / h_dur)) 0 + Real.log (2 + R)) ≤
          C_T * h_dur ^ (1 / 3 : ℝ) *
            (a + max (Real.log (1 / h_dur)) 0 + Real.log (2 + R)) := by
        have hfac : 0 ≤ h_dur ^ (1 / 3 : ℝ) *
            (a + max (Real.log (1 / h_dur)) 0 + Real.log (2 + R)) := by positivity
        have := mul_le_mul_of_nonneg_right (le_max_left C_det C_prob) hfac
        linarith only [this]
      have hdet_eq :
          C_det * h_dur ^ (1 / 3 : ℝ) *
            (a + max (Real.log (1 / h_dur)) 0 + Real.log (2 + R)) =
          (C_b / c.α) * (1 + 3 * M) * h_dur ^ (1 / 3 : ℝ) *
            (a + max (Real.log (1 / h_dur)) 0 + Real.log (2 + R)) +
          (4 * C_tan * c.β ^ 2 / c.α) * h_dur ^ (1 / 3 : ℝ) *
            (a + max (Real.log (1 / h_dur)) 0 + Real.log (2 + R)) := by
        dsimp [C_det]; ring
      linarith only [hfluc_div, htan_div, hcub_bd, hC_ge, hdet_eq]
    change C_T * h_dur ^ (1 / 3 : ℝ) *
        (a + max (Real.log (1 / h_dur)) 0 + Real.log (2 + R)) + rem n <
      |grid r c n ω k i l j + (y - x) ^ 2 / h_dur| at hbad
    linarith only [htot, hbad]
  -- Union bound over `q ∈ Q_set` and `p ∈ validCells T R H_q`.
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
  refine (measureReal_biUnion_finset_le Q_set _).trans ?_
  have hq_bd : ∀ q ∈ Q_set,
      (e.law : Measure Noise).real (⋃ p ∈ validCells T R ((2 : ℝ) ^ q / N n), cellEvent q p) ≤
        (15750 * C_b * T * Real.exp (-c_b * a)) * ((2 + 1 / ((2 : ℝ) ^ q / N n)) ^ 2)⁻¹ := by
    intro q hq
    let m : ℝ := (2 : ℝ) ^ q
    let H : ℝ := m / N n
    have hm_ge1 : (1 : ℝ) ≤ m := one_le_pow₀ (by norm_num)
    have hH_pos : 0 < H := lt_trans (half_pos hε) (Finset.mem_filter.mp hq).2.1
    let a_q : ℝ := a + M * (Real.log (2 + R) + Real.log (2 + 1 / H))
    have haq_ge1 : 1 ≤ a_q := by
      have h1 : 0 ≤ Real.log (2 + R) := Real.log_nonneg (by linarith only [hR])
      have h2 : 0 ≤ Real.log (2 + 1 / H) := Real.log_nonneg (by linarith only [div_nonneg zero_le_one hH_pos.le])
      dsimp [a_q]; nlinarith only [ha, hM_pos, h1, h2]
    have hcell_prob : ∀ p ∈ validCells T R H,
        (e.law : Measure Noise).real (cellEvent q p) ≤ C_b * Real.exp (-c_b * a_q) := by
      intro p hp
      have hσ_mem := (hcell_tilt q hq p hp).1
      exact hbox _ hσ_mem e _ _ m a_q hm_ge1 haq_ge1
    have h1 := (measureReal_biUnion_finset_le (validCells T R H) (cellEvent q)).trans
      (Finset.sum_le_sum hcell_prob)
    simp only [Finset.sum_const, nsmul_eq_mul] at h1
    have hcard := card_validCells_le hT hR hH_pos
    have hexp_eq : Real.exp (-c_b * a_q) =
        Real.exp (-c_b * a) * ((2 + R) ^ 7)⁻¹ * ((2 + 1 / H) ^ 7)⁻¹ := by
      have harg : -c_b * a_q = -c_b * a + (-(7 : ℝ) * Real.log (2 + R)) +
          (-(7 : ℝ) * Real.log (2 + 1 / H)) := by
        dsimp [a_q]
        have : -c_b * (a + M * (Real.log (2 + R) + Real.log (2 + 1 / H))) =
            -c_b * a + -(c_b * M) * Real.log (2 + R) + -(c_b * M) * Real.log (2 + 1 / H) := by ring
        rw [this, hcM]
      rw [harg, Real.exp_add, Real.exp_add]
      have hR_pos : 0 < 2 + R := by linarith only [hR]
      have hH2_pos : 0 < 2 + 1 / H := by positivity
      have hR_exp : Real.exp (-(7 : ℝ) * Real.log (2 + R)) = ((2 + R) ^ 7)⁻¹ := by
        rw [neg_mul, Real.exp_neg, show (7 : ℝ) * Real.log (2 + R) = (7 : ℕ) * Real.log (2 + R) by norm_num,
          Real.exp_nat_mul, Real.exp_log hR_pos]
      have hH_exp : Real.exp (-(7 : ℝ) * Real.log (2 + 1 / H)) = ((2 + 1 / H) ^ 7)⁻¹ := by
        rw [neg_mul, Real.exp_neg, show (7 : ℝ) * Real.log (2 + 1 / H) = (7 : ℕ) * Real.log (2 + 1 / H) by norm_num,
          Real.exp_nat_mul, Real.exp_log hH2_pos]
      rw [hR_exp, hH_exp]
    have h2 : ((validCells T R H).card : ℝ) * (C_b * Real.exp (-c_b * a_q)) ≤
        (15750 * T * (2 + R) ^ 4 * (2 + 1 / H) ^ 5) * (C_b * Real.exp (-c_b * a_q)) :=
      mul_le_mul_of_nonneg_right hcard (mul_nonneg hC_b.le (Real.exp_pos _).le)
    have hR_pos : 0 < 2 + R := by linarith only [hR]
    have hH2_pos : 0 < 2 + 1 / H := by positivity
    have hcancel :
        (15750 * T * (2 + R) ^ 4 * (2 + 1 / H) ^ 5) *
          (C_b * (Real.exp (-c_b * a) * ((2 + R) ^ 7)⁻¹ * ((2 + 1 / H) ^ 7)⁻¹)) =
        (15750 * C_b * T * Real.exp (-c_b * a)) * ((2 + R) ^ 3)⁻¹ * ((2 + 1 / H) ^ 2)⁻¹ := by
      field_simp [hR_pos.ne', hH2_pos.ne']
    have hR3 : ((2 + R) ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith only [hR]))
    have h3 : (15750 * C_b * T * Real.exp (-c_b * a)) * ((2 + R) ^ 3)⁻¹ * ((2 + 1 / H) ^ 2)⁻¹ ≤
        (15750 * C_b * T * Real.exp (-c_b * a)) * ((2 + 1 / H) ^ 2)⁻¹ := by
      have hfac : 0 ≤ (15750 * C_b * T * Real.exp (-c_b * a)) * ((2 + 1 / H) ^ 2)⁻¹ := by positivity
      nlinarith only [hR3, hfac]
    have h23 : (15750 * T * (2 + R) ^ 4 * (2 + 1 / H) ^ 5) * (C_b * Real.exp (-c_b * a_q)) ≤
        (15750 * C_b * T * Real.exp (-c_b * a)) * ((2 + 1 / H) ^ 2)⁻¹ := by
      rw [hexp_eq, hcancel]; exact h3
    exact h1.trans (h2.trans h23)
  have hsum := Finset.sum_le_sum hq_bd
  rw [← Finset.mul_sum] at hsum
  have hdyad := dyadic_sum_le hT n Q_set (fun q hq => (Finset.mem_filter.mp hq).2.2)
  have hmul : (15750 * C_b * T * Real.exp (-c_b * a)) *
      ∑ q ∈ Q_set, ((2 + 1 / ((2 : ℝ) ^ q / N n)) ^ 2)⁻¹ ≤
      (15750 * C_b * T * Real.exp (-c_b * a)) * (3 * T) :=
    mul_le_mul_of_nonneg_left hdyad (by positivity)
  have hC_ge : C_prob * Real.exp (-c_b * a) ≤ C_T * Real.exp (-c_b * a) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  have heq_prob : (15750 * C_b * T * Real.exp (-c_b * a)) * (3 * T) = C_prob * Real.exp (-c_b * a) := by
    dsimp [C_prob]; ring
  exact hsum.trans (hmul.trans (heq_prob.le.trans hC_ge))

/-- **Origin-window specialization of `compact_sharp` (matching `CMP02.CompactSharp`)**:
on the window `[-H, H]` with `H = (n : ℤ) + 1`, all gaps `H ≤ l - k` (automatically in `[H, 2H]`),
spatial radius `L ≥ 1`, and one unit of slack (`+ 1`), proves eventual simultaneous feasibility
and parabolic accuracy off probability `ENNReal.ofReal (C * exp (-c_exp * a))`. -/
theorem compact_sharp_origin (srcIn : IN01.Source) {b : Boundary} {r : Rule} (h : b.PC r) :
    let c := b.pcScales h
    ∃ C > 0, ∃ c_exp > 0,
      ∀ (e : Environment) (L a : ℝ), 1 ≤ L → 1 ≤ a →
        ∀ᶠ n : ℕ in atTop,
          let H : ℤ := (n : ℤ) + 1
          (e.law : Measure Noise)
            {ω | ¬ ∀ k i l j : ℤ,
              -H ≤ k → l ≤ H → H ≤ l - k →
              |((i : ℝ) - c.v * (k : ℝ)) / (c.β * (H : ℝ) ^ (2 / 3 : ℝ))| ≤ L →
              |((j : ℝ) - c.v * (l : ℝ)) / (c.β * (H : ℝ) ^ (2 / 3 : ℝ))| ≤ L →
              (i ≤ j ∧ k - i ≤ l - j) ∧
              |grid r c n ω k i l j +
                (((i : ℝ) - c.v * (k : ℝ)) / (c.β * (H : ℝ) ^ (2 / 3 : ℝ)) -
                  ((j : ℝ) - c.v * (l : ℝ)) / (c.β * (H : ℝ) ^ (2 / 3 : ℝ))) ^ 2 /
                  (((l : ℝ) - (k : ℝ)) / (H : ℝ))| ≤
                C * (a + Real.log (2 + L)) + 1} ≤
            ENNReal.ofReal (C * Real.exp (-c_exp * a)) := by
  intro c
  obtain ⟨c_exp, hc_exp, hcomp⟩ := compact_sharp srcIn h
  obtain ⟨C₁, hC₁, hT1⟩ := hcomp 1 le_rfl
  let C : ℝ := 2 * C₁
  have hC_pos : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC_pos, c_exp, hc_exp, fun e L a hL ha => ?_⟩
  obtain ⟨rem, hrem_lim, hev⟩ := hT1 L 1 hL zero_lt_one
  have hrem_le1 : ∀ᶠ n in atTop, rem n ≤ 1 :=
    (hrem_lim.eventually_lt_const zero_lt_one).mono fun _ hlt => hlt.le
  filter_upwards [hev, hrem_le1] with n hn hrem1
  let H : ℤ := (n : ℤ) + 1
  have hHN : (H : ℝ) = N n := by dsimp [H]; unfold N; push_cast; ring
  have hsp_eq : c.β * (H : ℝ) ^ (2 / 3 : ℝ) = space c n := by rw [hHN]; rfl
  have hn_pos : 0 < N n := npos n
  have hreal := hn.2 e a ha
  apply measure_le_ofReal_of_measureReal_le
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    (hreal.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith only [hC₁]) (Real.exp_pos _).le))
  intro ω hω
  simp only [Set.mem_ofPred_eq, not_forall] at hω
  rcases hω with ⟨k, i, l, j, hkH, hlH, hgapH, hiL, hjL, hfail⟩
  have hkT : -1 ≤ (k : ℝ) / N n := by
    rw [← hHN, le_div_iff₀ (hHN ▸ hn_pos)]
    have : (-H : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkH
    linarith only [this]
  have hlT : (l : ℝ) / N n ≤ 1 := by
    rw [← hHN, div_le_iff₀ (hHN ▸ hn_pos)]
    have : (l : ℝ) ≤ (H : ℝ) := by exact_mod_cast hlH
    linarith only [this]
  have hgap1 : 1 ≤ ((l : ℝ) - (k : ℝ)) / N n := by
    rw [← hHN, le_div_iff₀ (hHN ▸ hn_pos)]
    have : (H : ℝ) ≤ (l : ℝ) - (k : ℝ) := by exact_mod_cast hgapH
    linarith only [this]
  have hgap2 : ((l : ℝ) - (k : ℝ)) / N n ≤ 2 := by
    rw [← hHN, div_le_iff₀ (hHN ▸ hn_pos)]
    have h1 : (-H : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkH
    have h2 : (l : ℝ) ≤ (H : ℝ) := by exact_mod_cast hlH
    linarith only [h1, h2]
  rw [hsp_eq] at hiL hjL hfail
  have hfeas := (hn.1 k i l j hkT hlT hgap1 hiL hjL).2
  have hgt : C * (a + Real.log (2 + L)) + 1 <
      |grid r c n ω k i l j +
        (((i : ℝ) - c.v * (k : ℝ)) / space c n -
          ((j : ℝ) - c.v * (l : ℝ)) / space c n) ^ 2 /
          (((l : ℝ) - (k : ℝ)) / (H : ℝ))| := by
    by_contra hle
    exact hfail ⟨hfeas, not_lt.mp hle⟩
  refine ⟨k, i, l, j, hkT, hlT, hgap1, hiL, hjL, ?_⟩
  have hlog0 : max (Real.log (1 / (((l : ℝ) - (k : ℝ)) / N n))) 0 = 0 := by
    apply max_eq_right
    exact Real.log_nonpos (by positivity) ((div_le_one (by linarith only [hgap1])).mpr hgap1)
  have hh13_le2 : (((l : ℝ) - (k : ℝ)) / N n) ^ (1 / 3 : ℝ) ≤ 2 := by
    have h1 : (((l : ℝ) - (k : ℝ)) / N n) ^ (1 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hgap2 (by norm_num)
    have h2 : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 3 : ℝ) ≤ 1)
    exact h1.trans h2
  have haL_nn : 0 ≤ a + Real.log (2 + L) := add_nonneg (by positivity) (Real.log_nonneg (by linarith only [hL]))
  have hC_bd : C₁ * (((l : ℝ) - (k : ℝ)) / N n) ^ (1 / 3 : ℝ) * (a + 0 + Real.log (2 + L)) ≤
      C * (a + Real.log (2 + L)) := by
    rw [add_zero]
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh13_le2 hC₁.le) haL_nn
    dsimp [C]; linarith only [this]
  rw [hHN] at hgt
  rw [hlog0, show (((j : ℝ) - c.v * (l : ℝ)) / space c n - ((i : ℝ) - c.v * (k : ℝ)) / space c n) ^ 2 =
    (((i : ℝ) - c.v * (k : ℝ)) / space c n - ((j : ℝ) - c.v * (l : ℝ)) / space c n) ^ 2 by ring]
  linarith only [hgt, hC_bd, hrem1]

end KSZ.Work.LAT13

import KSZ.Work.LAT09
import KSZ.Work.LAT10

/-!
# One-box two-sided estimate and separated two-box upper bound (§4.2, `LAT-11`)

Completes Lemma `lem:boxes` (`ksz.tex:824-886`, equations `(box)` and `(two-box)`) for general
`J : TiltWindow b r` and `IN01.Source`:

1. **Two-sided single-box estimate (`box`, `box_around_zero`)**: for any closed
   `K ⊆ Ioo (b.velocity J.hi) (b.velocity J.lo)`, compact `K₀ ⊆ interior K`, and `c₀ > 0, C₀ > 0`,
   there exist uniform `C > 0, c > 0` such that for every `s ∈ Icc J.lo J.hi` with
   `b.velocity s ∈ K₀`, every `e : Environment`, every box origin `(k₀, w₀) : ℝ × ℝ`, every
   real `m ≥ 1`, and every real `a ≥ 1`, outside an event of probability at most `C exp(-c a)`,
   every feasible pair `(k, i), (l, j)` in the box of widths `C₀ m` (time) and `C₀ m^(2/3)`
   (moving space) with `l - k ≥ c₀ m` satisfies
   `|centeredHeight J s ω k i l j| ≤ C a m^(1/3)`.

2. **Separated two-box upper bound (`two_box`, `two_box_dist`, `two_box_around_zero`)**: for two
   boxes of widths `m` (time) and `m^(2/3)` (moving space) centered at `(k₁, w₁)` and `(k₂, w₂)`
   (with unrestricted moving separation `d = |w₂ - w₁|` and unrestricted time centers), outside an
   event of probability at most `C exp(-c a)`, every feasible pair from the first box to the second
   with `m / 2 ≤ l - k ≤ 2 m` satisfies
   `centeredHeight J s ω k i l j ≤ C a m^(1/3) - c (w₂ - w₁)^2 / m`.

Proof method:
- Place exterior vertices `p_*` at time buffer `L m` before the first box and `q_*` at time buffer
  `L m` after the second box, rounded to lattice sites at the respective moving centers.
- Because `v_s` is uniformly bounded away from `0` and `1` on `[J.lo, J.hi]` and `m^(2/3) ≤ m`,
  a fixed large buffer `L` makes every local connector `p_* → p` and `q → q_*` feasible for ALL
  `m ≥ 1` simultaneously (with no small-`m` case split needed).
- If no eligible pair exists, the bad event is empty; otherwise `Feasible p_* q_*` follows by
  transitivity, `LAT10.box_lower` bounds both local connectors from below on enlarged boxes,
  `LAT09.point_upper_tail_nat` bounds `F_s(p_*, q_*)` from above, and `LAT10.centeredHeight_super`
  gives `F_s(p, q) ≤ F_s(p_*, q_*) - F_s(p_*, p) - F_s(q, q_*)`.
- Since both exterior fractional rounding errors lie in `[0, 1)`, their difference has magnitude
  at most `1`, yielding `(w(q_*) - w(p_*))^2 ≥ (w₂ - w₁)^2 / 2 - 1`; the `O(1 / m)` error is
  absorbed into `C a m^(1/3)`.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal Classical
open KSZ.Model KSZ.Work.LAT10

noncomputable section

namespace KSZ.Work.LAT11

/-! ## Section 1: Exterior vertex placement, connector feasibility, and upper-bound core -/

/-- Exterior vertex placed at buffer `L * m` before a box `[k_lo, k_lo + Wk] ×_w [w_lo, w_lo + Ww]`,
rounded to a lattice site at the moving center `w_lo + Ww / 2`. -/
private def extStart (v k_lo w_mid L m : ℝ) : ℤ × ℤ :=
  let ks : ℤ := ⌊k_lo - L * m⌋
  (ks, ⌊w_mid + v * (ks : ℝ)⌋)

/-- Exterior vertex placed at buffer `L * m` after a box `[l_lo, l_lo + Wk] ×_w [w_lo, w_lo + Ww]`,
rounded to a lattice site at the moving center `w_lo + Ww / 2`. -/
private def extEnd (v l_hi w_mid L m : ℝ) : ℤ × ℤ :=
  let ls : ℤ := ⌊l_hi + L * m⌋ + 1
  (ls, ⌊w_mid + v * (ls : ℝ)⌋)

private theorem extStart_props {v η_v C_box L k_lo w_lo m : ℝ}
    (hη : 0 < η_v) (hv_lo : η_v ≤ v) (hv_hi : η_v ≤ 1 - v)
    (hC_box : 0 < C_box) (hm : 1 ≤ m)
    (hL_ge1 : 1 ≤ L) (hL_buf : (C_box / 2 + 2) / η_v ≤ L)
    {k i : ℤ} (hp : InBox v k_lo w_lo (C_box * m) (C_box * m ^ (2 / 3 : ℝ)) k i) :
    let w_mid : ℝ := w_lo + (C_box * m ^ (2 / 3 : ℝ)) / 2
    let ps := extStart v k_lo w_mid L m
    let C_en : ℝ := max (L + C_box + 1) (C_box + 2)
    Feasible ps.1 ps.2 k i ∧
    L * m ≤ (k : ℝ) - (ps.1 : ℝ) ∧
    (k : ℝ) - (ps.1 : ℝ) ≤ (L + C_box + 1) * m ∧
    w_mid - 1 < movingPos v ps.1 ps.2 ∧ movingPos v ps.1 ps.2 ≤ w_mid ∧
    InBox v (k_lo - (L + 1) * m) (w_lo - m ^ (2 / 3 : ℝ)) (C_en * m) (C_en * m ^ (2 / 3 : ℝ)) ps.1 ps.2 ∧
    InBox v (k_lo - (L + 1) * m) (w_lo - m ^ (2 / 3 : ℝ)) (C_en * m) (C_en * m ^ (2 / 3 : ℝ)) k i := by
  intro w_mid ps C_en
  have hm_pos : 0 < m := zero_lt_one.trans_le hm
  have hm23_ge1 : (1 : ℝ) ≤ m ^ (2 / 3 : ℝ) := Real.one_le_rpow hm (by norm_num)
  have hm23_le_m : m ^ (2 / 3 : ℝ) ≤ m := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hm (by norm_num : (2 / 3 : ℝ) ≤ 1)
  have hks_le : (ps.1 : ℝ) ≤ k_lo - L * m := Int.floor_le _
  have hks_gt : k_lo - L * m - 1 < (ps.1 : ℝ) := by
    dsimp only [ps, extStart]; linarith only [Int.lt_floor_add_one (k_lo - L * m)]
  have hgap_lo : L * m ≤ (k : ℝ) - (ps.1 : ℝ) := by linarith only [hp.1.1, hks_le]
  have hgap_hi : (k : ℝ) - (ps.1 : ℝ) ≤ (L + C_box + 1) * m := by linarith only [hp.1.2, hks_gt, hm]
  have hw_le : movingPos v ps.1 ps.2 ≤ w_mid := by
    unfold movingPos; dsimp only [ps, extStart]; linarith only [Int.floor_le (w_mid + v * (⌊k_lo - L * m⌋ : ℝ))]
  have hw_gt : w_mid - 1 < movingPos v ps.1 ps.2 := by
    unfold movingPos; dsimp only [ps, extStart]; linarith only [Int.lt_floor_add_one (w_mid + v * (⌊k_lo - L * m⌋ : ℝ))]
  have hdisp : |movingPos v k i - movingPos v ps.1 ps.2| ≤ (C_box / 2 + 1) * m := by
    have hwm : w_mid = w_lo + (C_box * m ^ (2 / 3 : ℝ)) / 2 := rfl
    have h1 : |movingPos v k i - movingPos v ps.1 ps.2| ≤ (C_box * m ^ (2 / 3 : ℝ)) / 2 + 1 := by
      rw [abs_le]; constructor <;> linarith only [hp.2.1, hp.2.2, hw_le, hw_gt, hwm]
    nlinarith only [h1, hC_box, hm23_le_m, hm]
  have hηL : C_box / 2 + 2 ≤ η_v * L := by
    have := (div_le_iff₀ hη).mp hL_buf
    linarith only [this]
  have hηgap : (C_box / 2 + 2) * m ≤ η_v * ((k : ℝ) - (ps.1 : ℝ)) := by
    have h1 : (C_box / 2 + 2) * m ≤ (η_v * L) * m := mul_le_mul_of_nonneg_right hηL hm_pos.le
    have h2 : η_v * (L * m) ≤ η_v * ((k : ℝ) - (ps.1 : ℝ)) := mul_le_mul_of_nonneg_left hgap_lo hη.le
    linarith only [h1, h2, show (η_v * L) * m = η_v * (L * m) by ring]
  have hfeas : Feasible ps.1 ps.2 k i := by
    have hgap_nn : 0 ≤ (k : ℝ) - (ps.1 : ℝ) := le_trans (by positivity) hgap_lo
    have hvi : (i : ℝ) - (ps.2 : ℝ) = v * ((k : ℝ) - (ps.1 : ℝ)) + (movingPos v k i - movingPos v ps.1 ps.2) := by
      unfold movingPos; ring
    have hvj : ((k : ℝ) - (i : ℝ)) - ((ps.1 : ℝ) - (ps.2 : ℝ)) =
        (1 - v) * ((k : ℝ) - (ps.1 : ℝ)) - (movingPos v k i - movingPos v ps.1 ps.2) := by
      unfold movingPos; ring
    have h1 : 0 ≤ (i : ℝ) - (ps.2 : ℝ) := by
      have hv_ge := mul_le_mul_of_nonneg_right hv_lo hgap_nn
      linarith only [hvi, hv_ge, hηgap, (abs_le.mp hdisp).1, hm_pos]
    have h2 : 0 ≤ ((k : ℝ) - (i : ℝ)) - ((ps.1 : ℝ) - (ps.2 : ℝ)) := by
      have hv_ge := mul_le_mul_of_nonneg_right hv_hi hgap_nn
      linarith only [hvj, hv_ge, hηgap, (abs_le.mp hdisp).2, hm_pos]
    refine ⟨?_, ?_⟩
    · have : (ps.2 : ℝ) ≤ (i : ℝ) := by linarith only [h1]
      exact_mod_cast this
    · have : ((ps.1 - ps.2 : ℤ) : ℝ) ≤ ((k - i : ℤ) : ℝ) := by push_cast; linarith only [h2]
      exact_mod_cast this
  have hC1 : L + C_box + 1 ≤ C_en := le_max_left _ _
  have hC2 : C_box + 2 ≤ C_en := le_max_right _ _
  have hC1m : (L + C_box + 1) * m ≤ C_en * m := mul_le_mul_of_nonneg_right hC1 hm_pos.le
  have hC2w : (C_box + 2) * m ^ (2 / 3 : ℝ) ≤ C_en * m ^ (2 / 3 : ℝ) :=
    mul_le_mul_of_nonneg_right hC2 (by positivity)
  have hps_box : InBox v (k_lo - (L + 1) * m) (w_lo - m ^ (2 / 3 : ℝ)) (C_en * m) (C_en * m ^ (2 / 3 : ℝ)) ps.1 ps.2 := by
    have hwm : w_mid = w_lo + (C_box * m ^ (2 / 3 : ℝ)) / 2 := rfl
    refine ⟨⟨by linarith only [hks_gt, hm], by nlinarith only [hks_le, hC_box, hL_ge1, hm_pos, hC1m]⟩,
      ⟨by nlinarith only [hw_gt, hwm, hm23_ge1, hC_box],
        by nlinarith only [hw_le, hwm, hm23_ge1, hC_box, hC2w]⟩⟩
  have hp_box : InBox v (k_lo - (L + 1) * m) (w_lo - m ^ (2 / 3 : ℝ)) (C_en * m) (C_en * m ^ (2 / 3 : ℝ)) k i := by
    refine ⟨⟨by nlinarith only [hp.1.1, hL_ge1, hm_pos], by linarith only [hp.1.2, hC1m]⟩,
      ⟨by linarith only [hp.2.1, hm23_ge1], by nlinarith only [hp.2.2, hm23_ge1, hC2w]⟩⟩
  exact ⟨hfeas, hgap_lo, hgap_hi, hw_gt, hw_le, hps_box, hp_box⟩

private theorem extEnd_props {v η_v C_box L l_lo w_lo m : ℝ}
    (hη : 0 < η_v) (hv_lo : η_v ≤ v) (hv_hi : η_v ≤ 1 - v)
    (hC_box : 0 < C_box) (hm : 1 ≤ m)
    (hL_ge1 : 1 ≤ L) (hL_buf : (C_box / 2 + 2) / η_v ≤ L)
    {l j : ℤ} (hq : InBox v l_lo w_lo (C_box * m) (C_box * m ^ (2 / 3 : ℝ)) l j) :
    let w_mid : ℝ := w_lo + (C_box * m ^ (2 / 3 : ℝ)) / 2
    let qs := extEnd v (l_lo + C_box * m) w_mid L m
    let C_en : ℝ := max (L + C_box + 1) (C_box + 2)
    Feasible l j qs.1 qs.2 ∧
    L * m ≤ (qs.1 : ℝ) - (l : ℝ) ∧
    (qs.1 : ℝ) - (l : ℝ) ≤ (L + C_box + 1) * m ∧
    w_mid - 1 < movingPos v qs.1 qs.2 ∧ movingPos v qs.1 qs.2 ≤ w_mid ∧
    InBox v l_lo (w_lo - m ^ (2 / 3 : ℝ)) (C_en * m) (C_en * m ^ (2 / 3 : ℝ)) l j ∧
    InBox v l_lo (w_lo - m ^ (2 / 3 : ℝ)) (C_en * m) (C_en * m ^ (2 / 3 : ℝ)) qs.1 qs.2 := by
  intro w_mid qs C_en
  have hm_pos : 0 < m := zero_lt_one.trans_le hm
  have hm23_ge1 : (1 : ℝ) ≤ m ^ (2 / 3 : ℝ) := Real.one_le_rpow hm (by norm_num)
  have hm23_le_m : m ^ (2 / 3 : ℝ) ≤ m := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hm (by norm_num : (2 / 3 : ℝ) ≤ 1)
  have hls_ge : l_lo + C_box * m + L * m < (qs.1 : ℝ) := by
    dsimp [qs, extEnd]; push_cast; exact Int.lt_floor_add_one _
  have hls_le : (qs.1 : ℝ) ≤ l_lo + C_box * m + L * m + 1 := by
    dsimp [qs, extEnd]; push_cast; linarith only [Int.floor_le (l_lo + C_box * m + L * m)]
  have hgap_lo : L * m ≤ (qs.1 : ℝ) - (l : ℝ) := by linarith only [hq.1.2, hls_ge]
  have hgap_hi : (qs.1 : ℝ) - (l : ℝ) ≤ (L + C_box + 1) * m := by linarith only [hq.1.1, hls_le, hm]
  have hw_le : movingPos v qs.1 qs.2 ≤ w_mid := by
    unfold movingPos; dsimp only [qs, extEnd]; linarith only [Int.floor_le (w_mid + v * ((⌊l_lo + C_box * m + L * m⌋ + 1 : ℤ) : ℝ))]
  have hw_gt : w_mid - 1 < movingPos v qs.1 qs.2 := by
    unfold movingPos; dsimp only [qs, extEnd]; linarith only [Int.lt_floor_add_one (w_mid + v * ((⌊l_lo + C_box * m + L * m⌋ + 1 : ℤ) : ℝ))]
  have hdisp : |movingPos v qs.1 qs.2 - movingPos v l j| ≤ (C_box / 2 + 1) * m := by
    have hwm : w_mid = w_lo + (C_box * m ^ (2 / 3 : ℝ)) / 2 := rfl
    have h1 : |movingPos v qs.1 qs.2 - movingPos v l j| ≤ (C_box * m ^ (2 / 3 : ℝ)) / 2 + 1 := by
      rw [abs_le]; constructor <;> linarith only [hq.2.1, hq.2.2, hw_le, hw_gt, hwm]
    nlinarith only [h1, hC_box, hm23_le_m, hm]
  have hηL : C_box / 2 + 2 ≤ η_v * L := by
    have := (div_le_iff₀ hη).mp hL_buf
    linarith only [this]
  have hηgap : (C_box / 2 + 2) * m ≤ η_v * ((qs.1 : ℝ) - (l : ℝ)) := by
    have h1 : (C_box / 2 + 2) * m ≤ (η_v * L) * m := mul_le_mul_of_nonneg_right hηL hm_pos.le
    have h2 : η_v * (L * m) ≤ η_v * ((qs.1 : ℝ) - (l : ℝ)) := mul_le_mul_of_nonneg_left hgap_lo hη.le
    linarith only [h1, h2, show (η_v * L) * m = η_v * (L * m) by ring]
  have hfeas : Feasible l j qs.1 qs.2 := by
    have hgap_nn : 0 ≤ (qs.1 : ℝ) - (l : ℝ) := le_trans (by positivity) hgap_lo
    have hvi : (qs.2 : ℝ) - (j : ℝ) = v * ((qs.1 : ℝ) - (l : ℝ)) + (movingPos v qs.1 qs.2 - movingPos v l j) := by
      unfold movingPos; ring
    have hvj : ((qs.1 : ℝ) - (qs.2 : ℝ)) - ((l : ℝ) - (j : ℝ)) =
        (1 - v) * ((qs.1 : ℝ) - (l : ℝ)) - (movingPos v qs.1 qs.2 - movingPos v l j) := by
      unfold movingPos; ring
    have h1 : 0 ≤ (qs.2 : ℝ) - (j : ℝ) := by
      have hv_ge := mul_le_mul_of_nonneg_right hv_lo hgap_nn
      linarith only [hvi, hv_ge, hηgap, (abs_le.mp hdisp).1, hm_pos]
    have h2 : 0 ≤ ((qs.1 : ℝ) - (qs.2 : ℝ)) - ((l : ℝ) - (j : ℝ)) := by
      have hv_ge := mul_le_mul_of_nonneg_right hv_hi hgap_nn
      linarith only [hvj, hv_ge, hηgap, (abs_le.mp hdisp).2, hm_pos]
    refine ⟨?_, ?_⟩
    · have : (j : ℝ) ≤ (qs.2 : ℝ) := by linarith only [h1]
      exact_mod_cast this
    · have : ((l - j : ℤ) : ℝ) ≤ ((qs.1 - qs.2 : ℤ) : ℝ) := by push_cast; linarith only [h2]
      exact_mod_cast this
  have hC1 : L + C_box + 1 ≤ C_en := le_max_left _ _
  have hC2 : C_box + 2 ≤ C_en := le_max_right _ _
  have hC1m : (L + C_box + 1) * m ≤ C_en * m := mul_le_mul_of_nonneg_right hC1 hm_pos.le
  have hC2w : (C_box + 2) * m ^ (2 / 3 : ℝ) ≤ C_en * m ^ (2 / 3 : ℝ) :=
    mul_le_mul_of_nonneg_right hC2 (by positivity)
  have hq_box : InBox v l_lo (w_lo - m ^ (2 / 3 : ℝ)) (C_en * m) (C_en * m ^ (2 / 3 : ℝ)) l j := by
    refine ⟨⟨hq.1.1, by nlinarith only [hq.1.2, hL_ge1, hm_pos, hC1m]⟩,
      ⟨by linarith only [hq.2.1, hm23_ge1], by nlinarith only [hq.2.2, hm23_ge1, hC2w]⟩⟩
  have hqs_box : InBox v l_lo (w_lo - m ^ (2 / 3 : ℝ)) (C_en * m) (C_en * m ^ (2 / 3 : ℝ)) qs.1 qs.2 := by
    have hwm : w_mid = w_lo + (C_box * m ^ (2 / 3 : ℝ)) / 2 := rfl
    refine ⟨⟨by nlinarith only [hls_ge, hC_box, hL_ge1, hm_pos], by linarith only [hls_le, hm, hC1m]⟩,
      ⟨by nlinarith only [hw_gt, hwm, hm23_ge1, hC_box],
        by nlinarith only [hw_le, hwm, hm23_ge1, hC_box, hC2w]⟩⟩
  exact ⟨hfeas, hgap_lo, hgap_hi, hw_gt, hw_le, hq_box, hqs_box⟩

/-- Common two-box upper bound engine: given two boxes of widths `C_box * m` and `C_box * m^(2/3)`
and an upper time-gap cap `l - k ≤ D_gap * m`, produces uniform `C > 0, c > 0` such that
simultaneously for all feasible pairs from box 1 to box 2 with `l - k ≤ D_gap * m`,
`F_s(p, q) ≤ C a m^(1/3) - c * (w₂_mid - w₁_mid)^2 / m` off probability `C exp(-c a)`. -/
theorem two_box_upper (srcIn : IN01.Source) {b : Boundary} {r : Rule} (J : TiltWindow b r)
    {K K₀ : Set ℝ} (hK_closed : IsClosed K) (hK_sub : K ⊆ Ioo (b.velocity J.hi) (b.velocity J.lo))
    (hK₀_compact : IsCompact K₀) (hK₀_sub : K₀ ⊆ interior K)
    {C_box D_gap : ℝ} (hC_box : 0 < C_box) (hD_gap : 0 < D_gap) :
    ∃ C > 0, ∃ c > 0,
      ∀ s ∈ Icc J.lo J.hi, b.velocity s ∈ K₀ →
      ∀ (e : Environment) (k₁_lo w₁_lo k₂_lo w₂_lo m a : ℝ), 1 ≤ m → 1 ≤ a →
        let w₁_mid : ℝ := w₁_lo + (C_box * m ^ (2 / 3 : ℝ)) / 2
        let w₂_mid : ℝ := w₂_lo + (C_box * m ^ (2 / 3 : ℝ)) / 2
        (e.law : Measure Noise).real
            {ω | ∃ k i l j : ℤ,
              InBox (b.velocity s) k₁_lo w₁_lo (C_box * m) (C_box * m ^ (2 / 3 : ℝ)) k i ∧
              InBox (b.velocity s) k₂_lo w₂_lo (C_box * m) (C_box * m ^ (2 / 3 : ℝ)) l j ∧
              Feasible k i l j ∧
              (l : ℝ) - (k : ℝ) ≤ D_gap * m ∧
              C * a * m ^ (1 / 3 : ℝ) - c * (w₂_mid - w₁_mid) ^ 2 / m <
                centeredHeight J s ω k i l j} ≤
          C * Real.exp (-c * a) := by
  have hv_hi_pos : 0 < b.velocity J.hi := by
    rw [b.velocity_eq (J.inside _ (right_mem_Icc.mpr J.ordered))]
    exact (b.tilt (J.inside _ (right_mem_Icc.mpr J.ordered))).v_interior.1
  have hv_lo_lt1 : b.velocity J.lo < 1 := by
    rw [b.velocity_eq (J.inside _ (left_mem_Icc.mpr J.ordered))]
    exact (b.tilt (J.inside _ (left_mem_Icc.mpr J.ordered))).v_interior.2
  let η_v : ℝ := min (b.velocity J.hi) (1 - b.velocity J.lo)
  have hη : 0 < η_v := lt_min hv_hi_pos (sub_pos.mpr hv_lo_lt1)
  let L : ℝ := max 1 ((C_box / 2 + 2) / η_v)
  have hL_ge1 : 1 ≤ L := le_max_left _ _
  have hL_pos : 0 < L := zero_lt_one.trans_le hL_ge1
  have hL_buf : (C_box / 2 + 2) / η_v ≤ L := le_max_right _ _
  let C_en : ℝ := max (L + C_box + 1) (C_box + 2)
  have hC_en_pos : 0 < C_en := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  obtain ⟨C_con, hC_con, c_con, hc_con, hcon⟩ :=
    LAT10.box_lower srcIn J hK_closed hK_sub hK₀_compact hK₀_sub hL_pos hC_en_pos
  obtain ⟨C_up, hC_up, c_up, hc_up, hup⟩ :=
    LAT09.point_upper_tail_nat srcIn J hK_closed hK_sub hK₀_compact hK₀_sub
  let M_dur : ℝ := 2 * (L + C_box + 1) + D_gap
  have hM_dur_pos : 0 < M_dur := by dsimp [M_dur]; positivity
  let C_det : ℝ := c_up + M_dur ^ (1 / 3 : ℝ) + 2 * C_con
  have hC_det_pos : 0 < C_det := by dsimp [C_det]; positivity
  let C : ℝ := max C_det (2 * C_con + C_up)
  let c : ℝ := min (c_up / (2 * M_dur)) (min c_con c_up)
  have hC_pos : 0 < C := lt_of_lt_of_le hC_det_pos (le_max_left _ _)
  have hc_pos : 0 < c := lt_min (div_pos hc_up (by positivity)) (lt_min hc_con hc_up)
  refine ⟨C, hC_pos, c, hc_pos, fun s hs_mem hs_K₀ e k₁_lo w₁_lo k₂_lo w₂_lo m a hm ha => ?_⟩
  intro w₁_mid w₂_mid
  let v : ℝ := b.velocity s
  have hv_mem := J.velocity_mem hs_mem
  have hv_lo : η_v ≤ v := (min_le_left _ _).trans hv_mem.1
  have hv_hi : η_v ≤ 1 - v := by
    have : η_v ≤ 1 - b.velocity J.lo := min_le_right _ _
    linarith only [this, hv_mem.2]
  have hm_pos : 0 < m := zero_lt_one.trans_le hm
  have hm13_ge1 : (1 : ℝ) ≤ m ^ (1 / 3 : ℝ) := Real.one_le_rpow hm (by norm_num)
  let Bad : Set Noise :=
    {ω | ∃ k i l j : ℤ,
      InBox v k₁_lo w₁_lo (C_box * m) (C_box * m ^ (2 / 3 : ℝ)) k i ∧
      InBox v k₂_lo w₂_lo (C_box * m) (C_box * m ^ (2 / 3 : ℝ)) l j ∧
      Feasible k i l j ∧
      (l : ℝ) - (k : ℝ) ≤ D_gap * m ∧
      C * a * m ^ (1 / 3 : ℝ) - c * (w₂_mid - w₁_mid) ^ 2 / m < centeredHeight J s ω k i l j}
  change (e.law : Measure Noise).real Bad ≤ C * Real.exp (-c * a)
  -- If no eligible geometric pair exists, `Bad` is empty and the claim is trivial.
  by_cases hex : ∃ k i l j : ℤ,
      InBox v k₁_lo w₁_lo (C_box * m) (C_box * m ^ (2 / 3 : ℝ)) k i ∧
      InBox v k₂_lo w₂_lo (C_box * m) (C_box * m ^ (2 / 3 : ℝ)) l j ∧
      Feasible k i l j ∧ (l : ℝ) - (k : ℝ) ≤ D_gap * m
  swap
  · have hEmpty : Bad = ∅ := by
      ext ω; simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨k, i, l, j, h1, h2, h3, h4, _⟩
      exact hex ⟨k, i, l, j, h1, h2, h3, h4⟩
    rw [hEmpty, measureReal_empty]
    exact mul_nonneg hC_pos.le (Real.exp_pos _).le
  -- Otherwise, witness an eligible pair to deduce feasibility and duration bounds for `(p_*, q_*)`.
  rcases hex with ⟨k₀w, i₀w, l₀w, j₀w, hp₀, hq₀, hfeas₀, hgap₀⟩
  let ps := extStart v k₁_lo w₁_mid L m
  let qs := extEnd v (k₂_lo + C_box * m) w₂_mid L m
  have hps₀ := extStart_props hη hv_lo hv_hi hC_box hm hL_ge1 hL_buf hp₀
  have hqs₀ := extEnd_props hη hv_lo hv_hi hC_box hm hL_ge1 hL_buf hq₀
  have hfeas_ext : Feasible ps.1 ps.2 qs.1 qs.2 := (hps₀.1.trans hfeas₀).trans hqs₀.1
  have hgap_ext_lo : 2 * L * m ≤ (qs.1 : ℝ) - (ps.1 : ℝ) := by
    have hkl₀ : (k₀w : ℝ) ≤ (l₀w : ℝ) := by exact_mod_cast hfeas₀.layer_le
    linarith only [hps₀.2.1, hqs₀.2.1, hkl₀]
  have hgap_ext_hi : (qs.1 : ℝ) - (ps.1 : ℝ) ≤ M_dur * m := by
    dsimp [M_dur]
    linarith only [hps₀.2.2.1, hqs₀.2.2.1, hgap₀]
  let n_ext : ℕ := (qs.1 - ps.1).toNat
  let dx_ext : ℕ := (qs.2 - ps.2).toNat
  have hgap_ge1 : (1 : ℝ) ≤ (qs.1 : ℝ) - (ps.1 : ℝ) := by nlinarith only [hgap_ext_lo, hL_ge1, hm]
  have hn_ext_ge1 : 1 ≤ n_ext := by
    have : (1 : ℤ) ≤ qs.1 - ps.1 := by
      have : ((1 : ℤ) : ℝ) ≤ ((qs.1 - ps.1 : ℤ) : ℝ) := by push_cast; linarith only [hgap_ge1]
      exact_mod_cast this
    dsimp [n_ext]; omega
  have hdx_le_n : dx_ext ≤ n_ext := by
    have h1 := hfeas_ext.1; have h2 := hfeas_ext.2
    dsimp [dx_ext, n_ext]; omega
  have hn_cast : (n_ext : ℝ) = (qs.1 : ℝ) - (ps.1 : ℝ) := by
    have hle : ps.1 ≤ qs.1 := hfeas_ext.layer_le
    have : ((n_ext : ℕ) : ℤ) = qs.1 - ps.1 := by dsimp [n_ext]; omega
    exact_mod_cast this
  have hdx_cast : (dx_ext : ℝ) = ((qs.2 - ps.2 : ℤ) : ℝ) := by
    have h1 := hfeas_ext.1
    dsimp [dx_ext]; exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ qs.2 - ps.2)
  have hdy_cast : ((n_ext - dx_ext : ℕ) : ℝ) = ((qs.1 - qs.2 - (ps.1 - ps.2) : ℤ) : ℝ) := by
    have h1 := hfeas_ext.1; have h2 := hfeas_ext.2
    have : ((n_ext - dx_ext : ℕ) : ℤ) = qs.1 - qs.2 - (ps.1 - ps.2) := by
      dsimp [n_ext, dx_ext]; omega
    exact_mod_cast this
  -- Define the four component bad events and prove `Bad ⊆ E_gm ∪ E_con1 ∪ E_con2 ∪ E_ext`.
  let E_gm : Set Noise := {ω | ¬ (Gradients b r ω ∧ Marks b r ω)}
  let E_con1 : Set Noise :=
    {ω | ∃ k i l j : ℤ,
      InBox v (k₁_lo - (L + 1) * m) (w₁_lo - m ^ (2 / 3 : ℝ)) (C_en * m) (C_en * m ^ (2 / 3 : ℝ)) k i ∧
      InBox v (k₁_lo - (L + 1) * m) (w₁_lo - m ^ (2 / 3 : ℝ)) (C_en * m) (C_en * m ^ (2 / 3 : ℝ)) l j ∧
      Feasible k i l j ∧ L * m ≤ (l : ℝ) - (k : ℝ) ∧
      centeredHeight J s ω k i l j < -C_con * a * m ^ (1 / 3 : ℝ)}
  let E_con2 : Set Noise :=
    {ω | ∃ k i l j : ℤ,
      InBox v k₂_lo (w₂_lo - m ^ (2 / 3 : ℝ)) (C_en * m) (C_en * m ^ (2 / 3 : ℝ)) k i ∧
      InBox v k₂_lo (w₂_lo - m ^ (2 / 3 : ℝ)) (C_en * m) (C_en * m ^ (2 / 3 : ℝ)) l j ∧
      Feasible k i l j ∧ L * m ≤ (l : ℝ) - (k : ℝ) ∧
      centeredHeight J s ω k i l j < -C_con * a * m ^ (1 / 3 : ℝ)}
  let E_ext : Set Noise :=
    {ω | -c_up * ((dx_ext : ℝ) - v * (n_ext : ℝ)) ^ 2 / (n_ext : ℝ) + a * (n_ext : ℝ) ^ (1 / 3 : ℝ) <
      height r ω (ps.2, ps.1 - ps.2) n_ext dx_ext - J.plane s (dx_ext : ℝ) ((n_ext - dx_ext : ℕ) : ℝ)}
  have hBad_sub : Bad ⊆ E_gm ∪ E_con1 ∪ E_con2 ∪ E_ext := by
    intro ω hω
    by_contra hnot
    have hgm : Gradients b r ω ∧ Marks b r ω := by
      by_contra h; exact hnot (Or.inl (Or.inl (Or.inl h)))
    have hnc1 : ω ∉ E_con1 := fun h => hnot (Or.inl (Or.inl (Or.inr h)))
    have hnc2 : ω ∉ E_con2 := fun h => hnot (Or.inl (Or.inr h))
    have hne : ω ∉ E_ext := fun h => hnot (Or.inr h)
    rcases hω with ⟨k, i, l, j, hp, hq, hfeas, _, hbad_gt⟩
    have hps := extStart_props hη hv_lo hv_hi hC_box hm hL_ge1 hL_buf hp
    have hqs := extEnd_props hη hv_lo hv_hi hC_box hm hL_ge1 hL_buf hq
    have hc1 : -C_con * a * m ^ (1 / 3 : ℝ) ≤ centeredHeight J s ω ps.1 ps.2 k i := by
      by_contra hlt
      exact hnc1 ⟨ps.1, ps.2, k, i, hps.2.2.2.2.2.1, hps.2.2.2.2.2.2, hps.1, hps.2.1, not_le.mp hlt⟩
    have hc2 : -C_con * a * m ^ (1 / 3 : ℝ) ≤ centeredHeight J s ω l j qs.1 qs.2 := by
      by_contra hlt
      exact hnc2 ⟨l, j, qs.1, qs.2, hqs.2.2.2.2.2.1, hqs.2.2.2.2.2.2, hqs.1, hqs.2.1, not_le.mp hlt⟩
    have hext_eq :
        height r ω (ps.2, ps.1 - ps.2) n_ext dx_ext - J.plane s (dx_ext : ℝ) ((n_ext - dx_ext : ℕ) : ℝ) =
        centeredHeight J s ω ps.1 ps.2 qs.1 qs.2 := by
      unfold centeredHeight; rw [hdx_cast, hdy_cast]
    have hext : centeredHeight J s ω ps.1 ps.2 qs.1 qs.2 ≤
        -c_up * ((dx_ext : ℝ) - v * (n_ext : ℝ)) ^ 2 / (n_ext : ℝ) + a * (n_ext : ℝ) ^ (1 / 3 : ℝ) := by
      rw [← hext_eq]; exact not_lt.mp hne
    -- Superadditivity: `F(ps, p) + F(p, q) + F(q, qs) ≤ F(ps, qs)`.
    have hsup1 : centeredHeight J s ω ps.1 ps.2 k i + centeredHeight J s ω k i l j ≤
        centeredHeight J s ω ps.1 ps.2 l j :=
      centeredHeight_super J s hgm.1 hgm.2 hps.1 hfeas
    have hsup2 : centeredHeight J s ω ps.1 ps.2 l j + centeredHeight J s ω l j qs.1 qs.2 ≤
        centeredHeight J s ω ps.1 ps.2 qs.1 qs.2 :=
      centeredHeight_super J s hgm.1 hgm.2 (hps.1.trans hfeas) hqs.1
    -- Compare `(dx_ext - v * n_ext)^2 = (w(qs) - w(ps))^2` with `(w₂_mid - w₁_mid)^2`.
    let Δ : ℝ := (dx_ext : ℝ) - v * (n_ext : ℝ)
    have hΔ_eq : Δ = movingPos v qs.1 qs.2 - movingPos v ps.1 ps.2 := by
      dsimp [Δ]; rw [hdx_cast, hn_cast]; unfold movingPos; push_cast; ring
    have hΔ_diff : |Δ - (w₂_mid - w₁_mid)| ≤ 1 := by
      rw [hΔ_eq, abs_le]
      constructor <;> linarith only [hps.2.2.2.1, hps.2.2.2.2.1, hqs.2.2.2.1, hqs.2.2.2.2.1]
    have hΔ_sq : (w₂_mid - w₁_mid) ^ 2 / 2 - 1 ≤ Δ ^ 2 := by
      have hd := abs_le.mp hΔ_diff
      nlinarith only [hd.1, hd.2, sq_nonneg (Δ - (w₂_mid - w₁_mid - Δ))]
    -- Bound the exterior quadratic penalty and `a * n_ext^(1/3)` term.
    have hn_pos : (0 : ℝ) < (n_ext : ℝ) := by rw [hn_cast]; linarith only [hgap_ge1]
    have hn_ge1 : (1 : ℝ) ≤ (n_ext : ℝ) := by rw [hn_cast]; exact hgap_ge1
    have hn_le_Mm : (n_ext : ℝ) ≤ M_dur * m := by rw [hn_cast]; exact hgap_ext_hi
    have hquad_bd :
        -c_up * Δ ^ 2 / (n_ext : ℝ) ≤
          -c * (w₂_mid - w₁_mid) ^ 2 / m + c_up * a * m ^ (1 / 3 : ℝ) := by
      have h1 : -c_up * Δ ^ 2 / (n_ext : ℝ) ≤
          -c_up * ((w₂_mid - w₁_mid) ^ 2 / 2 - 1) / (n_ext : ℝ) := by
        have := mul_le_mul_of_nonneg_left hΔ_sq hc_up.le
        have := div_le_div_of_nonneg_right (show -c_up * Δ ^ 2 ≤ -c_up * ((w₂_mid - w₁_mid) ^ 2 / 2 - 1) by linarith only [this]) hn_pos.le
        exact this
      have h2 : c_up / (n_ext : ℝ) ≤ c_up * a * m ^ (1 / 3 : ℝ) := by
        have hdiv : c_up / (n_ext : ℝ) ≤ c_up := div_le_self hc_up.le hn_ge1
        have ham : c_up ≤ c_up * a * m ^ (1 / 3 : ℝ) := by
          have : (1 : ℝ) ≤ a * m ^ (1 / 3 : ℝ) := one_le_mul_of_one_le_of_one_le ha hm13_ge1
          nlinarith only [hc_up, this]
        exact hdiv.trans ham
      have h3 : c * (w₂_mid - w₁_mid) ^ 2 / m ≤ c_up * (w₂_mid - w₁_mid) ^ 2 / (2 * (n_ext : ℝ)) := by
        have hc_le_q : c ≤ c_up / (2 * M_dur) := min_le_left _ _
        have hden : c_up / (2 * M_dur * m) ≤ c_up / (2 * (n_ext : ℝ)) :=
          div_le_div_of_nonneg_left hc_up.le (by positivity) (by linarith only [hn_le_Mm])
        have hcm : c / m ≤ c_up / (2 * M_dur * m) := by
          have := div_le_div_of_nonneg_right hc_le_q hm_pos.le
          rwa [div_div] at this
        have hmul := mul_le_mul_of_nonneg_right (hcm.trans hden) (sq_nonneg (w₂_mid - w₁_mid))
        have heq1 : c / m * (w₂_mid - w₁_mid) ^ 2 = c * (w₂_mid - w₁_mid) ^ 2 / m := by ring
        have heq2 : c_up / (2 * (n_ext : ℝ)) * (w₂_mid - w₁_mid) ^ 2 =
            c_up * (w₂_mid - w₁_mid) ^ 2 / (2 * (n_ext : ℝ)) := by ring
        linarith only [hmul, heq1, heq2]
      have hsplit : -c_up * ((w₂_mid - w₁_mid) ^ 2 / 2 - 1) / (n_ext : ℝ) =
          -(c_up * (w₂_mid - w₁_mid) ^ 2 / (2 * (n_ext : ℝ))) + c_up / (n_ext : ℝ) := by ring
      have hneg : -c * (w₂_mid - w₁_mid) ^ 2 / m = -(c * (w₂_mid - w₁_mid) ^ 2 / m) := by ring
      linarith only [h1, h2, h3, hsplit, hneg]
    have hn13_bd : a * (n_ext : ℝ) ^ (1 / 3 : ℝ) ≤ M_dur ^ (1 / 3 : ℝ) * a * m ^ (1 / 3 : ℝ) := by
      have h1 : (n_ext : ℝ) ^ (1 / 3 : ℝ) ≤ M_dur ^ (1 / 3 : ℝ) * m ^ (1 / 3 : ℝ) := by
        calc
          (n_ext : ℝ) ^ (1 / 3 : ℝ) ≤ (M_dur * m) ^ (1 / 3 : ℝ) :=
            Real.rpow_le_rpow hn_pos.le hn_le_Mm (by norm_num)
          _ = M_dur ^ (1 / 3 : ℝ) * m ^ (1 / 3 : ℝ) := Real.mul_rpow hM_dur_pos.le hm_pos.le
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ a)
      linarith only [h2, show a * (M_dur ^ (1 / 3 : ℝ) * m ^ (1 / 3 : ℝ)) =
        M_dur ^ (1 / 3 : ℝ) * a * m ^ (1 / 3 : ℝ) by ring]
    have hC_det_le : C_det * a * m ^ (1 / 3 : ℝ) ≤ C * a * m ^ (1 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)
    have hC_det_eq : C_det * a * m ^ (1 / 3 : ℝ) =
        c_up * a * m ^ (1 / 3 : ℝ) + M_dur ^ (1 / 3 : ℝ) * a * m ^ (1 / 3 : ℝ) +
          2 * (C_con * a * m ^ (1 / 3 : ℝ)) := by dsimp [C_det]; ring
    have hΔ_def : Δ = (dx_ext : ℝ) - v * (n_ext : ℝ) := rfl
    rw [hΔ_def] at hquad_bd
    linarith only [hsup1, hsup2, hc1, hc2, hext, hquad_bd, hn13_bd, hC_det_le, hC_det_eq, hbad_gt,
      show -C_con * a * m ^ (1 / 3 : ℝ) = -(C_con * a * m ^ (1 / 3 : ℝ)) by ring,
      show -c * (w₂_mid - w₁_mid) ^ 2 / m = -(c * (w₂_mid - w₁_mid) ^ 2 / m) by ring]
  -- Bound the probability of each of the four component events.
  have hE_gm_zero : (e.law : Measure Noise).real E_gm = 0 := by
    have hae : ∀ᵐ ω ∂(e.law : Measure Noise), Gradients b r ω ∧ Marks b r ω :=
      (valid_of_PC b r e J.pc).and (marks_ae b r e J.pc)
    rw [measureReal_def, ae_iff.mp hae, ENNReal.toReal_zero]
  have hP_con1 : (e.law : Measure Noise).real E_con1 ≤ C_con * Real.exp (-c_con * a) :=
    hcon s hs_mem hs_K₀ e (k₁_lo - (L + 1) * m) (w₁_lo - m ^ (2 / 3 : ℝ)) m a hm ha
  have hP_con2 : (e.law : Measure Noise).real E_con2 ≤ C_con * Real.exp (-c_con * a) :=
    hcon s hs_mem hs_K₀ e k₂_lo (w₂_lo - m ^ (2 / 3 : ℝ)) m a hm ha
  have hP_ext : (e.law : Measure Noise).real E_ext ≤ C_up * Real.exp (-c_up * a) :=
    hup s hs_mem hs_K₀ e (ps.2, ps.1 - ps.2) n_ext dx_ext hn_ext_ge1 hdx_le_n a ha
  have hc_le_con : c ≤ c_con := (min_le_right _ _).trans (min_le_left _ _)
  have hc_le_up : c ≤ c_up := (min_le_right _ _).trans (min_le_right _ _)
  have hexp_con : Real.exp (-c_con * a) ≤ Real.exp (-c * a) :=
    Real.exp_le_exp.mpr (by nlinarith only [ha, hc_le_con])
  have hexp_up : Real.exp (-c_up * a) ≤ Real.exp (-c * a) :=
    Real.exp_le_exp.mpr (by nlinarith only [ha, hc_le_up])
  have hu1 := measureReal_union_le (μ := (e.law : Measure Noise)) (E_gm ∪ E_con1 ∪ E_con2) E_ext
  have hu2 := measureReal_union_le (μ := (e.law : Measure Noise)) (E_gm ∪ E_con1) E_con2
  have hu3 := measureReal_union_le (μ := (e.law : Measure Noise)) E_gm E_con1
  have hmono : (e.law : Measure Noise).real Bad ≤ (e.law : Measure Noise).real (E_gm ∪ E_con1 ∪ E_con2 ∪ E_ext) :=
    measureReal_mono hBad_sub (measure_ne_top _ _)
  have hprob_sum :
      2 * (C_con * Real.exp (-c_con * a)) + C_up * Real.exp (-c_up * a) ≤
        (2 * C_con + C_up) * Real.exp (-c * a) := by
    have h1 := mul_le_mul_of_nonneg_left hexp_con hC_con.le
    have h2 := mul_le_mul_of_nonneg_left hexp_up hC_up.le
    linarith only [h1, h2]
  have hC_prob : (2 * C_con + C_up) * Real.exp (-c * a) ≤ C * Real.exp (-c * a) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  linarith only [hmono, hu1, hu2, hu3, hE_gm_zero, hP_con1, hP_con2, hP_ext, hprob_sum, hC_prob]

/-! ## Section 2: Main exported theorems of Lemma `lem:boxes` (`LAT11.box`, `LAT11.two_box`) -/

/-- **Two-sided simultaneous box estimate (`ksz.tex:824-831, eq:box`)**: for any closed
`K ⊆ Ioo (b.velocity J.hi) (b.velocity J.lo)`, compact `K₀ ⊆ interior K`, and `c₀ > 0, C₀ > 0`,
there exist uniform `C > 0, c > 0` such that for every `s ∈ Icc J.lo J.hi` with
`b.velocity s ∈ K₀`, every `e : Environment`, every `(k₀, w₀) : ℝ × ℝ`, every `m ≥ 1`, and
every `a ≥ 1`, outside an event of probability at most `C exp(-c a)`, every feasible pair
`(k, i), (l, j)` in the moving box of widths `C₀ m` (time) and `C₀ m^(2/3)` (moving space)
with `l - k ≥ c₀ m` satisfies `|centeredHeight J s ω k i l j| ≤ C a m^(1/3)`. -/
theorem box (srcIn : IN01.Source) {b : Boundary} {r : Rule} (J : TiltWindow b r)
    {K K₀ : Set ℝ} (hK_closed : IsClosed K) (hK_sub : K ⊆ Ioo (b.velocity J.hi) (b.velocity J.lo))
    (hK₀_compact : IsCompact K₀) (hK₀_sub : K₀ ⊆ interior K)
    {c₀ C₀ : ℝ} (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) :
    ∃ C > 0, ∃ c > 0,
      ∀ s ∈ Icc J.lo J.hi, b.velocity s ∈ K₀ →
      ∀ (e : Environment) (k₀ w₀ m a : ℝ), 1 ≤ m → 1 ≤ a →
        (e.law : Measure Noise).real
            {ω | ∃ k i l j : ℤ,
              InBox (b.velocity s) k₀ w₀ (C₀ * m) (C₀ * m ^ (2 / 3 : ℝ)) k i ∧
              InBox (b.velocity s) k₀ w₀ (C₀ * m) (C₀ * m ^ (2 / 3 : ℝ)) l j ∧
              Feasible k i l j ∧
              c₀ * m ≤ (l : ℝ) - (k : ℝ) ∧
              C * a * m ^ (1 / 3 : ℝ) < |centeredHeight J s ω k i l j|} ≤
          C * Real.exp (-c * a) := by
  obtain ⟨C₁, hC₁, c₁, hc₁, hlo⟩ :=
    LAT10.box_lower srcIn J hK_closed hK_sub hK₀_compact hK₀_sub hc₀ hC₀
  obtain ⟨C₂, hC₂, c₂, hc₂, hhi⟩ :=
    two_box_upper srcIn J hK_closed hK_sub hK₀_compact hK₀_sub hC₀ hC₀
  let C : ℝ := C₁ + C₂
  let c : ℝ := min c₁ c₂
  have hC_pos : 0 < C := add_pos hC₁ hC₂
  have hc_pos : 0 < c := lt_min hc₁ hc₂
  refine ⟨C, hC_pos, c, hc_pos, fun s hs_mem hs_K₀ e k₀ w₀ m a hm ha => ?_⟩
  have hm_pos : 0 < m := zero_lt_one.trans_le hm
  have hm13_pos : 0 < m ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hm_pos _
  let E_lo : Set Noise :=
    {ω | ∃ k i l j : ℤ,
      InBox (b.velocity s) k₀ w₀ (C₀ * m) (C₀ * m ^ (2 / 3 : ℝ)) k i ∧
      InBox (b.velocity s) k₀ w₀ (C₀ * m) (C₀ * m ^ (2 / 3 : ℝ)) l j ∧
      Feasible k i l j ∧ c₀ * m ≤ (l : ℝ) - (k : ℝ) ∧
      centeredHeight J s ω k i l j < -C₁ * a * m ^ (1 / 3 : ℝ)}
  let E_hi : Set Noise :=
    {ω | ∃ k i l j : ℤ,
      InBox (b.velocity s) k₀ w₀ (C₀ * m) (C₀ * m ^ (2 / 3 : ℝ)) k i ∧
      InBox (b.velocity s) k₀ w₀ (C₀ * m) (C₀ * m ^ (2 / 3 : ℝ)) l j ∧
      Feasible k i l j ∧ (l : ℝ) - (k : ℝ) ≤ C₀ * m ∧
      C₂ * a * m ^ (1 / 3 : ℝ) - c₂ * ((w₀ + (C₀ * m ^ (2 / 3 : ℝ)) / 2) -
        (w₀ + (C₀ * m ^ (2 / 3 : ℝ)) / 2)) ^ 2 / m < centeredHeight J s ω k i l j}
  have hsub :
      {ω | ∃ k i l j : ℤ,
        InBox (b.velocity s) k₀ w₀ (C₀ * m) (C₀ * m ^ (2 / 3 : ℝ)) k i ∧
        InBox (b.velocity s) k₀ w₀ (C₀ * m) (C₀ * m ^ (2 / 3 : ℝ)) l j ∧
        Feasible k i l j ∧ c₀ * m ≤ (l : ℝ) - (k : ℝ) ∧
        C * a * m ^ (1 / 3 : ℝ) < |centeredHeight J s ω k i l j|} ⊆ E_lo ∪ E_hi := by
    intro ω hω
    rcases hω with ⟨k, i, l, j, hp, hq, hfeas, hgap, habs⟩
    rcases lt_or_gt_of_ne (by
      intro h0; rw [h0, abs_zero] at habs
      linarith only [habs, show 0 < C * a * m ^ (1 / 3 : ℝ) by positivity] :
        centeredHeight J s ω k i l j ≠ 0) with hneg | hpos
    · left
      rw [abs_of_neg hneg] at habs
      refine ⟨k, i, l, j, hp, hq, hfeas, hgap, ?_⟩
      have hC₁_le : C₁ * a * m ^ (1 / 3 : ℝ) ≤ C * a * m ^ (1 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith only [hC₂])
          (by positivity)) hm13_pos.le
      linarith only [habs, hC₁_le, show -C₁ * a * m ^ (1 / 3 : ℝ) = -(C₁ * a * m ^ (1 / 3 : ℝ)) by ring]
    · right
      rw [abs_of_pos hpos] at habs
      have hlk_le : (l : ℝ) - (k : ℝ) ≤ C₀ * m := by linarith only [hp.1.1, hq.1.2]
      refine ⟨k, i, l, j, hp, hq, hfeas, hlk_le, ?_⟩
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        zero_div, sub_zero]
      have hC₂_le : C₂ * a * m ^ (1 / 3 : ℝ) ≤ C * a * m ^ (1 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith only [hC₁])
          (by positivity)) hm13_pos.le
      linarith only [habs, hC₂_le]
  have hP1 : (e.law : Measure Noise).real E_lo ≤ C₁ * Real.exp (-c₁ * a) :=
    hlo s hs_mem hs_K₀ e k₀ w₀ m a hm ha
  have hP2 : (e.law : Measure Noise).real E_hi ≤ C₂ * Real.exp (-c₂ * a) :=
    hhi s hs_mem hs_K₀ e k₀ w₀ k₀ w₀ m a hm ha
  have hexp1 : Real.exp (-c₁ * a) ≤ Real.exp (-c * a) :=
    Real.exp_le_exp.mpr (by nlinarith only [ha, min_le_left c₁ c₂])
  have hexp2 : Real.exp (-c₂ * a) ≤ Real.exp (-c * a) :=
    Real.exp_le_exp.mpr (by nlinarith only [ha, min_le_right c₁ c₂])
  have hmono := measureReal_mono hsub (measure_ne_top (e.law : Measure Noise) _)
  have hunion := measureReal_union_le (μ := (e.law : Measure Noise)) E_lo E_hi
  have h1 := mul_le_mul_of_nonneg_left hexp1 hC₁.le
  have h2 := mul_le_mul_of_nonneg_left hexp2 hC₂.le
  dsimp [C]
  linarith only [hmono, hunion, hP1, hP2, h1, h2]

/-- **Simultaneous upper bound for two separated moving boxes (`ksz.tex:832-839, eq:two-box`)**:
for two boxes of widths `m` (time) and `m^(2/3)` (moving space) centered at `(k₁, w₁)` and
`(k₂, w₂)` (with unrestricted moving separation `|w₂ - w₁|` and unrestricted time centers),
outside an event of probability at most `C exp(-c a)`, every feasible pair `(k, i)` in box 1 and
`(l, j)` in box 2 with `m / 2 ≤ l - k ≤ 2 m` satisfies
`centeredHeight J s ω k i l j ≤ C a m^(1/3) - c (w₂ - w₁)^2 / m`. -/
theorem two_box (srcIn : IN01.Source) {b : Boundary} {r : Rule} (J : TiltWindow b r)
    {K K₀ : Set ℝ} (hK_closed : IsClosed K) (hK_sub : K ⊆ Ioo (b.velocity J.hi) (b.velocity J.lo))
    (hK₀_compact : IsCompact K₀) (hK₀_sub : K₀ ⊆ interior K) :
    ∃ C > 0, ∃ c > 0,
      ∀ s ∈ Icc J.lo J.hi, b.velocity s ∈ K₀ →
      ∀ (e : Environment) (k₁ w₁ k₂ w₂ m a : ℝ), 1 ≤ m → 1 ≤ a →
        (e.law : Measure Noise).real
            {ω | ∃ k i l j : ℤ,
              InBox (b.velocity s) (k₁ - m / 2) (w₁ - m ^ (2 / 3 : ℝ) / 2) m (m ^ (2 / 3 : ℝ)) k i ∧
              InBox (b.velocity s) (k₂ - m / 2) (w₂ - m ^ (2 / 3 : ℝ) / 2) m (m ^ (2 / 3 : ℝ)) l j ∧
              Feasible k i l j ∧
              m / 2 ≤ (l : ℝ) - (k : ℝ) ∧ (l : ℝ) - (k : ℝ) ≤ 2 * m ∧
              C * a * m ^ (1 / 3 : ℝ) - c * (w₂ - w₁) ^ 2 / m <
                centeredHeight J s ω k i l j} ≤
          C * Real.exp (-c * a) := by
  obtain ⟨C, hC, c, hc, hcore⟩ :=
    two_box_upper srcIn J hK_closed hK_sub hK₀_compact hK₀_sub
      (C_box := 1) (D_gap := 2) zero_lt_one (by norm_num)
  refine ⟨C, hC, c, hc, fun s hs_mem hs_K₀ e k₁ w₁ k₂ w₂ m a hm ha => ?_⟩
  have hmain := hcore s hs_mem hs_K₀ e
    (k₁ - m / 2) (w₁ - m ^ (2 / 3 : ℝ) / 2) (k₂ - m / 2) (w₂ - m ^ (2 / 3 : ℝ) / 2) m a hm ha
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans hmain
  intro ω hω
  rcases hω with ⟨k, i, l, j, hp, hq, hfeas, _, hhi, hgt⟩
  refine ⟨k, i, l, j, ?_, ?_, hfeas, hhi, ?_⟩
  · simpa only [one_mul] using hp
  · simpa only [one_mul] using hq
  · convert hgt using 2
    ring

/-- Explicit distance-`d` form of `two_box` matching `ksz.tex:832-839` (`|k₂ - k₁| ≤ 4 m`,
`|w₂ - w₁| = d`). -/
theorem two_box_dist (srcIn : IN01.Source) {b : Boundary} {r : Rule} (J : TiltWindow b r)
    {K K₀ : Set ℝ} (hK_closed : IsClosed K) (hK_sub : K ⊆ Ioo (b.velocity J.hi) (b.velocity J.lo))
    (hK₀_compact : IsCompact K₀) (hK₀_sub : K₀ ⊆ interior K) :
    ∃ C > 0, ∃ c > 0,
      ∀ s ∈ Icc J.lo J.hi, b.velocity s ∈ K₀ →
      ∀ (e : Environment) (k₁ w₁ k₂ w₂ d m a : ℝ), 1 ≤ m → 1 ≤ a →
        |k₂ - k₁| ≤ 4 * m → |w₂ - w₁| = d →
        (e.law : Measure Noise).real
            {ω | ∃ k i l j : ℤ,
              InBox (b.velocity s) (k₁ - m / 2) (w₁ - m ^ (2 / 3 : ℝ) / 2) m (m ^ (2 / 3 : ℝ)) k i ∧
              InBox (b.velocity s) (k₂ - m / 2) (w₂ - m ^ (2 / 3 : ℝ) / 2) m (m ^ (2 / 3 : ℝ)) l j ∧
              Feasible k i l j ∧
              m / 2 ≤ (l : ℝ) - (k : ℝ) ∧ (l : ℝ) - (k : ℝ) ≤ 2 * m ∧
              C * a * m ^ (1 / 3 : ℝ) - c * d ^ 2 / m <
                centeredHeight J s ω k i l j} ≤
          C * Real.exp (-c * a) := by
  obtain ⟨C, hC, c, hc, htb⟩ := two_box srcIn J hK_closed hK_sub hK₀_compact hK₀_sub
  refine ⟨C, hC, c, hc, fun s hs hsK₀ e k₁ w₁ k₂ w₂ d m a hm ha _ hd => ?_⟩
  have hsq : d ^ 2 = (w₂ - w₁) ^ 2 := by rw [← hd, sq_abs]
  simpa only [hsq] using htb s hs hsK₀ e k₁ w₁ k₂ w₂ m a hm ha

/-- Specialization of `box` to a symmetric closed neighborhood `[-δ, δ]` of tilt `0`. -/
theorem box_around_zero (srcIn : IN01.Source) {b : Boundary} {r : Rule} (h : b.PC r)
    {c₀ C₀ : ℝ} (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) :
    ∃ (J : TiltWindow b r) (δ C c : ℝ),
      0 ∈ Ioo J.lo J.hi ∧ 0 < δ ∧ Icc (-δ) δ ⊆ Ioo J.lo J.hi ∧ 0 < C ∧ 0 < c ∧
      ∀ s ∈ Icc (-δ) δ,
      ∀ (e : Environment) (k₀ w₀ m a : ℝ), 1 ≤ m → 1 ≤ a →
        (e.law : Measure Noise).real
            {ω | ∃ k i l j : ℤ,
              InBox (b.velocity s) k₀ w₀ (C₀ * m) (C₀ * m ^ (2 / 3 : ℝ)) k i ∧
              InBox (b.velocity s) k₀ w₀ (C₀ * m) (C₀ * m ^ (2 / 3 : ℝ)) l j ∧
              Feasible k i l j ∧
              c₀ * m ≤ (l : ℝ) - (k : ℝ) ∧
              C * a * m ^ (1 / 3 : ℝ) < |centeredHeight J s ω k i l j|} ≤
          C * Real.exp (-c * a) := by
  obtain ⟨J, K, K₀, δ, h0, hδ, hδ_sub, hK_cl, hK_sub, hK₀_cp, hK₀_sub, hmem⟩ :=
    exists_tiltWindow_with_K₀ h
  obtain ⟨C, hC, c, hc, hbox⟩ := box srcIn J hK_cl hK_sub hK₀_cp hK₀_sub hc₀ hC₀
  exact ⟨J, δ, C, c, h0, hδ, hδ_sub, hC, hc, fun s hs e k₀ w₀ m a hm ha =>
    hbox s (hmem s hs).1 (hmem s hs).2 e k₀ w₀ m a hm ha⟩

/-- Specialization of `two_box` to a symmetric closed neighborhood `[-δ, δ]` of tilt `0`. -/
theorem two_box_around_zero (srcIn : IN01.Source) {b : Boundary} {r : Rule} (h : b.PC r) :
    ∃ (J : TiltWindow b r) (δ C c : ℝ),
      0 ∈ Ioo J.lo J.hi ∧ 0 < δ ∧ Icc (-δ) δ ⊆ Ioo J.lo J.hi ∧ 0 < C ∧ 0 < c ∧
      ∀ s ∈ Icc (-δ) δ,
      ∀ (e : Environment) (k₁ w₁ k₂ w₂ m a : ℝ), 1 ≤ m → 1 ≤ a →
        (e.law : Measure Noise).real
            {ω | ∃ k i l j : ℤ,
              InBox (b.velocity s) (k₁ - m / 2) (w₁ - m ^ (2 / 3 : ℝ) / 2) m (m ^ (2 / 3 : ℝ)) k i ∧
              InBox (b.velocity s) (k₂ - m / 2) (w₂ - m ^ (2 / 3 : ℝ) / 2) m (m ^ (2 / 3 : ℝ)) l j ∧
              Feasible k i l j ∧
              m / 2 ≤ (l : ℝ) - (k : ℝ) ∧ (l : ℝ) - (k : ℝ) ≤ 2 * m ∧
              C * a * m ^ (1 / 3 : ℝ) - c * (w₂ - w₁) ^ 2 / m <
                centeredHeight J s ω k i l j} ≤
          C * Real.exp (-c * a) := by
  obtain ⟨J, K, K₀, δ, h0, hδ, hδ_sub, hK_cl, hK_sub, hK₀_cp, hK₀_sub, hmem⟩ :=
    exists_tiltWindow_with_K₀ h
  obtain ⟨C, hC, c, hc, htb⟩ := two_box srcIn J hK_cl hK_sub hK₀_cp hK₀_sub
  exact ⟨J, δ, C, c, h0, hδ, hδ_sub, hC, hc, fun s hs e k₁ w₁ k₂ w₂ m a hm ha =>
    htb s (hmem s hs).1 (hmem s hs).2 e k₁ w₁ k₂ w₂ m a hm ha⟩

end KSZ.Work.LAT11

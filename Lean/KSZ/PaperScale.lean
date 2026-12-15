import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The comparison scales for a fixed positive duration

Use m^36 time steps and keep the logarithmic radius, the cell widths,
the exterior pin cutoff and the fine tolerance of the paper. All
thresholds below may depend on t but are uniform in the cell width.
-/

open Filter
noncomputable section
namespace KSZ

private theorem paper_log (t : ℝ) (ht : 0 < t) :
    ∀ᶠ x : ℝ in atTop, 5 ≤ Real.log x ∧
      Real.log x ≤ Real.log (1/(t/x^36)) ∧ Real.log (1/(t/x^36)) ≤ 37 * Real.log x := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 5,
    Real.tendsto_log_atTop.eventually_ge_atTop |Real.log t|,eventually_gt_atTop 0]
    with x hx hh hp
  rw [Real.log_div one_ne_zero (by positivity), Real.log_one,
    Real.log_div ht.ne' (by positivity),Real.log_pow]
  push_cast
  exact ⟨hx,by linarith [le_abs_self (Real.log t)],by linarith [neg_le_abs (Real.log t)]⟩

/-- A fixed power of the logarithmic scale is absorbed by any positive power. -/
theorem paper_log_power (t : ℝ) (ht : 0 < t) (k : ℕ)
    {C s : ℝ} (hc : 0 < C) (hs : 0 < s) :
    ∀ᶠ x : ℝ in atTop, C * Real.log (1/(t/x^36))^k ≤ x^s := by
  have he := ((isLittleO_log_rpow_rpow_atTop (k:ℝ) hs).const_mul_left
    (C * 37^k)).def (show (0:ℝ) < 1 by norm_num)
  filter_upwards [he, paper_log t ht, eventually_gt_atTop 0] with x hx hh hp
  rw [Real.norm_eq_abs,one_mul,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hp s),
    Real.rpow_natCast] at hx
  have hl : 0 ≤ Real.log (1/(t/x^36)) := by linarith [hh.1,hh.2.1]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hh.2.2 k) hc.le).trans ?_
  rw [mul_pow,← mul_assoc]
  exact (le_abs_self _).trans hx

/-- Exact spatial scale after the m^36 time subdivision. -/
theorem paper_rho {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    ((t/x^36) ^ (1/3:ℝ))^2 = t ^ (2/3:ℝ) / x^24 := by
  rw [← Real.rpow_mul_natCast (by positivity) _ 2,
    show (1/3:ℝ) * ↑(2:ℕ) = 2/3 by norm_num,Real.div_rpow ht.le (by positivity),
    ← Real.rpow_natCast_mul hx.le 36,show (↑(36:ℕ):ℝ)*(2/3) = ↑(24:ℕ) by norm_num,
    Real.rpow_natCast]

/-- Gaussian suppression, displacement and overlap for the literal
logarithmic radius, simultaneously on every admissible cell width. -/
theorem paper_scale (t : ℝ) (ht : 0 < t) :
    ∀ᶠ m : ℕ in atTop,
      let δ := t / (m:ℝ)^36
      let ρ := δ ^ (1/3:ℝ)
      let r := (Real.log (1/δ))^2
      let η := ρ*r
      ∀ w : ℝ, ρ^2/2 ≤ w → w ≤ ρ^2 →
        (88 * Real.log (m:ℝ)) * w ≤ η^2 ∧
        η^2 ≤ (m:ℝ) ^ (-119/5:ℝ) ∧ η^2 ≤ (m:ℝ) ^ (1/5:ℝ) * w := by
  have hm : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hm.eventually (paper_log t ht),hm.eventually_gt_atTop 0,
    hm.eventually (paper_log_power t ht 4 (Real.rpow_pos_of_pos ht (2/3))
      (show (0:ℝ) < 1/5 by norm_num)),
    hm.eventually (paper_log_power t ht 4 (show (0:ℝ) < 2 by norm_num)
      (show (0:ℝ) < 1/5 by norm_num))]
    with m hlog hp hsmall hratio
  intro δ ρ r η w hw hw'
  let L := Real.log (1/δ)
  have hL : 5 ≤ L := hlog.1.trans hlog.2.1
  have hcube : 88 ≤ L^3 := by
    have hb := pow_le_pow_left₀ (by norm_num) hL 3
    linarith
  have hlow : 88 * Real.log (m:ℝ) ≤ r^2 := by
    calc
      _ ≤ L^3 * L := mul_le_mul hcube hlog.2.1 (by linarith [hlog.1]) (by linarith)
      _ = _ := by change L^3 * L = (L^2)^2; ring
  have h₁ : t ^ (2/3:ℝ) * r^2 ≤ (m:ℝ) ^ (1/5:ℝ) := by
    unfold r
    rw [← pow_mul]
    exact hsmall
  have h₂ : 2 * r^2 ≤ (m:ℝ) ^ (1/5:ℝ) := by
    unfold r
    rw [← pow_mul]
    exact hratio
  unfold η
  rw [mul_pow]
  refine ⟨?_,?_,?_⟩
  · rw [mul_comm (ρ^2)]
    exact mul_le_mul hlow hw' (by linarith [sq_nonneg ρ]) (sq_nonneg _)
  · have eq : ρ^2 = t ^ (2/3:ℝ) / (m:ℝ)^24 := paper_rho ht hp
    rw [eq,div_mul_eq_mul_div]
    refine (div_le_div_of_nonneg_right h₁ (by positivity : 0 ≤ (m:ℝ)^24)).trans_eq ?_
    rw [← Real.rpow_natCast (m:ℝ) 24,← Real.rpow_sub hp]
    norm_num
  · calc
      ρ^2 * r^2 = (2*r^2)*(ρ^2/2) := by ring
      _ ≤ _ := mul_le_mul h₂ hw (by positivity) (by positivity)

/-- Bounds on the number of cells, the cutoff for the translated pin,
and the fine oscillation tolerance. -/
theorem paper_sizes (t : ℝ) (ht : 0 < t) :
    ∀ᶠ m : ℕ in atTop,
      let δ := t / (m:ℝ)^36
      let ρ := δ ^ (1/3:ℝ)
      let r := (Real.log (1/δ))^2
      (∀ w : ℝ, ρ^2/2 ≤ w → 2*r/w ≤ (m:ℝ)^25) ∧
      1/δ ≤ (m:ℝ)^37 ∧ δ^3 ≤ ((m:ℝ)^40)⁻¹ := by
  have hm : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hm.eventually_ge_atTop 1,hm.eventually_ge_atTop t,hm.eventually_ge_atTop (1/t),
    hm.eventually (paper_log_power t ht 2
      (show (0:ℝ) < 4 / t ^ (2/3:ℝ) by positivity) (show (0:ℝ) < 1 by norm_num))]
    with m hm₁ hmt hm' hr
  intro δ ρ r
  have hp : 0 < (m:ℝ) := by linarith
  have hρ : 0 < ρ := by unfold ρ δ; positivity
  refine ⟨?_,?_,?_⟩
  · intro w hw
    have hw' : 0 < w := lt_of_lt_of_le (by positivity) hw
    rw [Real.rpow_one] at hr
    have h : 4 * r ≤ (m:ℝ) * t ^ (2/3:ℝ) :=
      (div_le_iff₀ (by positivity)).mp (by rw [← div_mul_eq_mul_div]; exact hr)
    apply (div_le_iff₀ hw').mpr
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ (m:ℝ)^25))
    rw [show ρ^2 = t ^ (2/3:ℝ) / (m:ℝ)^24 from paper_rho ht hp]
    calc
      2*r ≤ (m:ℝ) * t ^ (2/3:ℝ) / 2 := by linarith
      _ = _ := by field_simp
  · calc
      1/δ = (1/t) * (m:ℝ)^36 := by unfold δ; field_simp
      _ ≤ (m:ℝ) * (m:ℝ)^36 := mul_le_mul_of_nonneg_right hm' (by positivity)
      _ = _ := by ring
  · unfold δ
    rw [div_pow,← pow_mul, ← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    calc
      t^3 * (m:ℝ)^40 ≤ (m:ℝ)^3 * (m:ℝ)^40 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le hmt _) (by positivity)
      _ = (m:ℝ)^43 := by ring
      _ ≤ _ := pow_le_pow_right₀ hm₁ (by decide)

/-- The ceiling partition in the paper has an admissible width and
covers exactly the interval of length 2r. -/
theorem paper_partition (t : ℝ) (ht : 0 < t) :
    ∀ᶠ m : ℕ in atTop,
      let δ := t / (m:ℝ)^36
      let ρ := δ ^ (1/3:ℝ)
      let r := (Real.log (1/δ))^2
      let n := ⌈2*r/ρ^2⌉₊
      let w := 2*r/(n:ℝ)
      0 < n ∧ ρ^2/2 ≤ w ∧ w ≤ ρ^2 ∧ (n:ℝ) ≤ (m:ℝ)^25 ∧ (n:ℝ)*w = 2*r := by
  have hm : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [paper_sizes t ht, hm.eventually (paper_log t ht),
    hm.eventually_ge_atTop 1, hm.eventually_ge_atTop t] with m hs hl hm₁ hmt
  intro δ ρ r n w
  have hp : 0 < (m:ℝ) := by linarith
  have hd : δ ≤ 1 := (div_le_one (by positivity)).mpr
    (hmt.trans (le_self_pow₀ hm₁ (by decide)))
  have hδ : 0 < δ := by unfold δ; positivity
  have hr : 1 ≤ r := one_le_pow₀ ((by norm_num : (1:ℝ) ≤ 5).trans (hl.1.trans hl.2.1))
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hδ _
  have hh : ρ^2 ≤ 1 := pow_le_one₀ hρ.le (Real.rpow_le_one hδ.le hd (by norm_num))
  have ha : 1 ≤ 2*r/ρ^2 := (one_le_div (by positivity)).mpr (by linarith)
  have h₁ : 2*r/ρ^2 ≤ (n:ℝ) := Nat.le_ceil _
  have h₂ : (n:ℝ) ≤ 2 * (2*r/ρ^2) := by
    have hh : (n:ℝ) < 2*r/ρ^2 + 1 := Nat.ceil_lt_add_one (zero_le_one.trans ha)
    linarith
  have hn : 0 < (n:ℝ) := lt_of_lt_of_le zero_lt_one (ha.trans h₁)
  have hw : ρ^2/2 ≤ w := by
    rw [← mul_div_assoc] at h₂
    have hb := (le_div_iff₀ (by positivity)).mp h₂
    exact (le_div_iff₀ hn).mpr (by linarith)
  have hw' : w ≤ ρ^2 :=
    (div_le_iff₀ hn).mpr (by linarith [(div_le_iff₀ (by positivity)).mp h₁])
  have he : (n:ℝ)*w = 2*r := mul_div_cancel₀ _ hn.ne'
  have hwpos : 0 < w := lt_of_lt_of_le (by positivity) hw
  have hcount := hs.1 w hw
  rw [← he,mul_div_cancel_right₀ _ hwpos.ne'] at hcount
  exact ⟨by exact_mod_cast hn,hw,hw',hcount,he⟩

end KSZ


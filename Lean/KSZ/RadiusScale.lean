import KSZ.LocalTransform

/-!
# Summing the errors along doubled radii

At the logarithmic radius of the switching construction, exponential
decay pays for an arbitrary prescribed polynomial loss. Successive
doublings also give an extra geometric factor.
-/
open Filter Topology
noncomputable section
namespace KSZ

def growRadius (δ : ℝ) (n : ℕ) : ℝ := slopeRadius δ * 2^n

theorem grow_nonneg (δ : ℝ) (n : ℕ) : 0 ≤ growRadius δ n := by
  unfold growRadius slopeRadius
  positivity

@[simp] theorem grow_zero (δ : ℝ) : growRadius δ 0 = slopeRadius δ := by
  simp [growRadius]

@[simp] theorem grow_succ (δ : ℝ) (n : ℕ) :
    growRadius δ (n+1) = 2 * growRadius δ n := by
  unfold growRadius
  rw [pow_succ]
  ring

theorem grow_tendsto {δ : ℝ} (h : 0 < slopeRadius δ) :
    Tendsto (growRadius δ) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).const_mul_atTop h

theorem radius_power {t c : ℝ} (ht : 0 < t) (hc : 0 < c) (K : ℝ) (k : ℕ) :
    ∀ᶠ m : ℕ in atTop,
      K * Real.exp (-c*slopeRadius (t/(m:ℝ)^36)) ≤ ((m:ℝ)^k)⁻¹ := by
  have hm : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl := Real.tendsto_log_atTop.comp hm
  filter_upwards [hm.eventually_ge_atTop 2, hm.eventually_ge_atTop K, hl.eventually_ge_atTop (Real.log t),
    hl.eventually_ge_atTop (2*((k:ℝ)+1)/c)] with m h2 hK hlog hlarge
  change 2 ≤ (m:ℝ) at h2
  change K ≤ (m:ℝ) at hK
  change Real.log t ≤ Real.log (m:ℝ) at hlog
  change 2*((k:ℝ)+1)/c ≤ Real.log (m:ℝ) at hlarge
  have hp : 0 < (m:ℝ) := by linarith
  have h0 : 0 ≤ Real.log (m:ℝ) := Real.log_nonneg (by linarith)
  let L := Real.log (1/(t/(m:ℝ)^36))
  have hL : Real.log (m:ℝ) ≤ L := by
    unfold L
    rw [Real.log_div one_ne_zero (by positivity), Real.log_one,
      Real.log_div ht.ne' (by positivity), Real.log_pow]
    push_cast
    linarith
  have hsq := mul_le_mul ((div_le_iff₀ hc).mp (hlarge.trans hL)) hL h0
    (mul_nonneg (h0.trans hL) hc.le)
  calc
    _ ≤ Real.exp (Real.log (m:ℝ)) * Real.exp (-c*(L^2/2)) := by
      rw [Real.exp_log hp]
      exact mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le
    _ ≤ Real.exp (-((k:ℝ)*Real.log (m:ℝ))) := by
      rw [← Real.exp_add,Real.exp_le_exp]
      linarith only [hsq]
    _ = _ := by rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hp]

theorem radius_geometric {t c K : ℝ} (ht : 0 < t) (hc : 0 < c) (k : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ,
      K * Real.exp (-c*growRadius (t/(m:ℝ)^36) n) ≤
        (((m:ℝ)^k)⁻¹/2) * (1/2:ℝ)^n := by
  filter_upwards [radius_power ht hc (2*K) k,radius_power ht hc 2 0] with m hm h2 n
  let δ := t/(m:ℝ)^36
  have h0 : Real.exp (-c*slopeRadius δ) ≤ 1/2 := by
    simp only [pow_zero,inv_one] at h2
    unfold δ
    linarith only [h2]
  induction n with
  | zero =>
    rw [grow_zero,pow_zero,mul_one]
    linarith only [hm]
  | succ n ih =>
    have hl : slopeRadius δ ≤ growRadius δ n := by
      have ha : 0 ≤ slopeRadius δ := by unfold slopeRadius; positivity
      exact le_mul_of_one_le_right ha (one_le_pow₀ (by norm_num))
    have he : Real.exp (-c*growRadius δ n) ≤ 1/2 :=
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hl (by linarith))).trans h0
    rw [grow_succ,show -c*(2*growRadius δ n) = -c*growRadius δ n + -c*growRadius δ n by ring,
      Real.exp_add,pow_succ,← mul_assoc,← mul_assoc]
    exact mul_le_mul ih he (Real.exp_pos _).le (by positivity)

end KSZ

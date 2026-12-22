import KSZUnconditional.Resample
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # The weight of a prescribed word of clock labels

For N active rate-one clocks, the probability of a particular ordered
word of k labels by time t is exp(-Nt) t^k/k!. Integrating out the
first waiting time increases k by one.
-/

open MeasureTheory Set KSZ.Model.Exponential
open scoped ENNReal
noncomputable section
namespace KSZ.Unconditional.Clocks

def word (N k : ℕ) (t : ℝ) : ℝ≥0∞ :=
  if 0 ≤ t then ENNReal.ofReal (Real.exp (-(N:ℝ)*t) * t^k / (k.factorial : ℝ)) else 0

theorem word_meas (N k : ℕ) : Measurable (word N k) := by
  unfold word
  exact Measurable.ite measurableSet_Ici (by fun_prop) measurable_const

private theorem combine (N k : ℕ) (t s : ℝ) (hs : s ≤ t) :
    survival s * (survival s ^ N * word (N+1) k (t-s)) =
    ENNReal.ofReal ((Real.exp (-((N+1 : ℕ):ℝ)*t) / (k.factorial : ℝ)) * (t-s)^k) := by
  rw [← mul_assoc, ← pow_succ', word, ite_eq_left (sub_nonneg.mpr hs),survival,
    ← ENNReal.ofReal_pow (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (pow_nonneg (Real.exp_pos _).le _), ← Real.exp_nat_mul,
    ← mul_div_assoc, ← mul_assoc, ← Real.exp_add]
  congr 1
  rw [show ((N+1 : ℕ):ℝ) * -s + -((N+1 : ℕ):ℝ) * (t-s) =
    -((N+1 : ℕ):ℝ) * t by ring]
  ring

private theorem integrate_power (N k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∫⁻ s in Ioc (0:ℝ) t, ENNReal.ofReal
      ((Real.exp (-(N:ℝ)*t) / (k.factorial : ℝ)) * (t-s)^k)) = word N (k+1) t := by
  let c := Real.exp (-(N:ℝ)*t) / (k.factorial : ℝ)
  have hc : 0 ≤ c := by unfold c; positivity
  have hi : IntegrableOn (fun s : ℝ => c * (t-s)^k) (Ioc 0 t) :=
    (show Continuous (fun s : ℝ => c * (t-s)^k) by fun_prop).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hn : ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) t), 0 ≤ c * (t-s)^k := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact mul_nonneg hc (pow_nonneg (sub_nonneg.mpr hs.2) _)
  change (∫⁻ s in Ioc (0:ℝ) t, ENNReal.ofReal (c * (t-s)^k)) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn, ← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun s : ℝ => s^k) t, sub_self,sub_zero,
    integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, word,ite_eq_left ht,
    Nat.factorial_succ]
  unfold c
  push_cast
  congr 1
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem word_step (N k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∫⁻ s, survival s ^ N * word (N+1) k (t-s) ∂expMeasure 1) =
      word (N+1) (k+1) t := by
  have hg : Measurable (fun s : ℝ => survival s ^ N * word (N+1) k (t-s)) :=
    (show Measurable (fun s : ℝ => survival s ^ N) by unfold survival; fun_prop).mul
      ((word_meas _ _).comp (measurable_const.sub measurable_id))
  have hd : Measurable (fun s : ℝ => ENNReal.ofReal (1 * Real.exp (-1*s))) := by fun_prop
  rw [expMeasure,lintegral_withDensity_eq_lintegral_mul _ hd hg, ← integrate_power _ _ ht,
    show Ioc (0:ℝ) t = Iic t ∩ Ioi 0 by ext; simp [and_comm], ← Measure.restrict_restrict measurableSet_Iic, ← lintegral_indicator measurableSet_Iic]
  refine lintegral_congr fun s => ?_
  simp only [Pi.mul_apply,neg_one_mul,one_mul]
  by_cases h : s ≤ t
  · rw [indicator_of_mem (mem_Iic.mpr h)]
    exact combine N k t s h
  · rw [indicator_of_notMem (mt mem_Iic.mp h),word, ite_eq_right (mt sub_nonneg.mp h),
      mul_zero,mul_zero]

end KSZ.Unconditional.Clocks

import KSZ.WindowCount
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Numerical scales for contact counting

The squared displacement divided by the cell width grows between
88 log m and m^(1/5). This suppresses the Gaussian error while keeping
the overlap small. Even at the largest permitted displacement the
sixth-moment comparison leaves a factor m^(-1/3) after rescaling.
-/
open MeasureTheory Filter Topology
noncomputable section
namespace KSZ

/-- Increasing the numerical budgets preserves the same coupling. -/
theorem Transfer.mono {W L : ProfileLaw} {x H e H' e' : ℝ}
    (h : Transfer W L x H e) (hH : H ≤ H') (he : e ≤ e') :
    Transfer W L x H' e' := by
  obtain ⟨Ω,mΩ,P,hP,⟨d⟩⟩ := h.comparison
  exact ⟨Ω,mΩ,P,hP,⟨{ d with
    localize := d.localize.trans he
    restore := d.restore.trans he
    norm := d.norm.trans hH }⟩⟩

namespace Window

private theorem inv_power {m : ℝ} (h : 0 < m) :
    (m^24)⁻¹ = m ^ (-24:ℝ) := by
  rw [← Real.rpow_natCast m 24, ← Real.rpow_neg h.le]
  norm_num

private theorem cost_bound {m η : ℝ} (hm : 2 ≤ m) (hη : η^2 ≤ m ^ (-119/5:ℝ))
    (hs : 2 * (reflectionConstant + 1) ^ (5/6:ℝ) ≤ m ^ (1/3:ℝ)) :
    m^19 * ((m^24)⁻¹ + Real.sqrt m *
      (reflectionConstant * η^2 + (m^24)⁻¹) ^ (5/6:ℝ)) ≤ 1 := by
  have h : 0 < m := by linarith
  have h1 : 1 ≤ m := by linarith
  have hR := reflectionConstant_pos
  have h₁ : m ^ (19:ℝ) * m ^ (-24:ℝ) ≤ 1/2 := by
    rw [← Real.rpow_add h]
    calc
      _ ≤ m ^ (-1:ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
      _ ≤ 1/2 := by rw [Real.rpow_neg_one,← one_div]; exact one_div_le_one_div_of_le
                      (by norm_num) hm
  have hbase : reflectionConstant * η^2 + m ^ (-24:ℝ) ≤
      (reflectionConstant + 1) * m ^ (-119/5:ℝ) := by
    rw [add_one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hη hR.le)
      (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num))
  let A := (reflectionConstant + 1) ^ (5/6:ℝ)
  have h₂ : m ^ (19:ℝ) * (m ^ (1/2:ℝ) *
      (reflectionConstant * η^2 + m ^ (-24:ℝ)) ^ (5/6:ℝ)) ≤ 1/2 := by
    calc
      _ ≤ m ^ (19:ℝ) * (m ^ (1/2:ℝ) *
          ((reflectionConstant + 1) * m ^ (-119/5:ℝ)) ^ (5/6:ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hbase (by norm_num)) (by positivity))
            (by positivity)
      _ = A * (m ^ (19:ℝ) * m ^ (1/2:ℝ) * m ^ ((-119/5:ℝ)*(5/6))) := by
        rw [Real.mul_rpow (by positivity) (by positivity),Real.rpow_mul h.le]
        unfold A
        ring
      _ = A / m ^ (1/3:ℝ) := by
        rw [← Real.rpow_add h,← Real.rpow_add h,
          show (19:ℝ)+1/2+(-119/5)*(5/6) = -(1/3) by norm_num,Real.rpow_neg h.le,← div_eq_mul_inv]
      _ ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by unfold A; linarith)
  rw [mul_add,inv_power h,Real.sqrt_eq_rpow,← Real.rpow_natCast m 19,
    show (↑(19:ℕ):ℝ) = 19 by norm_num]
  linarith

private theorem scaled {W : ProfileLaw} {σ : ProbabilityMeasure ℝ} (d : Window W σ)
    {m : ℝ} (hm : 1 ≤ m) (hη : d.η^2 ≤ m ^ (-119/5:ℝ))
    (hlo : d.η^2 ≤ m ^ (1/5:ℝ) * d.P.w) (hhi : (88 * Real.log m) * d.P.w ≤ d.η^2)
    (hc : (d.P.n:ℝ) ≤ m^25) (hb : bumpNorm ≤ m)
    (hcov : 4 ≤ m ^ (4/5:ℝ)) (hwidth : 169*d.c ≤ m ^ (4/5:ℝ)) :
    d.Scaled m := by
  have h : 0 < m := by linarith
  have hw := d.P.hw
  refine ⟨hc,?_,hb,?_,?_⟩
  · have hu : 1 ≤ m ^ (1/5:ℝ) := Real.one_le_rpow hm (by norm_num)
    calc
      _ ≤ 4 * m ^ (1/5:ℝ) := by
        rw [mul_div_assoc]
        linarith [(div_le_iff₀ hw).mpr hlo]
      _ ≤ m ^ (4/5:ℝ) * m ^ (1/5:ℝ) := mul_le_mul_of_nonneg_right hcov (by positivity)
      _ = m := by rw [← Real.rpow_add h, show (4/5:ℝ)+1/5 = 1 by norm_num,Real.rpow_one]
  · calc
      _ ≤ m^22 * Real.exp (-Real.log (m^22)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.exp_le_exp.mpr
        rw [Real.log_pow]
        norm_num
        exact (div_le_iff₀ (by positivity)).mpr (by linarith)
      _ = 1 := by
        rw [Real.exp_neg,Real.exp_log (by positivity),mul_inv_cancel₀ (by positivity)]
  · rw [← Real.rpow_natCast m 23, show (↑(23:ℕ):ℝ) = 23 by norm_num]
    calc
      _ ≤ m ^ (23:ℝ) * (m ^ (4/5:ℝ) * m ^ (-119/5:ℝ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hwidth hη (sq_nonneg _) (by positivity)) (by positivity)
      _ = 1 := by
        rw [← Real.rpow_add h,← Real.rpow_add h,
          show (23:ℝ)+(4/5 + -119/5) = 0 by norm_num,Real.rpow_zero]

/-- Uniform over laws, partitions, heights, and cell-dependent couplings.
The threshold depends only on the bound for the shift density. -/
theorem eventually_scaled_localized (C : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ {W : ProfileLaw} {σ : ProbabilityMeasure ℝ} (d : Window W σ),
      (88 * Real.log (m:ℝ)) * d.P.w ≤ d.η^2 →
      d.η^2 ≤ (m:ℝ) ^ (-119/5:ℝ) → d.η^2 ≤ (m:ℝ) ^ (1/5:ℝ) * d.P.w →
      (d.P.n:ℝ) ≤ (m:ℝ)^25 → d.c ≤ C →
      (∀ i, ∃ H e, Transfer W d.L (d.P.center i) H e ∧
        H ≤ Real.sqrt m ∧ e ≤ ((m:ℝ)^24)⁻¹) →
      d.Scaled m ∧ d.Localized m := by
  have ht : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hp := (tendsto_rpow_atTop (show (0:ℝ) < 4/5 by norm_num)).comp ht
  have hr := (tendsto_rpow_atTop (show (0:ℝ) < 1/3 by norm_num)).comp ht
  filter_upwards [ht.eventually_ge_atTop 2, ht.eventually_ge_atTop bumpNorm,
      hp.eventually_ge_atTop 4, hp.eventually_ge_atTop (169*C),
      hr.eventually_ge_atTop (2 * (reflectionConstant + 1) ^ (5/6:ℝ))] with m hm hb h₁ h₂ h₃
  intro W σ d hl hη hu hn hc htr
  have h : 1 ≤ (m:ℝ) := le_trans (by norm_num : (1:ℝ) ≤ 2) hm
  refine ⟨scaled d h hη hu hl hn hb h₁
    ((mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 169)).trans h₂),
    Real.sqrt m, ((m:ℝ)^24)⁻¹, ?_, cost_bound hm hη h₃⟩
  intro i
  obtain ⟨H,e,hT,hH,he⟩ := htr i
  exact hT.mono hH he

end Window
end KSZ

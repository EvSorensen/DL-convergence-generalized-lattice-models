import KSZ.WindowCount
import KSZ.WindowRegularity

/-!
# Lower contact at the full Hölder exponent

An auxiliary factor A covers the sixth moment norm, the squared spatial
tolerance after rescaling, and the reflection constant. We retain the
factor explicitly when applying the exponent 5/6 to the reflection bound.
-/
open MeasureTheory
noncomputable section
namespace KSZ.Window

private theorem low_numerical {m A η : ℝ} (hm : 1 ≤ m) (ha : 1 ≤ A)
    (hη : m^24 * η^2 ≤ A) (hc : reflectionConstant + 1 ≤ A) :
    m^20 * ((m^24)⁻¹ + A * (reflectionConstant * η^2 + (m^24)⁻¹) ^ (5/6:ℝ)) ≤
      2*A^3 := by
  have hp : 0 < m := zero_lt_one.trans_le hm
  have hA : 0 < A := zero_lt_one.trans_le ha
  have hR := reflectionConstant_pos
  let u := reflectionConstant * η^2 + (m^24)⁻¹
  have hu : 0 ≤ u := by unfold u; positivity
  have hb : m^24 * u ≤ A^2 := by
    unfold u
    rw [mul_add, mul_left_comm, mul_inv_cancel₀ (by positivity : m^24 ≠ 0)]
    calc
      _ ≤ reflectionConstant * A + A :=
        add_le_add (mul_le_mul_of_nonneg_left hη hR.le) ha
      _ = (reflectionConstant + 1) * A := by ring
      _ ≤ A^2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hc hA.le
  have hroot : m^20 * u ^ (5/6:ℝ) ≤ A^2 := by
    calc
      _ = (m^24 * u) ^ (5/6:ℝ) := by
        rw [Real.mul_rpow (by positivity) hu, ← Real.rpow_natCast m 24,
          ← Real.rpow_mul hp.le, show (↑(24:ℕ):ℝ)*(5/6) = ↑(20:ℕ) by norm_num,
          Real.rpow_natCast]
      _ ≤ (A^2) ^ (5/6:ℝ) := Real.rpow_le_rpow (by positivity) hb (by norm_num)
      _ ≤ (A^2) ^ (1:ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ ha) (by norm_num)
      _ = _ := Real.rpow_one _
  have herr : m^20 * (m^24)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    exact pow_le_pow_right₀ hm (by decide)
  change m^20 * ((m^24)⁻¹ + A * u ^ (5/6:ℝ)) ≤ _
  rw [mul_add, mul_left_comm (m^20) A]
  calc
    _ ≤ A^3 + A * A^2 :=
      add_le_add (herr.trans (one_le_pow₀ ha)) (mul_le_mul_of_nonneg_left hroot hA.le)
    _ = _ := by ring

variable {W : ProfileLaw} {σ : ProbabilityMeasure ℝ} {μ : Law} {δ : ℝ}

/-- The lower-contact estimate costs a factor at most twice the cube of
A, uniformly over the cells. -/
theorem sharp_low (d : Window W σ) (t : Trial W μ δ) {m : ℕ} {A : ℝ}
    (hm : 1 ≤ (m:ℝ)) (ha : 1 ≤ A) (hη : (m:ℝ)^24*d.η^2 ≤ A)
    (hc : reflectionConstant + 1 ≤ A)
    (h : ∀ i, Transfer W d.L (d.P.center i) A (((m:ℝ)^24)⁻¹)) (i : Fin d.P.n) :
    (m:ℝ)^20*(d.data t i).lower ≤ 2*A^3 := by
  rw [(d.data t i).lower_eq (first W μ)]
  exact (mul_le_mul_of_nonneg_left ((h i).low d.brownian d.pos.le)
    (by positivity : 0 ≤ (m:ℝ)^20)).trans (low_numerical hm ha hη hc)

end KSZ.Window


import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Fourier inversion for two independent Gaussian endpoints

The frequency convention is exp(i p·q). Both coordinates have the same
variance v. Thus the inverse transform carries a single factor (2π)⁻².
-/
open MeasureTheory ProbabilityTheory
noncomputable section
namespace KSZ.Endpoints

abbrev Plane := ℝ × ℝ

def phase (p q : Plane) : ℂ :=
  Complex.exp (↑(p.1*q.1 + p.2*q.2) * Complex.I)

def weight (v : ℝ) (p : Plane) : ℝ :=
  Real.exp (-(v/2)*(p.1^2+p.2^2))

def density (v : ℝ) (p : Plane) : ℝ :=
  gaussianPDFReal 0 v.toNNReal p.1 * gaussianPDFReal 0 v.toNNReal p.2

@[simp] theorem norm_phase (p q : Plane) : ‖phase p q‖ = 1 := by
  simp [phase, Complex.norm_exp]

theorem measurable_phase : Measurable (Function.uncurry phase) := by
  unfold Function.uncurry phase
  fun_prop

theorem weight_pos (v : ℝ) (p : Plane) : 0 < weight v p := Real.exp_pos _

theorem measurable_weight (v : ℝ) : Measurable (weight v) := by
  unfold weight
  fun_prop

theorem integrable_weight {v : ℝ} (hv : 0 < v) : Integrable (weight v) := by
  have hi := integrable_exp_neg_mul_sq (show 0 < v/2 by positivity)
  unfold weight
  simp only [mul_add, Real.exp_add]
  exact hi.mul_prod hi

theorem density_nonneg (v : ℝ) (p : Plane) : 0 ≤ density v p :=
  mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _)

theorem measurable_density (v : ℝ) : Measurable (density v) :=
  ((measurable_gaussianPDFReal _ _).comp measurable_fst).mul
    ((measurable_gaussianPDFReal _ _).comp measurable_snd)

theorem integrable_density (v : ℝ) : Integrable (density v) :=
  (integrable_gaussianPDFReal _ _).mul_prod (integrable_gaussianPDFReal _ _)

theorem integral_density {v : ℝ} (hv : 0 < v) : (∫ p : Plane, density v p) = 1 := by
  have hi := integral_gaussianPDFReal_eq_one 0 (Real.toNNReal_pos.mpr hv).ne'
  unfold density
  rw [show (volume : Measure Plane) = (volume : Measure ℝ).prod volume from rfl,
    integral_prod_mul, hi, one_mul]

theorem integral_weight {v : ℝ} (hv : 0 < v) :
    (∫ p : Plane, weight v p) = 2*Real.pi/v := by
  unfold weight
  simp only [mul_add, Real.exp_add]
  rw [show (volume : Measure Plane) = (volume : Measure ℝ).prod volume from rfl,
    integral_prod_mul (fun x : ℝ => Real.exp (-(v/2)*x^2))
      (fun y : ℝ => Real.exp (-(v/2)*y^2)), integral_gaussian, ← sq, Real.sq_sqrt (by positivity)]
  field_simp

theorem density_eq {v : ℝ} (hv : 0 < v) (p : Plane) :
    density v p = (2*Real.pi*v)⁻¹ *
      (Real.exp (-p.1^2/(2*v)) * Real.exp (-p.2^2/(2*v))) := by
  simp only [density, gaussianPDFReal, Real.coe_toNNReal _ hv.le, sub_zero]
  rw [mul_mul_mul_comm, ← sq, inv_pow, Real.sq_sqrt (by positivity)]

private def wave (v x y : ℝ) : ℂ :=
  Complex.exp (↑(-(v/2)) * (y:ℂ)^2 + ((x:ℂ) * Complex.I) * (y:ℂ) + 0)

private theorem factor (v : ℝ) (p q : Plane) :
    (weight v q : ℂ) * phase p q = wave v p.1 q.1 * wave v p.2 q.2 := by
  unfold weight phase wave
  rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem integral_wave {v : ℝ} (hv : 0 < v) (x : ℝ) :
    (∫ y, wave v x y) =
      ((Real.pi:ℂ) / ↑(v/2)) ^ (1/2:ℂ) * ↑(Real.exp (-x^2/(2*v))) := by
  have hb : (↑(-(v/2)) : ℂ).re < 0 := by rw [Complex.ofReal_re]; linarith
  unfold wave
  rw [integral_cexp_quadratic hb,Complex.ofReal_neg,neg_neg,Complex.ofReal_exp]
  congr 2
  rw [mul_pow,Complex.I_sq]
  push_cast
  have hn : (v:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
  field_simp
  ring

/-- Fourier inversion in two dimensions. The two square-root factors
from the one-dimensional integrals multiply to 2π/v. -/
theorem invert {v : ℝ} (hv : 0 < v) (p : Plane) :
    (density v p : ℂ) = (((2 * Real.pi)^2 : ℝ) : ℂ)⁻¹ *
      ∫ q : Plane, (weight v q : ℂ) * phase p q := by
  have hc (z : ℂ) : (z ^ (1/2:ℂ))^2 = z := by
    rw [← Complex.cpow_mul_nat, show (1/2:ℂ) * ↑(2:ℕ) = 1 by norm_num,
      Complex.cpow_one]
  simp_rw [factor]
  rw [show (volume : Measure Plane) = (volume : Measure ℝ).prod volume from rfl,
    integral_prod_mul, integral_wave hv, integral_wave hv, mul_mul_mul_comm
      (((Real.pi:ℂ) / ↑(v/2)) ^ (1/2:ℂ)), ← sq, hc, density_eq hv p]
  simp only [Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_pow,
    Complex.ofReal_ofNat,Complex.ofReal_div]
  have hn : (v:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
  have hπ : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  field_simp

end KSZ.Endpoints


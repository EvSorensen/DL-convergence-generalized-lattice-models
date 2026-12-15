import KSZ.NormalPair

/-!
# Normalization of the Brownian tilt

Each Brownian increment has variance twice the radius. The scalar
Gaussian moment generating function normalizes the exponential at
every complex slope.
-/
open MeasureTheory ProbabilityTheory
noncomputable section
namespace KSZ

private def tiltFactor (R : ℝ) (p : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (p/2*x) * Complex.exp (-(R:ℂ)*p^2/4)

private theorem tiltFactor_integral {R : ℝ} (hR : 0 < R) (p : ℂ) :
    (∫ x, tiltFactor R p x ∂gaussianReal 0 (2*R).toNNReal) = 1 := by
  unfold tiltFactor
  rw [integral_mul_const]
  change complexMGF id (gaussianReal 0 (2*R).toNNReal) (p/2) *
    Complex.exp (-(R:ℂ)*p^2/4) = 1
  rw [complexMGF_id_gaussianReal,← Complex.exp_add,Real.coe_toNNReal _ (by positivity)]
  refine Eq.trans ?_ Complex.exp_zero
  congr 1
  push_cast
  ring

private theorem brownTilt_factor (R : ℝ) (p q : ℂ) (z : ℝ × ℝ) :
    brownTilt R p q z = tiltFactor R p z.1 * tiltFactor R q z.2 := by
  unfold brownTilt tiltFactor
  rw [← Complex.exp_add,← Complex.exp_add,← Complex.exp_add]
  congr 1
  ring

theorem brownTilt_integral {R : ℝ} (hR : 0 < R) (p q : ℂ) :
    (∫ z, brownTilt R p q z ∂incrementPair R) = 1 := by
  simp_rw [brownTilt_factor]
  rw [incrementPair,integral_prod_mul (tiltFactor R p) (tiltFactor R q),
    tiltFactor_integral hR,tiltFactor_integral hR,one_mul]

end KSZ

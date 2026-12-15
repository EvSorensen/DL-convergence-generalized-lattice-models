import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Identification of the two-slope transform

The two real cycle identities imply the normalization and a multiplicative
relation. Restrict the complex derivative to the real axis and differentiate
the product with the inverse cubic exponential. The identity theorem is
then applied once in each variable. No complex logarithm is needed.
-/

open Metric Set Filter Topology
noncomputable section
namespace KSZ

/-- Limiting analytic data on a bidisc. The cycles and the derivative
on the diagonal are required only at real slopes. -/
structure TwoSlope (J : ℂ → ℂ → ℂ) (r : ℝ) : Prop where
  pos : 0 < r
  first : ∀ q : ℂ, ‖q‖ < r → DifferentiableOn ℂ (fun p => J p q) (ball 0 r)
  second : ∀ p : ℂ, ‖p‖ < r → DifferentiableOn ℂ (J p) (ball 0 r)
  cycle₂ : ∀ p q : ℝ, |p| < r → |q| < r → J p q * J q p = 1
  cycle₃ : ∀ p q u : ℝ, |p| < r → |q| < r → |u| < r →
    J p q * J q u * J u p = 1
  diagonal : ∀ m : ℝ, |m| < r →
    deriv (fun z : ℂ => J z m) (m:ℂ) = (m:ℂ)^2/8

namespace TwoSlope

variable {J : ℂ → ℂ → ℂ} {r : ℝ}

/-- Normalization already follows by taking both cycles at slope zero. -/
theorem normalized (h : TwoSlope J r) : J 0 0 = 1 := by
  have hz : |(0:ℝ)| < r := by simpa using h.pos
  have h₂ := h.cycle₂ 0 0 hz hz
  have h₃ := h.cycle₃ 0 0 0 hz hz hz
  rw [h₂,one_mul,Complex.ofReal_zero] at h₃
  exact h₃

/-- The cycles imply a multiplicative identity without choosing a
branch of the logarithm or assuming positivity. -/
theorem factor (h : TwoSlope J r) {p q : ℝ} (hp : |p| < r) (hq : |q| < r) :
    J p q * J q 0 = J p 0 := by
  have hz : |(0:ℝ)| < r := by simpa using h.pos
  have h₂ := h.cycle₂ p 0 hp hz
  have h₃ := h.cycle₃ p q 0 hp hq hz
  rw [Complex.ofReal_zero] at h₂ h₃
  have hn : J 0 p ≠ 0 := by
    intro he
    simp [he] at h₂
  exact mul_right_cancel₀ hn (h₃.trans h₂.symm)

/-- The first-variable derivative on the diagonal gives the scalar
differential equation along the real axis. -/
theorem axis_derivative (h : TwoSlope J r) {m : ℝ} (hm : |m| < r) :
    HasDerivAt (fun x : ℝ => J x 0) ((m:ℂ)^2/8 * J m 0) m := by
  have hmc : ‖(m:ℂ)‖ < r := by rwa [Complex.norm_real,Real.norm_eq_abs]
  have hmb : (m:ℂ) ∈ ball (0:ℂ) r := by rwa [mem_ball,dist_zero_right]
  have hd := ((h.first m hmc).differentiableAt (isOpen_ball.mem_nhds hmb)).hasDerivAt
  rw [h.diagonal m hm] at hd
  apply (hd.comp_ofReal.mul_const (J m 0)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (abs_lt.mp hm).1 (abs_lt.mp hm).2] with x hx
  exact (h.factor (abs_lt.mpr hx) hm).symm

private theorem inverse_cubic (z : ℂ) :
    HasDerivAt (fun p : ℂ => Complex.exp (-(p^3/24)))
      (Complex.exp (-(z^3/24)) * (-(z^2/8))) z := by
  apply HasDerivAt.cexp
  convert (((hasDerivAt_id' z).fun_pow 3).div_const 24).neg using 1
  norm_num
  ring

theorem axis (h : TwoSlope J r) {m : ℝ} (hm : |m| < r) :
    J m 0 = Complex.exp ((m:ℂ)^3/24) := by
  let f := fun x : ℝ => J x 0 * Complex.exp (-((x:ℂ)^3/24))
  have hd : ∀ x ∈ Ioo (-r) r, HasDerivAt f 0 x := by
    intro x hx
    have H := (h.axis_derivative (abs_lt.mpr hx)).mul (inverse_cubic x).comp_ofReal
    convert H using 1
    ring
  have he := isOpen_Ioo.is_const_of_deriv_eq_zero (f := f) isPreconnected_Ioo
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x hx).deriv) (show m ∈ Ioo (-r) r from abs_lt.mp hm)
    (show (0:ℝ) ∈ Ioo (-r) r from ⟨neg_neg_of_pos h.pos,h.pos⟩)
  apply (mul_inv_eq_one₀ (Complex.exp_ne_zero _)).mp
  rw [← Complex.exp_neg]
  exact he.trans (by simp [f,h.normalized])

theorem real_eq (h : TwoSlope J r) {p q : ℝ} (hp : |p| < r) (hq : |q| < r) :
    J p q = Complex.exp (((p:ℂ)^3-(q:ℂ)^3)/24) := by
  rw [sub_div,Complex.exp_sub,eq_div_iff (Complex.exp_ne_zero _),← h.axis hq,← h.axis hp]
  exact h.factor hp hq

/-- Real values on the diameter determine a complex analytic function
on the full disc. Positive real points already accumulate at its center. -/
private theorem disc_eq {f g : ℂ → ℂ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (ball 0 r)) (hg : DifferentiableOn ℂ g (ball 0 r))
    (he : ∀ x : ℝ, |x| < r → f x = g x) :
    EqOn f g (ball 0 r) := by
  apply (hf.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_mem_closure
    (hg.analyticOnNhd isOpen_ball) (convex_ball (0:ℂ) r).isPreconnected
    (mem_ball_self hr)
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let y := min ε r / 2
  have hy : 0 < y := half_pos (lt_min hε hr)
  have hlt : y < min ε r := half_lt_self (lt_min hε hr)
  refine ⟨(y:ℂ),⟨he y ?_,Complex.ofReal_ne_zero.mpr hy.ne'⟩,?_⟩
  · rw [abs_of_pos hy]
    exact hlt.trans_le (min_le_right _ _)
  · rw [dist_zero_left,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy]
    exact hlt.trans_le (min_le_left _ _)

/-- Separate holomorphy suffices. First fix a real second slope, then
fix the complex first slope obtained by continuation. -/
theorem transform (h : TwoSlope J r) {p q : ℂ} (hp : ‖p‖ < r) (hq : ‖q‖ < r) :
    J p q = Complex.exp ((p^3-q^3)/24) := by
  have h₁ (y : ℝ) (hy : |y| < r) :
      J p y = Complex.exp ((p^3-(y:ℂ)^3)/24) := by
    have hy' : ‖(y:ℂ)‖ < r := by rwa [Complex.norm_real,Real.norm_eq_abs]
    exact disc_eq (g := fun z => Complex.exp ((z^3-(y:ℂ)^3)/24))
      h.pos (h.first y hy') (by fun_prop) (fun _ hx => h.real_eq hx hy)
      (show p ∈ ball (0:ℂ) r by rwa [mem_ball,dist_zero_right])
  exact disc_eq (g := fun z => Complex.exp ((p^3-z^3)/24))
    h.pos (h.second p hp) (by fun_prop) h₁
    (show q ∈ ball (0:ℂ) r by rwa [mem_ball,dist_zero_right])

/-- The limiting multipliers in the Fourier argument have unit modulus. -/
theorem norm_imaginary (h : TwoSlope J r) {x y : ℝ} (hx : |x| < r) (hy : |y| < r) :
    ‖J ((x:ℂ)*Complex.I) ((y:ℂ)*Complex.I)‖ = 1 := by
  have small (z : ℝ) (hz : |z| < r) : ‖(z:ℂ)*Complex.I‖ < r := by
    rwa [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  rw [h.transform (small _ hx) (small _ hy)]
  have he : (((x:ℂ)*Complex.I)^3 - ((y:ℂ)*Complex.I)^3)/24 =
      (((y^3-x^3)/24:ℝ):ℂ)*Complex.I := by
    rw [mul_pow,mul_pow,Complex.I_pow_three]
    push_cast
    ring
  rw [he,Complex.norm_exp_ofReal_mul_I]

end TwoSlope
end KSZ


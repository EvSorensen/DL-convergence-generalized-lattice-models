import KSZ.Convolution

/-!
# Inversion with arbitrary middle tests

The two unused Brownian increments supply an integrable majorant on
frequency space. No density of the middle observations is needed.
-/
open MeasureTheory Set
noncomputable section
namespace KSZ.Endpoints
open Window

def coeff (M : Residual) (v : ℝ) (ψ : Middle → ℝ) (q : Plane) : ℂ :=
  ∫ z, ((ψ (middle z) : ℂ) * (weight v q : ℂ)) * phase (-ends z) q
    ∂(M : Measure OutputVector)

variable {ψ : Middle → ℝ} {v : ℝ}

theorem coeff_bound (M : Residual) (v : ℝ) (hψ : UnitTest ψ) (q : Plane) :
    ‖coeff M v ψ q‖ ≤ weight v q := by
  unfold coeff
  refine (norm_integral_le_of_norm_le_const (C := weight v q) ?_).trans_eq (by simp)
  filter_upwards with z
  have h := hψ.range (middle z)
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_phase,mul_one,
    abs_of_nonneg h.1,abs_of_pos (weight_pos v q)]
  exact mul_le_of_le_one_left (weight_pos v q).le h.2

theorem weight_le (hv : 0 < v) (q : Plane) : weight v q ≤ 1 :=
  Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))

private def kernel (v : ℝ) (ψ : Middle → ℝ) (p : Plane)
    (z : OutputVector) (q : Plane) : ℂ :=
  phase p q * (((ψ (middle z) : ℂ) * (weight v q : ℂ)) * phase (-ends z) q)

private theorem kernel_int (M : Residual) (hv : 0 < v) (hψ : UnitTest ψ) (p : Plane) :
    Integrable (Function.uncurry (kernel v ψ p))
      ((M : Measure OutputVector).prod volume) := by
  have hi : Integrable (fun a : OutputVector × Plane => weight v a.2)
      ((M : Measure OutputVector).prod volume) := by
    refine (integrable_prod_iff ((measurable_weight v).comp
      measurable_snd).aestronglyMeasurable).mpr
        ⟨ae_of_all _ fun _ => integrable_weight hv,?_⟩
    exact integrable_const (∫ q : Plane, ‖weight v q‖)
  have ht : Measurable (Function.uncurry (kernel v ψ p)) := by
    have z : Measurable (Prod.fst : OutputVector × Plane → OutputVector) := measurable_fst
    have q : Measurable (Prod.snd : OutputVector × Plane → Plane) := measurable_snd
    have h₁ := measurable_phase.comp ((measurable_const (a := p)).prodMk q)
    have h₂ := Complex.continuous_ofReal.measurable.comp (hψ.meas.comp (middle_meas.comp z))
    have h₃ := Complex.continuous_ofReal.measurable.comp ((measurable_weight v).comp q)
    have h₄ := measurable_phase.comp ((ends_meas.comp z).neg.prodMk q)
    exact h₁.mul ((h₂.mul h₃).mul h₄)
  refine hi.mono' ht.aestronglyMeasurable (ae_of_all _ fun a => ?_)
  have h := hψ.range (middle a.1)
  simp only [Function.uncurry,kernel,norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_phase,
    mul_one,one_mul,abs_of_nonneg h.1,abs_of_pos (weight_pos v a.2)]
  exact mul_le_of_le_one_left (weight_pos v a.2).le h.2

private theorem kernel_coeff (M : Residual) (v : ℝ) (ψ : Middle → ℝ) (p q : Plane) :
    (∫ z, kernel v ψ p z q ∂(M : Measure OutputVector)) = phase p q * coeff M v ψ q :=
  integral_const_mul _ _

theorem wave_int (M : Residual) (hv : 0 < v) (hψ : UnitTest ψ) (p : Plane) :
    Integrable (fun q => phase p q * coeff M v ψ q) := by
  simp_rw [← kernel_coeff]
  exact (kernel_int M hv hψ p).integral_prod_right

theorem coeff_integrable (M : Residual) (hv : 0 < v) (hψ : UnitTest ψ) :
    Integrable (coeff M v ψ) := by
  simpa [phase] using wave_int M hv hψ (0,0)


private theorem phase_sub (p z q : Plane) :
    phase (p-z) q = phase p q * phase (-z) q := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  simp only [Prod.fst_sub,Prod.snd_sub,Prod.fst_neg,Prod.snd_neg]
  push_cast
  ring

private def factor : ℂ := (((2 * Real.pi)^2 : ℝ) : ℂ)⁻¹

private theorem one_kernel (hv : 0 < v) (ψ : Middle → ℝ) (p : Plane) (z : OutputVector) :
    ((ψ (middle z) * density v (p - ends z) : ℝ) : ℂ) =
      factor * ∫ q, kernel v ψ p z q := by
  have he (q : Plane) : kernel v ψ p z q =
      (ψ (middle z) : ℂ) * ((weight v q : ℂ) * phase (p-ends z) q) := by
    rw [kernel,phase_sub]
    ring
  rw [Complex.ofReal_mul,invert hv]
  simp_rw [he]
  rw [integral_const_mul, factor]
  exact mul_left_comm _ _ _

theorem weighted_eq (M : Residual) (hv : 0 < v) (hψ : UnitTest ψ) (p : Plane) :
    (weighted M v ψ p : ℂ) = (((2 * Real.pi)^2 : ℝ) : ℂ)⁻¹ *
      ∫ q : Plane, phase p q * coeff M v ψ q := by
  have he := integral_integral_swap (f := kernel v ψ p) (kernel_int M hv hψ p)
  simp_rw [kernel_coeff] at he
  rw [← he]
  unfold weighted
  rw [← integral_complex_ofReal]
  simp_rw [one_kernel hv ψ p]
  exact integral_const_mul _ _

private theorem norm_factor : ‖(((2 * Real.pi)^2 : ℝ) : ℂ)⁻¹‖ ≤ 1 := by
  rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact inv_le_one_of_one_le₀ (by nlinarith [Real.two_le_pi])

theorem weighted_bound (M N : Residual) (hv : 0 < v) (hψ : UnitTest ψ) (p : Plane) :
    |weighted M v ψ p - weighted N v ψ p| ≤
      ∫ q : Plane, ‖coeff M v ψ q - coeff N v ψ q‖ := by
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,
    weighted_eq M hv hψ,weighted_eq N hv hψ,← mul_sub,norm_mul,
    ← integral_sub (wave_int M hv hψ p) (wave_int N hv hψ p)]
  refine (mul_le_of_le_one_left (norm_nonneg _) norm_factor).trans ?_
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp_rw [← mul_sub,norm_mul,norm_phase,one_mul]

end KSZ.Endpoints

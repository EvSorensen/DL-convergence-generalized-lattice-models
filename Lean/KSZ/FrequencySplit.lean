import KSZ.FourierGaussian

/-!
# Integrating the low- and high-frequency estimates

The pointwise comparison is used only on a square. On its complement
one half of each Gaussian exponent supplies a uniform small factor,
while the other half gives an integrable majorant on the entire plane.
-/

open MeasureTheory Set
noncomputable section
namespace KSZ.Endpoints

def square (R : ℝ) : Set Plane := Icc (-R,-R) (R,R)

theorem square_measurable (R : ℝ) : MeasurableSet (square R) := measurableSet_Icc

theorem volume_square {R : ℝ} (h : 0 < R) : volume.real (square R) = (2*R)^2 := by
  rw [square,← Icc_prod_Icc,measureReal_def,
    show (volume : Measure Plane) = (volume : Measure ℝ).prod volume from rfl,
    Measure.prod_prod,ENNReal.toReal_mul,← measureReal_def,Real.volume_real_Icc,
    max_eq_left (by linarith)]
  ring

theorem weight_outside {v R : ℝ} (hv : 0 < v) (hr : 0 < R) {p : Plane}
    (hp : p ∉ square R) :
    weight v p ≤ Real.exp (-(v/4)*R^2) * weight (v/2) p := by
  have hsq : R^2 ≤ p.1^2 + p.2^2 := by
    by_contra! hh
    have hx := sq_le_sq.mp (show p.1^2 ≤ R^2 by linarith [sq_nonneg p.2])
    have hy := sq_le_sq.mp (show p.2^2 ≤ R^2 by linarith [sq_nonneg p.1])
    rw [abs_of_pos hr] at hx hy
    exact hp ⟨⟨(abs_le.mp hx).1,(abs_le.mp hy).1⟩,⟨(abs_le.mp hx).2,(abs_le.mp hy).2⟩⟩
  rw [weight,weight,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_left hsq hv.le]

/-- An area term plus an explicit Gaussian tail term. -/
theorem frequency_bound {v R e : ℝ} (hv : 0 < v) (hr : 0 < R)
    {f g : Plane → ℂ} (hf : Integrable f) (hg : Integrable g)
    (bf : ∀ p, ‖f p‖ ≤ weight v p) (bg : ∀ p, ‖g p‖ ≤ weight v p)
    (hc : ∀ p ∈ square R, ‖f p - g p‖ ≤ e) :
    (∫ p, ‖f p - g p‖) ≤ (2*R)^2 * e +
      2 * Real.exp (-(v/4)*R^2) * (∫ p : Plane, weight (v/2) p) := by
  let k := 2 * Real.exp (-(v/4)*R^2)
  have h₁ : Integrable ((square R).indicator (fun _ => e)) :=
    (integrable_indicator_iff (square_measurable R)).mpr
      (integrableOn_const (by unfold square; exact measure_Icc_lt_top.ne))
  have h₂ := (integrable_weight (show 0 < v/2 by positivity)).const_mul k
  calc
    _ ≤ ∫ p : Plane, (square R).indicator (fun _ => e) p + k * weight (v/2) p := by
      refine integral_mono (show Integrable (fun p => ‖f p - g p‖) from (hf.sub hg).norm)
        (h₁.add h₂) ?_
      intro p
      dsimp only
      by_cases hp : p ∈ square R
      · rw [indicator_of_mem hp]
        exact (hc _ hp).trans (le_add_of_nonneg_right
          (mul_nonneg (by unfold k; positivity) (weight_pos _ _).le))
      · rw [indicator_of_notMem hp,zero_add]
        refine (norm_sub_le _ _).trans ((add_le_add (bf p) (bg p)).trans ?_)
        unfold k
        linarith only [weight_outside hv hr hp]
    _ = _ := by
      rw [integral_add h₁ h₂,integral_indicator_const _ (square_measurable R),
        smul_eq_mul,volume_square hr,integral_const_mul]

private theorem power_budget {m : ℝ} (hm : 4 ≤ m) :
    m^40 * (8 * (m^260)⁻¹) + (m^200)⁻¹ ≤ (m^190)⁻¹ := by
  have hp : 0 < m := by linarith
  have h1 : 1 ≤ m := by linarith
  have h10 : 9 ≤ m^10 := by
    have h2 : 9 ≤ m^2 := by nlinarith
    exact h2.trans (pow_le_pow_right₀ h1 (by decide))
  calc
    _ = 8 * (m^220)⁻¹ + (m^200)⁻¹ := by field_simp
    _ ≤ 8 * (m^200)⁻¹ + (m^200)⁻¹ := by
      have hh := one_div_le_one_div_of_le (by positivity : 0 < m^200)
        (pow_le_pow_right₀ h1 (by decide : 200 ≤ 220))
      rw [one_div,one_div] at hh
      linarith
    _ = 9 * (m^200)⁻¹ := by ring
    _ ≤ m^10 * (m^200)⁻¹ := mul_le_mul_of_nonneg_right h10 (by positivity)
    _ = (m^190)⁻¹ := by field_simp

/-- The low-frequency area loss and the two tails fit the stated
integral budget. -/
theorem frequency_split {v R : ℝ} {m : ℕ} (hm : 4 ≤ m) (hv : 0 < v) (hr : 0 < R)
    (hl : (2*R)^2 ≤ (m:ℝ)^40)
    (hh : 2 * Real.exp (-(v/4)*R^2) * (2*Real.pi/(v/2)) ≤ ((m:ℝ)^200)⁻¹)
    {f g : Plane → ℂ} (hf : Integrable f) (hg : Integrable g)
    (bf : ∀ p, ‖f p‖ ≤ weight v p) (bg : ∀ p, ‖g p‖ ≤ weight v p)
    (hc : ∀ p ∈ square R, ‖f p - g p‖ ≤ 8 * ((m:ℝ)^260)⁻¹) :
    (∫ p, ‖f p - g p‖) ≤ ((m:ℝ)^190)⁻¹ := by
  refine (frequency_bound hv hr hf hg bf bg hc).trans ?_
  rw [integral_weight (show 0 < v/2 by positivity)]
  exact (add_le_add (mul_le_mul_of_nonneg_right hl (by positivity)) hh).trans
    (power_budget (by exact_mod_cast hm))

end KSZ.Endpoints


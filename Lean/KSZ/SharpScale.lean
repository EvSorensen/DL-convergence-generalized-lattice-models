import KSZ.PaperScale
import KSZ.PaperWindow
import KSZ.BumpDensity
import KSZ.Reflection

/-!
# Arbitrarily small powers in the contact comparison

For a fixed duration and a fixed shift-density bound, one common
threshold handles all windows of the prescribed geometry. The logarithmic
factors in the count, the overlap and the squared displacement each cost
at most m^τ for any fixed positive τ.
-/

open Filter MeasureTheory
noncomputable section
namespace KSZ.Window

private theorem exp_cost {x η w : ℝ} (hx : 0 < x) (hw : 0 < w)
    (h : (88 * Real.log x) * w ≤ η^2) :
    x^22 * Real.exp (-(η^2)/(4*w)) ≤ 1 := by
  calc
    _ ≤ x^22 * Real.exp (-Real.log (x^22)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      rw [Real.log_pow]
      norm_num
      exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    _ = 1 := by
      rw [Real.exp_neg,Real.exp_log (by positivity),mul_inv_cancel₀ (by positivity)]

theorem sharp_scale (t C τ : ℝ) (ht : 0 < t) (hτ : 0 < τ) (h1 : τ ≤ 1) :
    ∀ᶠ m : ℕ in atTop,
      let A := (m:ℝ) ^ τ
      ∀ {W : ProfileLaw} {σ : ProbabilityMeasure ℝ} (d : Window W σ),
        d.Paper (t / (m:ℝ)^36) C →
        1 ≤ (m:ℝ) ∧ 1 ≤ A ∧ bumpNorm ≤ A ∧ A ≤ (m:ℝ) ∧
        (d.P.n:ℝ) ≤ (m:ℝ)^24 * A ∧ 2 + 2*d.η^2/d.P.w ≤ A ∧
        (m:ℝ)^22 * Real.exp (-(d.η^2)/(4*d.P.w)) ≤ 1 ∧
        (m:ℝ)^24 * d.η^2 ≤ A ∧ 169 * d.c ≤ A ∧ reflectionConstant + 1 ≤ A := by
  have hm : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ha := (tendsto_rpow_atTop hτ).comp hm
  have hT : 0 < t ^ (2/3:ℝ) := Real.rpow_pos_of_pos ht _
  filter_upwards [hm.eventually_ge_atTop 1,ha.eventually_ge_atTop 4,
    ha.eventually_ge_atTop bumpNorm,ha.eventually_ge_atTop (169*C),
    ha.eventually_ge_atTop (reflectionConstant+1),paper_scale t ht,
    hm.eventually (paper_log_power t ht 2
      (show (0:ℝ) < 4 / t ^ (2/3:ℝ) by positivity) hτ),
    hm.eventually (paper_log_power t ht 4 (show (0:ℝ) < 8 by norm_num) hτ),
    hm.eventually (paper_log_power t ht 4 hT hτ)]
    with m hm₁ ha₄ hb hc hr hscale hc' ho he
  intro A W σ d hd
  let δ := t / (m:ℝ)^36
  let ρ := δ ^ (1/3:ℝ)
  let r := (Real.log (1/δ))^2
  have hp : 0 < (m:ℝ) := zero_lt_one.trans_le hm₁
  have hρ : 0 < ρ := by unfold ρ δ; positivity
  have hρ₂ : ρ^2 = t ^ (2/3:ℝ) / (m:ℝ)^24 := paper_rho ht hp
  have hη : d.η^2 = ρ^2 * r^2 := by rw [hd.eta,mul_pow]
  have hw : ρ^2/2 ≤ d.P.w := hd.width_min
  have hA : 4 ≤ A := ha₄
  have hA' : A ≤ (m:ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hm₁ h1).trans_eq (Real.rpow_one _)
  refine ⟨hm₁,by linarith only [hA],hb,hA',?_,?_,?_,?_,by rw [hd.density]; exact hc,hr⟩
  · have hspan : (d.P.n:ℝ)*d.P.w = 2*r := by
      have h : d.P.a + (d.P.n:ℝ)*d.P.w = r := hd.right
      rw [show d.P.a = -r from hd.left] at h
      linarith
    have hcount : 4*r ≤ A * t ^ (2/3:ℝ) :=
      (div_le_iff₀ hT).mp (by rw [← div_mul_eq_mul_div]; exact hc')
    apply (mul_le_mul_iff_of_pos_right (sq_pos_of_pos hρ)).mp
    calc
      (d.P.n:ℝ) * ρ^2 ≤ 4*r := by
        have h := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α := ℝ) d.P.n)
        linarith only [h,hspan]
      _ ≤ _ := hcount
      _ = _ := by rw [hρ₂]; field_simp
  · have hu : 8*r^2 ≤ A := by unfold r; rw [← pow_mul]; exact ho
    have hratio : 2*d.η^2/d.P.w ≤ 4*r^2 := by
      apply (div_le_iff₀ d.P.hw).mpr
      rw [hη]
      linarith only [mul_le_mul_of_nonneg_left hw (sq_nonneg r)]
    linarith only [hu,hratio,hA]
  · apply exp_cost hp d.P.hw
    rw [hd.eta]
    exact (hscale _ hd.width_min hd.width_max).1
  · calc
      _ = t ^ (2/3:ℝ) * r^2 := by rw [hη,hρ₂]; field_simp
      _ ≤ A := by unfold r; rw [← pow_mul]; exact he

end KSZ.Window


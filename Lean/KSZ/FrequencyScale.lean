import KSZ.PaperScale
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Fourier scales for the two connectors

The product of the variance with the squared cutoff cancels the
one-third power of the time step. The remaining squared logarithm
absorbs both the reciprocal variance and the required error exponent.
-/
open Filter
noncomputable section
namespace KSZ.Endpoints

def cutoff (δ k : ℝ) := k / δ ^ (1/3:ℝ)
def variance (δ : ℝ) := 3 * Real.log (1/δ)^2 * (δ ^ (1/3:ℝ))^2

private theorem gaussian_decay {L x k ρ : ℝ} (hx : 0 < x) (hk : 0 < k) (hρ : 0 < ρ)
    (hl : 1 ≤ Real.log x) (hL : Real.log x ≤ L)
    (hbig : (4*225)/(3*k^2) ≤ Real.log x) :
    Real.exp (-(3*L^2*ρ^2/4)*(k/ρ)^2) ≤ (x^225)⁻¹ := by
  have he : -(3*L^2*ρ^2/4)*(k/ρ)^2 = -(3*k^2*L^2/4) := by
    field_simp
  have hmin : 4*225 ≤ L * (3*k^2) := (div_le_iff₀ (by positivity)).mp (hbig.trans hL)
  have hd : 4*225*Real.log x ≤ L*(3*k^2)*L :=
    mul_le_mul hmin hL (by linarith) (by linarith)
  rw [he]
  calc
    _ ≤ Real.exp (-(↑(225:ℕ) * Real.log x)) := by
      apply Real.exp_le_exp.mpr
      push_cast
      linarith only [hd]
    _ = _ := by rw [Real.exp_neg,Real.exp_nat_mul,Real.exp_log hx]

private theorem cutoff_bound {x k ρ T : ℝ} (hx : 1 ≤ x) (hT : 0 < T)
    (hs : ρ^2 = T / x^24) (hbig : 4*k^2/T ≤ x) :
    (2*(k/ρ))^2 ≤ x^40 := by
  have hp : 0 < x := by linarith
  rw [mul_pow,div_pow,hs]
  calc
    _ = (4*k^2/T) * x^24 := by field_simp; ring
    _ ≤ x*x^24 := mul_le_mul_of_nonneg_right hbig (by positivity)
    _ = x^25 := (pow_succ' x 24).symm
    _ ≤ _ := pow_le_pow_right₀ hx (by decide)

private theorem reciprocal_bound {x ρ T L : ℝ} (hx : 0 < x) (hT : 0 < T)
    (hs : ρ^2 = T / x^24) (hL : 1 ≤ L) (hbig : 8*Real.pi/(3*T) ≤ x) :
    2 * (2*Real.pi / (3*L^2*ρ^2/2)) ≤ x^25 := by
  have hp : 0 < L := by linarith
  rw [hs]
  calc
    _ = (8*Real.pi/(3*T)) * x^24 / L^2 := by field_simp; ring
    _ ≤ (8*Real.pi/(3*T)) * x^24 := div_le_self (by positivity) (one_le_pow₀ hL)
    _ ≤ x*x^24 := mul_le_mul_of_nonneg_right hbig (by positivity)
    _ = _ := (pow_succ' x 24).symm

theorem frequency_scale {t k : ℝ} (ht : 0 < t) (hk : 0 < k) :
    ∀ᶠ m : ℕ in atTop,
      let δ := t / (m:ℝ)^36
      0 < variance δ ∧ 0 < cutoff δ k ∧ (2*cutoff δ k)^2 ≤ (m:ℝ)^40 ∧
      2 * Real.exp (-(variance δ/4)*(cutoff δ k)^2) * (2*Real.pi/(variance δ/2)) ≤
        ((m:ℝ)^200)⁻¹ := by
  let T := t ^ (2/3:ℝ)
  have hT : 0 < T := Real.rpow_pos_of_pos ht _
  have hc : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl := Real.tendsto_log_atTop.comp hc
  filter_upwards [hc.eventually_ge_atTop 1,hc.eventually_ge_atTop (4*k^2/T),
    hc.eventually_ge_atTop (8*Real.pi/(3*T)),hl.eventually_ge_atTop 1,
    hl.eventually_ge_atTop (Real.log t),hl.eventually_ge_atTop (4*225/(3*k^2))]
    with m hx hcut hrec hlog hlt hbig
  intro δ
  let x := (m:ℝ)
  let L := Real.log (1/δ)
  let ρ := δ ^ (1/3:ℝ)
  change 1 ≤ x at hx
  change 1 ≤ Real.log x at hlog
  change Real.log t ≤ Real.log x at hlt
  have hp : 0 < x := by linarith
  have hδ : 0 < δ := div_pos ht (pow_pos hp _)
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hδ _
  have hL : Real.log x ≤ L := by
    change Real.log x ≤ Real.log (1/(t/x^36))
    rw [Real.log_div one_ne_zero (by positivity),Real.log_one,Real.log_div ht.ne'
      (by positivity),Real.log_pow]
    push_cast
    linarith
  have hL' : 1 ≤ L := hlog.trans hL
  have hLp : 0 < L := by linarith
  have hs : ρ^2 = T/x^24 := paper_rho ht hp
  change 0 < 3*L^2*ρ^2 ∧ 0 < k/ρ ∧ (2*(k/ρ))^2 ≤ x^40 ∧
    2 * Real.exp (-(3*L^2*ρ^2/4)*(k/ρ)^2) * (2*Real.pi/(3*L^2*ρ^2/2)) ≤ (x^200)⁻¹
  refine ⟨by positivity,div_pos hk hρ,cutoff_bound hx hT hs hcut,?_⟩
  rw [mul_comm 2 (Real.exp _),mul_assoc]
  calc
    _ ≤ (x^225)⁻¹ * x^25 :=
      mul_le_mul (gaussian_decay hp hk hρ hlog hL hbig)
        (reciprocal_bound hp hT hs hL' hrec) (by positivity) (by positivity)
    _ = _ := by field_simp

end KSZ.Endpoints

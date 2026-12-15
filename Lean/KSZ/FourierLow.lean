import KSZ.TwoSlope

/-!
# Low-frequency comparison by the two external multipliers

The two models may use different limiting transforms, analytic radii
and finite-radius multipliers. The limiting corrections coincide at
the two frequencies and have unit modulus. Linear perturbation bounds
therefore suffice, even without dividing by either finite multiplier.
-/

noncomputable section
namespace KSZ

/-- A weighted transform A whose external corrections give the same
target B up to error ε. The frequencies include the factor two used in
the Brownian change of drift. -/
structure Corrected (x y : ℝ) (A B : ℂ) (ε : ℝ) : Prop where
  witness : ∃ (J : ℂ → ℂ → ℂ) (r : ℝ), TwoSlope J r ∧ |x| < r ∧ |y| < r ∧
    ∃ P Q : ℂ, ‖P - J 0 ((x:ℂ) * Complex.I)‖ ≤ ε ∧
      ‖Q - J ((y:ℂ) * Complex.I) 0‖ ≤ ε ∧ ‖P*Q*A - B‖ ≤ ε

namespace Corrected

/-- Exact common limiting multiplier, in the order left then right. -/
def phase (x y : ℝ) :=
  Complex.exp ((((y:ℂ)*Complex.I)^3 - ((x:ℂ)*Complex.I)^3)/24)

variable {x y : ℝ} {A A' B : ℂ} {ε : ℝ}

private theorem product_error {P Q L R : ℂ}
    (hL : ‖L‖ = 1) (hR : ‖R‖ = 1)
    (hP : ‖P-L‖ ≤ ε) (hQ : ‖Q-R‖ ≤ ε) (he : ε ≤ 1) :
    ‖L*R - P*Q‖ ≤ 3*ε := by
  have hP' : ‖P‖ ≤ 2 := by
    have hh := (norm_sub_norm_le P L).trans hP
    linarith
  have hmul := mul_le_mul hP' hQ (norm_nonneg _) (by norm_num)
  rw [show L*R - P*Q = (L-P)*R + P*(R-Q) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,hR,mul_one,norm_sub_rev L P,norm_sub_rev R Q]
  linarith only [hP,hmul]

/-- Replacing both approximate multipliers by the common phase costs
at most three further copies of the error. -/
theorem phase_bound (h : Corrected x y A B ε) (he : ε ≤ 1) (ha : ‖A‖ ≤ 1) :
    ‖phase x y‖ = 1 ∧ ‖phase x y * A - B‖ ≤ 4*ε := by
  obtain ⟨J,r,hJ,hx,hy,P,Q,hP,hQ,hB⟩ := h.witness
  have hz : |(0:ℝ)| < r := by simpa using hJ.pos
  have hL : ‖J 0 ((x:ℂ)*Complex.I)‖ = 1 := by
    simpa only [Complex.ofReal_zero,zero_mul] using hJ.norm_imaginary hz hx
  have hR : ‖J ((y:ℂ)*Complex.I) 0‖ = 1 := by
    simpa only [Complex.ofReal_zero,zero_mul] using hJ.norm_imaginary hy hz
  have small (u : ℝ) (hu : |u| < r) : ‖(u:ℂ)*Complex.I‖ < r := by
    rwa [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  have h0 : ‖(0:ℂ)‖ < r := by simpa using hJ.pos
  have hp : phase x y = J 0 ((x:ℂ)*Complex.I) * J ((y:ℂ)*Complex.I) 0 := by
    rw [phase,hJ.transform h0 (small _ hx),hJ.transform (small _ hy) h0,← Complex.exp_add]
    congr 1
    ring
  have hprod : ‖phase x y - P*Q‖ ≤ 3*ε := by
    rw [hp]
    exact product_error hL hR hP hQ he
  refine ⟨by rw [hp,norm_mul,hL,hR,one_mul],?_⟩
  rw [show phase x y * A - B = (phase x y - P*Q)*A + (P*Q*A - B) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  have hh := mul_le_mul_of_nonneg_left ha (norm_nonneg (phase x y - P*Q))
  linarith only [hprod,hh,hB]

theorem compare (h : Corrected x y A B ε) (h' : Corrected x y A' B ε)
    (he : ε ≤ 1) (ha : ‖A‖ ≤ 1) (ha' : ‖A'‖ ≤ 1) : ‖A-A'‖ ≤ 8*ε := by
  obtain ⟨hu,h₁⟩ := h.phase_bound he ha
  have h₂ := (h'.phase_bound he ha').2
  calc
    _ = ‖(phase x y*A - B) + (B - phase x y*A')‖ := by
      rw [sub_add_sub_cancel,← mul_sub,norm_mul,hu,one_mul]
    _ ≤ 8*ε := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_sub_rev B]
      linarith only [h₁,h₂]

end Corrected
end KSZ


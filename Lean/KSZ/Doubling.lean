import KSZ.NestedRadii
import KSZ.RadiusScale
import KSZ.SlopeSequence
import KSZ.ClippedMoments

/-!
# Finite estimates for doubling the window

The change of height is clipped at each radius. A single uniform
exponential moment, independent of the radius, suffices on the bidisc.
-/
open MeasureTheory Filter Topology
noncomputable section
namespace KSZ

variable {R c r C δ : ℝ} {P : SlopeLaw} {p q : ℂ}

def expResponse (r : ℝ) (s : SlopeSample) := Real.exp (4*r*|s.2.2|)

private theorem response_bound (hp : ‖p‖ < r) (hq : ‖q‖ < r) (s : SlopeSample) :
    ‖responseTilt p q s‖^4 ≤ expResponse r s := by
  rw [responseTilt,Complex.norm_exp,← Real.exp_nat_mul,expResponse,Real.exp_le_exp]
  have hu : ((p-q)*(s.2.2:ℂ)/2).re ≤ r * |s.2.2| := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_ofNat]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    have he := (norm_sub_le p q).trans (show ‖p‖ + ‖q‖ ≤ 2*r by linarith)
    linarith [mul_le_mul_of_nonneg_right he (abs_nonneg s.2.2)]
  push_cast
  linarith only [hu]

structure ResponseWindow (R r C : ℝ) (P : SlopeLaw) : Prop where
  normal : AdjacentNormal R P
  clip : ∀ᵐ s ∂(P : Measure SlopeSample), |s.2.2| ≤ R
  moment : (∫ s, expResponse r s ∂(P : Measure SlopeSample)) ≤ C^4

theorem ResponseWindow.fourth (h : ResponseWindow R r C P) (hp : ‖p‖ < r)
    (hq : ‖q‖ < r) (hC : 0 ≤ C) :
    FourthBound (P : Measure SlopeSample) (responseTilt p q) C := by
  have hr : 0 ≤ r := (norm_nonneg _).trans hp.le
  have hi : Integrable (expResponse r) (P : Measure SlopeSample) := by
    refine (integrable_const (Real.exp (4*r*R))).mono' ?_ ?_
    · unfold expResponse
      fun_prop
    filter_upwards [h.clip] with s hs
    rw [expResponse,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left hs (by positivity)
  have hj : Integrable (fun s => ‖responseTilt p q s‖^4) (P : Measure SlopeSample) := by
    refine hi.mono' ((responseTilt_meas p q).norm.pow_const (4:ℕ)).aestronglyMeasurable ?_
    filter_upwards with s
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ ‖responseTilt p q s‖^4)]
    exact response_bound hp hq s
  exact ⟨responseTilt_meas p q,hC,hj,(integral_mono hj hi (response_bound hp hq)).trans h.moment⟩

def slopeError (R r C : ℝ) := C^2 * Real.exp (-4*(3*r^2)*R)

def transformAt (δ : ℝ) (A : ℕ → SlopeLaw) (n : ℕ) := localTransform (growRadius δ n) (A n)

structure Doubling (δ r C : ℝ) (A : ℕ → SlopeLaw) : Prop where
  pos : 0 < slopeRadius δ
  response : ∀ n, ResponseWindow (growRadius δ n) r C (A n)
  pair : ∀ n, NestedRadii (growRadius δ n) (A n) (A (n+1)) (slopeError (growRadius δ n) r C)

namespace Doubling
variable {A : ℕ → SlopeLaw}

theorem positive (h : Doubling δ r C A) (n : ℕ) : 0 < growRadius δ n :=
  mul_pos h.pos (by positivity)

theorem decay (h : Doubling δ r C A) (hC : 0 ≤ C)
    (hp : ‖p‖ < r) (hq : ‖q‖ < r) (n : ℕ) :
    ‖transformAt δ A n p q - transformAt δ A (n+1) p q‖ ≤
      2*C^2 * Real.exp (-(3*r^2)*growRadius δ n) := by
  have hn := (h.response (n+1)).normal
  rw [grow_succ] at hn
  unfold transformAt
  rw [grow_succ]
  exact (h.pair n).decay (h.positive n) hp hq le_rfl hn
    ((h.response n).fourth hp hq hC) ((h.response (n+1)).fourth hp hq hC)

theorem tendsto_error (h : Doubling δ r C A) (hr : 0 < r) :
    Tendsto (fun n => slopeError (growRadius δ n) r C) atTop (𝓝 0) := by
  have ht := (grow_tendsto h.pos).const_mul_atTop
    (show 0 < 4*(3*r^2) by positivity)
  have he := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)).const_mul (C^2)
  simpa only [slopeError,Function.comp_def,neg_mul,mul_zero] using he

end Doubling
end KSZ

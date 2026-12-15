import KSZ.OuterIndep
import KSZ.OuterNormal
import KSZ.BlockProduct
import KSZ.ExternalVector
import KSZ.FourierBounds

/-!
# Multiplying by the two exterior ratios

The observed mixed vector and the all-output vector have exactly
the same interior factor. The denominators below are characteristic
functions of free Brownian increments, hence nonzero at every frequency.
-/
open MeasureTheory Set
noncomputable section
namespace KSZ.Window
open Endpoints

variable {W : ProfileLaw} {σ : ProbabilityMeasure ℝ} {μ : Law}
variable (d : Window W σ) (c : Copies W μ)

def leftRatio (a ξ : ℝ) :=
  (∫ w, wave1 (d.leftPair a w).2 ξ ∂(c.law : Measure LocalizedSample)) /
    Complex.exp (↑(-(d.step/8)*ξ^2 : ℝ))

def rightRatio (b ξ : ℝ) :=
  (∫ w, wave1 (d.rightPair b w).2 ξ ∂(c.law : Measure LocalizedSample)) /
    Complex.exp (↑(-(d.step/8)*ξ^2 : ℝ))

theorem input_decomp (F : Finset ℝ) (a b : ℝ) (w : LocalizedSample) :
    d.outputVector F a b w = join
      (((d.leftPair a w).1,(d.rightPair b w).1) + ends (d.interior F a b w))
      (middle (d.interior F a b w)) := by
  apply Prod.ext
  · simp only [outputVector,join,Prod.fst_add,leftPair,outerLeft,ends,interior]
    ring
  · apply Prod.ext
    · rfl
    · simp only [outputVector,join,Prod.snd_add,rightPair,outerRight,ends,interior]
      ring

theorem output_decomp (F : Finset ℝ) (a b : ℝ) (w : LocalizedSample) :
    d.fullVector F a b w.2 = join
      (((d.leftPair a w).2,(d.rightPair b w).2) + ends (d.interior F a b w))
      (middle (d.interior F a b w)) := by
  apply Prod.ext
  · simp only [fullVector,join,Prod.fst_add,leftPair,outerLeft,ends,interior]
    ring
  · apply Prod.ext
    · rfl
    · simp only [fullVector,join,Prod.snd_add,rightPair,outerRight,ends,interior]
      ring

variable {d c} {F : Finset ℝ} {a b : ℝ} {ψ : Middle → ℝ}

theorem LocalCopies.ratios (h : d.LocalCopies c (d.expanded F))
    (ha : a ∈ F) (hb : b ∈ F) (hab : a ≤ b) (hψ : UnitTest ψ) (q : Plane) :
    d.leftRatio c a q.1 * d.rightRatio c b q.2 *
      transform (c.law : Measure LocalizedSample) (d.outputVector F a b) ψ q =
        transform (c.law : Measure LocalizedSample) (fun w => d.fullVector F a b w.2) ψ q := by
  have hl := h.left_indep ha hb hab
  have hr := h.right_indep ha hb hab
  have hi := block_product (d.leftPair_meas a) (d.rightPair_meas b) (d.interior_meas F a b)
    hl hr Prod.fst measurable_fst (d.input_decomp F a b) hψ q
  have ho := block_product (d.leftPair_meas a) (d.rightPair_meas b) (d.interior_meas F a b)
    hl hr Prod.snd measurable_snd (d.output_decomp F a b) hψ q
  rw [hi,ho,leftRatio,rightRatio]
  have hn (x : ℝ) : Complex.exp (↑(-(d.step/8)*x^2 : ℝ)) ≠ 0 := Complex.exp_ne_zero _
  have he₁ : (∫ w, wave1 (d.leftPair a w).1 q.1 ∂(c.law : Measure LocalizedSample)) =
      Complex.exp (↑(-(d.step/8)*q.1^2 : ℝ)) := d.left_normal c a q.1
  have he₂ : (∫ w, wave1 (d.rightPair b w).1 q.2 ∂(c.law : Measure LocalizedSample)) =
      Complex.exp (↑(-(d.step/8)*q.2^2 : ℝ)) := d.right_normal c b q.2
  rw [he₁,he₂,div_mul_div_comm,← mul_assoc,div_mul_cancel₀ _ (mul_ne_zero (hn _) (hn _))]

end KSZ.Window

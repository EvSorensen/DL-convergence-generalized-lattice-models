import KSZ.OuterBlocks

/-!
# Characteristic functions of the exterior Brownian blocks

Each block spans half a normalized radius, hence one eighth of the
physical step. The variance-two Brownian convention gives variance
equal to one quarter of the step.
-/
open MeasureTheory ProbabilityTheory
noncomputable section
namespace KSZ.Window

variable {W : ProfileLaw} {σ : ProbabilityMeasure ℝ} {μ : Law}
variable (d : Window W σ) (c : Copies W μ)

private theorem block_normal {x y : ℝ} (h : y-x = d.step/8) (ξ : ℝ) :
    (∫ w : LocalizedSample, Complex.exp (↑(-(w.1.1 y - w.1.1 x)*ξ) * Complex.I)
      ∂(c.law : Measure LocalizedSample)) =
      Complex.exp (↑(-(d.step/8)*ξ^2 : ℝ)) := by
  let f := fun w : LocalizedSample => w.1.1 y - w.1.1 x
  let g := fun u : ℝ => Complex.exp (↑(-ξ) * (u:ℂ) * Complex.I)
  have hp : 0 < d.step := d.P.hw.trans_le d.rough
  have ho : 0 ≤ y-x := by linarith
  have hi := d.brownian.increment_law x y
  have hf : MeasurePreserving f (c.law : Measure LocalizedSample)
      (gaussianReal 0 (2 * |y-x|).toNNReal) :=
    (show MeasurePreserving (fun B : Profile => B y - B x) (W : Measure Profile) _ from
      ⟨(ContinuousMap.measurable_eval y).sub (ContinuousMap.measurable_eval x),hi.map_eq⟩).comp
        c.input_preserving
  have hg : Measurable g := by unfold g; fun_prop
  calc
    _ = ∫ w, g (f w) ∂(c.law : Measure LocalizedSample) := by
      apply integral_congr_ae
      filter_upwards with w
      unfold g f
      congr 1
      push_cast
      ring
    _ = ∫ u, g u ∂gaussianReal 0 (2 * |y-x|).toNNReal := by
      rw [← hf.map_eq, integral_map hf.measurable.aemeasurable hg.aestronglyMeasurable]
    _ = _ := by
      unfold g
      rw [← charFun_apply_real, charFun_gaussianReal, Real.coe_toNNReal _ (by positivity),
        abs_of_nonneg ho, h]
      congr 1
      push_cast
      ring

theorem left_normal (a ξ : ℝ) :
    (∫ w, Complex.exp (↑(-((d.leftPair a w).1)*ξ) * Complex.I)
      ∂(c.law : Measure LocalizedSample)) =
      Complex.exp (↑(-(d.step/8)*ξ^2 : ℝ)) := by
  apply d.block_normal c (x := d.physical (d.outerLeft a)) (y := d.physical (d.innerLeft a))
  unfold physical innerLeft
  linarith only [d.scale_mul]

theorem right_normal (b ξ : ℝ) :
    (∫ w, Complex.exp (↑(-((d.rightPair b w).1)*ξ) * Complex.I)
      ∂(c.law : Measure LocalizedSample)) =
      Complex.exp (↑(-(d.step/8)*ξ^2 : ℝ)) := by
  apply d.block_normal c (x := d.physical (d.innerRight b)) (y := d.physical (d.outerRight b))
  unfold physical innerRight
  linarith only [d.scale_mul]

end KSZ.Window


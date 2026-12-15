import KSZ.BrownFourth
import KSZ.NormalTilt

/-!
# Comparing two coupled radii

At the larger radius, the additional Brownian increments are independent
of the entire smaller observation. The two localized changes need only
agree with high probability. No independence involving the larger
change is assumed.
-/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace KSZ

abbrev CoupledSample := SlopeSample × SlopeSample

def extra (w : CoupledSample) := adjacent w.2 - adjacent w.1

theorem extra_meas : Measurable extra :=
  (measurable_adjacent.comp measurable_snd).sub (measurable_adjacent.comp measurable_fst)

structure NestedRadii (R : ℝ) (P Q : SlopeLaw) (e : ℝ) : Prop where
  coupling : ∃ π : ProbabilityMeasure CoupledSample,
    MeasurePreserving Prod.fst (π : Measure CoupledSample) (P : Measure SlopeSample) ∧
    MeasurePreserving Prod.snd (π : Measure CoupledSample) (Q : Measure SlopeSample) ∧
    MeasurePreserving extra (π : Measure CoupledSample) (incrementPair R) ∧
    IndepFun Prod.fst extra (π : Measure CoupledSample) ∧
    (π : Measure CoupledSample).real {w | w.1.2.2 ≠ w.2.2.2} ≤ e

variable {R c r C e : ℝ} {P Q : SlopeLaw} {π : Measure CoupledSample}
variable {p q : ℂ}

private theorem extra_factor (R : ℝ) (p q : ℂ) (w : CoupledSample) :
    brownTilt (2*R) p q (adjacent w.2) * responseTilt p q w.1 =
      tiltWeight R p q w.1 * brownTilt R p q (extra w) := by
  unfold brownTilt responseTilt tiltWeight
  rw [← Complex.exp_add,← Complex.exp_add]
  congr 1
  simp only [extra,adjacent,Prod.fst_sub,Prod.snd_sub]
  push_cast
  ring

private theorem lift_integral {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {μ : Measure Ω} {ν : Measure X} {x : Ω → X} {f : X → ℂ}
    (hx : MeasurePreserving x μ ν) (hf : Measurable f) :
    (∫ w, f (x w) ∂μ) = ∫ y, f y ∂ν := by
  rw [← hx.map_eq]
  exact (integral_map hx.measurable.aemeasurable hf.aestronglyMeasurable).symm

private theorem extend_tilt (hR : 0 < R)
    (hx : MeasurePreserving Prod.fst π (P : Measure SlopeSample))
    (hy : MeasurePreserving extra π (incrementPair R)) (hi : IndepFun Prod.fst extra π)
    (p q : ℂ) :
    (∫ w, brownTilt (2*R) p q (adjacent w.2) * responseTilt p q w.1 ∂π) =
      localTransform R P p q := by
  simp_rw [extra_factor]
  have he : IndepFun (fun w => tiltWeight R p q w.1) (fun w => brownTilt R p q (extra w)) π :=
    hi.comp (tiltWeight_meas R p q) (brownTilt_meas R p q)
  rw [he.integral_fun_mul_eq_mul_integral
    ((tiltWeight_meas _ _ _).comp measurable_fst).aestronglyMeasurable
    ((brownTilt_meas _ _ _).comp extra_meas).aestronglyMeasurable]
  rw [localTransform,lift_integral hx (tiltWeight_meas _ _ _),lift_integral hy (brownTilt_meas _ _ _),
    brownTilt_integral hR, mul_one]

private theorem larger_tilt (hy : MeasurePreserving Prod.snd π (Q : Measure SlopeSample))
    (R : ℝ) (p q : ℂ) :
    (∫ w, brownTilt (2*R) p q (adjacent w.2) * responseTilt p q w.2 ∂π) =
      localTransform (2*R) Q p q := by
  simp_rw [← tiltWeight_eq]
  exact lift_integral hy (tiltWeight_meas _ _ _)

theorem NestedRadii.bound (h : NestedRadii R P Q e) (hR : 0 < R)
    (hp : ‖p‖ < r) (hq : ‖q‖ < r) (hc : 3*r^2 ≤ c)
    (hn : AdjacentNormal (2*R) Q)
    (hf : FourthBound (P : Measure SlopeSample) (responseTilt p q) C)
    (hg : FourthBound (Q : Measure SlopeSample) (responseTilt p q) C) :
    ‖localTransform R P p q - localTransform (2*R) Q p q‖ ≤
      Real.exp (c*R) * (C+C) * Real.sqrt e := by
  obtain ⟨M,hx,hy,he,hi,hm⟩ := h.coupling
  have hz := (brown_fourth hR hp hq hc).transport (hn.comp hy)
  rw [← extend_tilt hR hx he hi,← larger_tilt hy R]
  refine radius_comparison hz (hf.transport hx) (hg.transport hy) hm ?_
  intro w hw
  have hd : w.1.2.2 = w.2.2.2 := not_not.mp hw
  simp only [Function.comp_apply,responseTilt,hd]

theorem NestedRadii.decay (h : NestedRadii R P Q (C^2 * Real.exp (-4*c*R))) (hR : 0 < R)
    (hp : ‖p‖ < r) (hq : ‖q‖ < r) (hc : 3*r^2 ≤ c)
    (hn : AdjacentNormal (2*R) Q)
    (hf : FourthBound (P : Measure SlopeSample) (responseTilt p q) C)
    (hg : FourthBound (Q : Measure SlopeSample) (responseTilt p q) C) :
    ‖localTransform R P p q - localTransform (2*R) Q p q‖ ≤
      2*C^2 * Real.exp (-c*R) := by
  refine (h.bound hR hp hq hc hn hf hg).trans_eq ?_
  have he : C^2 * Real.exp (-4*c*R) = (C * Real.exp (-2*c*R))^2 := by
    rw [mul_pow,sq (Real.exp _),← Real.exp_add]
    ring_nf
  rw [he,Real.sqrt_sq (mul_nonneg hf.nonneg (Real.exp_pos _).le),
    show -c*R = c*R + (-2*c*R) by ring, Real.exp_add]
  ring

end KSZ

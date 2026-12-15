import KSZ.SmoothTransform

/-!
# Transform of three independent blocks

Only the exterior blocks contribute the two scalar characteristic
functions. The middle observation and both residual connector heights
remain together in a single weighted transform.
-/
open MeasureTheory ProbabilityTheory
noncomputable section
namespace KSZ.Endpoints
open Window

def wave1 (x ξ : ℝ) : ℂ := Complex.exp (↑(-x * ξ) * Complex.I)

@[simp] theorem norm_wave1 (x ξ : ℝ) : ‖wave1 x ξ‖ = 1 := by
  simp [wave1,Complex.norm_exp]

theorem wave1_meas (ξ : ℝ) : Measurable fun x => wave1 x ξ := by
  unfold wave1
  fun_prop

private theorem phase_blocks (l r : ℝ) (z q : Plane) :
    phase (-((l,r) + z)) q = wave1 l q.1 * (phase (-z) q * wave1 r q.2) := by
  unfold phase wave1
  rw [← Complex.exp_add,← Complex.exp_add]
  congr 1
  simp only [Prod.fst_neg,Prod.snd_neg,Prod.fst_add,Prod.snd_add]
  push_cast
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem block_product [IsProbabilityMeasure P] {L R : Ω → Plane} {Z f : Ω → OutputVector}
    (hL : Measurable L) (hR : Measurable R) (hZ : Measurable Z)
    (hi : IndepFun L (fun w => (Z w,R w)) P) (hj : IndepFun Z R P)
    (e : Plane → ℝ) (he : Measurable e)
    (eq : ∀ w, f w = join ((e (L w),e (R w)) + ends (Z w)) (middle (Z w)))
    {ψ : Middle → ℝ} (hψ : UnitTest ψ) (q : Plane) :
    transform P f ψ q = (∫ w, wave1 (e (L w)) q.1 ∂P) *
      (∫ w, wave1 (e (R w)) q.2 ∂P) * transform P Z ψ q := by
  let A := fun p => wave1 (e p) q.1
  let B := fun p => wave1 (e p) q.2
  let H (z : OutputVector) := (ψ (middle z) : ℂ) * phase (-ends z) q
  have ha : Measurable A := (wave1_meas q.1).comp he
  have hb : Measurable B := (wave1_meas q.2).comp he
  have hp := measurable_phase.comp (ends_meas.neg.prodMk (measurable_const (a := q)))
  have hu := Complex.measurable_ofReal.comp (hψ.meas.comp middle_meas)
  have hh : Measurable H := hu.mul hp
  have hpair : Measurable (fun p : OutputVector × Plane => H p.1 * B p.2) :=
    (hh.comp measurable_fst).mul (hb.comp measurable_snd)
  have hi' : IndepFun (fun w => A (L w)) (fun w => H (Z w) * B (R w)) P :=
    hi.comp ha hpair
  have hj' : IndepFun (fun w => H (Z w)) (fun w => B (R w)) P :=
    hj.comp hh hb
  have hprod (w : Ω) : H (f w) = A (L w) * (H (Z w) * B (R w)) := by
    rw [eq]
    change (ψ (middle (Z w)) : ℂ) * phase (-((e (L w),e (R w)) + ends (Z w))) q = _
    rw [phase_blocks]
    unfold A H B
    ring
  have hz := hh.comp hZ
  have hr := hb.comp hR
  change (∫ w, H (f w) ∂P) = (∫ w, A (L w) ∂P) * (∫ w, B (R w) ∂P) * ∫ w, H (Z w) ∂P
  simp_rw [hprod]
  rw [hi'.integral_fun_mul_eq_mul_integral (ha.comp hL).aestronglyMeasurable
    (hz.mul hr).aestronglyMeasurable,
    hj'.integral_fun_mul_eq_mul_integral hz.aestronglyMeasurable hr.aestronglyMeasurable]
  ring

end KSZ.Endpoints

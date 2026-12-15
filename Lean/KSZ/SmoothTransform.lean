import KSZ.IndependentNoise

/-!
# Characteristic function after adding the independent connectors

The smoothing identity for unit tests determines a pushforward law.
Under this law the joint transform factors into the transform of the
residual endpoints, weighted by the middle test, and the characteristic
function of the added Gaussian pair.
-/
open MeasureTheory ProbabilityTheory
noncomputable section
namespace KSZ.Endpoints
open Window

def transform {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f : Ω → OutputVector) (ψ : Middle → ℝ) (q : Plane) : ℂ :=
  ∫ w, (ψ (middle (f w)) : ℂ) * phase (-ends (f w)) q ∂P

private def noisy (p : OutputVector × Plane) : OutputVector :=
  join (p.2 + ends p.1) (middle p.1)

private theorem noisy_meas : Measurable noisy := by
  have hm : Measurable (fun p : OutputVector × Plane => (p.2 + ends p.1,middle p.1)) :=
    (measurable_snd.add (ends_meas.comp measurable_fst)).prodMk
      (middle_meas.comp measurable_fst)
  exact join_meas.comp hm

private abbrev pairLaw (v : ℝ) : Measure Plane :=
  (gaussianReal 0 v.toNNReal).prod (gaussianReal 0 v.toNNReal)

private theorem noisy_smooth (M : Residual) {v : ℝ} (hv : 0 < v) :
    Smooth ((M : Measure OutputVector).prod (pairLaw v)) noisy v M := by
  have hi : IndepFun Prod.fst Prod.snd ((M : Measure OutputVector).prod (pairLaw v)) :=
    indepFun_prod measurable_id measurable_id
  exact smooth_of_indep hv measurePreserving_fst measurePreserving_snd hi.symm
    (ae_of_all _ fun _ => rfl)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {f : Ω → OutputVector} {v : ℝ} {M : Residual}

private theorem law_eq (h : Smooth P f v M) (hv : 0 < v) (hf : Measurable f) :
    P.map f = ((M : Measure OutputVector).prod (pairLaw v)).map noisy := by
  apply Measure.ext
  intro s hs
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  let g := s.indicator (fun _ => (1:ℝ))
  have hg : UnitTest g := UnitTest.indicator hs
  have hl : (∫ z, g z ∂P.map f) = (P.map f).real s := integral_indicator_one hs
  have hr : (∫ z, g z ∂((M : Measure OutputVector).prod (pairLaw v)).map noisy) =
      (((M : Measure OutputVector).prod (pairLaw v)).map noisy).real s :=
    integral_indicator_one hs
  rw [integral_map hf.aemeasurable hg.meas.aestronglyMeasurable] at hl
  rw [integral_map noisy_meas.aemeasurable hg.meas.aestronglyMeasurable] at hr
  exact hl.symm.trans ((h g hg).trans (((noisy_smooth M hv) g hg).symm.trans hr))

theorem gaussian_plane_phase (hv : 0 < v) (q : Plane) :
    (∫ p, phase (-p) q ∂((gaussianReal 0 v.toNNReal).prod
      (gaussianReal 0 v.toNNReal))) = (weight v q : ℂ) := by
  have he (p : Plane) : phase (-p) q =
      Complex.exp (↑(-q.1) * (p.1:ℂ) * Complex.I) *
      Complex.exp (↑(-q.2) * (p.2:ℂ) * Complex.I) := by
    rw [phase,← Complex.exp_add]
    congr 1
    simp only [Prod.fst_neg,Prod.snd_neg]
    push_cast
    ring
  simp_rw [he]
  rw [integral_prod_mul
    (fun x : ℝ => Complex.exp (↑(-q.1) * (x:ℂ) * Complex.I))
    (fun y : ℝ => Complex.exp (↑(-q.2) * (y:ℂ) * Complex.I)),
    ← charFun_apply_real,← charFun_apply_real,charFun_gaussianReal,charFun_gaussianReal,
    ← Complex.exp_add,weight,Complex.ofReal_exp,Real.coe_toNNReal _ hv.le]
  congr 1
  push_cast
  ring

private theorem phase_neg_sum (p z q : Plane) :
    phase (-(p+z)) q = phase (-z) q * phase (-p) q := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  simp only [Prod.fst_neg,Prod.snd_neg,Prod.fst_add,Prod.snd_add]
  push_cast
  ring

/-- A test on the entire middle coordinate can be carried through the
Gaussian factorization without any density for that coordinate. -/
theorem Smooth.transform_eq (h : Smooth P f v M) (hv : 0 < v) (hf : Measurable f)
    {ψ : Middle → ℝ} (hψ : UnitTest ψ) (q : Plane) :
    transform P f ψ q =
      ∫ z, ((ψ (middle z) : ℂ) * (weight v q : ℂ)) * phase (-ends z) q
        ∂(M : Measure OutputVector) := by
  let H (z : OutputVector) := (ψ (middle z) : ℂ) * phase (-ends z) q
  have hp := measurable_phase.comp (ends_meas.neg.prodMk (measurable_const (a := q)))
  have hu := Complex.measurable_ofReal.comp (hψ.meas.comp middle_meas)
  have hm : Measurable H := hu.mul hp
  have he (p : OutputVector × Plane) :
      H (noisy p) = H p.1 * phase (-p.2) q := by
    change (ψ (middle p.1) : ℂ) * phase (-(p.2 + ends p.1)) q = _
    rw [phase_neg_sum,← mul_assoc]
  calc
    _ = ∫ z, H z ∂P.map f := (integral_map hf.aemeasurable hm.aestronglyMeasurable).symm
    _ = ∫ p, H (noisy p) ∂((M : Measure OutputVector).prod (pairLaw v)) := by
      rw [law_eq h hv hf]
      exact integral_map noisy_meas.aemeasurable hm.aestronglyMeasurable
    _ = (∫ z, H z ∂(M : Measure OutputVector)) * (weight v q : ℂ) := by
      simp_rw [he]
      rw [integral_prod_mul H (fun p => phase (-p) q),gaussian_plane_phase hv]
    _ = _ := by
      rw [← integral_mul_const]
      apply integral_congr_ae
      filter_upwards with z
      unfold H
      ring

end KSZ.Endpoints

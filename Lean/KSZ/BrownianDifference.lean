import KSZ.Support
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Normalized differences of two-sided Brownian paths

First combine the two independent Brownian halves into a centered Gaussian
process. One-dimensional projections of each finite vector are invariant
under normalized independent differences. Uniqueness of characteristic
functions and the evaluation description of the compact-open Borel space
then give the full path law.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace KSZ

/-- A centered one-dimensional Gaussian has the same law as the normalized
difference of two independent copies, including the zero-variance case. -/
private theorem real_difference {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hm : Measurable X)
    (hg : HasGaussianLaw X P) (h0 : (∫ x, X x ∂P) = 0) :
    (P.prod P).map (fun p => (X p.1 - X p.2) / Real.sqrt 2) = P.map X := by
  let v := (variance X P).toNNReal
  have hl : HasLaw X (gaussianReal 0 v) P := by
    refine ⟨hm.aemeasurable, ?_⟩
    rw [hg.map_eq_gaussianReal, h0]
  have hl₁ : HasLaw (fun p : Ω × Ω => X p.1) (gaussianReal 0 v) (P.prod P) :=
    hl.comp measurePreserving_fst.hasLaw
  have hl₂ : HasLaw (fun p : Ω × Ω => X p.2) (gaussianReal 0 v) (P.prod P) :=
    hl.comp measurePreserving_snd.hasLaw
  have hi : IndepFun (fun p : Ω × Ω => X p.1) (fun p => -X p.2) (P.prod P) :=
    indepFun_prod hm hm.neg
  have hsub : HasLaw (fun p : Ω × Ω => X p.1 - X p.2) (gaussianReal 0 (v+v)) (P.prod P) := by
    refine ⟨((hm.comp measurable_fst).sub (hm.comp measurable_snd)).aemeasurable, ?_⟩
    simpa only [Pi.add_def, Pi.neg_def, sub_eq_add_neg, neg_zero, add_zero] using
      gaussianReal_add_gaussianReal_of_indepFun hi hl₁ (gaussianReal_neg hl₂)
  rw [(gaussianReal_div_const hsub (Real.sqrt 2)).map_eq, hl.map_eq, zero_div]
  congr 1
  ext
  simp only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_mk, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

/-- Gaussianity and centering at an arbitrary finite set of positive and
negative times. Each value is the sum of the two independent half paths,
one evaluated at zero. -/
theorem TwoSided.finiteGaussian {W : ProfileLaw} (hw : TwoSided W) (I : Finset ℝ) :
    HasGaussianLaw (fun b : Profile => fun i : I => b i) (W : Measure Profile) ∧
    (∫ b : Profile, (fun i : I => b i) ∂(W : Measure Profile)) = 0 := by
  let p (x : ℝ) := 2 * x.toNNReal
  let n (x : ℝ) := 2 * (-x).toNNReal
  let A (b : Profile) (i : I) := b ((p i : ℝ)/2)
  let D (b : Profile) (i : I) := b (-(n i : ℝ)/2)
  have hp := hw.1.toIsPreBrownianReal
  have hn := hw.2.1.toIsPreBrownianReal
  have hA : HasGaussianLaw A (W : Measure Profile) :=
    (hp.isGaussianProcess.comp_right p).hasGaussianLaw I
  have hD : HasGaussianLaw D (W : Measure Profile) :=
    (hn.isGaussianProcess.comp_right n).hasGaussianLaw I
  have hi : IndepFun A D (W : Measure Profile) := by
    let a (v : ℝ≥0 → ℝ) (i : I) := v (p i / 2)
    let d (v : ℝ≥0 → ℝ) (i : I) := v (n i / 2)
    have ha : Measurable a := .of_eval fun i => measurable_pi_apply (p i / 2)
    have hd : Measurable d := .of_eval fun i => measurable_pi_apply (n i / 2)
    have ht := hw.2.2.comp ha hd
    simpa only [A, D, a, d, Function.comp_def, NNReal.coe_div, NNReal.coe_ofNat, neg_div]
      using ht
  have he : (fun b => A b + D b) =ᵐ[(W : Measure Profile)]
      (fun b : Profile => fun i : I => b i) := by
    filter_upwards [hp.eval_zero_ae_eq_zero] with b hb
    have hb0 : b 0 = 0 := by simpa using hb
    funext i
    change b ((p i : ℝ)/2) + b (-(n i : ℝ)/2) = b i
    rcases le_total 0 (i : ℝ) with h | h
    · simp [p, n, Real.toNNReal_of_nonpos (neg_nonpos.mpr h), Real.coe_toNNReal _ h, hb0]
    · simp [p, n, Real.toNNReal_of_nonpos h, Real.coe_toNNReal _ (neg_nonneg.mpr h), hb0]
  refine ⟨(hi.hasGaussianLaw hA hD).fun_add.congr he, ?_⟩
  rw [← integral_congr_ae he, integral_add hA.integrable hD.integrable]
  funext i
  rw [Pi.add_apply, eval_integral (fun j : I => hp.integrable_eval (p j)),
    eval_integral (fun j : I => hn.integrable_eval (n j))]
  exact (congrArg₂ (· + ·) (hp.integral_eval (p i)) (hn.integral_eval (n i))).trans (zero_add _)

theorem TwoSided.isGaussianProcess {W : ProfileLaw} (hw : TwoSided W) :
    IsGaussianProcess (fun t : ℝ => fun b : Profile => b t) (W : Measure Profile) where
  hasGaussianLaw I := (hw.finiteGaussian I).1

/-- Finite evaluation laws determine measures on the continuous path space. -/
theorem profile_ext {μ ν : Measure Profile} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ I : Finset ℝ, μ.map (fun b => fun i : I => b i) =
      ν.map (fun b => fun i : I => b i)) : μ = ν := by
  let e : Profile → ℝ → ℝ := fun b x => b x
  have he : Measurable e := .of_eval fun i => ContinuousMap.measurable_eval i
  have hcomp : (inferInstance : MeasurableSpace Profile) =
      MeasurableSpace.comap e (inferInstance : MeasurableSpace (ℝ → ℝ)) := by
    change ContinuousMap.measurableSpace =
      MeasurableSpace.comap e (⨆ x : ℝ, MeasurableSpace.comap
        (fun v : ℝ → ℝ => v x) (inferInstance : MeasurableSpace ℝ))
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.comap_iSup]
    simp only [MeasurableSpace.comap_comp, Function.comp_def, e]
  have hfull : μ.map e = ν.map e := by
    let family (I : Finset ℝ) := (ν.map e).map (I.restrict (π := fun _ => ℝ))
    apply IsProjectiveLimit.unique (P := family) _ (fun _ => rfl)
    intro I
    unfold family
    rw [Measure.map_map I.measurable_restrict he, Measure.map_map I.measurable_restrict he]
    exact h I
  ext S hS
  have hS' : @MeasurableSet Profile
      (MeasurableSpace.comap e (inferInstance : MeasurableSpace (ℝ → ℝ))) S := by
    rw [← hcomp]
    exact hS
  obtain ⟨T, ht, rfl⟩ := hS'
  rw [← Measure.map_apply he ht, ← Measure.map_apply he ht, hfull]

/-- Invariance under normalized independent differences, as a statement
about probability measures on the compact-open path space. -/
theorem TwoSided.difference {W : ProfileLaw} (hw : TwoSided W) : DifferenceLaw W := by
  have hd : Measurable scaledDifference := ContinuousMap.measurable_iff_eval.mpr fun x =>
    (((ContinuousMap.measurable_eval x).comp measurable_fst).sub
      ((ContinuousMap.measurable_eval x).comp measurable_snd)).div_const _
  refine ⟨hd, profile_ext ?_⟩
  intro I
  let f (b : Profile) (i : I) := b i
  have hf : Measurable f := .of_eval fun i => ContinuousMap.measurable_eval i.val
  have hg : HasGaussianLaw f (W : Measure Profile) := (hw.finiteGaussian I).1
  have h0 : (∫ b, f b ∂(W : Measure Profile)) = 0 := (hw.finiteGaussian I).2
  apply Measure.ext_of_charFunDual
  funext L
  have hL : (∫ b, L (f b) ∂(W : Measure Profile)) = 0 := by
    rw [L.integral_comp_comm hg.integrable, h0, map_zero]
  have hp := real_difference (L.measurable.comp hf) (hg.map L) hL
  have hdiff : (L ∘ f) ∘ scaledDifference =
      fun p : Profile × Profile => (L (f p.1) - L (f p.2)) / Real.sqrt 2 := by
    funext p
    have he : f (scaledDifference p) = (Real.sqrt 2)⁻¹ • (f p.1 - f p.2) := by
      funext i
      change (p.1 i - p.2 i) / Real.sqrt 2 = (Real.sqrt 2)⁻¹ * (p.1 i - p.2 i)
      rw [div_eq_inv_mul]
    simp only [Function.comp_apply, he, map_smul, map_sub, smul_eq_mul, div_eq_inv_mul]
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one,
    Measure.map_map L.measurable hf, Measure.map_map L.measurable hf,
    Measure.map_map (L.measurable.comp hf) hd, hdiff]
  exact congrArg (fun μ => charFun μ 1) hp

end KSZ

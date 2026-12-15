import KSZ.BrownianDifference

/-!
# Spatial reflection of the Brownian profile

Reflection exchanges two independent rays. Equality of the ray laws
is obtained directly from the finite Brownian distributions.
-/
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace KSZ

def mirror (f : Profile) : Profile := ⟨fun x => f (-x), f.continuous.comp continuous_neg⟩

theorem mirror_meas : Measurable mirror := ContinuousMap.measurable_iff_eval.mpr
  fun x => ContinuousMap.measurable_eval (-x)

theorem TwoSided.mirror {W : ProfileLaw} (hw : TwoSided W) :
    MeasurePreserving mirror (W : Measure Profile) (W : Measure Profile) := by
  let r := fun w : Profile => fun t : ℝ≥0 => w ((t:ℝ)/2)
  let l := fun w : Profile => fun t : ℝ≥0 => w (-(t:ℝ)/2)
  have hr : Measurable r := Measurable.of_eval fun _ => ContinuousMap.measurable_eval _
  have hl : Measurable l := Measurable.of_eval fun _ => ContinuousMap.measurable_eval _
  have hrl : (W : Measure Profile).map r = (W : Measure Profile).map l := by
    let fam (I : Finset ℝ≥0) := ((W : Measure Profile).map l).map (I.restrict (π := fun _ => ℝ))
    apply IsProjectiveLimit.unique (P := fam) _ (fun _ => rfl)
    intro I
    unfold fam
    rw [Measure.map_map I.measurable_restrict hr,Measure.map_map I.measurable_restrict hl]
    exact (hw.1.toIsPreBrownianReal.hasLaw I).map_eq.trans
      (hw.2.1.toIsPreBrownianReal.hasLaw I).map_eq.symm
  have hi : IndepFun r l (W : Measure Profile) := by
    let cut := fun w : ℝ≥0 → ℝ => fun t : ℝ≥0 => w (t/2)
    have hc : Measurable cut := Measurable.of_eval fun _ => measurable_pi_apply _
    have h := hw.2.2.comp hc hc
    simpa only [Function.comp_def, cut, r, l, NNReal.coe_div, NNReal.coe_ofNat, neg_div] using h
  have he : (W : Measure Profile).map (fun w => (l w,r w)) =
      (W : Measure Profile).map (fun w => (r w,l w)) := by
    rw [hi.symm.map_prod_eq_prod_map_map hl.aemeasurable hr.aemeasurable,
      hi.map_prod_eq_prod_map_map hr.aemeasurable hl.aemeasurable, hrl]
  refine ⟨mirror_meas,profile_ext ?_⟩
  intro I
  let read := fun p : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) => fun i : I =>
    if 0 ≤ (i:ℝ) then p.1 (2*(i:ℝ)).toNNReal else p.2 (-(2*(i:ℝ))).toNNReal
  have hm : Measurable read := by
    apply Measurable.of_eval
    intro i
    by_cases h : 0 ≤ (i:ℝ)
    · simp only [read, ite_eq_left h]
      exact (measurable_pi_apply _).comp measurable_fst
    · simp only [read, ite_eq_right h]
      exact (measurable_pi_apply _).comp measurable_snd
  have hread (w : Profile) : read (r w,l w) = fun i : I => w i := by
    funext i
    by_cases h : 0 ≤ (i:ℝ)
    · simp only [read, ite_eq_left h, r, Real.coe_toNNReal _ (by positivity : 0 ≤ 2*(i:ℝ)),
        mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    · simp only [read, ite_eq_right h, l, Real.coe_toNNReal _ (by linarith : 0 ≤ -(2*(i:ℝ))),
        neg_neg, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have hf : Measurable (fun w : Profile => fun i : I => w i) :=
    Measurable.of_eval fun i => ContinuousMap.measurable_eval _
  have hx : (fun w : Profile => fun i : I => w i) ∘ KSZ.mirror = read ∘ (fun w => (l w,r w)) := by
    funext w
    have heq : (l w,r w) = (r (KSZ.mirror w),l (KSZ.mirror w)) := by
      simp only [r,l,KSZ.mirror,ContinuousMap.coe_mk, neg_div, neg_neg]
    rw [Function.comp_apply,Function.comp_apply,heq,hread]
  rw [Measure.map_map hf mirror_meas, hx, ← Measure.map_map hm (hl.prodMk hr), he,
    Measure.map_map hm (hr.prodMk hl)]
  exact congrArg (Measure.map · (W : Measure Profile)) (funext hread)

end KSZ

import KSZ.ExponentialMoments

/-!
# The exponential conditional quantile

Conditioning both inputs to exceed a level translates each by the
same amount. The difference is unchanged, proving independence of
the difference and the minimum directly on Borel rectangles.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace KSZ.Model.Exponential
open Boundary

private theorem tail_ext {μ ν : Measure ℝ} [IsFiniteMeasure μ]
    (h : μ univ = ν univ) (hh : ∀ t, μ (Ioi t) = ν (Ioi t)) : μ = ν := by
  apply Measure.ext_of_Iic
  intro t
  rw [← compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top μ _),
    measure_compl measurableSet_Ioi (by rw [← hh]; exact measure_ne_top μ _),h,hh]

theorem memoryless {r : ℝ} (hr : 0 < r) (t : ℝ) :
    (expMeasure r).restrict (Ioi t) =
      ENNReal.ofReal (Real.exp (-(r * max t 0))) •
        (expMeasure r).map (fun x => x + max t 0) := by
  let := exp_probability hr
  have hm : Measurable (fun x : ℝ => x + max t 0) := measurable_id.add_const _
  apply tail_ext
  · rw [Measure.restrict_apply_univ,exp_Ioi hr,smul_apply,smul_eq_mul,
      Measure.map_apply hm MeasurableSet.univ,preimage_univ,measure_univ,mul_one]
  intro x
  have hp : (fun y => y + max t 0) ⁻¹' Ioi x = Ioi (x - max t 0) := by
    ext y
    change x < y + max t 0 ↔ x - max t 0 < y
    rw [sub_lt_iff_lt_add]
  have he : max (x ⊔ t) 0 = max t 0 + max (x - max t 0) 0 := by
    rw [max_assoc]
    rcases le_total x (max t 0) with h | h
    · rw [max_eq_right h,max_eq_right (sub_nonpos.mpr h),add_zero]
    · rw [max_eq_left h,max_eq_left (sub_nonneg.mpr h),add_sub_cancel]
  rw [Measure.restrict_apply measurableSet_Ioi, Ioi_inter_Ioi, exp_Ioi hr, he,
    smul_apply,smul_eq_mul,Measure.map_apply hm measurableSet_Ioi,hp,exp_Ioi hr,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,mul_add,neg_add]

private def smaller (p : ℝ × ℝ) := min p.1 p.2

private theorem mD : Measurable difference := measurable_fst.sub measurable_snd

private theorem mZ : Measurable smaller := measurable_fst.min measurable_snd

private theorem survival {s : Set ℝ} (hs : MeasurableSet s) :
    (boundary.incoming.restrict (difference ⁻¹' s)).map smaller =
      boundary.diffLaw s • expMeasure 1 := by
  let := exp_probability one_pos
  have : IsProbabilityMeasure boundary.incoming := by unfold incoming; infer_instance
  apply tail_ext
  · rw [Measure.map_apply mZ MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ,
      smul_apply,smul_eq_mul,measure_univ,mul_one,diffLaw,Measure.map_apply mD hs]
  intro t
  let c := ENNReal.ofReal (Real.exp (-((1/2 : ℝ) * max t 0)))
  let f := fun x : ℝ => x + max t 0
  have hm : Measurable f := measurable_id.add_const _
  have hpm : Measurable (Prod.map f f) := hm.prodMap hm
  have hsub : Prod.map f f ⁻¹' (difference ⁻¹' s) = difference ⁻¹' s := by
    ext p
    simp only [preimage,mem_ofPred_eq,Prod.map,difference,f,add_sub_add_right_eq_sub]
  have hr : (edge : Measure ℝ).restrict (Ioi t) = c • (edge : Measure ℝ).map f :=
    memoryless (show (0:ℝ) < 1/2 by norm_num) t
  have ha : boundary.incoming.restrict (Ioi t ×ˢ Ioi t) =
      c • c • boundary.incoming.map (Prod.map f f) := by
    change ((edge : Measure ℝ).prod (edge : Measure ℝ)).restrict _ =
      c • c • ((edge : Measure ℝ).prod (edge : Measure ℝ)).map _
    rw [← Measure.prod_restrict, hr, Measure.prod_smul_left,Measure.prod_smul_right,
      Measure.map_prod_map _ _ hm hm]
  have hc : expMeasure 1 (Ioi t) = c*c := by
    unfold c
    rw [exp_Ioi one_pos, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  have hpre : smaller ⁻¹' Ioi t = (Ioi t ×ˢ Ioi t) := by
    ext p
    change t < min p.1 p.2 ↔ t < p.1 ∧ t < p.2
    exact lt_min_iff
  rw [Measure.map_apply mZ measurableSet_Ioi,Measure.restrict_apply' (mD hs), hpre,inter_comm,
    ← Measure.restrict_apply (mD hs), ha,smul_apply,smul_apply,
    Measure.map_apply hpm (mD hs),hsub,smul_apply,hc,diffLaw,Measure.map_apply mD hs]
  simp only [smul_eq_mul]
  ac_rfl

theorem minimum_law :
    boundary.incoming.map (fun p => (difference p, min p.1 p.2)) =
      boundary.diffLaw.prod (expMeasure 1) := by
  let := exp_probability one_pos
  have : IsProbabilityMeasure boundary.incoming := by unfold incoming; infer_instance
  apply Measure.ext_prod
  intro s t hs ht
  have hz := congrArg (fun ν : Measure ℝ => ν t) (survival hs)
  rw [Measure.map_apply mZ ht,Measure.restrict_apply' (mD hs),smul_apply,smul_eq_mul] at hz
  change boundary.incoming.map (fun p => (difference p,smaller p)) _ = _
  rw [Measure.map_apply (mD.prodMk mZ) (hs.prod ht),Measure.prod_prod,← hz,inter_comm]
  rfl

theorem sample :
    (boundary.diffLaw.prod uniform).map (draw rule) =
      boundary.incoming.map (fun p => (difference p,p.1)) := by
  let g : ℝ × ℝ → ℝ × ℝ := fun p => (p.1,p.2 + max p.1 0)
  have hg : Measurable g :=
    measurable_fst.prodMk (measurable_snd.add (measurable_fst.max measurable_const))
  have : SFinite uniform := by unfold uniform; infer_instance
  have hu := Measure.map_prod_map boundary.diffLaw uniform measurable_id mark_meas
  rw [Measure.map_id,mark_law,← minimum_law] at hu
  change boundary.incoming.map (fun p => (difference p,smaller p)) = _ at hu
  have hh := congrArg (Measure.map g) hu.symm
  rw [Measure.map_map hg (measurable_id.prodMap mark_meas),
    Measure.map_map hg (mD.prodMk mZ)] at hh
  have he : g ∘ (fun p => (difference p,smaller p)) =
      (fun p => (difference p,p.1)) := by
    funext p
    simp only [g,Function.comp_apply,smaller,difference,Prod.mk.injEq,true_and]
    rcases le_total p.1 p.2 with h | h
    · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),add_zero]
    · rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h),add_sub_cancel]
  change _ = boundary.incoming.map (fun p => (difference p,p.1))
  rw [← he]
  exact hh

end KSZ.Model.Exponential


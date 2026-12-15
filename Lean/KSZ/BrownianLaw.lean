import KSZ.BrownianProcess
import KSZ.Limit
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-!
# Construction of the two-sided Brownian profile law

Use two independent copies of a continuous version of the canonical Gaussian
process. Subtracting each initial value gives exact agreement at the origin,
including on exceptional samples. The spatial speed on each ray is two.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace KSZ
namespace BrownianGrid

private def clock (x : ℝ) : ℝ≥0 := (2*x).toNNReal

private theorem clock_cont : Continuous clock :=
  continuous_real_toNNReal.comp (continuous_const.mul continuous_id)

private def glue (p : Path × Path) : Profile :=
  ⟨fun x => (path p.1 (clock x) - path p.1 0) + (path p.2 (clock (-x)) - path p.2 0),
    (((path_continuous p.1).comp clock_cont).sub continuous_const).add
      (((path_continuous p.2).comp (clock_cont.comp continuous_neg)).sub continuous_const)⟩

private theorem glue_meas : Measurable glue := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro x
  exact (((measurable_path (clock x)).comp measurable_fst).sub
    ((measurable_path 0).comp measurable_fst)).add
    (((measurable_path (clock (-x))).comp measurable_snd).sub
      ((measurable_path 0).comp measurable_snd))

private theorem glue_pos (p : Path × Path) {x : ℝ} (hx : 0 ≤ x) :
    glue p x = path p.1 (clock x) - path p.1 0 := by
  have h : clock (-x) = 0 := Real.toNNReal_of_nonpos (by linarith)
  simp [glue, h]

private theorem glue_neg (p : Path × Path) {x : ℝ} (hx : 0 ≤ x) :
    glue p (-x) = path p.2 (clock x) - path p.2 0 := by
  have h : clock (-x) = 0 := Real.toNNReal_of_nonpos (by linarith)
  simp [glue, h]

def profileLaw : ProfileLaw :=
  ⟨(law.prod law).map glue, (Measure.isProbabilityMeasure_map_iff glue_meas.aemeasurable).mpr
    inferInstance⟩

private theorem ray (d : ℝ≥0 → ℝ) (hd : Continuous d)
    {pr : Path × Path → Path} (hp : MeasurePreserving pr (law.prod law) law)
    (he : ∀ p t, glue p (d t) = path (pr p) t - path (pr p) 0) :
    IsBrownianReal (fun t (w : Profile) => w (d t)) (profileLaw : Measure Profile) where
  cont := ae_of_all _ fun w => w.continuous.comp hd
  hasLaw I := by
    let F := fun w : Profile => fun i : I => w (d i)
    have hm : Measurable F := Measurable.of_eval fun _ => ContinuousMap.measurable_eval _
    refine ⟨hm.aemeasurable, ?_⟩
    change ((law.prod law).map glue).map F = _
    rw [Measure.map_map hm glue_meas]
    have h := ((motion.shift 0).toIsPreBrownianReal.hasLaw I).comp hp.hasLaw
    have hF : F ∘ glue = fun p => I.restrict (fun t => path (pr p) (0+t) - path (pr p) 0) := by
      funext p i
      simpa only [F, Function.comp_apply, Finset.restrict_def, zero_add] using he p i
    rw [hF]
    exact h.map_eq

private theorem clock_half (t : ℝ≥0) : clock ((t:ℝ)/2) = t := by
  rw [clock, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), Real.toNNReal_coe]

private theorem rays_independent :
    IndepFun (fun (w : Profile) (t : ℝ≥0) => w (t:ℝ))
      (fun (w : Profile) (t : ℝ≥0) => w (-(t:ℝ))) (profileLaw : Measure Profile) := by
  let r := fun w : Profile => fun t : ℝ≥0 => w (t:ℝ)
  let l := fun w : Profile => fun t : ℝ≥0 => w (-(t:ℝ))
  have hr : Measurable r := Measurable.of_eval fun _ => ContinuousMap.measurable_eval _
  have hl : Measurable l := Measurable.of_eval fun _ => ContinuousMap.measurable_eval _
  let f := fun w : Path => fun t : ℝ≥0 => path w (clock t) - path w 0
  have hf : Measurable f :=
    Measurable.of_eval fun t => (measurable_path (clock t)).sub (measurable_path 0)
  have hi : IndepFun (r ∘ glue) (l ∘ glue) (law.prod law) := by
    have h₁ : r ∘ glue = fun p => f p.1 := by
      funext p t
      exact glue_pos p t.coe_nonneg
    have h₂ : l ∘ glue = fun p => f p.2 := by
      funext p t
      exact glue_neg p t.coe_nonneg
    rw [h₁, h₂]
    exact indepFun_prod hf hf
  apply (indepFun_iff_map_prod_eq_prod_map_map hr.aemeasurable hl.aemeasurable).mpr
  change ((law.prod law).map glue).map (fun w => (r w, l w)) =
    (((law.prod law).map glue).map r).prod (((law.prod law).map glue).map l)
  rw [Measure.map_map (hr.prodMk hl) glue_meas,
    Measure.map_map hr glue_meas, Measure.map_map hl glue_meas]
  exact hi.map_prod_eq_prod_map_map (hr.comp glue_meas).aemeasurable (hl.comp glue_meas).aemeasurable

theorem profileLaw_twoSided : TwoSided profileLaw := by
  refine ⟨ray (fun t => (t:ℝ)/2) (NNReal.continuous_coe.div_const _) measurePreserving_fst ?_,
    ray (fun t => -(t:ℝ)/2) (NNReal.continuous_coe.neg.div_const _) measurePreserving_snd ?_,
    rays_independent⟩
  · intro p t
    rw [glue_pos p (by positivity : 0 ≤ (t:ℝ)/2), clock_half]
  · intro p t
    rw [neg_div, glue_neg p (by positivity : 0 ≤ (t:ℝ)/2), clock_half]

end BrownianGrid

theorem twoSided_exists : ∃ W : ProfileLaw, TwoSided W :=
  ⟨BrownianGrid.profileLaw, BrownianGrid.profileLaw_twoSided⟩

end KSZ

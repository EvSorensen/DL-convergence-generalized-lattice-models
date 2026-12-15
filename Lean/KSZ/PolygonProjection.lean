import KSZ.BrownianIncrements
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

/-!
# Translation along the Brownian covariance kernel

Project a path onto its value at a fixed location. The residual path is
independent of this Gaussian coordinate. Translating its one-dimensional
normal law establishes absolute continuity for every multiple of the
corresponding covariance section. Such shifts can be composed finitely.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace KSZ

/-- Absolute continuity under translation by a single specified profile. -/
def ShiftAC (W : ProfileLaw) (g : Profile) : Prop :=
  (W : Measure Profile).map (fun b => b + g) ≪ (W : Measure Profile)

private theorem measurable_shift (g : Profile) : Measurable (fun b : Profile => b + g) :=
  ContinuousMap.measurable_iff_eval.mpr fun x =>
    (ContinuousMap.measurable_eval x).add measurable_const

theorem ShiftAC.zero (W : ProfileLaw) : ShiftAC W 0 := by
  simpa [ShiftAC] using (Measure.AbsolutelyContinuous.rfl :
    (W : Measure Profile) ≪ (W : Measure Profile))

theorem ShiftAC.add {W : ProfileLaw} {f g : Profile} (hf : ShiftAC W f) (hg : ShiftAC W g) :
    ShiftAC W (f + g) := by
  unfold ShiftAC at *
  have h := (hf.map (measurable_shift g)).trans hg
  rw [Measure.map_map (measurable_shift g) (measurable_shift f)] at h
  simpa only [Function.comp_def, add_assoc] using h

theorem ShiftAC.sum {W : ProfileLaw} {ι : Type*} (s : Finset ι) (g : ι → Profile)
    (h : ∀ i, ShiftAC W (g i)) : ShiftAC W (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero _
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

/-- The projection at x and its Gaussian residual are independent as a
scalar and a continuous path. -/
private theorem residual_indep {W : ProfileLaw} (hw : TwoSided W)
    (x : ℝ) (a : Profile)
    (ha : ∀ y, covariance (fun b : Profile => b x) (fun b : Profile => b y)
      (W : Measure Profile) = a y * variance (fun b : Profile => b x) (W : Measure Profile)) :
    IndepFun (fun b : Profile => b x) (fun b => b - b x • a) (W : Measure Profile) := by
  let X (_ : Unit) (b : Profile) := b x
  let Y (y : ℝ) (b : Profile) := b y - a y * b x
  have hp : IsGaussianProcess (Sum.elim X Y) (W : Measure Profile) := by
    apply hw.isGaussianProcess.of_isGaussianProcess
    rintro (u | y)
    · exact ⟨{x}, { toFun z := z ⟨x, by simp⟩
                    map_add' := by simp
                    map_smul' := by simp }, fun _ => rfl⟩
    · exact ⟨{x,y}, { toFun z := z ⟨y, by simp⟩ - a y * z ⟨x, by simp⟩
                      map_add' := by intros; simp; ring
                      map_smul' := by intros; simp; ring }, fun _ => rfl⟩
  have hX (u : Unit) : Measurable (X u) := ContinuousMap.measurable_eval x
  have hY (y : ℝ) : Measurable (Y y) := (ContinuousMap.measurable_eval y).sub
    (measurable_const.mul (ContinuousMap.measurable_eval x))
  have hz (u : Unit) (y : ℝ) : covariance (X u) (Y y) (W : Measure Profile) = 0 := by
    have hLp (t : ℝ) := (hw.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
    unfold X Y
    rw [covariance_fun_sub_right (hLp x) (hLp y) ((hLp x).const_mul _),
      covariance_const_mul_right, covariance_self (hX u).aemeasurable, ha, sub_self]
  have hi := hp.indepFun_of_covariance_eq_zero
    (fun u => (hX u).aemeasurable) (fun y => (hY y).aemeasurable) hz
  let e : Profile → ℝ → ℝ := fun b y => b y
  let V (b : Profile) := b - b x • a
  have hi' : IndepFun (fun b : Profile => b x) (e ∘ V) (W : Measure Profile) := by
    have hi'' := hi.comp (measurable_pi_apply ()) measurable_id
    have he : e ∘ V = fun b y => Y y b := by
      funext b y
      change b y - b x * a y = b y - a y * b x
      rw [mul_comm]
    rw [he]
    exact hi''
  have hcomp : (inferInstance : MeasurableSpace Profile) =
      MeasurableSpace.comap e (inferInstance : MeasurableSpace (ℝ → ℝ)) := by
    change ContinuousMap.measurableSpace =
      MeasurableSpace.comap e (⨆ x : ℝ, MeasurableSpace.comap
        (fun v : ℝ → ℝ => v x) (inferInstance : MeasurableSpace ℝ))
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.comap_iSup]
    simp only [MeasurableSpace.comap_comp, Function.comp_def, e]
  have hc : MeasurableSpace.comap V (inferInstance : MeasurableSpace Profile) =
      MeasurableSpace.comap (e ∘ V) (inferInstance : MeasurableSpace (ℝ → ℝ)) := by
    rw [hcomp, MeasurableSpace.comap_comp]
  change Indep (MeasurableSpace.comap (fun b : Profile => b x) (inferInstance : MeasurableSpace ℝ))
    (MeasurableSpace.comap V (inferInstance : MeasurableSpace Profile)) (W : Measure Profile)
  rw [hc]
  exact hi'

def covarianceSection (x : ℝ) : Profile :=
  ⟨fun y => |x| + |y| - |x-y|,
    (continuous_const.add continuous_id.abs).sub (continuous_const.sub continuous_id).abs⟩

/-- Shift along a covariance section. Only the scalar coordinate is
translated in the independent decomposition into coordinate and residual.
Its nondegenerate Gaussian law is equivalent to Lebesgue measure. -/
theorem TwoSided.covarianceShift {W : ProfileLaw} (hw : TwoSided W) (x c : ℝ) :
    ShiftAC W (c • covarianceSection x) := by
  by_cases hx : x = 0
  · have he : covarianceSection x = 0 := by ext; simp [covarianceSection, hx]
    rw [he, smul_zero]
    exact .zero _
  let X (b : Profile) := b x
  let P := (W : Measure Profile)
  let v := 2 * |x|
  have hv : 0 < v := mul_pos (by norm_num) (abs_pos.mpr hx)
  have hm : Measurable X := ContinuousMap.measurable_eval x
  have hvx : variance X P = v := by
    rw [← covariance_self hm.aemeasurable]
    unfold X P v
    rw [hw.covariance_eval]
    simp [two_mul]
  let a := v⁻¹ • covarianceSection x
  let V (b : Profile) := b - X b • a
  have hi : IndepFun X V P := by
    apply residual_indep hw x a
    intro y
    rw [hw.covariance_eval, hvx]
    change covarianceSection x y = v⁻¹ * covarianceSection x y * v
    field_simp
  have hV : Measurable V := ContinuousMap.measurable_iff_eval.mpr fun y =>
    (ContinuousMap.measurable_eval y).sub (hm.mul measurable_const)
  let T (t : ℝ) := t + c * v
  have hT : Measurable T := measurable_id.add measurable_const
  have ht : P.map (T ∘ X) ≪ P.map X := by
    have hg : HasGaussianLaw X P := hw.isGaussianProcess.hasGaussianLaw_eval x
    rw [← Measure.map_map hT hm, hg.map_eq_gaussianReal, hvx, gaussianReal_map_add_const]
    have hv' : v.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hv).ne'
    exact (gaussianReal_absolutelyContinuous _ hv').trans (gaussianReal_absolutelyContinuous' _ hv')
  have hj : P.map (fun b => ((T ∘ X) b, V b)) ≪ P.map (fun b => (X b, V b)) := by
    have hi' : IndepFun (T ∘ X) V P := hi.comp hT measurable_id
    rw [hi'.map_prod_eq_prod_map_map (hT.comp hm).aemeasurable hV.aemeasurable,
      hi.map_prod_eq_prod_map_map hm.aemeasurable hV.aemeasurable]
    exact ht.prod .rfl
  let G (p : ℝ × Profile) := p.2 + p.1 • a
  have hG : Measurable G := ContinuousMap.measurable_iff_eval.mpr fun y =>
    ((ContinuousMap.measurable_eval y).comp measurable_snd).add
      (measurable_fst.mul measurable_const)
  have he : G ∘ (fun b => ((T ∘ X) b, V b)) = fun b => b + c • covarianceSection x := by
    funext b
    change b - X b • a + (X b + c * v) • a = b + c • covarianceSection x
    rw [add_smul, ← add_assoc, sub_add_cancel]
    unfold a
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ hv.ne', mul_one]
  have he' : G ∘ (fun b => (X b, V b)) = id := by
    funext b
    exact sub_add_cancel _ _
  have h := hj.map hG
  rw [Measure.map_map hG ((hT.comp hm).prodMk hV), Measure.map_map hG (hm.prodMk hV),
    he, he', Measure.map_id] at h
  exact h

end KSZ

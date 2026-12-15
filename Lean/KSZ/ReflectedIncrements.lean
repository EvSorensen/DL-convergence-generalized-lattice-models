import KSZ.BrownianIncrements

/-!
# Independence and symmetry for the reflection estimate

Families of Brownian increments on opposite sides of a deterministic
cut are independent. The increments within either family may overlap.
The centered Gaussian symmetry argument permits zero variance.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal
noncomputable section
namespace KSZ

variable {W : ProfileLaw}

namespace TwoSided

private theorem incrementProcess (hw : TwoSided W) {ι : Type*} (a b : ι → ℝ) :
    IsGaussianProcess (fun i (w : Profile) => w (b i) - w (a i)) (W : Measure Profile) := by
  apply hw.isGaussianProcess.of_isGaussianProcess
  intro i
  exact ⟨{a i,b i},
    { toFun v := v ⟨b i, by simp⟩ - v ⟨a i, by simp⟩
      map_add' x y := by simp; ring
      map_smul' c x := by simp; ring }, by simp⟩

/-- The directions of the increments can be arbitrary on each side.
Touching the cut is allowed. -/
theorem independentBlocks (hw : TwoSided W) {ι κ : Type*}
    (a b : ι → ℝ) (c d : κ → ℝ) (x : ℝ)
    (hl : ∀ i, a i ≤ x ∧ b i ≤ x) (hr : ∀ j, x ≤ c j ∧ x ≤ d j) :
    IndepFun (fun (w : Profile) i => w (b i) - w (a i))
      (fun (w : Profile) j => w (d j) - w (c j)) (W : Measure Profile) := by
  apply IsGaussianProcess.indepFun_of_covariance_eq_zero
  · have he : Sum.elim (fun i (w : Profile) => w (b i) - w (a i))
        (fun j (w : Profile) => w (d j) - w (c j)) =
        (fun k (w : Profile) => w (Sum.elim b d k) - w (Sum.elim a c k)) := by
      funext k
      cases k <;> rfl
    rw [he]
    exact hw.incrementProcess _ _
  · intro i
    exact ((ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)).aemeasurable
  · intro j
    exact ((ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)).aemeasurable
  intro i j
  rw [hw.covariance_increments,
    abs_of_nonpos (sub_nonpos.mpr ((hl i).2.trans (hr j).1)),
    abs_of_nonpos (sub_nonpos.mpr ((hl i).1.trans (hr j).2)),
    abs_of_nonpos (sub_nonpos.mpr ((hl i).2.trans (hr j).2)),
    abs_of_nonpos (sub_nonpos.mpr ((hl i).1.trans (hr j).1))]
  ring

end TwoSided

namespace Crossing

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem indep_real {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {f : Ω → X} {g : Ω → Y} (h : IndepFun f g P) {s : Set X} {t : Set Y}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    P.real (f ⁻¹' s ∩ g ⁻¹' t) = P.real (f ⁻¹' s) * P.real (g ⁻¹' t) := by
  simp only [Measure.real, h.measure_inter_preimage_eq_mul s t hs ht, ENNReal.toReal_mul]

omit [IsProbabilityMeasure P] in
private theorem symmetric {X : Ω → ℝ} {v : ℝ≥0} (hm : Measurable X)
    (h : HasLaw X (gaussianReal 0 v) P) (a : ℝ) :
    P.real {w | a < X w} = P.real {w | X w < -a} := by
  have he : P.map X = P.map (-X) := by
    rw [h.map_eq, (gaussianReal_neg h).map_eq, neg_zero]
  have hh := congrArg (fun Q : Measure ℝ => Q.real (Ioi a)) he
  simp only [Measure.real, Measure.map_apply hm measurableSet_Ioi,
    Measure.map_apply hm.neg measurableSet_Ioi] at hh
  have eq : (-X) ⁻¹' Ioi a = {w | X w < -a} := by
    ext w
    change a < - X w ↔ X w < -a
    constructor <;> intro h' <;> linarith
  rw [eq] at hh
  exact hh

theorem positive_half {X : Ω → ℝ} {v : ℝ≥0} (hm : Measurable X)
    (h : HasLaw X (gaussianReal 0 v) P) :
    2 * P.real {w | 0 < X w} ≤ 1 := by
  have hd : Disjoint {w | 0 < X w} {w | X w < -(0:ℝ)} := by
    apply Set.disjoint_left.mpr
    intro w h₁ h₂
    change 0 < X w at h₁
    change X w < -0 at h₂
    linarith
  have hu := measureReal_union (μ := P) hd (measurableSet_lt hm measurable_const)
    (measure_ne_top _ _) (measure_ne_top _ _)
  linarith only [symmetric hm h 0, hu, (show P.real ({w | 0 < X w} ∪
    {w | X w < -(0:ℝ)}) ≤ 1 from measureReal_le_one)]

/-- Peak of the density at unit spatial distance. -/
def peak := (Real.sqrt (2 * Real.pi * 2))⁻¹

theorem peak_pos : 0 < peak := by unfold peak; positivity

private theorem small_ball {a : ℝ} (ha : 0 ≤ a) :
    (gaussianReal 0 2).real (Icc (-a) a) ≤ 2 * peak * a := by
  have hpdf (z : ℝ) : gaussianPDFReal 0 2 z ≤ peak := by
    unfold gaussianPDFReal peak
    norm_num only [NNReal.coe_ofNat]
    refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)
  have hi : Integrable (gaussianPDFReal 0 2)
      ((volume : Measure ℝ).restrict (Icc (-a) a)) := (integrable_gaussianPDFReal _ _).restrict
  have hj : Integrable (fun _ => peak) ((volume : Measure ℝ).restrict (Icc (-a) a)) :=
    integrable_const _
  rw [Measure.real, gaussianReal_apply_eq_integral _ (by norm_num),
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  refine (integral_mono hi hj hpdf).trans ?_
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc, max_eq_left (by linarith)]
  exact le_of_eq (by ring)

theorem terminal {X : Ω → ℝ} (hm : Measurable X) (h : HasLaw X (gaussianReal 0 2) P)
    {a : ℝ} (ha : 0 ≤ a) : 1 ≤ 2 * P.real {w | a < X w} + 2 * peak * a := by
  have he : P.real (X ⁻¹' Icc (-a) a) = (gaussianReal 0 2).real (Icc (-a) a) := by
    rw [← h.map_eq, Measure.real, Measure.real, Measure.map_apply hm measurableSet_Icc]
  have hcov : univ ⊆ (X ⁻¹' Icc (-a) a) ∪ ({w | a < X w} ∪ {w | X w < -a}) := by
    intro w _
    rcases lt_or_ge a (X w) with hi | hi
    · exact Or.inr (Or.inl hi)
    rcases lt_or_ge (X w) (-a) with hl | hl
    · exact Or.inr (Or.inr hl)
    exact Or.inl ⟨hl,hi⟩
  have hu := (measureReal_mono hcov (measure_ne_top P _)).trans (measureReal_union_le _ _)
  rw [probReal_univ, he] at hu
  linarith only [hu, small_ball ha, symmetric hm h a,
    measureReal_union_le (μ := P) {w | a < X w} {w | X w < -a}]

end Crossing
end KSZ


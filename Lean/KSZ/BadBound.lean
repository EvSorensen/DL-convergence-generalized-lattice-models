import KSZ.Counting

/-!
# Lower tail at an upper-profile selection

Conditioning on the independent upper profile fixes the selected point.
A single Gaussian increment then suffices, even when the interval crosses
zero or the selected point is the reference point.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace KSZ

theorem TwoSided.increment_tail {W : ProfileLaw} (hw : TwoSided W)
    {x y η w : ℝ} (hη : 0 ≤ η) (hw' : 0 < w) (hd : |y-x| ≤ w) :
    (W : Measure Profile).real {B | B y - B x < -η} ≤ Real.exp (-(η^2) / (4*w)) := by
  let X := fun B : Profile => B y - B x
  let t := -η / (2*w)
  have ht : t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη) (by positivity)
  have hm : mgf X (W : Measure Profile) t = Real.exp (|y-x| * t^2) := by
    rw [mgf_gaussianReal (hw.increment_law x y) t,
      Real.coe_toNNReal _ (by positivity)]
    congr 1
    ring
  have hi : Integrable (fun B => Real.exp (t * X B)) (W : Measure Profile) := by
    rw [← mgf_pos_iff, hm]
    exact Real.exp_pos _
  refine (measureReal_mono (show {B | X B < -η} ⊆ {B | X B ≤ -η} from
    fun B h => (show X B < -η from h).le)).trans ((measure_le_le_exp_mul_mgf (-η) ht hi).trans ?_)
  rw [hm, ← Real.exp_add, Real.exp_le_exp]
  calc
    _ ≤ -t * -η + w * t^2 := add_le_add le_rfl (mul_le_mul_of_nonneg_right hd (sq_nonneg _))
    _ = _ := by unfold t; field_simp; ring

theorem CellData.bad_measurable (d : CellData)
    (hy : Measurable (fun u : Profile => (d.y u).val)) : MeasurableSet d.bad := by
  have he : Measurable (fun p : Profile × ℝ => p.1 p.2) :=
    (show Continuous (fun p : Profile × ℝ => p.1 p.2) from continuous_eval).measurable
  have h₁ : Measurable (fun p : PairSample => p.2 (d.y p.1)) :=
    he.comp (measurable_snd.prodMk (hy.comp measurable_fst))
  have h₂ : Measurable (fun p : PairSample => p.2 d.x) :=
    (ContinuousMap.measurable_eval d.x.val).comp measurable_snd
  exact measurableSet_lt (h₁.sub h₂) measurable_const

/-- The choice of y may depend measurably on the entire upper profile. -/
theorem TwoSided.bad_bound {W : ProfileLaw} (hw : TwoSided W) (U : ProfileLaw)
    (d : CellData) (hy : Measurable (fun u : Profile => (d.y u).val))
    {w : ℝ} (hw' : 0 < w) (hd : ∀ u : Profile, |(d.y u).val - d.x.val| ≤ w) :
    ((U : Measure Profile).prod (W : Measure Profile)).real d.bad ≤
      Real.exp (-(d.η^2) / (4*w)) := by
  let R := Real.exp (-(d.η^2) / (4*w))
  have hR : 0 ≤ R := (Real.exp_pos _).le
  have hb (u : Profile) : (W : Measure Profile) (Prod.mk u ⁻¹' d.bad) ≤ ENNReal.ofReal R := by
    apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hR).mpr
    exact hw.increment_tail d.hη hw' (hd u)
  apply ENNReal.toReal_le_of_le_ofReal hR
  rw [Measure.prod_apply (d.bad_measurable hy)]
  exact (lintegral_mono hb).trans (by simp)

end KSZ

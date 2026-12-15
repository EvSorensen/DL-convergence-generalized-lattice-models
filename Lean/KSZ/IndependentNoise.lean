import KSZ.Convolution

/-!
# Independent Gaussian connectors

The random middle profile is not assumed independent of the residual
endpoint coordinates. Independence of the added two-dimensional noise
from the entire residual vector suffices.
-/
open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace KSZ.Endpoints
open Window

/-- The plane density is the product of the two one-dimensional densities. -/
theorem gaussian_plane_density {v : ℝ} (hv : 0 < v) :
    (gaussianReal 0 v.toNNReal).prod (gaussianReal 0 v.toNNReal) =
      (volume : Measure Plane).withDensity (fun p => ENNReal.ofReal (density v p)) := by
  have hm := measurable_gaussianPDF 0 v.toNNReal
  rw [gaussianReal_of_var_ne_zero 0 (Real.toNNReal_pos.mpr hv).ne',prod_withDensity hm hm]
  have he : (fun p : Plane => ENNReal.ofReal (density v p)) =
      (fun p => gaussianPDF 0 v.toNNReal p.1 * gaussianPDF 0 v.toNNReal p.2) := by
    funext p
    rw [density, ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
    rfl
  rw [he]
  rfl

theorem gaussian_plane_integral {v : ℝ} (hv : 0 < v) (g : Plane → ℝ) :
    (∫ q, g q ∂((gaussianReal 0 v.toNNReal).prod (gaussianReal 0 v.toNNReal))) =
      ∫ q : Plane, g q * density v q := by
  rw [gaussian_plane_density hv, integral_withDensity_eq_integral_toReal_smul
    (measurable_density v).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with q
  rw [ENNReal.toReal_ofReal (density_nonneg _ _),smul_eq_mul,mul_comm]

theorem smooth_of_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f z : Ω → OutputVector} {q : Ω → Plane}
    {v : ℝ} {M : Residual} (hv : 0 < v)
    (hz : MeasurePreserving z P (M : Measure OutputVector))
    (hq : MeasurePreserving q P ((gaussianReal 0 v.toNNReal).prod (gaussianReal 0 v.toNNReal)))
    (hi : IndepFun q z P)
    (he : ∀ᵐ w ∂P, f w = join (q w + ends (z w)) (middle (z w))) :
    Smooth P f v M := by
  intro g hg
  let G := (gaussianReal 0 v.toNNReal).prod (gaussianReal 0 v.toNNReal)
  let H := fun p : OutputVector × Plane => g (join (p.2 + ends p.1) (middle p.1))
  have hu : UnitTest H := by
    have hm : Measurable (fun p : OutputVector × Plane => (p.2 + ends p.1,middle p.1)) :=
      (measurable_snd.add (ends_meas.comp measurable_fst)).prodMk
        (middle_meas.comp measurable_fst)
    exact ⟨hg.meas.comp (join_meas.comp hm),fun _ => hg.range _⟩
  have hp : P.map (fun w => (z w,q w)) = (M : Measure OutputVector).prod G := by
    rw [hi.symm.map_prod_eq_prod_map_map hz.measurable.aemeasurable hq.measurable.aemeasurable,
      hz.map_eq,hq.map_eq]
  calc
    _ = ∫ w, H (z w,q w) ∂P := by
      apply integral_congr_ae
      filter_upwards [he] with w hw
      exact congrArg g hw
    _ = ∫ p, H p ∂((M : Measure OutputVector).prod G) := by
      rw [← hp]
      exact (integral_map (hz.measurable.prodMk hq.measurable).aemeasurable
        hu.meas.aestronglyMeasurable).symm
    _ = _ := by
      rw [integral_prod H (hu.int _)]
      apply integral_congr_ae
      filter_upwards with u
      exact gaussian_plane_integral hv (fun q => H (u,q))

theorem smooth_of_map {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} {f : Ω' → OutputVector} {φ : Ω → Ω'}
    {v : ℝ} {M : Residual} (hφ : MeasurePreserving φ P Q) (hf : Measurable f)
    (h : Smooth P (f ∘ φ) v M) : Smooth Q f v M := by
  intro g hg
  rw [← hφ.map_eq]
  exact (integral_map hφ.measurable.aemeasurable (hg.meas.comp hf).aestronglyMeasurable).trans
    (h g hg)

end KSZ.Endpoints

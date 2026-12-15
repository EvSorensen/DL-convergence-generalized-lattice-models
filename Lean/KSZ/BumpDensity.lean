import KSZ.Counting
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Cameron–Martin change of law for a cell bump

Only one Gaussian coordinate needs to be translated. It is the difference
of the two ramp increments divided by 2η. Its variance is one, and its
covariance with the path is the pinned bump divided by 15. Projecting
onto this coordinate gives the density and its exact twelfth moment.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace KSZ

/-- The L¹² norm of the Cameron–Martin density, independent of cell and scale. -/
def bumpNorm : ℝ := Real.exp 14850 ^ (1/12:ℝ)

theorem bumpNorm_pos : 0 < bumpNorm := Real.rpow_pos_of_pos (Real.exp_pos _) _

namespace CellBump

variable {a b η : ℝ} {W : ProfileLaw}

/-- A trapezoid of height η and ramp width η². -/
def shape (a b η x : ℝ) : ℝ :=
  (2*η)⁻¹ * (|(a-η^2)-x| - |a-x| + |(b+η^2)-x| - |b-x|)

theorem plateau (hη : 0 < η) {x : ℝ} (hx : x ∈ Icc a b) : shape a b η x = η := by
  unfold shape
  rw [abs_of_nonpos (by linarith [hx.1, sq_nonneg η] : a-η^2-x ≤ 0),
    abs_of_nonpos (sub_nonpos.mpr hx.1),
    abs_of_nonneg (by linarith [hx.2, sq_nonneg η] : 0 ≤ b+η^2-x),
    abs_of_nonneg (sub_nonneg.mpr hx.2)]
  field_simp
  ring

theorem left_ramp (hab : a ≤ b) (hη : 0 < η) {x : ℝ} (hx : x ∈ Icc (a-η^2) a) :
    shape a b η x = (x-(a-η^2))/η := by
  unfold shape
  rw [abs_of_nonpos (sub_nonpos.mpr hx.1), abs_of_nonneg (sub_nonneg.mpr hx.2),
    abs_of_nonneg (by linarith [hx.2, sq_nonneg η] : 0 ≤ b+η^2-x),
    abs_of_nonneg (sub_nonneg.mpr (hx.2.trans hab))]
  field_simp
  ring

theorem right_ramp (hab : a ≤ b) (hη : 0 < η) {x : ℝ} (hx : x ∈ Icc b (b+η^2)) :
    shape a b η x = (b+η^2-x)/η := by
  unfold shape
  rw [abs_of_nonpos (by linarith [hx.1, sq_nonneg η] : a-η^2-x ≤ 0),
    abs_of_nonpos (sub_nonpos.mpr (hab.trans hx.1)), abs_of_nonneg (sub_nonneg.mpr hx.2),
    abs_of_nonpos (sub_nonpos.mpr hx.1)]
  field_simp
  ring

private theorem zero_left (hab : a ≤ b) {x : ℝ} (hx : x ≤ a-η^2) : shape a b η x = 0 := by
  unfold shape
  rw [abs_of_nonneg (sub_nonneg.mpr hx),
    abs_of_nonneg (by linarith [sq_nonneg η] : 0 ≤ a-x),
    abs_of_nonneg (by linarith [sq_nonneg η] : 0 ≤ b+η^2-x),
    abs_of_nonneg (by linarith [sq_nonneg η] : 0 ≤ b-x)]
  ring

private theorem zero_right (hab : a ≤ b) {x : ℝ} (hx : b+η^2 ≤ x) : shape a b η x = 0 := by
  unfold shape
  rw [abs_of_nonpos (by linarith [sq_nonneg η] : a-η^2-x ≤ 0),
    abs_of_nonpos (by linarith [sq_nonneg η] : a-x ≤ 0),
    abs_of_nonpos (sub_nonpos.mpr hx),
    abs_of_nonpos (by linarith [sq_nonneg η] : b-x ≤ 0)]
  ring

theorem off (hab : a ≤ b) {x : ℝ} (hx : x ∉ Icc (a-η^2) (b+η^2)) :
    shape a b η x = 0 := by
  rcases not_and_or.mp hx with h | h
  · exact zero_left hab (le_of_not_ge h)
  · exact zero_right hab (le_of_not_ge h)

def pinned (a b η : ℝ) : Profile :=
  ⟨fun x => shape a b η x - shape a b η 0, by unfold shape; fun_prop⟩

def coord (a b η : ℝ) (w : Profile) : ℝ :=
  (2*η)⁻¹ * ((w a - w (a-η^2)) - (w (b+η^2) - w b))

theorem coord_meas (a b η : ℝ) : Measurable (coord a b η) :=
  measurable_const.mul (((ContinuousMap.measurable_eval a).sub
    (ContinuousMap.measurable_eval (a-η^2))).sub
    ((ContinuousMap.measurable_eval (b+η^2)).sub (ContinuousMap.measurable_eval b)))

private theorem cov (hw : TwoSided W) (a b η x : ℝ) :
    covariance (coord a b η) (fun w : Profile => w x) (W : Measure Profile) =
      pinned a b η x := by
  have h (t : ℝ) := (hw.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have hi (s t : ℝ) : MemLp (fun w : Profile => w s - w t) 2 (W : Measure Profile) :=
    (h s).sub (h t)
  unfold coord
  rw [covariance_const_mul_left, covariance_fun_sub_left (hi _ _) (hi _ _) (h x),
    covariance_fun_sub_left (h _) (h _) (h _), covariance_fun_sub_left (h _) (h _) (h _)]
  simp only [hw.covariance_eval, pinned, ContinuousMap.coe_mk, shape, sub_zero]
  ring

private def residual (a b η : ℝ) (w : Profile) : Profile :=
  w - coord a b η w • pinned a b η

private theorem residual_meas (a b η : ℝ) : Measurable (residual a b η) :=
  ContinuousMap.measurable_iff_eval.mpr fun x =>
    (ContinuousMap.measurable_eval x).sub ((coord_meas a b η).mul measurable_const)

private def joint (a b η : ℝ) : Unit ⊕ ℝ → Profile → ℝ :=
  Sum.elim (fun _ => coord a b η) (fun x w => residual a b η w x)

private theorem joint_gaussian (hw : TwoSided W) (a b η : ℝ) :
    IsGaussianProcess (joint a b η) (W : Measure Profile) := by
  apply hw.isGaussianProcess.of_isGaussianProcess
  rintro (u | y)
  · refine ⟨{a, a-η^2, b+η^2, b}, ?_, ?_⟩
    exact { toFun := fun z => (2*η)⁻¹ * ((z ⟨a, by simp⟩ - z ⟨a-η^2, by simp⟩) -
              (z ⟨b+η^2, by simp⟩ - z ⟨b, by simp⟩))
            map_add' := by intros; simp; ring
            map_smul' := by intros; simp; ring }
    exact fun _ => rfl
  · refine ⟨{y, a, a-η^2, b+η^2, b}, ?_, ?_⟩
    exact { toFun := fun z => z ⟨y, by simp⟩ -
              (2*η)⁻¹ * ((z ⟨a, by simp⟩ - z ⟨a-η^2, by simp⟩) -
                (z ⟨b+η^2, by simp⟩ - z ⟨b, by simp⟩)) * pinned a b η y
            map_add' := by intros; simp; ring
            map_smul' := by intros; simp; ring }
    exact fun _ => rfl

private theorem coord_gaussian (hw : TwoSided W) (a b η : ℝ) :
    HasGaussianLaw (coord a b η) (W : Measure Profile) :=
  (joint_gaussian hw a b η).hasGaussianLaw_eval (.inl ())

private theorem coord_var (hw : TwoSided W) (hab : a ≤ b) (hη : 0 < η) :
    variance (coord a b η) (W : Measure Profile) = 1 := by
  have h (t : ℝ) := (hw.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have hX := (coord_gaussian hw a b η).memLp_two
  have hi (s t : ℝ) : MemLp (fun w : Profile => w s - w t) 2 (W : Measure Profile) :=
    (h s).sub (h t)
  rw [← covariance_self (coord_meas a b η).aemeasurable]
  change covariance (coord a b η) (fun w : Profile =>
    (2*η)⁻¹ * ((w a - w (a-η^2)) - (w (b+η^2) - w b))) (W : Measure Profile) = 1
  rw [covariance_const_mul_right, covariance_fun_sub_right hX (hi _ _) (hi _ _),
    covariance_fun_sub_right hX (h _) (h _), covariance_fun_sub_right hX (h _) (h _)]
  simp only [cov hw, pinned, ContinuousMap.coe_mk,
    plateau hη (left_mem_Icc.mpr hab), plateau hη (right_mem_Icc.mpr hab),
    zero_left (η := η) hab le_rfl, zero_right (η := η) hab le_rfl]
  field_simp
  ring

theorem coord_law (hw : TwoSided W) (hab : a ≤ b) (hη : 0 < η) :
    HasLaw (coord a b η) (gaussianReal 0 1) (W : Measure Profile) := by
  have h (s t : ℝ) := hw.increment_law s t
  have hi (s t : ℝ) := (h s t).hasGaussianLaw.integrable
  have hm (s t : ℝ) : (∫ w : Profile, w t - w s ∂(W : Measure Profile)) = 0 := by
    rw [(h s t).integral_eq, integral_id_gaussianReal]
  have he : (∫ w, coord a b η w ∂(W : Measure Profile)) = 0 := by
    unfold coord
    rw [integral_const_mul, integral_sub (hi _ _) (hi _ _), hm, hm, sub_zero, mul_zero]
  refine ⟨(coord_meas a b η).aemeasurable, ?_⟩
  rw [(coord_gaussian hw a b η).map_eq_gaussianReal, he, coord_var hw hab hη]
  simp

private theorem coord_indep (hw : TwoSided W) (hab : a ≤ b) (hη : 0 < η) :
    IndepFun (coord a b η) (residual a b η) (W : Measure Profile) := by
  let X := fun _ : Unit => coord a b η
  let Y := fun x (w : Profile) => residual a b η w x
  have hg : IsGaussianProcess (Sum.elim X Y) (W : Measure Profile) := joint_gaussian hw a b η
  have hX (u : Unit) : Measurable (X u) := coord_meas a b η
  have hY (x : ℝ) : Measurable (Y x) :=
    (ContinuousMap.measurable_eval x).comp (residual_meas a b η)
  have hzero (u : Unit) (x : ℝ) : covariance (X u) (Y x) (W : Measure Profile) = 0 := by
    have hx := (coord_gaussian hw a b η).memLp_two
    have ht := (hw.isGaussianProcess.hasGaussianLaw_eval x).memLp_two
    change covariance (coord a b η)
      (fun w : Profile => w x - coord a b η w * pinned a b η x) (W : Measure Profile) = 0
    rw [covariance_fun_sub_right hx ht (hx.mul_const _), covariance_mul_const_right,
      covariance_self (coord_meas a b η).aemeasurable, coord_var hw hab hη, cov hw,
      one_mul, sub_self]
  have hi := hg.indepFun_of_covariance_eq_zero
    (fun u => (hX u).aemeasurable) (fun x => (hY x).aemeasurable) hzero
  let e := fun w : Profile => fun x => w x
  have he : (inferInstance : MeasurableSpace Profile) =
      MeasurableSpace.comap e (inferInstance : MeasurableSpace (ℝ → ℝ)) := by
    change ContinuousMap.measurableSpace =
      MeasurableSpace.comap e (⨆ x : ℝ, MeasurableSpace.comap
        (fun v : ℝ → ℝ => v x) (inferInstance : MeasurableSpace ℝ))
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.comap_iSup]
    simp only [MeasurableSpace.comap_comp, Function.comp_def, e]
  have hc : MeasurableSpace.comap (residual a b η) (inferInstance : MeasurableSpace Profile) =
      MeasurableSpace.comap (e ∘ residual a b η) (inferInstance : MeasurableSpace (ℝ → ℝ)) := by
    rw [he, MeasurableSpace.comap_comp]
  change Indep (MeasurableSpace.comap (coord a b η) (inferInstance : MeasurableSpace ℝ))
    (MeasurableSpace.comap (residual a b η) (inferInstance : MeasurableSpace Profile))
    (W : Measure Profile)
  rw [hc]
  exact hi.comp (measurable_pi_apply ()) measurable_id

/-- The density for translating a standard normal coordinate by 15. -/
def rho (t : ℝ) : ℝ := Real.exp (15*t - 225/2)

private theorem rho_meas : Measurable rho := by unfold rho; fun_prop

private def weight (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (rho t)

private theorem weight_meas : Measurable weight := rho_meas.ennreal_ofReal

private theorem shift_normal :
    (gaussianReal 0 1).map (· + 15) = (gaussianReal 0 1).withDensity weight := by
  rw [gaussianReal_map_add_const, zero_add, gaussianReal_of_var_ne_zero _ one_ne_zero,
    gaussianReal_of_var_ne_zero _ one_ne_zero, ← withDensity_mul _ (measurable_gaussianPDF _ _) weight_meas]
  apply congrArg (Measure.withDensity volume)
  funext x
  rw [Pi.mul_apply, weight, gaussianPDF, gaussianPDF,
    ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  unfold gaussianPDFReal rho
  rw [NNReal.coe_one, mul_assoc _ (Real.exp _), ← Real.exp_add]
  congr 3
  ring

private theorem map_weight {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure α) {f : α → β} {g : β → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (P.withDensity (g ∘ f)).map f = (P.map f).withDensity g := by
  ext s hs
  rw [Measure.map_apply hf hs, withDensity_apply _ (hf hs), withDensity_apply _ hs,
    Measure.restrict_map hf hs, lintegral_map hg hf]
  rfl

def shift (a b η : ℝ) (w : Profile) : Profile := w + (15:ℝ) • pinned a b η

theorem shift_meas (a b η : ℝ) : Measurable (shift a b η) :=
  ContinuousMap.measurable_iff_eval.mpr fun x =>
    (ContinuousMap.measurable_eval x).add measurable_const

/-- Cameron–Martin formula on the full continuous profile space. -/
theorem shift_map (hw : TwoSided W) (hab : a ≤ b) (hη : 0 < η) :
    (W : Measure Profile).map (shift a b η) =
      (W : Measure Profile).withDensity (fun w => ENNReal.ofReal (rho (coord a b η w))) := by
  let P := (W : Measure Profile)
  let X := coord a b η
  let Y := residual a b η
  let T := fun x : ℝ => x + 15
  let F := fun w => (X w, Y w)
  let H := fun w => (T (X w), Y w)
  let G := fun p : ℝ × Profile => p.2 + p.1 • pinned a b η
  have hx : Measurable X := coord_meas a b η
  have hy : Measurable Y := residual_meas a b η
  have ht : Measurable T := measurable_id.add measurable_const
  have hf : Measurable F := hx.prodMk hy
  have hh : Measurable H := (ht.comp hx).prodMk hy
  have hg : Measurable G := ContinuousMap.measurable_iff_eval.mpr fun y =>
    ((ContinuousMap.measurable_eval y).comp measurable_snd).add
      (measurable_fst.mul measurable_const)
  have hi : IndepFun X Y P := coord_indep hw hab hη
  have hi' : IndepFun (T ∘ X) Y P := hi.comp ht measurable_id
  have hn : P.map (T ∘ X) = (P.map X).withDensity weight := by
    have hX : P.map X = gaussianReal 0 1 := (coord_law hw hab hη).map_eq
    rw [← Measure.map_map ht hx, hX]
    exact shift_normal
  have hj : P.map H = (P.withDensity (weight ∘ X)).map F := by
    have hG := map_weight P hf (weight_meas.comp measurable_fst)
    change (P.withDensity (weight ∘ X)).map F =
      (P.map F).withDensity (fun p => weight p.1) at hG
    rw [hG]
    unfold F H
    change P.map (fun w => ((T ∘ X) w, Y w)) = _
    have : IsProbabilityMeasure (P.map Y) := (Measure.isProbabilityMeasure_map_iff
      hy.aemeasurable).mpr inferInstance
    rw [hi'.map_prod_eq_prod_map_map (ht.comp hx).aemeasurable hy.aemeasurable,
      hi.map_prod_eq_prod_map_map hx.aemeasurable hy.aemeasurable, hn,
      prod_withDensity_left weight_meas]
  have h1 : G ∘ H = shift a b η := by
    funext w
    change w - X w • pinned a b η + (X w + 15) • pinned a b η = w + (15:ℝ) • pinned a b η
    rw [add_smul, ← add_assoc, sub_add_cancel]
  have h2 : G ∘ F = id := by
    funext w
    exact sub_add_cancel _ _
  have hmap := congrArg (Measure.map G) hj
  rw [Measure.map_map hg hh, Measure.map_map hg hf, h1, h2, Measure.map_id] at hmap
  exact hmap

private theorem rho_pow (x : ℝ) :
    rho x ^ (12:ℝ) = Real.exp (180*x) * Real.exp (-1350) := by
  rw [rho, ← Real.exp_mul, ← Real.exp_add]
  congr 1
  ring

theorem twelfth {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (h : HasLaw X (gaussianReal 0 1) P) :
    MemLp (fun p => rho (X p)) (ENNReal.ofReal 12) P ∧
    (∫ p, (rho (X p)) ^ (12:ℝ) ∂P) = Real.exp 14850 := by
  have hm := mgf_gaussianReal h 180
  have hi : Integrable (fun p => Real.exp (180 * X p)) P :=
    mgf_pos_iff.mp (hm.symm ▸ Real.exp_pos _)
  constructor
  · have hm' : AEStronglyMeasurable (fun p => rho (X p)) P :=
      (rho_meas.comp_aemeasurable h.aemeasurable).aestronglyMeasurable
    apply (integrable_norm_rpow_iff hm' (by norm_num : ENNReal.ofReal 12 ≠ 0)
      ENNReal.ofReal_ne_top).mp
    have hn (x : ℝ) : ‖rho x‖ = rho x := Real.norm_of_nonneg (Real.exp_pos _).le
    simp only [ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 12), hn, rho_pow]
    exact hi.mul_const _
  · simp only [rho_pow]
    rw [integral_mul_const]
    change mgf X P 180 * _ = _
    rw [hm, ← Real.exp_add, NNReal.coe_one]
    congr 1
    norm_num

def move (a b η : ℝ) : PairSample → PairSample := Prod.map id (shift a b η)
def density (a b η : ℝ) (p : PairSample) := rho (coord a b η p.2)

private theorem density_meas (a b η : ℝ) : Measurable (density a b η) :=
  rho_meas.comp ((coord_meas a b η).comp measurable_snd)

theorem change (hw : TwoSided W) (U : ProfileLaw) (hab : a ≤ b) (hη : 0 < η)
    (A : Set PairSample) (hA : MeasurableSet A) :
    ((U : Measure Profile).prod (W : Measure Profile)).real (move a b η ⁻¹' A) =
      ∫ p in A, density a b η p ∂((U : Measure Profile).prod (W : Measure Profile)) := by
  let P := (U : Measure Profile).prod (W : Measure Profile)
  have hf : Measurable (move a b η) := measurable_id.prodMap (shift_meas a b η)
  have he : P.map (move a b η) = P.withDensity (fun p => ENNReal.ofReal (density a b η p)) := by
    unfold P move
    rw [← Measure.map_prod_map _ _ measurable_id (shift_meas a b η), Measure.map_id,
      shift_map hw hab hη]
    have hm : Measurable (fun w => ENNReal.ofReal (rho (coord a b η w))) :=
      weight_meas.comp (coord_meas a b η)
    exact prod_withDensity_right hm
  rw [measureReal_def, ← Measure.map_apply hf hA, he, withDensity_apply _ hA]
  exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le)
    (density_meas a b η).aestronglyMeasurable).symm

end CellBump

open CellBump in
/-- The pinned bump and its exact density for an arbitrary independent upper profile. -/
def TwoSided.bump {W : ProfileLaw} (hw : TwoSided W) (U : ProfileLaw)
    (d : CellData) {a b m : ℝ} (hab : a ≤ b) (hη : 0 < d.η)
    (hinside : ∀ u : Profile, (d.y u).val ∈ Icc a b) (hm : bumpNorm ≤ m) :
    Bump ((U : Measure Profile).prod (W : Measure Profile)) m d where
  D := Icc (a-d.η^2) (b+d.η^2)
  b := fun x => 15 * shape a b d.η x
  large := fun u => by rw [plateau hη (hinside u)]
  off := fun x hx => by rw [off hab hx, mul_zero]
  move := move a b d.η
  first := fun _ => rfl
  second := by
    intro p x
    change p.2 x + 15 * (shape a b d.η x - shape a b d.η 0) = _
    rw [mul_sub]
  density := density a b d.η
  nonneg := ae_of_all _ fun _ => (Real.exp_pos _).le
  lp := (twelfth ((coord_law hw hab hη).comp
    (measurePreserving_snd (μ := (U : Measure Profile))).hasLaw)).1
  norm := by
    have hh := (twelfth ((coord_law hw hab hη).comp
      (measurePreserving_snd (μ := (U : Measure Profile))).hasLaw)).2
    change (∫ p, density a b d.η p ^ (12:ℝ)
      ∂((U : Measure Profile).prod (W : Measure Profile))) = Real.exp 14850 at hh
    rw [hh]
    exact hm
  change := change hw U hab hη

end KSZ

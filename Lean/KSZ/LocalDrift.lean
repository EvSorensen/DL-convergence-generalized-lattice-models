import KSZ.LocalDriftGeometry
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Gaussian density for the localized drift

The single coordinate Z of variance a has covariance g with the path.
The residual after projection is independent of Z, so translating the
path by g translates just Z by a. The density on the original Brownian
space is exp(Z − a/2), with sixth moment exp(15a).
-/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace KSZ.LocalDrift
variable {W : ProfileLaw} {a : ℝ}

private def slope (x a : ℝ) : Profile := a⁻¹ • g x a

private def residual (x a : ℝ) (B : Profile) : Profile :=
  B - Z x a B • slope x a

private theorem residual_meas (x a : ℝ) : Measurable (residual x a) :=
  ContinuousMap.measurable_iff_eval.mpr fun y =>
    (ContinuousMap.measurable_eval y).sub ((Z_meas x a).mul measurable_const)

private def joint (x a : ℝ) : Unit ⊕ ℝ → Profile → ℝ :=
  Sum.elim (fun _ => Z x a) (fun y B => residual x a B y)

private theorem joint_gaussian (hw : TwoSided W) (x a : ℝ) :
    IsGaussianProcess (joint x a) (W : Measure Profile) := by
  apply hw.isGaussianProcess.of_isGaussianProcess
  rintro (u | y)
  · refine ⟨{clip x a 0, x-a, x+a}, ?_, ?_⟩
    exact { toFun := fun z => (2:ℝ)⁻¹ * ((z ⟨clip x a 0, by simp⟩ - z ⟨x-a, by simp⟩) -
              (z ⟨x+a, by simp⟩ - z ⟨clip x a 0, by simp⟩))
            map_add' := by intros; simp; ring
            map_smul' := by intros; simp; ring }
    exact fun _ => rfl
  · refine ⟨{y, clip x a 0, x-a, x+a}, ?_, ?_⟩
    exact { toFun := fun z => z ⟨y, by simp⟩ -
              (2:ℝ)⁻¹ * ((z ⟨clip x a 0, by simp⟩ - z ⟨x-a, by simp⟩) -
                (z ⟨x+a, by simp⟩ - z ⟨clip x a 0, by simp⟩)) * slope x a y
            map_add' := by intros; simp; ring
            map_smul' := by intros; simp; ring }
    exact fun _ => rfl

theorem Z_law (hw : TwoSided W) (x : ℝ) (ha : 0 ≤ a) :
    HasLaw (Z x a) (gaussianReal 0 a.toNNReal) (W : Measure Profile) := by
  have h (s t : ℝ) := hw.increment_law s t
  have hi (s t : ℝ) := (h s t).hasGaussianLaw.integrable
  have hm (s t : ℝ) : (∫ B : Profile, B t - B s ∂(W : Measure Profile)) = 0 := by
    rw [(h s t).integral_eq, integral_id_gaussianReal]
  have he : (∫ w, Z x a w ∂(W : Measure Profile)) = 0 := by
    unfold Z
    rw [integral_const_mul, integral_sub (hi _ _) (hi _ _), hm, hm, sub_zero, mul_zero]
  have hg : HasGaussianLaw (Z x a) (W : Measure Profile) :=
    (joint_gaussian hw x a).hasGaussianLaw_eval (.inl ())
  refine ⟨(Z_meas x a).aemeasurable, ?_⟩
  rw [hg.map_eq_gaussianReal, he, Z_var hw x ha]

private theorem Z_indep (hw : TwoSided W) (x : ℝ) (ha : 0 < a) :
    IndepFun (Z x a) (residual x a) (W : Measure Profile) := by
  let X := fun _ : Unit => Z x a
  let Y := fun y (w : Profile) => residual x a w y
  have hg : IsGaussianProcess (Sum.elim X Y) (W : Measure Profile) := joint_gaussian hw x a
  have hX (u : Unit) : Measurable (X u) := Z_meas x a
  have hY (y : ℝ) : Measurable (Y y) :=
    (ContinuousMap.measurable_eval y).comp (residual_meas x a)
  have hzero (u : Unit) (y : ℝ) : covariance (X u) (Y y) (W : Measure Profile) = 0 := by
    have hx := (Z_law hw x ha.le).hasGaussianLaw.memLp_two
    have ht := (hw.isGaussianProcess.hasGaussianLaw_eval y).memLp_two
    change covariance (Z x a)
      (fun w : Profile => w y - Z x a w * slope x a y) (W : Measure Profile) = 0
    rw [covariance_fun_sub_right hx ht (hx.mul_const _), covariance_mul_const_right,
      covariance_self (Z_meas x a).aemeasurable, Z_var hw x ha.le, cov hw x ha.le]
    change g x a y - a * (a⁻¹ * g x a y) = 0
    field_simp
    ring
  have hi := hg.indepFun_of_covariance_eq_zero
    (fun u => (hX u).aemeasurable) (fun y => (hY y).aemeasurable) hzero
  let e := fun w : Profile => fun y => w y
  have he : (inferInstance : MeasurableSpace Profile) =
      MeasurableSpace.comap e (inferInstance : MeasurableSpace (ℝ → ℝ)) := by
    change ContinuousMap.measurableSpace =
      MeasurableSpace.comap e (⨆ y : ℝ, MeasurableSpace.comap
        (fun v : ℝ → ℝ => v y) (inferInstance : MeasurableSpace ℝ))
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.comap_iSup]
    simp only [MeasurableSpace.comap_comp, Function.comp_def, e]
  have hc : MeasurableSpace.comap (residual x a) (inferInstance : MeasurableSpace Profile) =
      MeasurableSpace.comap (e ∘ residual x a) (inferInstance : MeasurableSpace (ℝ → ℝ)) := by
    rw [he, MeasurableSpace.comap_comp]
  change Indep (MeasurableSpace.comap (Z x a) (inferInstance : MeasurableSpace ℝ))
    (MeasurableSpace.comap (residual x a) (inferInstance : MeasurableSpace Profile))
    (W : Measure Profile)
  rw [hc]
  exact hi.comp (measurable_pi_apply ()) measurable_id

def density (x a : ℝ) (B : Profile) : ℝ := Real.exp (Z x a B - a/2)

theorem density_meas (x a : ℝ) : Measurable (density x a) :=
  Real.measurable_exp.comp ((Z_meas x a).sub measurable_const)

theorem density_pos (x a : ℝ) (B : Profile) : 0 < density x a B := Real.exp_pos _

private def weight (a t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (t - a/2))

private theorem weight_meas (a : ℝ) : Measurable (weight a) := by unfold weight; fun_prop

private theorem shift_normal (ha : 0 < a) :
    (gaussianReal 0 a.toNNReal).map (· + a) =
      (gaussianReal 0 a.toNNReal).withDensity (weight a) := by
  have ha' : a.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr ha).ne'
  rw [gaussianReal_map_add_const, zero_add, gaussianReal_of_var_ne_zero _ ha',
    gaussianReal_of_var_ne_zero _ ha', ← withDensity_mul _ (measurable_gaussianPDF _ _)
      (weight_meas a)]
  apply congrArg (Measure.withDensity volume)
  funext t
  rw [Pi.mul_apply, weight, gaussianPDF, gaussianPDF,
    ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  unfold gaussianPDFReal
  rw [Real.coe_toNNReal _ ha.le, mul_assoc _ (Real.exp _), ← Real.exp_add]
  congr 3
  field_simp
  ring

private theorem map_weight {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure α) {f : α → β} {v : β → ℝ≥0∞} (hf : Measurable f) (hv : Measurable v) :
    (P.withDensity (v ∘ f)).map f = (P.map f).withDensity v := by
  ext s hs
  rw [Measure.map_apply hf hs, withDensity_apply _ (hf hs), withDensity_apply _ hs,
    Measure.restrict_map hf hs, lintegral_map hv hf]
  rfl

/-- Density of the translated path law on the entire continuous profile space. -/
theorem shift_map (hw : TwoSided W) (x : ℝ) (ha : 0 < a) :
    (W : Measure Profile).map (shift x a) =
      (W : Measure Profile).withDensity (fun B => ENNReal.ofReal (density x a B)) := by
  let P := (W : Measure Profile)
  let X := Z x a
  let Y := residual x a
  let T := fun z : ℝ => z + a
  let F := fun w => (X w, Y w)
  let H := fun w => (T (X w), Y w)
  let G := fun p : ℝ × Profile => p.2 + p.1 • slope x a
  have hx : Measurable X := Z_meas x a
  have hy : Measurable Y := residual_meas x a
  have ht : Measurable T := measurable_id.add measurable_const
  have hf : Measurable F := hx.prodMk hy
  have hh : Measurable H := (ht.comp hx).prodMk hy
  have hg : Measurable G := ContinuousMap.measurable_iff_eval.mpr fun y =>
    ((ContinuousMap.measurable_eval y).comp measurable_snd).add
      (measurable_fst.mul measurable_const)
  have hi : IndepFun X Y P := Z_indep hw x ha
  have hi' : IndepFun (T ∘ X) Y P := hi.comp ht measurable_id
  have hn : P.map (T ∘ X) = (P.map X).withDensity (weight a) := by
    have hX : P.map X = gaussianReal 0 a.toNNReal := (Z_law hw x ha.le).map_eq
    rw [← Measure.map_map ht hx, hX]
    exact shift_normal ha
  have hj : P.map H = (P.withDensity (weight a ∘ X)).map F := by
    have hG := map_weight P hf ((weight_meas a).comp measurable_fst)
    change (P.withDensity (weight a ∘ X)).map F =
      (P.map F).withDensity (fun p => weight a p.1) at hG
    rw [hG]
    unfold F H
    change P.map (fun w => ((T ∘ X) w, Y w)) = _
    have : IsProbabilityMeasure (P.map Y) := (Measure.isProbabilityMeasure_map_iff
      hy.aemeasurable).mpr inferInstance
    rw [hi'.map_prod_eq_prod_map_map (ht.comp hx).aemeasurable hy.aemeasurable,
      hi.map_prod_eq_prod_map_map hx.aemeasurable hy.aemeasurable, hn,
      prod_withDensity_left (weight_meas a)]
  have h1 : G ∘ H = shift x a := by
    funext w
    change w - X w • slope x a + (X w + a) • slope x a = w + g x a
    rw [add_smul, ← add_assoc, sub_add_cancel, slope, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  have h2 : G ∘ F = id := by
    funext w
    exact sub_add_cancel _ _
  have hmap := congrArg (Measure.map G) hj
  rw [Measure.map_map hg hh, Measure.map_map hg hf, h1, h2, Measure.map_id] at hmap
  exact hmap

private theorem density_pow (x a : ℝ) (B : Profile) :
    density x a B ^ (6:ℝ) = Real.exp (6 * Z x a B) * Real.exp (-3*a) := by
  rw [density, ← Real.exp_mul, ← Real.exp_add]
  congr 1
  ring

/-- Exact sixth moment on the original Brownian path space. -/
theorem sixth (hw : TwoSided W) (x : ℝ) (ha : 0 < a) :
    MemLp (density x a) (ENNReal.ofReal 6) (W : Measure Profile) ∧
    (∫ B, density x a B ^ (6:ℝ) ∂(W : Measure Profile)) = Real.exp (15*a) := by
  have hm := mgf_gaussianReal (Z_law hw x ha.le) 6
  have hi : Integrable (fun B => Real.exp (6 * Z x a B)) (W : Measure Profile) :=
    mgf_pos_iff.mp (hm.symm ▸ Real.exp_pos _)
  constructor
  · apply (integrable_norm_rpow_iff (density_meas x a).aestronglyMeasurable
      (by norm_num : ENNReal.ofReal 6 ≠ 0) ENNReal.ofReal_ne_top).mp
    have hn (B : Profile) : ‖density x a B‖ = density x a B :=
      Real.norm_of_nonneg (density_pos _ _ _).le
    simp only [ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 6), hn, density_pow]
    exact hi.mul_const _
  · simp only [density_pow]
    rw [integral_mul_const]
    change mgf (Z x a) (W : Measure Profile) 6 * _ = _
    rw [hm, ← Real.exp_add, Real.coe_toNNReal _ ha.le]
    congr 1
    ring

/-- The norm including the bounded domination constant, on any probability
space carrying a path S with Brownian law. -/
theorem sixth_norm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Ω → Profile}
    (hw : TwoSided W) (x : ℝ) (ha : 0 < a)
    (hS : MeasurePreserving S P (W : Measure Profile)) (C : ℝ≥0) :
    MemLp (fun ω => (C:ℝ) * density x a (S ω)) (ENNReal.ofReal 6) P ∧
    (∫ ω, ((C:ℝ) * density x a (S ω)) ^ (6:ℝ) ∂P) ^ (1/6:ℝ) =
      (C:ℝ) * Real.exp (5*a/2) := by
  obtain ⟨hl, he⟩ := sixth hw x ha
  refine ⟨(hl.comp_measurePreserving hS).const_mul _, ?_⟩
  have hs : HasLaw S (W : Measure Profile) P := ⟨hS.measurable.aemeasurable, hS.map_eq⟩
  have hm : Measurable (fun B => density x a B ^ (6:ℝ)) :=
    (density_meas x a).pow_const _
  have hh : (∫ ω, density x a (S ω) ^ (6:ℝ) ∂P) = Real.exp (15*a) :=
    (hs.integral_comp hm.aestronglyMeasurable).trans he
  simp only [Real.mul_rpow C.coe_nonneg (density_pos _ _ _).le]
  rw [integral_const_mul, hh,
    Real.mul_rpow (Real.rpow_nonneg C.coe_nonneg _) (Real.exp_pos _).le,
    ← Real.rpow_mul C.coe_nonneg, show (6:ℝ) * (1/6) = 1 by norm_num,
    Real.rpow_one, ← Real.exp_mul, show (15:ℝ)*a*(1/6) = 5*a/2 by ring]

/-- Removing the drift away from the window transforms the dominated
barrier law into a measure dominated by the tilted Brownian law. -/
theorem remove_le {L : ProfileLaw} {c : ℝ} {C : ℝ≥0}
    (hw : TwoSided W) (x : ℝ) (ha : 0 < a)
    (h : ∀ A : Set Profile, MeasurableSet A →
      (L : Measure Profile) A ≤ C * (W : Measure Profile) (drift c ⁻¹' A)) :
    (L : Measure Profile).map (remove x a c) ≤
      C • (W : Measure Profile).withDensity (fun B => ENNReal.ofReal (density x a B)) := by
  rw [← shift_map hw x ha]
  apply Measure.le_iff.mpr
  intro A hA
  rw [smul_apply, Measure.map_apply (remove_meas _ _ _) hA,
    Measure.map_apply (shift_meas _ _) hA]
  have he : drift c ⁻¹' (remove x a c ⁻¹' A) = shift x a ⁻¹' A := by
    ext B
    simp only [mem_preimage, remove_drift]
  exact (h _ ((remove_meas _ _ _) hA)).trans_eq (by rw [he]; rfl)

theorem remove_ac {L : ProfileLaw} {c : ℝ} {C : ℝ≥0}
    (hw : TwoSided W) (x : ℝ) (ha : 0 < a)
    (h : ∀ A : Set Profile, MeasurableSet A →
      (L : Measure Profile) A ≤ C * (W : Measure Profile) (drift c ⁻¹' A)) :
    (L : Measure Profile).map (remove x a c) ≪ (W : Measure Profile) := by
  intro A hA
  have hn : (W : Measure Profile).withDensity (fun B => ENNReal.ofReal (density x a B)) A = 0 :=
    withDensity_absolutelyContinuous _ _ hA
  refine le_zero_iff.mp ((remove_le hw x ha h A).trans ?_)
  rw [smul_apply, hn, smul_zero]

end KSZ.LocalDrift


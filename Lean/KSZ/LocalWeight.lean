import KSZ.LocalDrift
import KSZ.Transfer

/-!
# Changing the lower input and its independent auxiliary variables

The same kernel is used for the original and modified profiles. A
second independent input-kernel pair realizes the drift-free comparison.
All observations use a common independent Brownian test path. This
construction requires only one localization error.
-/
open MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace KSZ.LocalWeight
open LocalDrift

variable {W L D : ProfileLaw} {ν : Law} {a x c e : ℝ} {C : ℝ≥0}

/-- The weighted probability inequality holds for an arbitrary independent
auxiliary sample, even for events using the kernel itself. -/
theorem change {α : Type*} [MeasurableSpace α] (ν : Law)
    (τ : Measure α) [IsProbabilityMeasure τ]
    (hw : TwoSided W) (x : ℝ) (ha : 0 < a)
    (hdom : ∀ A : Set Profile, MeasurableSet A →
      (L : Measure Profile) A ≤ C * (W : Measure Profile) (drift c ⁻¹' A))
    (A : Set (LocalSample × α)) (hA : MeasurableSet A) :
    (((L : Measure Profile).prod (ν : Measure Kernel)).prod τ).real
      (Prod.map (Prod.map (remove x a c) id) id ⁻¹' A) ≤
    ∫ p in A, (C:ℝ) * density x a p.1.1
      ∂(((W : Measure Profile).prod (ν : Measure Kernel)).prod τ) := by
  let w := fun B => ENNReal.ofReal (density x a B)
  have hm : Measurable w := (density_meas _ _).ennreal_ofReal
  have hμ : IsProbabilityMeasure ((W : Measure Profile).withDensity w) := by
    rw [show (W : Measure Profile).withDensity w = (W : Measure Profile).map (shift x a)
      from (shift_map hw x ha).symm]
    exact (Measure.isProbabilityMeasure_map_iff (shift_meas x a).aemeasurable).mpr inferInstance
  have hd := Measure.prod_mono (Measure.prod_mono (remove_le hw x ha hdom)
    (le_refl (ν : Measure Kernel))) (le_refl τ)
  rw [Measure.prod_smul_left, Measure.prod_smul_left] at hd
  have hr := (remove_meas x a c).prodMap (measurable_id (α := Kernel))
  rw [measureReal_def, ← Measure.map_apply (hr.prodMap measurable_id) hA,
    ← Measure.map_prod_map _ _ hr measurable_id, Measure.map_id,
    ← Measure.map_prod_map _ _ (remove_meas x a c) measurable_id, Measure.map_id]
  refine (ENNReal.toReal_mono ?_ (hd A)).trans_eq ?_
  · change (C • (((W : Measure Profile).withDensity w).prod (ν : Measure Kernel)).prod τ) A ≠ ⊤
    exact measure_ne_top _ _
  rw [smul_apply, prod_withDensity_left hm, prod_withDensity_left
    (show Measurable (fun t : LocalSample => w t.1) from hm.comp measurable_fst),
    withDensity_apply _ hA, integral_const_mul]
  change ((C:ℝ≥0∞) * _).toReal = _
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal]
  congr 1
  exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun p => (density_pos _ _ _).le)
    ((density_meas x a).comp measurable_fst.fst).aestronglyMeasurable).symm

/-- A single coupling error suffices. The drift-free observation is already
Brownian, so restoration is exact. The outputs need agree only in increments. -/
theorem transfer {Y R : LocalSample → Profile}
    (hw : TwoSided W) (ha : 0 < a)
    (hdom : ∀ A : Set Profile, MeasurableSet A →
      (L : Measure Profile) A ≤ C * (W : Measure Profile) (drift c ⁻¹' A))
    (hy : MeasurePreserving Y ((L : Measure Profile).prod (ν : Measure Kernel))
      (D : Measure Profile))
    (hr : MeasurePreserving R ((W : Measure Profile).prod (ν : Measure Kernel))
      (W : Measure Profile))
    (hlocal : ((L : Measure Profile).prod (ν : Measure Kernel)).real
      {p | ¬ ∀ z ∈ Icc (x-1) (x+1), Y p z - Y p x =
        R (remove x a c p.1, p.2) z - R (remove x a c p.1, p.2) x} ≤ e) :
    Transfer W D x ((C:ℝ) * Real.exp (5*a/2)) e := by
  let P := (L : Measure Profile).prod (ν : Measure Kernel)
  let Q := ((W : Measure Profile).prod (ν : Measure Kernel)).prod (W : Measure Profile)
  let Ω := LocalSample × (LocalSample × Profile)
  let μ := P.prod Q
  let left : Ω → LocalSample × Profile := Prod.map id Prod.snd
  let right : Ω → LocalSample × Profile := Prod.snd
  let F := Prod.map (Prod.map (remove x a c) (id : Kernel → Kernel)) (id : Profile → Profile)
  let A := Prod.map Y (id : Profile → Profile)
  let B := Prod.map R (id : Profile → Profile)
  let v (p : LocalSample × Profile) := (C:ℝ) * density x a p.1.1
  have hl : MeasurePreserving left μ (P.prod (W : Measure Profile)) :=
    (MeasurePreserving.id P).prod measurePreserving_snd
  have hd : MeasurePreserving right μ Q := measurePreserving_snd
  have hA : MeasurePreserving A (P.prod (W : Measure Profile))
      ((D : Measure Profile).prod (W : Measure Profile)) :=
    hy.prod (MeasurePreserving.id _)
  have hB : MeasurePreserving B Q ((W : Measure Profile).prod (W : Measure Profile)) :=
    hr.prod (MeasurePreserving.id _)
  have hF : Measurable F := ((remove_meas _ _ _).prodMap measurable_id).prodMap measurable_id
  have hv : Measurable v := measurable_const.mul ((density_meas x a).comp measurable_fst.fst)
  have hS : MeasurePreserving (fun ω : Ω => (right ω).1.1) μ (W : Measure Profile) :=
    measurePreserving_fst.comp (measurePreserving_fst.comp hd)
  obtain ⟨hlp,hn⟩ := sixth_norm hw x ha hS C
  refine ⟨Ω, inferInstance, μ, inferInstance, ⟨{
    actual := A ∘ left
    restricted := B ∘ F ∘ left
    driftFree := B ∘ right
    brownian := B ∘ right
    actual_meas := (hA.comp hl).measurable
    restricted_meas := hB.measurable.comp (hF.comp hl.measurable)
    driftFree_meas := (hB.comp hd).measurable
    brownian_meas := (hB.comp hd).measurable
    actual_law := (hA.comp hl).map_eq
    brownian_law := (hB.comp hd).map_eq
    localize := ?_
    restore := ?_
    weight := v ∘ right
    nonneg := ae_of_all _ fun ω => mul_nonneg C.coe_nonneg (density_pos _ _ _).le
    lp := hlp
    norm := hn.le
    change := ?_
  }⟩⟩
  · let E := {p : LocalSample | ¬ ∀ z ∈ Icc (x-1) (x+1), Y p z - Y p x =
        R (remove x a c p.1, p.2) z - R (remove x a c p.1, p.2) x}
    have hs : {ω | ¬ AgreeOnWindow x ((A ∘ left) ω) ((B ∘ F ∘ left) ω)} ⊆ Prod.fst ⁻¹' E :=
      fun _ h h' => h fun z hz => ⟨h' z hz, rfl⟩
    refine (measureReal_mono hs (measure_ne_top _ _)).trans ?_
    refine le_trans ?_ hlocal
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    have hm : MeasurePreserving Prod.fst μ P := measurePreserving_fst
    exact (Measure.le_map_apply hm.measurable.aemeasurable E).trans_eq
      (congrArg (fun M : Measure LocalSample => M E) hm.map_eq)
  · have he : 0 ≤ e := measureReal_nonneg.trans hlocal
    have hz : {ω | ¬ AgreeOnWindow x ((B ∘ right) ω) ((B ∘ right) ω)} = ∅ :=
      eq_empty_of_forall_notMem fun _ h => h fun _ _ => ⟨rfl,rfl⟩
    rwa [hz, measureReal_empty]
  · intro T ht _
    let E := B ⁻¹' T
    have hm : MeasurableSet E := hB.measurable ht
    have he : μ.real ((B ∘ F ∘ left) ⁻¹' T) = (P.prod (W : Measure Profile)).real (F ⁻¹' E) := by
      rw [measureReal_def, measureReal_def, ← hl.map_eq, Measure.map_apply hl.measurable (hF hm)]
      rfl
    have hwg : (∫ p in E, v p ∂Q) = ∫ ω in (B ∘ right) ⁻¹' T, (v ∘ right) ω ∂μ := by
      rw [← hd.map_eq, setIntegral_map hm hv.aestronglyMeasurable hd.measurable.aemeasurable]
      rfl
    exact he.le.trans ((change ν (W : Measure Profile) hw x ha hdom E hm).trans_eq hwg)

end KSZ.LocalWeight


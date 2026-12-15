import KSZ.ReferencePin

/-!
# Restoring the free height after proving pinned balance

The amount by which we recenter the reversed pair depends on the sample.
That is harmless for the Lebesgue coordinate, by integrating it first.
-/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace KSZ.Trial
open Window

private def pins (A : Set (Profile × Profile)) (p : Profile × Profile) :=
  volume {a : ℝ | translatePair a p ∈ A}

private theorem pins_meas {A : Set (Profile × Profile)} (ha : MeasurableSet A) :
    Measurable (pins A) := by
  have hc : Measurable (fun z : (Profile × Profile) × ℝ => ContinuousMap.const ℝ z.2) :=
    ContinuousMap.measurable_iff_eval.mpr (fun _ => measurable_snd)
  have hm : Measurable (fun z : (Profile × Profile) × ℝ => translatePair z.2 z.1) :=
    (measurable_fst.fst.add hc).prodMk (measurable_fst.snd.add hc)
  exact measurable_measure_prodMk_left (ν := volume) (hm ha)

variable {W : ProfileLaw} {μ : Law} {δ : ℝ} {t : Trial W μ δ}

theorem Balance.integrated (h : t.Balance) : t.IntegratedBalance := by
  ext A ha
  have hh := dual_meas.comp t.lifted_meas
  rw [Measure.map_apply hh ha,Measure.map_apply t.lifted_meas ha,
    Measure.prod_apply (hh ha),Measure.prod_apply (t.lifted_meas ha)]
  have hm := pins_meas ha
  change (∫⁻ z, volume {a : ℝ | (dual ∘ t.lifted) (z,a) ∈ A} ∂inputLaw W μ) =
    ∫⁻ z, pins A (t.chain z) ∂inputLaw W μ
  rw [← lintegral_map hm t.chain_meas,
    ← show (inputLaw W μ).map t.reverse = (inputLaw W μ).map t.chain from h,
    lintegral_map hm t.reverse_meas]
  apply lintegral_congr
  intro z
  let f (a : ℝ) := -(t.Y z 0) + -a
  have hf : MeasurePreserving f volume volume :=
    (measurePreserving_add_left volume (-(t.Y z 0))).comp (Measure.measurePreserving_neg volume)
  have hc : Measurable (fun a : ℝ => ContinuousMap.const ℝ a) :=
    ContinuousMap.measurable_iff_eval.mpr fun _ => measurable_id
  have hg : Measurable (fun a : ℝ => translatePair a (t.reverse z)) :=
    (measurable_const.add hc).prodMk (measurable_const.add hc)
  have he : {a : ℝ | (dual ∘ t.lifted) (z,a) ∈ A} =
      f ⁻¹' {a : ℝ | translatePair a (t.reverse z) ∈ A} := by
    ext a
    have eq : (dual ∘ t.lifted) (z,a) = translatePair (f a) (t.reverse z) := by
      ext <;> simp [f,dual,lifted,translatePair,reverse,chain,Bridge.reflect] <;> ring
    exact iff_of_eq (congrArg (· ∈ A) eq)
  rw [he]
  exact hf.measure_preimage (hg ha).nullMeasurableSet

end KSZ.Trial

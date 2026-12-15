import KSZ.HybridBridge

/-!
# Passing from the integrated reference adjoint to a pinned probability law

The reference identity is invariance of the pair measure with Lebesgue
starting height under exchange and negation, as in the proof of (14.1)
in BYZ §14.2. A unit interval for the first height recovers the pinned
probability law even if the output height and increments are dependent.
-/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace KSZ
open Window

namespace Trial
variable {W : ProfileLaw} {μ : Law} {δ : ℝ} (t : Trial W μ δ)

def translatePair (a : ℝ) (p : Profile × Profile) :=
  (p.1 + ContinuousMap.const ℝ a, p.2 + ContinuousMap.const ℝ a)

def lifted (z : LocalSample × ℝ) := translatePair z.2 (t.chain z.1)

def dual (p : Profile × Profile) := (-p.2,-p.1)

theorem lifted_meas : Measurable t.lifted := by
  have hc : Measurable (fun z : LocalSample × ℝ => ContinuousMap.const ℝ z.2) :=
    ContinuousMap.measurable_iff_eval.mpr (fun _ => measurable_snd)
  exact (((t.chain_meas.comp measurable_fst).fst).add hc).prodMk
    (((t.chain_meas.comp measurable_fst).snd).add hc)

theorem dual_meas : Measurable dual := measurable_snd.neg.prodMk measurable_fst.neg

def IntegratedBalance : Prop :=
  ((inputLaw W μ).prod volume).map (dual ∘ t.lifted) =
    ((inputLaw W μ).prod volume).map t.lifted

private def sectionSet (A : Set (Profile × Profile)) : Set (Profile × Profile) :=
  {p | p.1 0 ∈ Icc (0:ℝ) 1 ∧ translatePair (-(p.1 0)) p ∈ A}

private theorem sectionSet_meas {A : Set (Profile × Profile)} (ha : MeasurableSet A) :
    MeasurableSet (sectionSet A) := by
  have he : Measurable (fun p : Profile × Profile => p.1 0) :=
    (ContinuousMap.measurable_eval 0).comp measurable_fst
  have hc : Measurable (fun p : Profile × Profile => ContinuousMap.const ℝ (-(p.1 0))) :=
    ContinuousMap.measurable_iff_eval.mpr (fun _ => he.neg)
  exact (he measurableSet_Icc).inter
    (((measurable_fst.add hc).prodMk (measurable_snd.add hc)) ha)

private theorem slice_volume (p : Profile × Profile) (hp : p.1 0 = 0)
    {f : ℝ → ℝ} (hf : MeasurePreserving f volume volume) (A : Set (Profile × Profile)) :
    volume {a | translatePair (f a) p ∈ sectionSet A} = A.indicator (1 : Profile × Profile → ℝ≥0∞) p := by
  have he (a : ℝ) : (translatePair (f a) p).1 0 = f a := by simp [translatePair,hp]
  have hn (a : ℝ) : translatePair (-(f a)) (translatePair (f a) p) = p := by
    ext <;> simp [translatePair]
  by_cases h : p ∈ A
  · rw [indicator_of_mem h]
    have hset : {a | translatePair (f a) p ∈ sectionSet A} = f ⁻¹' Icc (0:ℝ) 1 := by
      ext a
      simp only [sectionSet,mem_ofPred_eq,he,hn,h,and_true,mem_preimage]
    rw [hset,hf.measure_preimage measurableSet_Icc.nullMeasurableSet,Real.volume_Icc]
    simp
  · rw [indicator_of_notMem h]
    simp only [sectionSet,mem_ofPred_eq,he,hn,h,and_false,ofPred_false,measure_empty]

private theorem unit_slice {F : LocalSample × ℝ → Profile × Profile}
    {X : LocalSample → Profile × Profile} (hF : Measurable F) (hX : Measurable X)
    (h0 : ∀ᵐ w ∂inputLaw W μ, (X w).1 0 = 0)
    (hshift : ∀ w, ∃ f : ℝ → ℝ, MeasurePreserving f volume volume ∧
      ∀ a, F (w,a) = translatePair (f a) (X w))
    {A : Set (Profile × Profile)} (ha : MeasurableSet A) :
    (((inputLaw W μ).prod volume).map F) (sectionSet A) = (inputLaw W μ).map X A := by
  have hs := sectionSet_meas ha
  rw [Measure.map_apply hF hs,Measure.prod_apply (hF hs),Measure.map_apply hX ha,
    ← lintegral_indicator_one (μ := inputLaw W μ) (hX ha)]
  apply lintegral_congr_ae
  filter_upwards [h0] with w hw
  obtain ⟨f,hf,he⟩ := hshift w
  change volume {a | F (w,a) ∈ sectionSet A} = _
  simp_rw [he]
  exact (slice_volume _ hw hf A).trans (by by_cases h : X w ∈ A <;> simp [Set.indicator,show w ∈ X ⁻¹' A ↔ X w ∈ A from Iff.rfl,h])

theorem IntegratedBalance.balance (hw : TwoSided W) (h : t.IntegratedBalance) : t.Balance := by
  have hz : ∀ᵐ f ∂(W : Measure Profile), f 0 = 0 := by
    simpa using hw.1.eval_zero_ae_eq_zero
  ext A ha
  have h₁ : ∀ᵐ w ∂inputLaw W μ, (t.chain w).1 0 = 0 :=
    Measure.quasiMeasurePreserving_fst.ae hz
  have h₂ : ∀ᵐ w ∂inputLaw W μ, (t.reverse w).1 0 = 0 :=
    ae_of_all _ fun w => sub_self _
  have ht (w : LocalSample) : ∃ f : ℝ → ℝ, MeasurePreserving f volume volume ∧
      ∀ a, (dual ∘ t.lifted) (w,a) = translatePair (f a) (t.reverse w) := by
    refine ⟨fun a => -(t.Y w 0) + -a,
      (measurePreserving_add_left volume (-(t.Y w 0))).comp (Measure.measurePreserving_neg volume),?_⟩
    intro a
    ext <;> simp [dual,lifted,translatePair,reverse,chain,Bridge.reflect] <;> ring
  rw [← unit_slice (dual_meas.comp t.lifted_meas) t.reverse_meas h₂ ht ha,h]
  exact unit_slice t.lifted_meas t.chain_meas h₁
    (fun _ => ⟨id,MeasurePreserving.id _,fun _ => rfl⟩) ha

end Trial

def ReferenceAdjoint (DL : Law) : Prop :=
  ∀ W : ProfileLaw, TwoSided W → ∀ δ : ℝ, 0 < δ → (∃ q : ℚ, δ = (q:ℝ)) →
    ∀ t : Trial W DL δ, t.IntegratedBalance

theorem ReferenceAdjoint.balance {DL : Law} (h : ReferenceAdjoint DL)
    (W : ProfileLaw) (hw : TwoSided W) : ReferenceBalance W DL :=
  fun δ hd hr t => Trial.IntegratedBalance.balance t hw (h W hw δ hd hr t)

end KSZ

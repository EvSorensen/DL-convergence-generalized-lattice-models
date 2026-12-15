import KSZ.Disintegrate

/-!
Observing the input and the negative output at rational coordinates.
The absolute input height at zero determines the pin because the centered
profile vanishes there. The proof works directly with inverse images of
Borel sets, without assuming that arbitrary sequences extend continuously.
-/

open Filter Topology MeasureTheory ProbabilityTheory Set
noncomputable section
namespace KSZ

def record (v : JointOutput) : (ℚ ⊕ ℚ) → ℝ :=
  Sum.elim (fun x : ℚ => input v.1 (x:ℝ)) (fun y : ℚ => -v.2 y)

theorem record_measurable : Measurable record := by
  apply Measurable.of_eval
  rintro (x | y)
  · exact measurable_fst.fst.add ((ContinuousMap.measurable_eval (x:ℝ)).comp measurable_fst.snd)
  · exact ((measurable_pi_apply y).comp measurable_snd).neg

theorem pinned_zero {W : ProfileLaw} (hw : TwoSided W) :
    ∀ᵐ b ∂(W : Measure Profile), b 0 = 0 := by
  simpa using hw.1.eval_zero_ae_eq_zero

/-- Change the decomposition of the input path so that the second component
vanishes at zero. The spatial input and the whole output are unchanged. -/
def repin (v : JointOutput) : JointOutput :=
  ((input v.1 0, ⟨fun t => v.1.2 t - v.1.2 0, v.1.2.continuous.sub continuous_const⟩), v.2)

theorem repin_eq {v : JointOutput} (hv : v.1.2 0 = 0) : repin v = v := by
  refine Prod.ext ?_ rfl
  apply Prod.ext
  · change v.1.1 + v.1.2 0 = v.1.1
    rw [hv, add_zero]
  · ext x
    change v.1.2 x - v.1.2 0 = v.1.2 x
    rw [hv, sub_zero]

/-- Measurability of the observations suffices to reconstruct the repinned
random element on any underlying sample space. -/
theorem repin_measurable_of_record {Ω : Type*} [MeasurableSpace Ω] {g : Ω → JointOutput}
    (h : Measurable (record ∘ g)) : Measurable (repin ∘ g) := by
  have hx (r : ℚ) : Measurable fun ω => input (g ω).1 (r:ℝ) :=
    (measurable_pi_apply (Sum.inl r : ℚ ⊕ ℚ)).comp h
  have h₀ : Measurable fun ω => input (g ω).1 0 := by simpa using hx 0
  have hf : Measurable fun ω => (repin (g ω)).1.2 := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro x
    have dense : DenseRange (fun r : ℚ => (r:ℝ)) := Rat.denseRange_cast
    obtain ⟨t,ht,htx⟩ := mem_closure_iff_seq_limit.mp (dense x)
    refine measurable_of_tendsto_metrizable
      (f := fun n ω => (repin (g ω)).1.2 (t n)) ?_ ?_
    · intro n
      obtain ⟨r,hr⟩ := ht n
      rw [← hr]
      simpa only [repin, ContinuousMap.coe_mk, input, Pi.sub_def, add_sub_add_left_eq_sub]
        using (hx r).sub h₀
    · exact tendsto_pi_nhds.mpr fun ω =>
        ((repin (g ω)).1.2.continuous.tendsto x).comp htx
  have hy : Measurable fun ω => (g ω).2 := by
    apply Measurable.of_eval
    intro y
    have hn : Measurable fun ω => -(g ω).2 y :=
      (measurable_pi_apply (Sum.inr y : ℚ ⊕ ℚ)).comp h
    simpa only [Pi.neg_def, neg_neg] using hn.neg
  exact (h₀.prodMk hf).prodMk hy

/-- Every measurable event after repinning can be tested on the countable
array of observations. -/
theorem repin_preimage {s : Set JointOutput} (hs : MeasurableSet s) :
    ∃ t : Set ((ℚ ⊕ ℚ) → ℝ), MeasurableSet t ∧ record ⁻¹' t = repin ⁻¹' s := by
  have hr := @repin_measurable_of_record JointOutput
    (MeasurableSpace.comap record inferInstance) id (comap_measurable record)
  exact MeasurableSpace.measurableSet_comap.mp (hr hs)

theorem record_injOn : InjOn record {v | v.1.2 0 = 0} := by
  intro v hv w hw he
  obtain ⟨t,_,ht⟩ := repin_preimage (measurableSet_singleton v)
  have hx : record v ∈ t := by
    change v ∈ record ⁻¹' t
    rw [ht]
    exact repin_eq hv
  rw [he] at hx
  change w ∈ record ⁻¹' t at hx
  rw [ht] at hx
  change repin w = v at hx
  exact hx.symm.trans (repin_eq hw)

theorem repin_ae {W : ProfileLaw} (hw : TwoSided W) (μ : Law) (q : Times) (k : ℕ) :
    repin =ᵐ[jointLaw W μ q k] id := by
  have hz : ∀ᵐ b ∂pinWindow W k, b.2 0 = 0 := by
    apply ae_restrict_of_ae
    exact Measure.quasiMeasurePreserving_snd.ae (pinned_zero hw)
  have hmeas : MeasurableSet {v : JointOutput | v.1.2 0 = 0} :=
    measurableSet_eq_fun ((ContinuousMap.measurable_eval 0).comp measurable_fst.snd)
      measurable_const
  have h : ∀ᵐ v ∂jointLaw W μ q k, v.1.2 0 = 0 := by
    apply (ae_map_iff (jointOutput_measurable q).aemeasurable hmeas).mpr
    exact Measure.quasiMeasurePreserving_fst.ae hz
  exact h.mono fun _ hv => repin_eq hv

theorem of_record {W : ProfileLaw} (hw : TwoSided W) {μ ν : Law} (q : Times) (k : ℕ)
    (h : (jointLaw W μ q k).map record = (jointLaw W ν q k).map record) :
    jointLaw W μ q k = jointLaw W ν q k := by
  apply Measure.ext
  intro s hs
  obtain ⟨t,ht,he⟩ := repin_preimage hs
  calc
    jointLaw W μ q k s = jointLaw W μ q k (repin ⁻¹' s) :=
      measure_congr ((repin_ae hw μ q k).symm.preimage s)
    _ = jointLaw W ν q k (repin ⁻¹' s) := by
      rw [← he, ← Measure.map_apply record_measurable ht, h, Measure.map_apply record_measurable ht]
    _ = jointLaw W ν q k s := measure_congr ((repin_ae hw ν q k).preimage s)

end KSZ

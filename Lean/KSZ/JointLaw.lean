import KSZ.ApproximateLaw
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.Topology.Metrizable.Uniformity

/-!
# Joint compactness for forward equilibrium

The input and the kernel are independent. The output has the input's law,
but may depend on both coordinates. Tightness of each marginal group gives
a subsequential limit retaining exactly these two marginal identities.
-/
open Filter Topology TopologicalSpace MeasureTheory Set
noncomputable section
namespace KSZ.Model.Stationary

private theorem tight_of_tendsto {X : Type*} [UniformSpace X] [T2Space X]
    [CompleteSpace X] [Filter.IsCountablyGenerated (uniformity X)]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {ρ : ℕ → ProbabilityMeasure X} {ν : ProbabilityMeasure X}
    (hw : Tendsto ρ atTop (𝓝 ν)) :
    IsTightMeasureSet {((P : ProbabilityMeasure X) : Measure X) | P ∈ Set.range ρ} := by
  let _ := UniformSpace.metricSpace X
  exact isTightMeasureSet_of_isCompact_closure (S := Set.range ρ)
    (hw.isCompact_insert_range.closure_of_subset (Set.subset_insert _ _))

/-- Extract a joint weak limit of the input, kernel and output, keeping
the product law of the first pair and the equilibrium law of the output. -/
theorem joint_subseq {J : ℕ → ProbabilityMeasure ((Profile × Kernel) × Profile)}
    {I : ℕ → ProfileLaw} {K : ℕ → Law} {W : ProfileLaw} {μ : Law}
    (hi : Tendsto I atTop (𝓝 W)) (hk : Tendsto K atTop (𝓝 μ))
    (h₁ : ∀ n, (J n).map Prod.fst = (I n).prod (K n))
    (h₂ : ∀ n, (J n).map Prod.snd = I n) :
    ∃ ψ : ℕ → ℕ, ∃ π : ProbabilityMeasure ((Profile × Kernel) × Profile),
      StrictMono ψ ∧ Tendsto (J ∘ ψ) atTop (𝓝 π) ∧
      MeasurePreserving Prod.fst (π : Measure ((Profile × Kernel) × Profile))
        ((W : Measure Profile).prod (μ : Measure Kernel)) ∧
      MeasurePreserving Prod.snd (π : Measure ((Profile × Kernel) × Profile)) (W : Measure Profile) := by
  have hip : Tendsto (fun n => (I n).prod (K n)) atTop (𝓝 (W.prod μ)) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hi.prodMk_nhds hk)
  have hleft : Tendsto (fun n => (J n).map Prod.fst) atTop (𝓝 (W.prod μ)) :=
    hip.congr' (Eventually.of_forall fun n => (h₁ n).symm)
  have hright : Tendsto (fun n => (J n).map Prod.snd) atTop (𝓝 W) :=
    hi.congr' (Eventually.of_forall fun n => (h₂ n).symm)
  have ht : IsTightMeasureSet
      {((P : ProbabilityMeasure ((Profile × Kernel) × Profile))
        : Measure ((Profile × Kernel) × Profile)) | P ∈ Set.range J} := by
    apply IsTightMeasureSet.prodMk
    · apply (tight_of_tendsto hleft).subset
      rintro _ ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩
      exact ⟨(J n).map Prod.fst, ⟨n, rfl⟩, rfl⟩
    · apply (tight_of_tendsto hright).subset
      rintro _ ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩
      exact ⟨(J n).map Prod.snd, ⟨n, rfl⟩, rfl⟩
  have hc := isCompact_closure_of_isTightMeasureSet (S := Set.range J) ht
  obtain ⟨π, _, ψ, hψ, hπ⟩ := hc.tendsto_subseq (x := J)
    (fun n => subset_closure (Set.mem_range_self n))
  have hleft' : π.map Prod.fst = W.prod μ := tendsto_nhds_unique
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hπ continuous_fst)
    (hleft.comp hψ.tendsto_atTop)
  have hright' : π.map Prod.snd = W := tendsto_nhds_unique
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hπ continuous_snd)
    (hright.comp hψ.tendsto_atTop)
  exact ⟨ψ, π, hψ, hπ, ⟨measurable_fst, congrArg ProbabilityMeasure.toMeasure hleft'⟩,
    ⟨measurable_snd, congrArg ProbabilityMeasure.toMeasure hright'⟩⟩

end KSZ.Model.Stationary


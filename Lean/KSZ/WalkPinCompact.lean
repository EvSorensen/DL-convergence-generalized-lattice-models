import KSZ.WalkPinData

/-!
# Compactness with an extra marked coordinate

The first three coordinates come from the stationary joint limit.
Adding the extended-real height retains tightness, with no separate
probability bound for the additive constant.
-/

open MeasureTheory Filter Topology TopologicalSpace Set
noncomputable section
namespace KSZ.Model.Stationary

abbrev Marked := ((Profile × Kernel) × Profile) × EReal

def marked (r : Rule) (c : Scales) (p : Times) (n : ℕ) (w : Layer × Noise) : Marked :=
  (triple r c p n w,(pin r c p n w : EReal))

theorem marked_meas (r : Rule) (c : Scales) (p : Times) (n : ℕ) :
    Measurable (marked r c p n) :=
  (((walk_meas c n).prodMap (field_meas r c n)).prodMk
    (evolved_meas r c p n)).prodMk (pin_meas r c p n).coe_real_ereal

private theorem tight_triples {ρ : ℕ → ProbabilityMeasure ((Profile × Kernel) × Profile)}
    {ν : ProbabilityMeasure ((Profile × Kernel) × Profile)}
    (hw : Tendsto ρ atTop (𝓝 ν)) :
    IsTightMeasureSet {((P : ProbabilityMeasure ((Profile × Kernel) × Profile)) :
      Measure ((Profile × Kernel) × Profile)) | P ∈ range ρ} := by
  let _ := UniformSpace.metricSpace ((Profile × Kernel) × Profile)
  exact isTightMeasureSet_of_isCompact_closure (S := range ρ)
    (hw.isCompact_insert_range.closure_of_subset (Set.subset_insert _ _))

private theorem lift_limit (J : ℕ → ProbabilityMeasure Marked)
    {π : ProbabilityMeasure ((Profile × Kernel) × Profile)}
    (hj : Tendsto (fun n => (J n).map Prod.fst) atTop (𝓝 π)) :
    ∃ ψ : ℕ → ℕ, ∃ ξ : ProbabilityMeasure Marked,
      StrictMono ψ ∧ Tendsto (J ∘ ψ) atTop (𝓝 ξ) ∧
      MeasurePreserving Prod.fst (ξ : Measure Marked)
        (π : Measure ((Profile × Kernel) × Profile)) := by
  have ht : IsTightMeasureSet
      {((P : ProbabilityMeasure Marked) : Measure Marked) | P ∈ range J} := by
    apply IsTightMeasureSet.prodMk
    · apply (tight_triples hj).subset
      rintro _ ⟨_,⟨_,⟨n,rfl⟩,rfl⟩,rfl⟩
      exact ⟨(J n).map Prod.fst,⟨n,rfl⟩,rfl⟩
    · exact IsTightMeasureSet.of_compactSpace
  have hc := isCompact_closure_of_isTightMeasureSet (S := range J) ht
  obtain ⟨ξ,_,ψ,hψ,hξ⟩ := hc.tendsto_subseq (x := J)
    (fun n => subset_closure (Set.mem_range_self n))
  have he : ξ.map Prod.fst = π := tendsto_nhds_unique
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hξ continuous_fst)
    (hj.comp hψ.tendsto_atTop)
  exact ⟨ψ,ξ,hψ,hξ,measurable_fst,congrArg ProbabilityMeasure.toMeasure he⟩

theorem marked_limit {b : Boundary} {r : Rule} {e : Environment} {μ : Law} {W : ProfileLaw}
    {φ : ℕ → ℕ} (h : b.PC r) (p : Times)
    (hi : Tendsto (walkLaw b (b.pcScales h) ∘ φ) atTop (𝓝 W))
    (hk : Tendsto (laws r (b.pcScales h) e ∘ φ) atTop (𝓝 μ)) :
    let c := b.pcScales h
    ∃ ψ : ℕ → ℕ, ∃ ξ : ProbabilityMeasure Marked,
      StrictMono ψ ∧
      Tendsto (fun n => (sourceLaw b e).map (marked r c p (φ (ψ n)))) atTop (𝓝 ξ) ∧
      MeasurePreserving (fun z => z.1.1) (ξ : Measure Marked) (Window.inputLaw W μ) ∧
      MeasurePreserving (fun z => z.1.2) (ξ : Measure Marked) (W : Measure Profile) := by
  intro c
  obtain ⟨ψ,π,hψ,hπ,h₁,h₂⟩ := joint_limit h p hi hk
  let J := fun n => (sourceLaw b e).map (marked r c p (φ (ψ n)))
  have hj : Tendsto (fun n => (J n).map Prod.fst) atTop (𝓝 π) := by
    refine hπ.congr' (Eventually.of_forall fun n => ?_)
    apply Subtype.ext
    exact (Measure.map_map measurable_fst (marked_meas r c p _)).symm
  obtain ⟨g,ξ,hg,hξ,h₀⟩ := lift_limit J hj
  exact ⟨ψ ∘ g,ξ,hψ.comp hg,hξ,h₁.comp h₀,h₂.comp h₀⟩

end KSZ.Model.Stationary


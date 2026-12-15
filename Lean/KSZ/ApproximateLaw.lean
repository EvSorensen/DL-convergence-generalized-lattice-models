import KSZ.Model
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Approximation by admissible realizations under weak convergence

Every tail of the approximating sequence puts full mass on the closure
of its admissible outputs. Portmanteau transfers each of these closed
conditions to the limit. A decreasing countable neighborhood basis then
selects realizations from progressively later tails.
-/
open Filter Topology MeasureTheory Set
noncomputable section
namespace KSZ

/-- The realizations may depend on the limit point. In particular no
Skorokhod representation or measurable selection is needed. -/
theorem ae_approximate_map {X Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
    [HasOuterApproxClosed X] [FirstCountableTopology X]
    {ν : ProbabilityMeasure Ω} {μ : ProbabilityMeasure X}
    {f : ℕ → Ω → X} (hf : ∀ n, Measurable (f n))
    (hw : Tendsto (fun n => ν.map (f n)) atTop (𝓝 μ))
    {P : Ω → Prop} (hg : ∀ᵐ ω ∂(ν : Measure Ω), P ω) :
    ∀ᵐ x ∂(μ : Measure X), ∃ (ψ : ℕ → ℕ) (ω : ℕ → Ω),
      Tendsto ψ atTop atTop ∧ (∀ n, P (ω n)) ∧
      Tendsto (fun n => f (ψ n) (ω n)) atTop (𝓝 x) := by
  let S : ℕ → Set X := fun N => {x | ∃ n ≥ N, ∃ ω, P ω ∧ f n ω = x}
  have hs : ∀ᵐ x ∂(μ : Measure X), ∀ N, x ∈ closure (S N) := by
    apply ae_all_iff.mpr
    intro N
    have ho : IsOpen (closure (S N))ᶜ := isClosed_closure.isOpen_compl
    apply ae_iff.mpr
    change (μ : Measure X) (closure (S N))ᶜ = 0
    refine nonpos_iff_eq_zero.mp ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto hw ho).trans ?_)
    refine (liminf_le_limsup).trans (limsup_le_of_le (h := ?_))
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (hf n) ho.measurableSet]
    apply le_of_eq
    refine measure_mono_null ?_ (ae_iff.mp hg)
    intro ω hω hgood
    exact hω (subset_closure (show f n ω ∈ S N from ⟨n, hn, ω, hgood, rfl⟩))
  filter_upwards [hs] with x hx
  obtain ⟨U, hU⟩ := (𝓝 x).exists_antitone_basis
  have hadm (N : ℕ) : ∃ n ≥ N, ∃ ω, P ω ∧ f n ω ∈ U N := by
    obtain ⟨_, hu, n, hn, ω, hw, rfl⟩ :=
      mem_closure_iff_nhds.mp (hx N) (U N) (hU.mem N)
    exact ⟨n, hn, ω, hw, hu⟩
  choose ψ hψ ω hgω hω using hadm
  exact ⟨ψ, ω, tendsto_atTop_mono hψ tendsto_id, hgω, hU.tendsto hω⟩

namespace Model

/-- For almost every limiting kernel, the approximating fields can be
chosen from the prescribed subsequence and from good environments. -/
theorem approximate_law {r : Rule} {c : Scales} {e : Environment} {μ : Law}
    {φ : ℕ → ℕ} (hp : StrictMono φ)
    (hw : Tendsto (laws r c e ∘ φ) atTop (𝓝 μ))
    {P : Noise → Prop} (hg : ∀ᵐ ω ∂(e.law : Measure Noise), P ω) :
    ∀ᵐ K ∂(μ : Measure Kernel), ∃ (ψ : ℕ → ℕ) (ω : ℕ → Noise),
      Tendsto ψ atTop atTop ∧ (∀ n, P (ω n)) ∧
      Tendsto (fun n => field r c (ψ n) (ω n)) atTop (𝓝 K) := by
  have ha := ae_approximate_map (ν := e.law) (μ := μ)
    (fun n => field_meas r c (φ n)) hw hg
  filter_upwards [ha] with K hK
  obtain ⟨ψ, ω, hψ, hω, hK⟩ := hK
  exact ⟨φ ∘ ψ, ω, hp.tendsto_atTop.comp hψ, hω, hK⟩

end Model
end KSZ


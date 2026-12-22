import KSZ.Work.REF04
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# A closed-set bound for events observed on moving grids

The event may depend on the noise as well as the rescaled kernel.
An exceptional set of probability tending to zero may be discarded.
Only a deterministic sequential implication is required on the rest.
-/

open Filter Topology TopologicalSpace MeasureTheory Set KSZ.Model KSZ.Model.Exponential
open scoped ENNReal
noncomputable section
namespace KSZ.Unconditional.Particles

abbrev env := (Environment.iidUniform.law : Measure Noise)
abbrev kernel := field rule (boundary.pcScales pc)
abbrev kernels := laws rule (boundary.pcScales pc) Environment.iidUniform

private def later (A B : ℕ → Set Noise) (m : ℕ) : Set Kernel :=
  closure {K | ∃ n ≥ m, ∃ ω ∈ A n, ω ∉ B n ∧ kernel n ω = K}

private theorem later_mono (A B : ℕ → Set Noise) : Antitone (later A B) := by
  intro i j hij
  apply closure_mono
  rintro K ⟨n, hn, h⟩
  exact ⟨n, hij.trans hn, h⟩

private theorem later_subset {A B : ℕ → Set Noise} {C : Set Kernel}
    (h : ∀ (φ : ℕ → ℕ) (ω : ℕ → Noise) (K : Kernel), Tendsto φ atTop atTop →
      Tendsto (fun r => kernel (φ r) (ω r)) atTop (𝓝 K) →
      (∀ r, ω r ∈ A (φ r)) → (∀ r, ω r ∉ B (φ r)) → K ∈ C) :
    (⋂ m, later A B m) ⊆ C := by
  let _ := TopologicalSpace.metrizableSpaceMetric Kernel
  intro K hK
  have approx (m : ℕ) : ∃ n ≥ m, ∃ ω ∈ A n, ω ∉ B n ∧
      edist K (kernel n ω) < (m : ℝ≥0∞)⁻¹ := by
    obtain ⟨G, ⟨n, hn, ω, ha, hb, rfl⟩, hd⟩ :=
      EMetric.mem_closure_iff.mp (mem_iInter.mp hK m) ((m : ℝ≥0∞)⁻¹) (by simp)
    exact ⟨n,hn,ω,ha,hb,hd⟩
  choose φ hφ ω ha hb hd using approx
  refine h φ ω K (tendsto_atTop_mono hφ tendsto_id) ?_ ha hb
  apply EMetric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [ENNReal.tendsto_inv_nat_nhds_zero.eventually (gt_mem_nhds hε)] with n hn
  rw [edist_comm]
  exact (hd n).trans hn

theorem moving_bound {φ : ℕ → ℕ} {μ : Law} {A B : ℕ → Set Noise} {C : Set Kernel}
    {p : ℝ≥0∞} (hφ : Tendsto φ atTop atTop)
    (hl : Tendsto (fun r => kernels (φ r)) atTop (𝓝 μ))
    (ha : Tendsto (fun n => env (A n)) atTop (𝓝 p))
    (hb : Tendsto (fun n => env (B n)) atTop (𝓝 0))
    (h : ∀ (ψ : ℕ → ℕ) (ω : ℕ → Noise) (K : Kernel), Tendsto ψ atTop atTop →
      Tendsto (fun r => kernel (ψ r) (ω r)) atTop (𝓝 K) →
      (∀ r, ω r ∈ A (ψ r)) → (∀ r, ω r ∉ B (ψ r)) → K ∈ C) :
    p ≤ μ.toMeasure C := by
  have hc (m : ℕ) : IsClosed (later A B m) := isClosed_closure
  have ht := tendsto_measure_iInter_atTop (μ := μ.toMeasure) (s := later A B)
    (fun m => (hc m).measurableSet.nullMeasurableSet) (later_mono A B) ⟨0,measure_ne_top _ _⟩
  refine le_trans (ge_of_tendsto ht ?_) (measure_mono (later_subset h))
  refine Eventually.of_forall fun m => ?_
  by_contra! he
  obtain ⟨b,hm,hp⟩ := exists_between he
  have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hl (hc m)
  have hs : Tendsto (fun n => b + env (B n)) atTop (𝓝 b) := by
    simpa only [add_zero] using hb.const_add b
  obtain ⟨r,hr,h₁,h₂⟩ := ((hφ.eventually (eventually_ge_atTop m)).and
    ((eventually_lt_of_limsup_lt (hlim.trans_lt hm)).and
      (hφ.eventually (hs.eventually_lt ha hp)))).exists
  change (kernels (φ r)).toMeasure (later A B m) < b at h₁
  rw [kernels, laws, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (field_meas _ _ _) (hc m).measurableSet] at h₁
  apply h₂.not_ge
  have sub : A (φ r) ⊆ kernel (φ r) ⁻¹' later A B m ∪ B (φ r) := by
    intro ω hω
    by_cases hbad : ω ∈ B (φ r)
    · exact Or.inr hbad
    · exact Or.inl (subset_closure ⟨φ r,hr,ω,hω,hbad,rfl⟩)
  exact (measure_mono sub).trans ((measure_union_le _ _).trans (add_le_add_left h₁.le _))

end KSZ.Unconditional.Particles

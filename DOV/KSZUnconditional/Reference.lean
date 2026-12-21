import KSZUnconditional.Distribution
import KSZUnconditional.Enumerate
import KSZUnconditional.Reduction

/-!
# Identification of the symmetric exponential reference

Tightness, composition and independence are supplied by the lattice
estimates. The remaining marginal condition follows from the packed
particle distribution on a single interval. This argument does not
invoke the comparison with the reference that is used for general
polymer-convex updates.
-/

open Filter Topology MeasureTheory KSZ.Model KSZ.Model.Exponential KSZ.Work
open KPZDirectedLandscape (FiniteWedge IsDLLaw mqrCdf)
noncomputable section
namespace KSZ.Unconditional
open Particles

/-- The precise specialization of the packed-height limit needed below. -/
def PackedLimit : Prop :=
  ∀ (H : FiniteWedge) (r : KPZDirectedLandscape.TASEP.Positive) (m : ℕ+)
    (ξ : Fin (m : ℕ) → ℝ) (hξ : StrictMono ξ) (b : Fin (m : ℕ) → ℝ),
    Tendsto (fun n => KPZDirectedLandscape.TASEP.packedCdf (pack H) (spacing n)
      r (recenter H ξ) b) atTop (𝓝 (mqrCdf H r ξ hξ b))

variable {S : IN02.SheetLaw} (dov : IN02.Source S)
    (criterion : ∀ μ : Law, IsDLLaw (fieldLaw μ) ↔ μ = REF01.DL dov)
    (particle_limit : PackedLimit)

include criterion particle_limit in
theorem exponential_subsequence {φ : ℕ → ℕ} {μ : Law} (hφ : StrictMono φ)
    (hl : Tendsto (kernels ∘ φ) atTop (𝓝 μ)) :
    μ = REF01.DL dov := by
  have hi := slabIndependent rule (boundary.pcScales pc) Environment.iidUniform hφ hl
  have sharp := LAT90.vertexSharp LAT16.rains_ejs pc Environment.iidUniform
  have hc := composition pc sharp hφ hl
  have ht := translationInvariant rule (boundary.pcScales pc) Environment.iidUniform hφ hl
  refine (criterion μ).mp ⟨field_independent hi,field_composition hc,?_⟩
  intro s t hst H m ξ hξ b
  have href := ((criterion (REF01.DL dov)).mpr rfl).2.2 s t hst H m ξ hξ
  have htr := (REF01.reference dov).1
  let r : KPZDirectedLandscape.TASEP.Positive := ⟨t-s,sub_pos.mpr hst⟩
  have hp (a : Fin (m : ℕ) → ℝ) :
      Tendsto (fun n => KPZDirectedLandscape.TASEP.packedCdf (pack H) (spacing n)
        r (recenter H ξ) a) atTop
        (𝓝 ((REF01.DL dov).toMeasure.real (observed (pack H) r (recenter H ξ) a))) := by
    have hlaw := (in_frame H hst ξ a htr).symm.trans (href a)
    rw [show (REF01.DL dov).toMeasure.real (observed (pack H) r (recenter H ξ) a) =
      mqrCdf H r ξ hξ a from hlaw]
    exact particle_limit H r m ξ hξ a
  rw [in_frame H hst ξ b ht, ← href b, in_frame H hst ξ b htr]
  exact congrArg ENNReal.toReal
    (distribution (pack H) r (recenter H ξ) b (strict_recenter H hξ).injective
      hφ.tendsto_atTop hl hp)

include criterion particle_limit in
theorem exponential_convergence : ExponentialLimit (REF01.DL dov) := by
  have mid := LAT91.midpoints LAT16.rains_ejs pc Environment.iidUniform
  have htight := (KernelControls.of_midpoints mid).tight
  have hc := isCompact_closure_of_isTightMeasureSet (S := Set.range kernels) htight
  refine hc.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun n => subset_closure (Set.mem_range_self n)) ?_
  intro μ _ hμ
  obtain ⟨φ,hφ,hl⟩ := hμ.tendsto_subseq
  exact exponential_subsequence dov criterion particle_limit hφ hl

end KSZ.Unconditional

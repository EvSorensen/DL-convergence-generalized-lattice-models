import KSZ.Conclusion
import KSZ.SymmetricLimit
import KSZ.ReferenceTail
import KSZ.ReferenceCuts

/-!
# Convergence relative to the reference landscape results

All the fields of LandscapeInputs concern an independently specified
reference law. Its composition property and box estimate are stated
before the reductions to section laws and summable tails. The adjoint
is derived from a symmetric lattice limit. This last hypothesis still
requires matching the rotated exponential limit of Dauvergne–Virág.
-/
open MeasureTheory Filter Topology
noncomputable section
namespace KSZ

/-- Statements about the reference law only. The specialization of
Dauvergne–Zhang to continuous kernels appears as characterization. -/
structure LandscapeInputs (DL : Law) : Prop where
  translation : TranslationInvariant DL
  slabs : SlabIndependent DL
  composition : ReferenceComposition DL
  boxes : ReferenceBoxes DL
  rotated : SymmetricModelLimit DL
  characterization : Characterization DL

theorem LandscapeInputs.adjoint {DL : Law} (h : LandscapeInputs DL) : ReferenceAdjoint DL :=
  h.rotated.adjoint (h.boxes.sharp.squareTail (φ := id) strictMono_id tendsto_const_nhds)

theorem LandscapeInputs.reference {DL : Law} (h : LandscapeInputs DL) : ReferenceInputs DL :=
  ⟨h.composition.semigroup h.translation h.slabs, h.adjoint.balance⟩

/-- The remaining estimates on the candidate and on the two short steps
are visible arguments. The candidate has no reversal hypothesis. -/
theorem LandscapeInputs.identification {μ DL : Law} (h : LandscapeInputs DL)
    (hu : UpperLaw μ) (ho : OriginMoment μ) (ht : TranslationInvariant μ)
    (indep : SlabIndependent μ)
    (cut : ∀ᵐ K ∂(μ : Measure Kernel), SuperadditiveAtCuts K)
    (upper : ∀ᵐ K ∂(μ : Measure Kernel), UpperAtCuts K)
    (fwd : ∀ W : ProfileLaw, TwoSided W → ForwardEquilibrium W μ)
    (tests : BarrierInputs μ DL) : μ = DL :=
  oneSidedIdentification h.characterization hu h.boxes.dyadic.upperLaw ho h.boxes.origin
    ht h.translation indep cut upper fwd h.reference tests

namespace Model

/-- An alternative statement of conditional KSZ convergence with an
explicit separation between reference properties and model estimates. -/
theorem kszConvergence_of_landscape {DL : Law} (ext : LandscapeInputs DL)
    (b : Boundary) (r : Rule) (e : Environment) (h : b.PC r)
    (midpoints : Midpoints (laws r (b.pcScales h) e))
    (sharp : VertexSharp r (b.pcScales h) e)
    (estimates : ∀ μ : Law, (∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (laws r (b.pcScales h) e ∘ φ) atTop (𝓝 μ)) →
        BarrierInputs μ DL) :
    Tendsto (laws r (b.pcScales h) e) atTop (𝓝 DL) :=
  kszConvergence b r e h DL ext.characterization ext.boxes.dyadic ext.boxes.origin
    ext.translation ext.reference midpoints sharp estimates

end Model
end KSZ

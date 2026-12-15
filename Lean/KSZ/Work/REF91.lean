import KSZ.Work.REF11
import KSZ.Work.REF01
import KSZ.Work.REF02
import KSZ.Characterization
import KSZ.ExternalLandscape
import KSZ.Conclusion

/-!
# Exporting the DZ characterization for continuous KSZ kernels (REF-91)

Assembles the Dauvergne–Zhang characterization `Characterization (REF01.DL dov)`
from `KSZ.Work.REF11` and the DOV reference specializations (`REF01.reference`
and `REF02.uniform`), together with the direct `identifyLaw` consequence using
`response_shift` and `order_of_superadditive`, and the `LandscapeInputs`
assembly helper for downstream consumer `END-01`.
-/

open MeasureTheory
noncomputable section

namespace KSZ.Work.REF91

open KSZ KSZ.Work

/-- The Dauvergne–Zhang characterization specialized to the DOV reference law
`REF01.DL dov`. Requires no extra growth, reversibility, coupling, or
within-slab independence premise on the candidate law `μ`. -/
theorem characterization {A : IN02.SheetLaw} (dov : IN02.Source A)
    (dz : IN04.Source (REF01.DL dov)) :
    Characterization (REF01.DL dov) :=
  REF11.characterization_reference dov dz

/-- Identification of an arbitrary candidate kernel law `μ` with `REF01.DL dov`
from slab independence, a.s. superadditivity at rational cuts, and `SameWedges`,
applying `identifyLaw` (hence `order_of_superadditive` and `response_shift`). -/
theorem identifyLaw_of_sources {A : IN02.SheetLaw} (dov : IN02.Source A)
    (dz : IN04.Source (REF01.DL dov))
    {μ : Law} (hi : SlabIndependent μ)
    (hc : ∀ᵐ K ∂(μ : Measure Kernel), SuperadditiveAtCuts K)
    (hw : SameWedges μ (REF01.DL dov)) :
    μ = REF01.DL dov :=
  identifyLaw (characterization dov dz) hi hc hw

/-- Direct application of `characterization` under `SlabIndependent`,
`PreservesOrder`, rational vertical shifts, and `SameWedges`. -/
theorem identifyLaw_of_order_shift {A : IN02.SheetLaw} (dov : IN02.Source A)
    (dz : IN04.Source (REF01.DL dov))
    {μ : Law} (hi : SlabIndependent μ)
    (hord : ∀ᵐ K ∂(μ : Measure Kernel), PreservesOrder K)
    (hshift : ∀ (K : Kernel) (q : Times) (f : Seed) (c y : ℚ),
      response K q (f.raise c) y = response K q f y + (c : ℝ))
    (hw : SameWedges μ (REF01.DL dov)) :
    μ = REF01.DL dov :=
  characterization dov dz μ hi hord hshift hw

/-- Assemble `LandscapeInputs (REF01.DL dov)` once the rotated symmetric model
limit is supplied, populating the `characterization` field via `REF91.characterization`. -/
theorem landscapeInputs_of_rotated {A : IN02.SheetLaw} (dov : IN02.Source A)
    (dz : IN04.Source (REF01.DL dov))
    (rotated : SymmetricModelLimit (REF01.DL dov)) :
    LandscapeInputs (REF01.DL dov) where
  translation := (REF01.reference dov).1
  slabs := (REF01.reference dov).2.2.2.1
  composition := (REF01.reference dov).2.2.2.2.1
  boxes := REF02.boxes dov
  rotated := rotated
  characterization := characterization dov dz

end KSZ.Work.REF91

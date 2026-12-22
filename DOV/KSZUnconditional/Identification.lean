import KSZUnconditional.Coordinates
import KSZUnconditional.Reduction
import KPZIdentification.Frozen.Roots.IsDLLawIffEqDovFieldLaw

/-! # The finite-wedge identification of the DOV law -/

open KSZ.Work KSZ.Model
open KPZDirectedLandscape (IsDLLaw)
noncomputable section
namespace KSZ.Unconditional

theorem criterion (μ : Law) : IsDLLaw (fieldLaw μ) ↔ μ = DOV.landscape := by
  rw [KPZIdentification.isDLLaw_iff_eq_dovFieldLaw DOV.fieldLaw DOV.field_spec,
    ← landscape_field, field_injective.eq_iff]

theorem of_exponential_limit (hL : ExponentialLimit DOV.landscape)
    {b : Boundary} {r : Rule} (pc : b.PC r) (e : Environment) :
    (0 < Paper.curvature b 0 ∧ Paper.Matches b 0 (b.pcScales pc) ∧
      END04.Joint b r (b.pcScales pc) e DOV.landscape) ∧
    ∀ (s : ℝ) (hs : b.TiltDomain s),
      let c := (b.tilt hs).pcScales (pc.tilt hs)
      0 < Paper.curvature b s ∧ Paper.Matches b s c ∧
        END04.Joint (b.tilt hs) r c e DOV.landscape :=
  reduction DOV.source hL criterion pc e

end KSZ.Unconditional

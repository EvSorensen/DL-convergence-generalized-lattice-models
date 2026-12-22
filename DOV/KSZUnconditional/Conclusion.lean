import KSZUnconditional.Reference
import KSZUnconditional.Identification
import KPZDirectedLandscape.KPZFixedPoint.Representation.FiniteWedgeCdf

/-!
# Theorem 1.1 with the landscape and reference limit constructed in Lean

Apply the packed-height convergence theorem to the mesh (n+1)^(-2/3).
All source and observation indices are kept in the rightmost frame
until the common translation in Particles.in_frame.
-/

open KSZ.Model KSZ.Work
noncomputable section
namespace KSZ.Unconditional

theorem particle_limit : PackedLimit := by
  intro H r m ξ hξ b
  exact (KPZDirectedLandscape.KPZFixedPoint.tendsto_packedCdf_mqrCdf H r ξ hξ b).comp
    Particles.spacing_limit

theorem exponential_limit : ExponentialLimit DOV.landscape :=
  exponential_convergence DOV.source criterion particle_limit

theorem theorem_1_1
    {b : Boundary} {r : Rule} (pc : b.PC r) (e : Environment) :
    (0 < Paper.curvature b 0 ∧ Paper.Matches b 0 (b.pcScales pc) ∧
      END04.Joint b r (b.pcScales pc) e DOV.landscape) ∧
    ∀ (s : ℝ) (hs : b.TiltDomain s),
      let c := (b.tilt hs).pcScales (pc.tilt hs)
      0 < Paper.curvature b s ∧ Paper.Matches b s c ∧
        END04.Joint (b.tilt hs) r c e DOV.landscape :=
  of_exponential_limit exponential_limit pc e

end KSZ.Unconditional

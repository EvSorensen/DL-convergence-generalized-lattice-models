import KSZDOV.Source
import KSZ.Work.END04

/-!
# Directed landscape convergence with two external paper inputs

Both external statements use the same transported DOV law. The model
hypotheses and the entire conclusion are those of END04.theorem_1_1.
-/

namespace KSZ.Work.DOV
open KSZ.Model

/-- Theorem 1.1 at the base law and each fixed interior tilt, with
joint convergence for all admissible finite families of sources. -/
theorem theorem_1_1
    (dv : IN03.Source landscape) (dz : IN04.Source landscape)
    {b : Boundary} {r : Rule} (pc : b.PC r) (e : Environment) :
    (0 < Paper.curvature b 0 ∧ Paper.Matches b 0 (b.pcScales pc) ∧
      END04.Joint b r (b.pcScales pc) e landscape) ∧
    ∀ (s : ℝ) (hs : b.TiltDomain s),
      let c := (b.tilt hs).pcScales (pc.tilt hs)
      0 < Paper.curvature b s ∧ Paper.Matches b s c ∧
        END04.Joint (b.tilt hs) r c e landscape :=
  END04.theorem_1_1 source dv dz pc e

end KSZ.Work.DOV

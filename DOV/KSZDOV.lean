import KSZDOV.Theorem

namespace KSZ.Work.DOV
open KSZ.Model

-- Unlike a printed axiom list, these checks also reject an extra DOV
-- parameter, a different law or a loss of the joint or tilt conclusions.
example : PathLaws.DL.Draft.IsAirySheet sheet := @sheet_spec
example : PathLaws.DL.Draft.IsDirectedLandscapeLaw fieldLaw := @field_spec
example : IN02.Source sheet := @source
example : landscape = REF01.DL source := rfl
example : landscape = REF01.law (native fieldLaw) := @landscape_eq

example :
    IN03.Source landscape → IN04.Source landscape →
    ∀ {b : Boundary} {r : Rule} (pc : b.PC r) (e : Environment),
      (0 < Paper.curvature b 0 ∧ Paper.Matches b 0 (b.pcScales pc) ∧
        END04.Joint b r (b.pcScales pc) e landscape) ∧
      ∀ (s : ℝ) (hs : b.TiltDomain s),
        let c := (b.tilt hs).pcScales (pc.tilt hs)
        0 < Paper.curvature b s ∧ Paper.Matches b s c ∧
          END04.Joint (b.tilt hs) r c e landscape :=
  @theorem_1_1

end KSZ.Work.DOV

/-! Read the public theorem type as well as its transitive axiom report. -/
#check KSZ.Work.DOV.sheet_spec
#check KSZ.Work.DOV.field_spec
#check KSZ.Work.DOV.landscape_eq
#check KSZ.Work.DOV.theorem_1_1
#print axioms KSZ.Work.DOV.sheet_spec
#print axioms KSZ.Work.DOV.field_spec
#print axioms KSZ.Work.DOV.source
#print axioms KSZ.Work.DOV.landscape_eq
#print axioms KSZ.Work.DOV.theorem_1_1

import KSZUnconditional.Conclusion

namespace KSZ.Work.DOV
open KSZ.Model

example : PathLaws.DL.Draft.IsAirySheet sheet := @sheet_spec
example : PathLaws.DL.Draft.IsDirectedLandscapeLaw fieldLaw := @field_spec
example : IN02.Source sheet := @source
example : landscape = REF01.DL source := rfl
example : landscape = REF01.law (native fieldLaw) := @landscape_eq

-- Exact type check at the already constructed DOV law. This is the
-- type in KSZDOV.lean after discharging both external inputs.
example :
    ∀ {b : Boundary} {r : Rule} (pc : b.PC r) (e : Environment),
      (0 < Paper.curvature b 0 ∧ Paper.Matches b 0 (b.pcScales pc) ∧
        END04.Joint b r (b.pcScales pc) e landscape) ∧
      ∀ (s : ℝ) (hs : b.TiltDomain s),
        let c := (b.tilt hs).pcScales (pc.tilt hs)
        0 < Paper.curvature b s ∧ Paper.Matches b s c ∧
          END04.Joint (b.tilt hs) r c e landscape :=
  @KSZ.Unconditional.theorem_1_1

end KSZ.Work.DOV

#check KSZ.Unconditional.theorem_1_1
#print axioms KSZ.Unconditional.criterion
#print axioms KSZ.Unconditional.particle_limit
#print axioms KSZ.Unconditional.exponential_limit
#print axioms KSZ.Unconditional.theorem_1_1

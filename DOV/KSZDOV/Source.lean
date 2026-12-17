import KSZDOV.Bound
import KSZDOV.Symmetry
import PathLaws.Frozen.DL.Headline.IsDirectedLandscapeLaw
import KSZ.Work.REF01

/-!
# Constructing the DOV input in the KSZ coordinates

Choose one unit sheet and one full field jointly from the upstream construction.
Fixed-sheet uniqueness identifies every candidate with the transported field.
The two remaining external results are used only in `KSZDOV.Theorem`.
-/

open MeasureTheory
open KSZ.Work.IN02
open PathLaws.DL

noncomputable section
namespace KSZ.Work.DOV

/-- The unit law is a witness of the upstream Airy sheet definition. -/
def sheet : SheetLaw := witness.choose

/-- Keep the actual field carrying the global random bound. -/
def fieldLaw : ProbabilityMeasure UpField := witness.choose_spec.choose

private theorem spec :
    Draft.IsAirySheet sheet ∧ IsContinuumLandscapeLaw sheet fieldLaw ∧
      SheetShifts sheet ∧ SheetReflections sheet ∧ ParabolicBound fieldLaw :=
  witness.choose_spec.choose_spec

theorem sheet_spec : Draft.IsAirySheet sheet := spec.1

theorem field_spec : Draft.IsDirectedLandscapeLaw fieldLaw :=
  ⟨sheet, sheet_spec, spec.2.1⟩

theorem native_spec : IsLandscape sheet (native fieldLaw) :=
  native_iff.mpr spec.2.1

private theorem all_symmetries : Symmetries (native fieldLaw) := by
  obtain ⟨_, h, shift, reflect, _⟩ := spec
  refine symmetries native_spec (fun _ hQ => (native_unique h).unique hQ native_spec) ?_ ?_
  · intro a ha
    have hf := reflect (a ^ 3) (pow_pos ha 3)
    rw [scale_eq a ha] at hf
    exact hf
  · intro a ha x y
    have hs := shift (a ^ 3) (pow_pos ha 3) x y
    rw [scale_eq a ha] at hs
    exact hs

/-- DOV existence, uniqueness, the five symmetries and the joint bound. -/
theorem source : IN02.Source sheet := by
  have hu := native_unique spec.2.1
  refine ⟨hu, ?_, ?_⟩
  · intro Q hQ
    rw [hu.unique hQ native_spec]
    exact all_symmetries
  · intro Q hQ
    rw [hu.unique hQ native_spec]
    exact native_bound spec.2.2.2.2

/-- The single time-first reference law for the DV and DZ statements. -/
def landscape : Law := REF01.DL source

theorem landscape_eq : landscape = REF01.law (native fieldLaw) :=
  (REF01.law_eq source native_spec).symm

end KSZ.Work.DOV

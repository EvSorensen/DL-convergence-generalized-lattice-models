import KSZUnconditional.Field
import KSZDOV.Source
import KPZIdentification.Frozen.Defs.DovFieldLaw

/-!
# Agreement of the two directed landscape references

Both pushforwards start from precisely the same DOV random field.
-/

open MeasureTheory KSZ.Work
noncomputable section
namespace KSZ.Unconditional

theorem landscape_field :
    fieldLaw DOV.landscape = KPZIdentification.dovFieldLaw DOV.fieldLaw := by
  rw [DOV.landscape_eq]
  apply ProbabilityMeasure.toMeasure_injective
  rw [← (preserves (REF01.law (DOV.native DOV.fieldLaw))).map_eq,
    ← (REF01.preserves (DOV.native DOV.fieldLaw)).map_eq, ← (DOV.preserves DOV.fieldLaw).map_eq,
    Measure.map_map REF01.toKernel.continuous.measurable DOV.toNative.continuous.measurable,
    Measure.map_map toField.continuous.measurable
      (REF01.toKernel.continuous.measurable.comp DOV.toNative.continuous.measurable)]
  rfl

end KSZ.Unconditional

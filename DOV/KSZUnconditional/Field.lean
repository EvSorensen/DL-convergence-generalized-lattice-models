import KSZUnconditional.Independence
import KSZ.Work.REF01
import KPZDirectedLandscape.Frozen.Defs.IsDLLaw

/-!
# The finite-wedge criterion in field coordinates

The coordinate homeomorphism is applied once to the whole kernel. This
retains the couplings across different time intervals. Only the marginal
finite-wedge clause is transferred from the reference field.
-/

open MeasureTheory ProbabilityTheory Set
open KPZDirectedLandscape (R4up FieldLaw IsDLLaw FiniteWedge evolveWedge)
noncomputable section
namespace KSZ.Unconditional

local instance : LocallyCompactSpace R4up :=
  IsOpen.locallyCompactSpace (isOpen_lt continuous_snd.fst continuous_snd.snd.snd)

def reindex : Domain ≃ₜ R4up where
  toFun p := ⟨(p.1.1.2,p.1.1.1,p.1.2.2,p.1.2.1),p.2⟩
  invFun p := ⟨((p.1.2.1,p.1.1),(p.1.2.2.2,p.1.2.2.1)),p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def toField : Kernel ≃ₜ KPZDirectedLandscape.Field :=
  reindex.arrowCongr (Homeomorph.refl ℝ)

def fieldLaw (μ : Law) : FieldLaw := μ.map toField

theorem preserves (μ : Law) :
    MeasurePreserving toField μ.toMeasure (fieldLaw μ).toMeasure :=
  ⟨toField.continuous.measurable,rfl⟩

theorem preserves_inv (μ : Law) :
    MeasurePreserving toField.symm (fieldLaw μ).toMeasure μ.toMeasure := by
  refine ⟨toField.symm.continuous.measurable,?_⟩
  rw [← (preserves μ).map_eq,
    Measure.map_map toField.symm.continuous.measurable (preserves μ).measurable]
  simp

theorem field_injective : Function.Injective fieldLaw := by
  intro μ ν eq
  apply ProbabilityMeasure.toMeasure_injective
  rw [← (preserves_inv μ).map_eq, ← (preserves_inv ν).map_eq, eq]

variable {μ ν : Law}

theorem field_composition (h : Work.REF01.RealComposition μ) :
    KPZDirectedLandscape.metric_composition (fieldLaw μ) := by
  filter_upwards [(preserves_inv μ).quasiMeasurePreserving.ae h] with K hK s u t x y hs ht
  exact (hK s u t hs ht x y).isLUB

private theorem transfer {n : ℕ} (F : Fin n → KPZDirectedLandscape.Field → Slice)
    (hm : ∀ i, Measurable (F i))
    (hi : iIndepFun (β := fun _ => Slice) (fun i => F i ∘ toField) μ.toMeasure) :
    iIndepFun (β := fun _ => Slice) F (fieldLaw μ).toMeasure := by
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hm i).aemeasurable)).mpr
  rw [← (preserves μ).map_eq, Measure.map_map (Measurable.of_eval hm) (preserves μ).measurable]
  refine (hi.map_fun_eq_pi_map (fun i => ((hm i).comp (preserves μ).measurable).aemeasurable)).trans ?_
  congrm Measure.pi fun i => ?_
  exact (Measure.map_map (hm i) (preserves μ).measurable).symm

theorem field_independent (h : SlabIndependent μ) :
    KPZDirectedLandscape.increment_independent (fieldLaw μ) := by
  intro k s t hst hd
  refine transfer _ (fun _ => ContinuousMap.measurable_iff_eval.mpr fun _ =>
    ContinuousMap.measurable_eval _) ?_
  exact real_independence h s t hst hd

theorem wedge_cdf {s t : ℝ} (hst : s < t) (h : FiniteWedge) {m : ℕ}
    (ξ b : Fin m → ℝ) [Nonempty ↥h.sites] (ρ : Law) :
    (fieldLaw ρ).toMeasure.real {K | ∀ i, evolveWedge K h s t hst (ξ i) ≤ b i} =
    (ρ.toMeasure.map (wedge hst Subtype.val h.height ξ)).real (Iic b) := by
  let F (K : KPZDirectedLandscape.Field) := fun i => evolveWedge K h s t hst (ξ i)
  have eq : F = wedge hst Subtype.val h.height ξ ∘ toField.symm := by rfl
  have hm : Measurable F := eq.symm ▸
    (wedge_cont hst Subtype.val h.height ξ).measurable.comp toField.symm.continuous.measurable
  change (fieldLaw ρ).toMeasure.real (F ⁻¹' Iic b) = _
  unfold Measure.real
  rw [← Measure.map_apply hm measurableSet_Iic, ← (preserves ρ).map_eq,
    Measure.map_map hm (preserves ρ).measurable]
  rfl

/-- Transfer the finite-wedge clause without any joint-in-the-initial-data
hypothesis. The other two clauses are proved on the candidate law itself. -/
theorem transfer_criterion (hi : SlabIndependent μ) (hc : Work.REF01.RealComposition μ)
    (hw : SameWedges μ ν) (href : IsDLLaw (fieldLaw ν)) :
    IsDLLaw (fieldLaw μ) := by
  refine ⟨field_independent hi,field_composition hc,?_⟩
  intro s t hst h m ξ hξ b
  let _ : Nonempty ↥h.sites := h.nonempty.to_subtype
  rw [← href.2.2 s t hst h m ξ hξ b, wedge_cdf hst h ξ b μ, wedge_cdf hst h ξ b ν,
    real_wedge hw hst Subtype.val h.height ξ Subtype.val_injective]

end KSZ.Unconditional

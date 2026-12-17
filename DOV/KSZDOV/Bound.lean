import KSZDOV.Transport
import KSZDOV.Witness

/-!
# Global parabolic estimate in the coordinates of IN02

The pushforward keeps the field and its random envelope constant together.
The bound used by IN02 must hold on a single full-measure set for every
point in the strict-time domain.
-/

open MeasureTheory Set
open PathLaws.DL
open KSZ.Work.IN02

noncomputable section
namespace KSZ.Work.DOV

private theorem envelope_measurable :
    MeasurableSet {z : Landscape × ℝ | ∀ p, excess z.1 p ≤ z.2 * weight p} := by
  apply IsClosed.measurableSet
  rw [Set.ofPred_forall]
  refine isClosed_iInter fun p => isClosed_le ?_ ?_
  · exact (((continuous_eval_const p).comp continuous_fst).add continuous_const).abs
  · exact continuous_snd.mul continuous_const

/-- Transport the simultaneous DOV parabolic envelope and its tail. -/
theorem native_bound {P : ProbabilityMeasure UpField} (h : ParabolicBound P) :
    RandomBound (native P) := by
  obtain ⟨c, δ, hc, hδ, A, hA, _, htail, hbound⟩ := h
  let F : UpField → Landscape × ℝ := fun g => (toNative g, A g)
  have hF : Measurable F := toNative.measurable.prodMk hA
  refine ⟨P.map F, c, δ, hc, hδ, ?_, ?_, ?_⟩
  · rw [ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_fst hF]
    rfl
  · rw [ProbabilityMeasure.toMeasure_map, ae_map_iff hF.aemeasurable envelope_measurable]
    filter_upwards [hbound] with g hg
    intro p
    let q := continuumMetricPoint p.val.1.1 p.val.2.1 p.val.1.2 p.val.2.2 p.property
    have hN : 2 + Real.sqrt (∑ j, (q.1 j)^2) = radius p + 2 := by
      rw [add_comm, Fin.sum_univ_four]
      unfold radius
      congr 2
      change p.val.1.1^2 + p.val.2.1^2 + p.val.1.2^2 + p.val.2.2^2 = _
      ring
    specialize hg q
    dsimp only at hg
    rw [hN] at hg
    change excess (toNative g) p ≤ A g * weight p
    unfold excess weight
    rw [toNative_apply]
    simp only [← mul_assoc]
    exact hg
  · intro m hm
    rw [ProbabilityMeasure.toMeasure_map,
      Measure.map_apply hF (measurableSet_lt measurable_const measurable_snd)]
    have ht := ENNReal.ofReal_le_ofReal (htail m hm)
    rw [ofReal_measureReal] at ht
    exact ht

end KSZ.Work.DOV
end

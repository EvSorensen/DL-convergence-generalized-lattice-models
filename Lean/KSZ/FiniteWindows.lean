import KSZ.ProfileGrowth

/-!
# Finite-mass windows in the measure with an unrestricted pin

The input and output constraints at zero force the pin into a finite
interval. Only a first moment at the single kernel entry is needed.
-/
open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace KSZ

def OriginMoment (μ : Law) : Prop :=
  ∀ q : Times, Integrable (fun K => q.sectionAt K 0 0) (μ : Measure Kernel)

namespace Probe

variable {W : ProfileLaw} {μ : Law}

local instance sf (W : ProfileLaw) : SFinite (pinnedLaw W) := by
  unfold pinnedLaw
  infer_instance

private theorem window_bound (hw : TwoSided W) (q : Times)
    (s : Finset Index) (hi : Sum.inl 0 ∈ s) (hj : Sum.inr 0 ∈ s)
    (a : Index → ℝ) {K : Kernel} (hk : ParabolicUpper (q.sectionAt K)) :
    pinnedLaw W {b | record (jointOutput q (b,K)) ∈ cyl s a} ≤
      ENNReal.ofReal (-a (Sum.inr 0) - q.sectionAt K 0 0 - a (Sum.inl 0)) := by
  let I := Icc (a (Sum.inl 0)) (-a (Sum.inr 0) - q.sectionAt K 0 0)
  have hz : ∀ᵐ b ∂pinnedLaw W, b.2 0 = 0 :=
    Measure.quasiMeasurePreserving_snd.ae (pinned_zero hw)
  have hsub : {b | record (jointOutput q (b,K)) ∈ cyl s a} ≤ᵐ[pinnedLaw W]
      I ×ˢ (univ : Set Profile) := by
    filter_upwards [hz,mild_input hw] with b hb hr
    intro h
    have h₁ : a (Sum.inl 0) ≤ input b (↑(0:ℚ) : ℝ) := h _ hi
    have h₂ : a (Sum.inr 0) ≤ -profileOut (q.sectionAt K) (input b) (↑(0:ℚ) : ℝ) := h _ hj
    rw [Rat.cast_zero] at h₁ h₂
    have hu : input b 0 + q.sectionAt K 0 0 ≤ profileOut (q.sectionAt K) (input b) 0 :=
      le_ciSup ((coercive hk hr).boundedAbove 0) 0
    have he : input b 0 = b.1 := by simp [input,hb]
    exact ⟨⟨by linarith,by linarith⟩,mem_univ _⟩
  refine (measure_mono_ae hsub).trans ?_
  unfold pinnedLaw I
  rw [Measure.prod_prod,measure_univ,mul_one,Real.volume_Icc]


/-- The path and finiteness conditions needed by the determination theorem. -/
theorem admissible (hw : TwoSided W) (hu : UpperLaw μ) (ho : OriginMoment μ) :
    Admissible W μ := by
  refine ⟨paths hw hu,?_⟩
  intro q s hi hj a
  have hm := record_measurable.comp (jointOutput_measurable q)
  have ha := cyl_meas s a
  unfold free
  rw [Measure.map_apply hm ha,Measure.prod_apply_symm (hm ha)]
  have fi : Integrable (fun K => -a (Sum.inr 0) - q.sectionAt K 0 0 - a (Sum.inl 0))
      (μ : Measure Kernel) :=
    ((integrable_const _).sub (ho q)).sub (integrable_const _)
  refine ne_top_of_le_ne_top fi.lintegral_lt_top.ne (lintegral_mono_ae ?_)
  filter_upwards [hu q] with K hk
  exact window_bound hw q s hi hj a hk

end Probe
end KSZ

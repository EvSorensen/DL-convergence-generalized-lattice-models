import KSZ.ProbeOrder
import Mathlib.Probability.ConditionalProbability

/-!
# Concentrating the random barrier tests

For a profile whose difference from the negative absolute value is
bounded, shift down by ε and condition the drifted Brownian law on
a weighted neighborhood. The resulting law has bounded density and
the prescribed pin. No bound uniform in ε is required.
-/
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal
noncomputable section
namespace KSZ.Probe
variable {W : ProfileLaw}

theorem concentrate (h : SmallBall W) (f : Profile)
    (hb : bounded (fun x => f x + |x|)) (ε r : ℝ) (hr : 0 < r) :
    ∃ P : ProfileLaw, DominatedBarrier W P ∧
      ∀ᵐ g ∂(P : Measure Profile), ∀ x, |g x - (f x - ε)| ≤ r*(1+|x|) := by
  let c := f 0 - ε
  let g (x : ℝ) := f x + |x| - f 0
  have hg : Continuous g := (f.continuous.add continuous_abs).sub continuous_const
  obtain ⟨m,M,hf⟩ := hb
  have bg : bounded g := ⟨m-f 0,M-f 0,fun x =>
    ⟨sub_le_sub_right (hf x).1 _,sub_le_sub_right (hf x).2 _⟩⟩
  have hpos := h g hg bg (by simp [g]) r hr
  have hm : Measurable (drift c) := ContinuousMap.measurable_iff_eval.mpr fun x =>
    ((ContinuousMap.measurable_eval x).sub measurable_const).add measurable_const
  let μ := (W : Measure Profile).map (drift c)
  let S := weightedBall (fun x => f x - ε) r
  have hs : MeasurableSet S := by
    apply IsClosed.measurableSet
    simp only [S,weightedBall,ofPred_forall]
    exact isClosed_iInter fun x => isClosed_le
      ((continuous_eval_const x).sub continuous_const).abs continuous_const
  have hn : μ S ≠ 0 := by
    unfold μ
    rw [Measure.map_apply hm hs]
    intro hz
    apply hpos
    refine measure_mono_null ?_ hz
    intro b hb x
    change |b x - |x| + c - (f x - ε)| ≤ r*(1+|x|)
    have he : b x - |x| + c - (f x - ε) = b x - g x := by unfold c g; ring
    rw [he]
    exact hb x
  have hp : IsProbabilityMeasure (ProbabilityTheory.cond μ S) := by
    constructor
    rw [cond_apply hs,inter_univ,ENNReal.inv_mul_cancel hn (measure_ne_top _ _)]
  refine ⟨⟨_,hp⟩,⟨c,((μ S)⁻¹).toNNReal,?_⟩,?_⟩
  · intro A hA
    change (ProbabilityTheory.cond μ S) A ≤ _
    rw [cond_apply hs,ENNReal.coe_toNNReal (ENNReal.inv_ne_top.mpr hn),
      ← Measure.map_apply hm hA]
    exact mul_le_mul_right (measure_mono inter_subset_right) _
  · exact Measure.ae_smul_measure (ae_restrict_mem (μ := μ) hs) (μ S)⁻¹

def confined (p : Profile × Profile) (ε r : ℝ) (z : Profile × Profile) : Prop :=
  ∀ i, |level z i - (level p i - ε)| ≤ r * (1+|pos i|)

theorem random_test (h : SmallBall W) (q : Times) (p : Profile × Profile)
    (h₁ : bounded (fun x => p.1 x + |x|)) (h₂ : bounded (fun x => p.2 x + |x|))
    (ε r : ℝ) (hr : 0 < r) :
    ∃ d : Test W, d.t = (q.t:ℝ) - q.s ∧
      ∀ᵐ z ∂((d.L : Measure Profile).prod (d.V : Measure Profile)), confined p ε r z := by
  obtain ⟨L,hdL,hL⟩ := concentrate h p.1 h₁ ε r hr
  obtain ⟨V,hdV,hV⟩ := concentrate h p.2 h₂ ε r hr
  refine ⟨⟨_,sub_pos.mpr q.lt,L,V,hdL,hdV,⟨q.t - q.s,(Rat.cast_sub _ _).symm⟩⟩,rfl,?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hL,
    Measure.quasiMeasurePreserving_snd.ae hV] with z hl hv
  rintro (x|y)
  · exact hl x
  · exact hv y

end KSZ.Probe

import KSZ.Support
import Mathlib.MeasureTheory.Constructions.Projective

/-!
# Sublinear growth by Brownian time inversion

Time inversion gives the same finite-dimensional distributions. The
event we transfer is countably observed. Continuity of the original
paths suffices to extend the bound from the dense set to the half-line.
-/
open Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal
noncomputable section
namespace KSZ
namespace Inversion

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}

def path (X : ℝ≥0 → Ω → ℝ) (ω : Ω) (t : ℝ≥0) := X t ω

def tests (v : ℝ≥0 → ℝ) : Prop :=
  ∀ m : ℕ, ∃ n : ℕ, ∀ k : ℕ,
    (denseSeq ℝ≥0 k:ℝ) ≤ n ∨ |v (1 / denseSeq ℝ≥0 k)| ≤ 1 / ((m:ℝ)+1)

theorem projective (hx : IsPreBrownianReal X P) (hm : ∀ t, Measurable (X t)) :
    IsProjectiveLimit (P.map (path X)) BrownianReal.projectiveFamily := by
  intro I
  rw [Measure.map_map I.measurable_restrict (Measurable.of_eval hm : Measurable (path X))]
  exact (hx.hasLaw I).map_eq

theorem measurable_tests : MeasurableSet {v | tests v} := by
  unfold tests
  simp only [Set.ofPred_forall, Set.ofPred_exists]
  refine MeasurableSet.iInter fun m => MeasurableSet.iUnion fun n =>
    MeasurableSet.iInter fun k => ?_
  by_cases h : (denseSeq ℝ≥0 k:ℝ) ≤ n
  · simp [h]
  simp only [h,false_or]
  exact measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply _)) measurable_const

theorem near_zero (hx : IsBrownianReal X P) : ∀ᵐ ω ∂P, tests (path X ω) := by
  filter_upwards [hx.tendsto_nhds_zero] with ω hω
  intro m
  have ht : Tendsto (fun t : ℝ≥0 => 1 / t) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_inv_atTop_zero (𝕜 := ℝ≥0))
  obtain ⟨R,hR⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp (hω.comp ht)
    (1 / ((m:ℝ)+1)) (by positivity))
  obtain ⟨n,hn⟩ := exists_nat_gt (R:ℝ)
  refine ⟨n,fun k => ?_⟩
  refine or_iff_not_imp_left.mpr fun h => ?_
  have hk := hR (denseSeq ℝ≥0 k) (NNReal.coe_le_coe.mp (hn.trans (lt_of_not_ge h)).le)
  simpa only [path,Function.comp_apply,Real.dist_eq,sub_zero] using hk.le

theorem inverse_tests (hx : IsBrownianReal X P) (hm : ∀ t, Measurable (X t)) :
    ∀ᵐ ω ∂P, tests (fun t : ℝ≥0 => (t:ℝ) * X (1/t) ω) := by
  let Y := fun t : ℝ≥0 => fun ω => (t:ℝ) * X (1/t) ω
  have hy : IsPreBrownianReal Y P := hx.toIsPreBrownianReal.inv
  have hm' (t) : Measurable (Y t) := measurable_const.mul (hm _)
  have he := (projective hy hm').unique (projective hx.toIsPreBrownianReal hm)
  have he' : ∀ᵐ v ∂P.map (path Y), tests v := by
    rw [he]
    exact (ae_map_iff (Measurable.of_eval hm : Measurable (path X)).aemeasurable
      measurable_tests).mpr (near_zero hx)
  exact (ae_map_iff (Measurable.of_eval hm' : Measurable (path Y)).aemeasurable
    measurable_tests).mp he'

theorem growth (hx : IsBrownianReal X P) (hm : ∀ t, Measurable (X t)) :
    ∀ᵐ ω ∂P, ∀ r : ℝ, 0 < r → ∃ n : ℕ, ∀ t : ℝ≥0, (n:ℝ) < t →
      |X t ω| ≤ r * (t:ℝ) := by
  filter_upwards [hx.cont,inverse_tests hx hm] with ω hc hi
  intro r hr
  obtain ⟨m,hsmall⟩ := exists_nat_one_div_lt hr
  obtain ⟨n,hn⟩ := hi m
  let A := fun t : ℝ≥0 => (t:ℝ) ≤ n ∨ |X t ω| ≤ r * (t:ℝ)
  have hclosed : IsClosed {t | A t} := by
    unfold A
    rw [Set.ofPred_or]
    exact (isClosed_le NNReal.continuous_coe continuous_const).union
      (isClosed_le hc.abs (continuous_const.mul NNReal.continuous_coe))
  have hd (k : ℕ) : A (denseSeq ℝ≥0 k) := by
    let t := denseSeq ℝ≥0 k
    rcases le_or_gt (t:ℝ) n with h | h
    · exact Or.inl h
    have ht : 0 < (t:ℝ) := (Nat.cast_nonneg n).trans_lt h
    have hi' : |((1 / t : ℝ≥0):ℝ) * X (1 / (1 / t)) ω| ≤ 1 / ((m:ℝ)+1) :=
      (hn k).resolve_left (not_le.mpr h)
    rw [one_div_one_div,NNReal.coe_div,NNReal.coe_one,abs_mul,
      abs_of_pos (one_div_pos.mpr ht),one_div,inv_mul_eq_div] at hi'
    exact Or.inr ((div_le_iff₀ ht).mp (hi'.trans hsmall.le))
  exact ⟨n,fun t ht =>
    ((denseRange_denseSeq ℝ≥0).induction_on (p := A) t hclosed hd).resolve_left
      (not_le.mpr ht)⟩

end Inversion

theorem TwoSided.sublinear {W : ProfileLaw} (hw : TwoSided W) : SublinearPaths W := by
  have hpos := Inversion.growth hw.1 (fun _ => ContinuousMap.measurable_eval _)
  have hneg := Inversion.growth hw.2.1 (fun _ => ContinuousMap.measurable_eval _)
  filter_upwards [hpos,hneg] with b hb hc
  intro r hr
  obtain ⟨n,hn⟩ := hb (r/2) (half_pos hr)
  obtain ⟨m,hm⟩ := hc (r/2) (half_pos hr)
  refine ⟨n+m+1,?_⟩
  intro x hx
  push_cast at hx
  let t : ℝ≥0 := ⟨2*|x|,by positivity⟩
  have ht : (t:ℝ) = 2*|x| := rfl
  rcases le_total 0 x with h | h
  · have he := hn t (by linarith [Nat.cast_nonneg (α := ℝ) m])
    rw [ht,abs_of_nonneg h,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at he
    rw [abs_of_nonneg h]
    linarith
  · have he := hm t (by linarith [Nat.cast_nonneg (α := ℝ) n])
    rw [ht,abs_of_nonpos h,show -(2 * -x) / 2 = x by ring] at he
    rw [abs_of_nonpos h]
    linarith

end KSZ

import KSZ.BrownianGrid
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Constructing the one-sided process

Kolmogorov extension gives a process on the full function space. Its
fourth moments control all neighboring grid increments simultaneously.
The continuous paths from BrownianGrid give a measurable modification.
-/

open MeasureTheory ProbabilityTheory ProbabilityTheory.BrownianReal Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace KSZ.BrownianGrid


/-- The canonical process has the prescribed finite-dimensional marginals. -/
def law : Measure Path :=
  projectiveLimit (α := fun _ : ℝ≥0 => ℝ) projectiveFamily
    isProjectiveMeasureFamily_projectiveFamily

instance : IsProbabilityMeasure law := by unfold law; infer_instance

theorem pre : IsPreBrownianReal (fun t (w : Path) => w t) law where
  hasLaw I := ⟨I.measurable_restrict.aemeasurable,
    isProjectiveLimit_projectiveLimit isProjectiveMeasureFamily_projectiveFamily I⟩

private def fourth : ℝ := ∫ x, |x|^4 ∂gaussianReal 0 1

private theorem fourth_nn : 0 ≤ fourth := integral_nonneg fun _ => by positivity

private theorem fourth_scale (v : ℝ≥0) :
    (∫ x, |x|^4 ∂gaussianReal 0 v) = (v:ℝ)^2 * fourth := by
  let c := Real.sqrt v
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hs : c^2 = v := Real.sq_sqrt v.coe_nonneg
  have hmap : (gaussianReal 0 1).map (fun x => c*x) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    exact congrArg (gaussianReal 0) (NNReal.eq hs)
  rw [← hmap, integral_map (by fun_prop) (by fun_prop)]
  have h (x : ℝ) : |c*x|^4 = (v:ℝ)^2 * |x|^4 := by
    rw [abs_mul, abs_of_nonneg hc, mul_pow, ← hs, ← pow_mul]
  simp only [h]
  exact integral_const_mul _ _

private theorem bound {s t : ℝ≥0} {n : ℕ} (hd : |(s:ℝ) - t| ≤ 1/(K n:ℝ)) :
    law.real {w | radius n < |w s - w t|} ≤ fourth * radius n / K n := by
  let f := fun w : Path => w s - w t
  have hl : HasLaw f (gaussianReal 0 (nndist (s:ℝ) (t:ℝ))) law := pre.hasLaw_sub s t
  have hlp : MemLp f (↑(4:ℕ)) law := hl.hasGaussianLaw.memLp (by simp)
  have hi : Integrable (fun w => |f w|^4) law := by
    simpa only [Real.norm_eq_abs] using hlp.integrable_norm_pow'
  have he : (∫ w, |f w|^4 ∂law) = |(s:ℝ) - t|^2 * fourth := by
    have hm : Measurable (fun x : ℝ => |x|^4) := by fun_prop
    have hh := hl.integral_comp hm.aestronglyMeasurable
    rw [fourth_scale, coe_nndist, Real.dist_eq] at hh
    exact hh
  have hε := rpos n
  have hk := Kpos n
  have hinc : {w | radius n < |f w|} ⊆ {w | radius n ^ 4 ≤ |f w|^4} :=
    fun w h => pow_le_pow_left₀ hε.le (le_of_lt h) 4
  refine (measureReal_mono (μ := law) hinc).trans ?_
  apply (mul_le_mul_iff_right₀ (pow_pos hε 4)).mp
  refine (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => by positivity) hi _).trans ?_
  rw [he]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hd 2) fourth_nn).trans ?_
  have hscale : radius n ^ 5 * (K n : ℝ) = 1 := by
    simp only [radius, K, Nat.cast_pow, Nat.cast_ofNat]
    rw [← pow_mul, mul_comm n, pow_mul, ← mul_pow]
    norm_num
  refine le_of_eq ?_
  field_simp
  linear_combination -fourth * hscale

private theorem eventual {E : ℕ → Set Path} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ n, law.real (E n) ≤ C * radius n) :
    ∀ᵐ w ∂law, ∀ᶠ n in atTop, w ∉ E n := by
  have hsum : Summable (fun n => C * radius n) :=
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left _
  have hn : ∀ n, 0 ≤ C * radius n := fun n => mul_nonneg hC (rpos n).le
  have hle : (fun n => law (E n)) ≤ fun n => ENNReal.ofReal (C * radius n) :=
    fun n => (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (hn n)).mpr (h n)
  apply ae_eventually_notMem
  refine ne_of_lt ((tsum_le_tsum hle).trans_lt ?_)
  rw [← ENNReal.ofReal_tsum_of_nonneg hn hsum]
  exact ENNReal.ofReal_lt_top

theorem good_ae : ∀ᵐ w ∂law, Good w := by
  apply ae_all_iff.mpr
  intro m
  let S := fun n k => {w : Path | radius n < |w (time n (k+1)) - w (time n k)|}
  let E := fun n => ⋃ k ∈ Finset.range (m * K n), S n k
  have h (n : ℕ) : law.real (E n) ≤ ((m:ℝ)*fourth) * radius n := by
    refine (measureReal_biUnion_finset_le _ (S n)).trans ?_
    have hb (k) : law.real (S n k) ≤ fourth * radius n / K n := bound (mesh_step _ _)
    refine (Finset.sum_le_sum fun k _ => hb k).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul]
    have hk := Kpos n
    field_simp
    exact le_rfl
  filter_upwards [eventual (mul_nonneg (Nat.cast_nonneg _) fourth_nn) h] with w hw
  filter_upwards [hw] with n hn
  intro k hk
  exact le_of_not_gt fun hbad =>
    hn (Set.mem_biUnion (Finset.mem_range.mpr hk) (show w ∈ S n k from hbad))

/-- At any fixed time the grid projection converges to the canonical value,
with an exceptional set allowed to depend on that time. -/
theorem path_ae (t : ℝ≥0) : (fun w => path w t) =ᵐ[law] fun w => w t := by
  let E := fun n => {w : Path | radius n < |w t - sample n t w|}
  have h (n : ℕ) : law.real (E n) ≤ fourth * radius n := by
    refine (bound (mesh n t)).trans ?_
    exact div_le_self (mul_nonneg fourth_nn (rpos n).le)
      (by exact_mod_cast (show 1 ≤ K n from Nat.one_le_iff_ne_zero.mpr (by unfold K; positivity)))
  filter_upwards [good_ae, eventual fourth_nn h] with w hw he
  have hl : Tendsto (fun n => sample n t w) atTop (𝓝 (w t)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [he, radius_lim.eventually_lt_const hε] with n hn hεn
    rw [dist_comm, Real.dist_eq]
    exact lt_of_le_of_lt (le_of_not_gt hn) hεn
  have hs := tendsto_nhds_unique (sample_lim hw t) hl
  simpa only [path, ite_eq_left hw] using hs

theorem motion : IsBrownianReal (fun t w => path w t) law where
  toIsPreBrownianReal := pre.congr fun t => (path_ae t).symm
  cont := ae_of_all _ path_continuous

end KSZ.BrownianGrid

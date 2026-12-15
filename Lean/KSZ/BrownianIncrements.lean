import KSZ.BrownianDifference
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# Increments of a two-sided Brownian profile

The half-line Brownian motions determine the covariance on the whole line.
Increments on disjoint intervals have zero covariance, and their joint law
is Gaussian.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace KSZ

variable {W : ProfileLaw} {ι : Type*} [Fintype ι]

namespace TwoSided

private def X (t : ℝ) (w : Profile) := w t
private def P (s : ℝ≥0) (w : Profile) := w ((s:ℝ)/2)
private def N (s : ℝ≥0) (w : Profile) := w (-(s:ℝ)/2)

private theorem pos_eq {t : ℝ} (ht : 0 ≤ t) :
    X t = P (NNReal.mk (2*t) (by positivity)) := by
  funext w
  change w t = w (2 * t / 2)
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]

private theorem neg_eq {t : ℝ} (ht : t ≤ 0) :
    X t = N (NNReal.mk (-(2*t)) (by linarith)) := by
  funext w
  change w t = w (-(-(2 * t)) / 2)
  rw [neg_neg, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]

private theorem mean_zero (hw : TwoSided W) (t : ℝ) :
    (∫ w, X t w ∂(W : Measure Profile)) = 0 := by
  rcases le_total 0 t with ht | ht
  · rw [pos_eq ht]
    exact hw.1.toIsPreBrownianReal.integral_eval _
  · rw [neg_eq ht]
    exact hw.2.1.toIsPreBrownianReal.integral_eval _

private theorem cov_ordered (hw : TwoSided W) {s t : ℝ} (hst : s ≤ t) :
    covariance (X s) (X t) (W : Measure Profile) = |s| + |t| - |s-t| := by
  have hp : IsPreBrownianReal P (W : Measure Profile) := hw.1.toIsPreBrownianReal
  have hn : IsPreBrownianReal N (W : Measure Profile) := hw.2.1.toIsPreBrownianReal
  rw [abs_of_nonpos (sub_nonpos.mpr hst)]
  by_cases hs : 0 ≤ s
  · have ht := hs.trans hst
    rw [pos_eq hs, pos_eq ht, hp.covariance_eval, min_eq_left,
      abs_of_nonneg hs, abs_of_nonneg ht]
    · change 2*s = _
      ring
    · exact NNReal.coe_le_coe.mp (by change 2*s ≤ 2*t; linarith)
  have hs' := le_of_not_ge hs
  rw [abs_of_nonpos hs', neg_eq hs']
  rcases le_total t 0 with ht | ht
  · rw [neg_eq ht, hn.covariance_eval, min_eq_right, abs_of_nonpos ht]
    · change -(2*t) = _
      ring
    · exact NNReal.coe_le_coe.mp (by change -(2*t) ≤ -(2*s); linarith)
  have hm (u v : ℝ≥0) : IndepFun (N u) (P v) (W : Measure Profile) := by
    change IndepFun (fun w : Profile => w (-(u:ℝ)/2)) (fun w : Profile => w ((v:ℝ)/2)) _
    simpa only [Function.comp_def, NNReal.coe_div, NNReal.coe_ofNat, neg_div] using
      hw.2.2.symm.comp (measurable_pi_apply (u / 2)) (measurable_pi_apply (v / 2))
  rw [pos_eq ht, (hm _ _).covariance_eq_zero
    (hn.isGaussianProcess.hasGaussianLaw_eval _).memLp_two
    (hp.isGaussianProcess.hasGaussianLaw_eval _).memLp_two, abs_of_nonneg ht]
  ring

/-- The two-sided profile has variance two per unit length. -/
theorem covariance_eval (hw : TwoSided W) (s t : ℝ) :
    covariance (fun w : Profile => w s) (fun w : Profile => w t) (W : Measure Profile) =
      |s| + |t| - |s-t| := by
  rcases le_total s t with h | h
  · exact cov_ordered hw h
  · rw [covariance_comm, add_comm, abs_sub_comm]
    exact cov_ordered hw h

theorem covariance_increments (hw : TwoSided W) (a b c d : ℝ) :
    covariance (fun w : Profile => w b - w a) (fun w : Profile => w d - w c)
      (W : Measure Profile) = |b-c| + |a-d| - |b-d| - |a-c| := by
  have h (x : ℝ) := (hw.isGaussianProcess.hasGaussianLaw_eval x).memLp_two
  rw [covariance_fun_sub_fun_sub (h b) (h a) (h d) (h c)]
  simp only [hw.covariance_eval]
  ring

/-- Gaussian increments, including intervals crossing zero and degenerate intervals. -/
theorem increment_law (hw : TwoSided W) (a b : ℝ) :
    HasLaw (fun w : Profile => w b - w a)
      (gaussianReal 0 (2 * |b-a|).toNNReal) (W : Measure Profile) := by
  have hg : HasGaussianLaw (fun w : Profile => w b - w a) (W : Measure Profile) :=
    hw.isGaussianProcess.hasGaussianLaw_fun_sub
  have hi (x : ℝ) := (hw.isGaussianProcess.hasGaussianLaw_eval x).integrable
  have hm (x : ℝ) : (∫ w : Profile, w x ∂(W : Measure Profile)) = 0 := mean_zero hw x
  refine ⟨hg.aemeasurable, ?_⟩
  rw [hg.map_eq_gaussianReal, integral_sub (hi b) (hi a), hm, hm, sub_zero,
    ← covariance_self hg.aemeasurable, hw.covariance_increments, abs_sub_comm a b]
  simp [two_mul]

/-- Joint independence for any finite family of ordered disjoint intervals,
with common endpoints allowed. -/
theorem increments (hw : TwoSided W) (a b : ι → ℝ) (hab : ∀ i, a i ≤ b i)
    (hd : ∀ i j, i ≠ j → b i ≤ a j ∨ b j ≤ a i) :
    iIndepFun (fun i (w : Profile) => w (b i) - w (a i)) (W : Measure Profile) := by
  classical
  let I := Finset.univ.image a ∪ Finset.univ.image b
  let L : (I → ℝ) →L[ℝ] (ι → ℝ) :=
    { toFun := fun f i => f ⟨b i, by simp [I]⟩ - f ⟨a i, by simp [I]⟩
      map_add' := by intro f g; ext; simp; ring
      map_smul' := by intro c f; ext; simp; ring }
  apply HasGaussianLaw.iIndepFun_of_covariance_eq_zero
  · exact (hw.finiteGaussian I).1.map L
  intro i j hij
  rw [hw.covariance_increments]
  rcases hd i j hij with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),
      abs_of_nonpos (sub_nonpos.mpr ((hab i).trans (h.trans (hab j)))),
      abs_of_nonpos (sub_nonpos.mpr (h.trans (hab j))),
      abs_of_nonpos (sub_nonpos.mpr ((hab i).trans h))]
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr ((hab j).trans (h.trans (hab i)))),
      abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (sub_nonneg.mpr (h.trans (hab i))),
      abs_of_nonneg (sub_nonneg.mpr ((hab j).trans h))]
    ring

end TwoSided
end KSZ

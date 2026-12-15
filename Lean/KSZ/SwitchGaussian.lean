import KSZ.PaperWindow
import KSZ.BadBound

/-!
# Brownian increments on the switching scale

For all pairs at distance at most one step, the squared height threshold
divided by four times the step is exactly the logarithmic radius divided
by 1600. This dominates every fixed multiple of the log subdivision size.
-/
open Filter MeasureTheory Set
noncomputable section
namespace KSZ

theorem TwoSided.abs_increment_tail {W : ProfileLaw} (hw : TwoSided W)
    {x y η w : ℝ} (hη : 0 ≤ η) (hw' : 0 < w) (hd : |x-y| ≤ w) :
    (W : Measure Profile).real {B | η < |B x - B y|} ≤ 2 * Real.exp (-(η^2) / (4*w)) := by
  have hsub : {B : Profile | η < |B x - B y|} ⊆
      {B | B x - B y < -η} ∪ {B | B y - B x < -η} := by
    intro B h
    change η < |B x - B y| at h
    rcases lt_abs.mp h with h | h
    · exact Or.inr (by change B y - B x < -η; linarith)
    · exact Or.inl (by change B x - B y < -η; linarith)
  rw [two_mul]
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    (add_le_add (hw.increment_tail hη hw' hd)
      (hw.increment_tail hη hw' ((abs_sub_comm y x).le.trans hd))))

namespace Window

variable {W : ProfileLaw} {σ : ProbabilityMeasure ℝ} {d : Window W σ} {δ C : ℝ}

theorem Paper.pin_dist (h : d.Paper δ C) : |d.P.a - d.pin| ≤ d.step := by
  rw [h.pin, abs_le]
  have hpos := d.P.hw.trans_le d.rough
  constructor <;> linarith

theorem Paper.increment (h : d.Paper δ C) {x y : ℝ} (hxy : |x-y| ≤ d.step) :
    (W : Measure Profile).real {B | d.η/10 < |B x - B y|} ≤
      2 * Real.exp (-(Real.log (1/δ))^2 / 1600) := by
  have hstep := d.P.hw.trans_le d.rough
  have he : -((d.η/10)^2)/(4*d.step) = -(Real.log (1/δ))^2 / 1600 := by
    rw [div_eq_iff (by positivity : (4:ℝ)*d.step ≠ 0),h.eta,h.step]
    ring
  exact (d.brownian.abs_increment_tail (div_nonneg d.pos.le (by norm_num)) hstep hxy).trans_eq
    (by rw [he])

private theorem log_tail {t : ℝ} (ht : 0 < t) (k : ℕ) :
    ∀ᶠ m : ℕ in atTop,
      2 * Real.exp (-(Real.log (1/(t/(m:ℝ)^36)))^2 / 1600) ≤ ((m:ℝ)^k)⁻¹ := by
  have hm : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl := Real.tendsto_log_atTop.comp hm
  filter_upwards [hm.eventually_ge_atTop 2, hl.eventually_ge_atTop (Real.log t),
    hl.eventually_ge_atTop (1600*((k:ℝ)+1))] with m h2 hlog hlarge
  change 2 ≤ (m:ℝ) at h2
  change Real.log t ≤ Real.log (m:ℝ) at hlog
  change 1600*((k:ℝ)+1) ≤ Real.log (m:ℝ) at hlarge
  have hp : 0 < (m:ℝ) := by linarith
  have h0 : 0 ≤ Real.log (m:ℝ) := Real.log_nonneg (by linarith)
  let L := Real.log (1/(t/(m:ℝ)^36))
  have hL : Real.log (m:ℝ) ≤ L := by
    unfold L
    rw [Real.log_div one_ne_zero (by positivity), Real.log_one,
      Real.log_div ht.ne' (by positivity), Real.log_pow]
    push_cast
    linarith
  have hsq : 1600*((k:ℝ)+1) * Real.log (m:ℝ) ≤ L^2 := by
    rw [sq]
    exact mul_le_mul (hlarge.trans hL) hL h0 (h0.trans hL)
  calc
    _ ≤ Real.exp (Real.log (m:ℝ)) * Real.exp (-L^2 / 1600) := by
      rw [Real.exp_log hp]
      exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ ≤ Real.exp (-((k:ℝ)*Real.log (m:ℝ))) := by
      rw [← Real.exp_add,Real.exp_le_exp]
      linarith only [hsq]
    _ = _ := by rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hp]

/-- The threshold is independent of the window and of the pair. -/
theorem eventually_gaussian {t : ℝ} (ht : 0 < t) :
    ∀ᶠ m : ℕ in atTop, ∀ {W : ProfileLaw} {σ : ProbabilityMeasure ℝ}
      {d : Window W σ} {C : ℝ}, d.Paper (t/(m:ℝ)^36) C →
      ∀ x y : ℝ, |x-y| ≤ d.step →
        (W : Measure Profile).real {B | d.η/10 < |B x - B y|} ≤ ((m:ℝ)^1100)⁻¹ := by
  filter_upwards [log_tail ht 1100] with m hm W σ d C hd x y hxy
  exact (hd.increment hxy).trans hm

end Window
end KSZ


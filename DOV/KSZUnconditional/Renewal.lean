import KSZUnconditional.Resample

/-! # Uniqueness for the first-attempt recursion

Use exp(t) as a weight on nonnegative times. Integrating a discrepancy
bounded by a exp(t) against the first of N+1 clocks improves the
constant a by the factor (N+1)/(N+2). This handles all the attempts that
leave the state unchanged without induction on a space of configurations.
-/

open MeasureTheory Set Filter Topology KSZ.Model.Exponential
open scoped ENNReal
noncomputable section
namespace KSZ.Unconditional.Clocks

def advance (N : ℕ) (f : ℝ → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ s, survival s ^ N * f (t-s) ∂expMeasure 1

private def weight (a t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (a * Real.exp t)

private theorem scale (N : ℕ) {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    advance N (weight a) t = weight (a / (N+2:ℝ)) t := by
  let r : ℝ := N + 2
  have hr : 0 < r := by unfold r; positivity
  have hd : Measurable (fun s : ℝ => ENNReal.ofReal (1 * Real.exp (-1*s))) := by fun_prop
  have hg : Measurable (fun s : ℝ => survival s ^ N * weight a (t-s)) := by
    unfold survival weight
    fun_prop
  have h1 : (∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal (r * Real.exp (-r*s))) = 1 := by
    have h := (exp_probability hr).measure_univ
    rwa [expMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at h
  rw [advance,expMeasure,lintegral_withDensity_eq_lintegral_mul _ hd hg]
  have eq (s : ℝ) : ENNReal.ofReal (1 * Real.exp (-1*s)) *
      (survival s ^ N * weight a (t-s)) =
      weight (a / r) t * ENNReal.ofReal (r * Real.exp (-r*s)) := by
    unfold weight survival
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (pow_nonneg (Real.exp_pos _).le _),
      ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
      ← Real.exp_nat_mul]
    congr 1
    calc
      _ = a * Real.exp (-1*s + (N:ℝ)* -s + (t-s)) := by rw [Real.exp_add,Real.exp_add]; ring
      _ = a * Real.exp (t + -r*s) := by unfold r; congr 2; ring
      _ = _ := by rw [Real.exp_add]; field_simp
  simp only [Pi.mul_apply,eq]
  rw [lintegral_const_mul _ (by fun_prop),h1,mul_one]

private theorem improve (N : ℕ) {a : ℝ} (ha : 0 ≤ a) {u v : ℝ → ℝ≥0∞}
    (hu : ∀ t, u t ≤ v t + weight a t) (t : ℝ) :
    advance N u t ≤ advance N v t + weight (a / (N+2:ℝ)) t := by
  rw [← scale N ha t]
  unfold advance
  rw [← lintegral_add_right _ (by unfold survival weight; fun_prop)]
  refine lintegral_mono fun s => ?_
  simp only [← mul_add]
  exact mul_le_mul_right (hu _) _

variable {Y : Type} {N : ℕ}

def Recurs (step : Y → Fin (N+1) → Y) (terminal : Y → Prop)
    (u : Y → ℝ → ℝ≥0∞) : Prop :=
  (∀ y t, u y t ≤ 1) ∧ (∀ y t, t < 0 → u y t = 0) ∧
  (∀ y, terminal y → ∀ t, 0 ≤ t → u y t = 1) ∧
  ∀ y, ¬ terminal y → ∀ t, 0 ≤ t →
    u y t = ∑ i, advance N (u (step y i)) t

variable {step : Y → Fin (N+1) → Y} {terminal : Y → Prop} {u v : Y → ℝ → ℝ≥0∞}

theorem Recurs.le (hu : Recurs step terminal u) (hv : Recurs step terminal v)
    (y : Y) (t : ℝ) : u y t ≤ v y t := by
  let q := ((N:ℝ)+1)/(N+2:ℝ)
  have hq : 0 ≤ q := by unfold q; positivity
  have hlt : q < 1 := (div_lt_one (by positivity : 0 < (N:ℝ)+2)).mpr (by linarith)
  have bound (n : ℕ) (z : Y) (x : ℝ) : u z x ≤ v z x + weight (q^n) x := by
    induction n generalizing z x with
    | zero =>
      rcases lt_or_ge x 0 with h | h
      · rw [hu.2.1 z x h]; exact zero_le
      refine (hu.1 z x).trans ((show 1 ≤ weight (q^0) x from ?_).trans (le_add_self))
      simpa [weight] using ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr h)
    | succ n ih =>
      rcases lt_or_ge x 0 with h | h
      · rw [hu.2.1 z x h]; exact zero_le
      by_cases hz : terminal z
      · rw [hu.2.2.1 z hz x h, hv.2.2.1 z hz x h]; exact le_self_add
      rw [hu.2.2.2 z hz x h, hv.2.2.2 z hz x h]
      refine le_trans (Finset.sum_le_sum fun i _ => improve N (pow_nonneg hq n)
        (ih (step z i)) x) ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      suffices ((N+1:ℕ) : ℝ≥0∞) * weight (q^n / (N+2:ℝ)) x = weight (q^(n+1)) x by
        rw [this]
      unfold weight
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),pow_succ]
      congr 1
      push_cast
      unfold q
      ring
  have hlim := ENNReal.tendsto_ofReal
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hlt).mul_const (Real.exp t))
  rw [zero_mul,ENNReal.ofReal_zero] at hlim
  have h := tendsto_const_nhds (x := v y t) |>.add hlim
  rw [add_zero] at h
  exact ge_of_tendsto h (.of_forall fun n => bound n y t)

theorem Recurs.unique (hu : Recurs step terminal u) (hv : Recurs step terminal v) :
    u = v := by
  funext y t
  exact le_antisymm (hu.le hv y t) (hv.le hu y t)

end KSZ.Unconditional.Clocks

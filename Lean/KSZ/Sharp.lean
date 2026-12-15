import KSZ.OriginTail
import KSZ.Envelope

/-!
# Two consequences of the parabolic estimate on bounded windows

Fix a rational time pair. The constant absorbs the duration factors and
the vanishing deterministic error. The threshold in the approximation
index may depend on the window and on the tail parameter.
-/

open Filter MeasureTheory
open scoped ENNReal
noncomputable section
namespace KSZ

/-- Two-sided parabolic control of the interpolated field at fixed time cuts. -/
def GridSharp (laws : ℕ → Law) : Prop :=
  ∀ q : Times, ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ a R : ℝ, 1 ≤ a → 1 ≤ R → ∀ᶠ m in atTop,
      (laws m : Measure Kernel) {K | ∃ x y : ℝ, |x| ≤ R ∧ |y| ≤ R ∧
        C * (a + Real.log (2 + R)) <
          |q.sectionAt K x y + (x-y)^2 / ((q.t:ℝ) - q.s)|} ≤
        ENNReal.ofReal (C * Real.exp (-c * a))

namespace GridSharp

private def tail (M d : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (M * Real.exp (-d * n))

private theorem tail_finite {M d : ℝ} (hM : 0 < M) (hd : 0 < d) :
    (∑' n, tail M d n) ≠ ⊤ := by
  have hs : Summable (fun n : ℕ => M * Real.exp (-d * n)) := by
    have hexp : Real.exp (-d) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hd)
    have h := (summable_geometric_of_lt_one (Real.exp_pos _).le hexp).mul_left M
    simpa only [mul_comm (-d), Real.exp_nat_mul] using h
  unfold tail
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs]
  exact ENNReal.ofReal_ne_top

variable {laws : ℕ → Law}

/-- For the dyadic radius 2^(n+1), taking a = n+1 yields a summable tail. -/
theorem dyadic (h : GridSharp laws) : GridDyadicTail laws := by
  intro q
  obtain ⟨C, c, hC, hc, hs⟩ := h q
  refine ⟨3*C, by positivity, tail C c, tail_finite hC hc, fun n => ?_⟩
  have hr : (2:ℝ) ≤ 2^(n+1) := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ n+1 by omega)
  have hn : 1 ≤ (n:ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hlog : Real.log (2 + (2:ℝ)^(n+1)) ≤ 2*((n:ℝ)+1) := by
    have hpow : 2 + (2:ℝ)^(n+1) ≤ 2^(n+2) := by
      rw [pow_succ 2 (n+1)]
      linarith
    refine (Real.log_le_log (by positivity) hpow).trans ?_
    rw [Real.log_pow]
    push_cast
    have h₂ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    nlinarith
  filter_upwards [hs ((n:ℝ)+1) (2^(n+1)) hn (by linarith)] with m hm
  refine le_trans (measure_mono ?_) (hm.trans ?_)
  · rintro K ⟨x, y, hxy, hK⟩
    refine ⟨x, y, by linarith [abs_nonneg y], by linarith [abs_nonneg x], ?_⟩
    refine lt_of_le_of_lt ?_ (hK.trans_le (le_abs_self _))
    linarith [mul_le_mul_of_nonneg_left hlog hC.le]
  · apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC.le

/-- At radius one choose the tail parameter matching the integer threshold.
A fixed prefactor makes the same geometric sequence dominate the trivial
probability bound at all thresholds below the admissible range. -/
theorem origin (h : GridSharp laws) : GridOriginTail laws := by
  intro q
  obtain ⟨C, c, hC, hc, hs⟩ := h q
  let M := (1+C) * Real.exp (c * (1 + Real.log (2+1)))
  refine ⟨tail M (c/C), tail_finite (by unfold M; positivity) (div_pos hc hC), fun n => ?_⟩
  let a : ℝ := n/C - Real.log (2+1)
  have he : tail M (c/C) n = ENNReal.ofReal ((1+C) * Real.exp (c * (1-a))) := by
    unfold tail M a
    rw [mul_assoc, ← Real.exp_add]
    congr 3
    ring
  by_cases ha : 1 ≤ a
  · filter_upwards [hs a 1 ha le_rfl] with m hm
    refine le_trans (measure_mono ?_) (hm.trans ?_)
    · intro K hK
      refine ⟨0, 0, by norm_num, by norm_num, ?_⟩
      have heq : C * (a + Real.log (2+1)) = n := by
        unfold a
        rw [sub_add_cancel, mul_div_cancel₀ _ hC.ne']
      simpa only [Set.mem_ofPred_eq, heq, sub_self, zero_pow (by decide : 2 ≠ 0), zero_div, add_zero] using hK
    · rw [he]
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul (by linarith) (Real.exp_le_exp.mpr (by linarith))
        (Real.exp_pos _).le (by positivity)
  · refine Eventually.of_forall fun m => prob_le_one.trans ?_
    rw [he, ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    exact one_le_mul_of_one_le_of_one_le (by linarith)
      (Real.one_le_exp_iff.mpr (mul_nonneg hc.le (by linarith)))

end GridSharp
end KSZ

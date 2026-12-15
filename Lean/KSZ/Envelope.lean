import KSZ.Transition
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# From summable dyadic upper tails to a parabolic envelope

For each rational time interval, the first Borel–Cantelli lemma gives a random
starting scale. Taking every dyadic ball above this scale also controls its interior.
-/

open Filter Topology MeasureTheory
open scoped ENNReal
noncomputable section
namespace KSZ

/-- A strict exceedance somewhere on the dyadic ball. -/
def Times.dyadicExcess (q : Times) (C : ℝ) (n : ℕ) : Set Kernel :=
  {K | ∃ x y : ℝ, 2 + |x| + |y| ≤ 2 ^ (n+1) ∧
    C * ((n:ℝ) + 1) < q.sectionAt K x y + (x-y)^2 / ((q.t:ℝ) - q.s)}

/-- The dyadic upper tail is summable for each rational time interval. -/
def DyadicTail (μ : Law) : Prop :=
  ∀ q : Times, ∃ C : ℝ, 0 < C ∧ ∃ p : ℕ → ℝ≥0∞, (∑' n, p n) ≠ ⊤ ∧
    ∀ n, (μ : Measure Kernel) (q.dyadicExcess C n) ≤ p n

/-- The first good ball controls the missing small scales. The coefficient
of the resulting logarithm may depend on the first good scale. -/
private theorem eventual_dyadic {q : Times} {C : ℝ} (hC : 0 < C) {K : Kernel}
    (h : ∀ᶠ n in atTop, K ∉ q.dyadicExcess C n) : ParabolicUpper (q.sectionAt K) := by
  obtain ⟨k, hk⟩ := eventually_atTop.mp h
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(q.t:ℝ) - q.s, C * (((k:ℝ) + 2) / Real.log 2),
    sub_pos.mpr q.lt, by positivity, ?_⟩
  intro x y
  let R := 2 + |x| + |y|
  have hR : 2 ≤ R := by unfold R; linarith [abs_nonneg x, abs_nonneg y]
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near (show 1 ≤ R by linarith)
    (by norm_num : (1:ℝ) < 2)
  have hRn : R ≤ 2 ^ (k+n+1) :=
    hn'.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hlog := Real.log_le_log (by positivity) hn
  rw [Real.log_pow] at hlog
  have hlow := Real.log_le_log (by norm_num) hR
  have hbound : ((k+n:ℕ):ℝ) + 1 ≤ ((k:ℝ) + 2) / Real.log 2 * Real.log R := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h₂, Nat.cast_add]
    linarith [mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ (k:ℝ) + 1)]
  rw [mul_assoc C]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hbound hC.le)
  exact le_of_not_gt fun bad => hk (k+n) (Nat.le_add_right _ _) ⟨x, y, hRn, bad⟩

/-- First Borel–Cantelli gives almost sure logarithmic control of the
parabolically adjusted kernel, with no independence across scales. -/
theorem DyadicTail.upperLaw {μ : Law} (h : DyadicTail μ) : UpperLaw μ := by
  intro q
  obtain ⟨C, hC, p, hp, hbound⟩ := h q
  have hsum : (∑' n, (μ : Measure Kernel) (q.dyadicExcess C n)) ≠ ⊤ :=
    ne_of_lt ((tsum_le_tsum (f := fun n => (μ : Measure Kernel) (q.dyadicExcess C n))
      (g := p) hbound).trans_lt (lt_top_iff_ne_top.mpr hp))
  filter_upwards [ae_eventually_notMem hsum] with K hK
  exact eventual_dyadic hC hK

/-- Openness lets an asymptotic estimate at each fixed scale pass to any weak limit. -/
theorem Times.isOpen_dyadicExcess (q : Times) (C : ℝ) (n : ℕ) :
    IsOpen (q.dyadicExcess C n) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro K ⟨x, y, hxy, hK⟩
  have h : Continuous (fun L : Kernel => q.sectionAt L x y) :=
    continuous_eval_const (⟨(((q.s:ℝ), x), ((q.t:ℝ), y)), q.lt⟩ : Domain)
  refine ⟨{L | C * ((n:ℝ)+1) < q.sectionAt L x y + (x-y)^2 / ((q.t:ℝ)-q.s)},
    fun L hL => ⟨x, y, hxy, hL⟩, isOpen_lt continuous_const (h.add continuous_const), hK⟩

/-- Eventual dyadic estimates for the approximating laws. The threshold
in the approximation index need not be uniform over the dyadic scales. -/
def GridDyadicTail (laws : ℕ → Law) : Prop :=
  ∀ q : Times, ∃ C : ℝ, 0 < C ∧ ∃ p : ℕ → ℝ≥0∞, (∑' n, p n) ≠ ⊤ ∧
    ∀ n, ∀ᶠ m in atTop, (laws m : Measure Kernel) (q.dyadicExcess C n) ≤ p n

theorem GridDyadicTail.limit {laws : ℕ → Law} {μ : Law} (h : GridDyadicTail laws)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (ht : Tendsto (laws ∘ φ) atTop (𝓝 μ)) :
    DyadicTail μ := by
  intro q
  obtain ⟨C, hC, p, hp, hbound⟩ := h q
  refine ⟨C, hC, p, hp, fun n => ?_⟩
  refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht
    (q.isOpen_dyadicExcess C n)).trans ?_
  exact (liminf_le_limsup).trans (limsup_le_of_le (h := hφ.tendsto_atTop.eventually (hbound n)))

end KSZ

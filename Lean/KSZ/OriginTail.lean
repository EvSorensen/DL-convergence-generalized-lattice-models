import KSZ.FiniteWindows
import KSZ.Envelope

/-!
# Recovering the origin moment from integer tails

The estimates are required only eventually at each fixed threshold.
First pass to the limiting law and then sum over thresholds.
-/

open Filter Topology MeasureTheory
open scoped ENNReal
noncomputable section
namespace KSZ

/-- Eventual bounds at each fixed integer threshold. The index from which a
bound holds can depend on the threshold and the rational time interval. -/
def GridOriginTail (laws : ℕ → Law) : Prop :=
  ∀ q : Times, ∃ p : ℕ → ℝ≥0∞, (∑' n, p n) ≠ ⊤ ∧
    ∀ n : ℕ, ∀ᶠ m in atTop, (laws m : Measure Kernel) {K | (n : ℝ) < |q.sectionAt K 0 0|} ≤ p n

/-- The integer tail count of a real absolute value is its ceiling.
The upper bound suffices to integrate by summing the tail measures. -/
theorem integrable_of_integer_tails {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : Measurable f) {p : ℕ → ℝ≥0∞} (hp : (∑' n, p n) ≠ ⊤)
    (h : ∀ n : ℕ, P {x | (n : ℝ) < |f x|} ≤ p n) : Integrable f P := by
  let A (n : ℕ) := {x | (n : ℝ) < |f x|}
  let g (n : ℕ) : Ω → ℝ≥0∞ := (A n).indicator 1
  have hA (n : ℕ) : MeasurableSet (A n) := measurableSet_lt measurable_const (continuous_abs.measurable.comp hf)
  have hg (n : ℕ) : AEMeasurable (g n) P :=
    (measurable_const.indicator (hA n)).aemeasurable
  have hbound (x : Ω) : ‖f x‖ₑ ≤ ∑' n, g n x := by
    let k := ⌈|f x|⌉₊
    have hk : ‖f x‖ₑ ≤ (k : ℝ≥0∞) := by
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (Nat.le_ceil _)
    have he : (∑ n ∈ Finset.range k, g n x) = (k : ℝ≥0∞) := by
      have he' : (∑ n ∈ Finset.range k, g n x) = ∑ _n ∈ Finset.range k, (1 : ℝ≥0∞) := by
        apply Finset.sum_congr rfl
        intro n hn
        have hx : x ∈ A n := Nat.lt_ceil.mp (Finset.mem_range.mp hn)
        exact Set.indicator_of_mem hx _
      simpa using he'
    rw [← he] at hk
    exact hk.trans (sum_le_tsum _)
  refine ⟨hf.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
  refine (lintegral_mono hbound).trans_lt ?_
  rw [lintegral_tsum hg]
  refine (tsum_le_tsum (g := p) ?_).trans_lt (lt_top_iff_ne_top.mpr hp)
  intro n
  exact (lintegral_indicator_one (μ := P) (hA n)).trans_le (h n)

/-- Strict exceedances are open in the compact-open topology. Portmanteau
therefore passes each tail estimate to the limiting kernel law. -/
theorem GridOriginTail.limit {laws : ℕ → Law} {μ : Law} (h : GridOriginTail laws)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (ht : Tendsto (laws ∘ φ) atTop (𝓝 μ)) :
    OriginMoment μ := by
  intro q
  obtain ⟨p, hp, hbound⟩ := h q
  have hc : Continuous (fun K : Kernel => q.sectionAt K 0 0) :=
    continuous_eval_const (⟨(((q.s : ℝ), 0), ((q.t : ℝ), 0)), q.lt⟩ : Domain)
  refine integrable_of_integer_tails hc.measurable hp fun n => ?_
  have ho : IsOpen {K : Kernel | (n : ℝ) < |q.sectionAt K 0 0|} :=
    isOpen_lt continuous_const hc.abs
  refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht ho).trans ?_
  exact (liminf_le_limsup).trans (limsup_le_of_le (h := hφ.tendsto_atTop.eventually (hbound n)))

end KSZ

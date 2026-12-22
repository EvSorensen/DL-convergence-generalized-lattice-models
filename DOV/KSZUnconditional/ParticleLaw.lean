import KSZUnconditional.Encoding
import KSZUnconditional.Series
import KPZDirectedLandscape.TASEP.Law.Mass
import KPZDirectedLandscape.TASEP.Law.Defs2

/-!
# From the first-jump recursion to the finite TASEP law

The particle process in the KPZ fixed-point library draws a Poisson
number of attempts, then an independent uniform word of labels. Each
word of a given length has the same mass. The series obtained by grouping
them by length is the unique bounded solution of the clock recursion.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Classical
noncomputable section
namespace KSZ.Unconditional.Particles

open KPZDirectedLandscape.TASEP
open KSZ.Unconditional.Clocks

private theorem finite_probability {X : Type} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : Measure X) (A : Set X) :
    P A = ∑ a : X, if a ∈ A then P {a} else 0 := by
  have he : A = ⋃ a ∈ (Finset.univ : Finset X), ({a} ∩ A) := by
    ext; simp
  conv_lhs => rw [he]
  rw [measure_biUnion_finset]
  · refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : a ∈ A
    · rw [ite_eq_left h, inter_eq_self_of_subset_left (singleton_subset_iff.mpr h)]
    · rw [ite_eq_right h, show {a} ∩ A = ∅ by ext; simp; grind, measure_empty]
  · intro i _ j _ h
    exact (disjoint_singleton.mpr h).mono inter_subset_left inter_subset_left
  · exact fun i _ => (Set.toFinite _).measurableSet

private theorem mass {n : ℕ} (hn : 0 < n) (k : ℕ) (t : ℝ≥0) :
    poissonMeasure ((n:ℝ≥0) * t) {k} * ((n:ℝ≥0∞)⁻¹)^k = word n k t := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have ht : (0:ℝ) ≤ (t:ℝ) := t.property
  rw [poissonMeasure_singleton,word,ite_eq_left ht,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_inv_of_pos hp, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  push_cast
  rw [neg_mul,mul_pow,inv_pow]
  field_simp

variable {N : ℕ}

theorem law_eq_series (t : ℝ≥0) (y : Config (N+1)) (E : Set (Config (N+1))) :
    KPZDirectedLandscape.TASEP.law t y E = series attempt (· ∈ E) y t := by
  have hn := Nat.succ_pos N
  have hm : MeasurableSet E := (Set.to_countable E).measurableSet
  rw [law_apply_of_pos hn t y hm,series]
  refine tsum_congr fun k => ?_
  rw [finite_probability (X := Fin k → Fin (N+1)), count, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun labels _ => ?_
  rw [law_label_vector_singleton hn]
  simp only [mem_preimage]
  by_cases h : (List.ofFn labels).foldl attempt y ∈ E
  · simpa only [ite_eq_left h, mul_one] using mass hn k t
  · simp only [ite_eq_right h,mul_zero]

variable {α : Type} [PartialOrder α] [Countable α] {D : Config (N+1) → Finset α}

omit [Countable α] in
private theorem stays (h : Tasks.Encoding attempt D) {y : Config (N+1)}
    (hy : D y = ∅) (l : List (Fin (N+1))) : D (l.foldl attempt y) = ∅ := by
  induction l generalizing y with
  | nil => exact hy
  | cons i l ih =>
    rw [List.foldl_cons]
    apply ih
    rw [h.next,hy]
    simp

/-- The probability of completing every task at or before time t. -/
theorem encoded_law (h : Tasks.Encoding attempt D) (t : ℝ≥0) (y : Config (N+1)) :
    KPZDirectedLandscape.TASEP.law t y {x | D x = ∅} = Tasks.cdf (D y) t := by
  let E := {x | D x = ∅}
  have hm : MeasurableSet E := (Set.to_countable E).measurableSet
  have hs : Recurs attempt (fun x => D x = ∅) (series attempt (· ∈ E)) := by
    apply series_recurs
    · intro z r
      rcases lt_or_ge r 0 with hr | hr
      · rw [series_negative _ _ _ hr]; exact zero_le
      let s : ℝ≥0 := ⟨r,hr⟩
      let _ := law_isProbabilityMeasure s z
      change series attempt (· ∈ E) z s ≤ 1
      rw [← law_eq_series s z E]
      exact prob_le_one
    intro z hz r hr
    let s : ℝ≥0 := ⟨r,hr⟩
    let _ := law_isProbabilityMeasure s z
    change series attempt (· ∈ E) z s = 1
    rw [← law_eq_series]
    have he : KPZDirectedLandscape.TASEP.law s z E =
        KPZDirectedLandscape.TASEP.law s z univ := by
      rw [law_apply_of_pos (Nat.succ_pos N) s z hm,
        law_apply_of_pos (Nat.succ_pos N) s z MeasurableSet.univ]
      refine tsum_congr fun k => ?_
      have he : (fun a : Fin k → Fin (N+1) => (List.ofFn a).foldl attempt z) ⁻¹' E =
          Set.univ := Set.eq_univ_of_forall fun a => stays h hz (List.ofFn a)
      rw [preimage_univ,he]
    rw [he,measure_univ]
  rw [law_eq_series,hs.unique h.recurs]

end KSZ.Unconditional.Particles

import KSZUnconditional.Renewal
import KSZUnconditional.Word
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.OfFn

/-!
# First-label decomposition of a Poissonized process

Count the words leading to a specified event. These counts depend on
the initial state and the word length but not on the time parameter.
-/

open MeasureTheory
open scoped ENNReal Classical
noncomputable section
namespace KSZ.Unconditional.Clocks

variable {Y : Type} {N : ℕ}

def count (step : Y → Fin (N+1) → Y) (hit : Y → Prop) (y : Y) (k : ℕ) : ℝ≥0∞ :=
  ∑ a : Fin k → Fin (N+1), if hit ((List.ofFn a).foldl step y) then 1 else 0

def series (step : Y → Fin (N+1) → Y) (hit : Y → Prop) (y : Y) (t : ℝ) : ℝ≥0∞ :=
  ∑' k, word (N+1) k t * count step hit y k

variable (step : Y → Fin (N+1) → Y) (hit : Y → Prop) (y : Y)

theorem count_succ (k : ℕ) :
    count step hit y (k+1) = ∑ i, count step hit (step y i) k := by
  unfold count
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => Fin (N+1))),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
  simp [Fin.consEquiv_apply,List.ofFn_succ]

theorem advance_series {t : ℝ} (ht : 0 ≤ t) :
    advance N (series step hit y) t =
      ∑' k, word (N+1) (k+1) t * count step hit y k := by
  unfold advance series
  simp_rw [← ENNReal.tsum_mul_left,← mul_assoc]
  have hm (k : ℕ) : Measurable (fun s => survival s ^ N * word (N+1) k (t-s)) := by
    exact (show Measurable (fun s : ℝ => survival s ^ N) by unfold survival; fun_prop).mul
      ((word_meas _ _).comp (measurable_const.sub measurable_id))
  rw [lintegral_tsum (fun k => ((hm k).mul_const _).aemeasurable)]
  refine tsum_congr fun k => ?_
  rw [lintegral_mul_const _ (hm k),word_step _ _ ht]

theorem series_step (hy : ¬ hit y) {t : ℝ} (ht : 0 ≤ t) :
    series step hit y t = ∑ i, advance N (series step hit (step y i)) t := by
  have hzero : count step hit y 0 = 0 := by simp [count,hy]
  simp_rw [advance_series _ _ _ ht]
  unfold series
  rw [tsum_eq_zero_add' CompleteLattice.summable, hzero, mul_zero, zero_add]
  let a (i : Fin (N+1)) (k : ℕ) := word (N+1) (k+1) t * count step hit (step y i) k
  have he : (∑ i, ∑' k, a i k) = ∑' k, ∑ i, a i k := by
    simpa only [tsum_fintype] using (tsum_comm (f := a))
  refine Eq.trans ?_ he.symm
  exact tsum_congr fun k => by simp only [a,count_succ,Finset.mul_sum]

theorem series_negative {t : ℝ} (ht : t < 0) : series step hit y t = 0 := by
  simp [series,word,ht.not_ge]

theorem series_recurs
    (hprob : ∀ z t, series step hit z t ≤ 1)
    (hfull : ∀ z, hit z → ∀ t, 0 ≤ t → series step hit z t = 1) :
    Recurs step hit (series step hit) :=
  ⟨hprob,fun z _ ht => series_negative step hit z ht,hfull,
    fun z hz _ ht => series_step step hit z hz ht⟩

end KSZ.Unconditional.Clocks

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter Topology

/-!
# Linear interpolation with continuous parameter dependence

On the open interval of radius one about a station, the interpolant is
a continuous combination of the value at the station and its two slopes.
This expression also covers points directly over the station.
-/

noncomputable section
namespace KSZ.Model

def lin (f : ℤ → ℝ) (x : ℝ) : ℝ :=
  f ⌊x⌋ + (x - (⌊x⌋ : ℝ)) * (f (⌊x⌋+1) - f ⌊x⌋)

theorem lin_at (f : ℤ → ℝ) (k : ℤ) : lin f k = f k := by
  simp [lin]

theorem lin_local (f : ℤ → ℝ) (k : ℤ) {x : ℝ}
    (hl : (k : ℝ) - 1 < x) (hr : x < (k : ℝ) + 1) :
    lin f x = f k + max (x - k) 0 * (f (k+1) - f k) +
      min (x - k) 0 * (f k - f (k-1)) := by
  unfold lin
  by_cases h : (k : ℝ) ≤ x
  · rw [Int.floor_eq_iff.mpr ⟨h, hr⟩, max_eq_left (sub_nonneg.mpr h),
      min_eq_right (sub_nonneg.mpr h), zero_mul, add_zero]
  · have h' : ⌊x⌋ = k-1 := by
      rw [Int.floor_eq_iff, Int.cast_sub, Int.cast_one]
      exact ⟨hl.le, by linarith⟩
    have hx : x - (k : ℝ) ≤ 0 := by linarith
    rw [h', sub_add_cancel, Int.cast_sub, Int.cast_one,
      max_eq_right hx, min_eq_left hx]
    ring

theorem lin_cont {X : Type*} [TopologicalSpace X] {f : ℤ → X → ℝ} {v : X → ℝ}
    (hf : ∀ k, Continuous (f k)) (hv : Continuous v) :
    Continuous (fun z => lin (fun k => f k z) (v z)) := by
  rw [continuous_iff_continuousAt]
  intro z
  let k := ⌊v z⌋
  have ht : Continuous (fun y => v y - (k : ℝ)) := hv.sub continuous_const
  have hg : Continuous (fun y => f k y +
      max (v y - k) 0 * (f (k+1) y - f k y) +
      min (v y - k) 0 * (f k y - f (k-1) y)) :=
    ((hf k).add ((ht.max continuous_const).mul ((hf (k+1)).sub (hf k)))).add
      ((ht.min continuous_const).mul ((hf k).sub (hf (k-1))))
  have hl : (k : ℝ) - 1 < v z :=
    (sub_lt_self (k : ℝ) zero_lt_one).trans_le (Int.floor_le _)
  have hr : v z < (k : ℝ) + 1 := Int.lt_floor_add_one _
  apply hg.continuousAt.congr
  filter_upwards [(hv.tendsto z) (Ioo_mem_nhds hl hr)] with y hy
  exact (lin_local (fun i => f i y) k hy.1 hy.2).symm

end KSZ.Model

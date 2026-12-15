import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecificLimits.Basic

/-!
One-sided contact summation and comparison of integrated barrier tests.
Use n = m^36 subdivisions of a fixed slab so that the natural height
scale is a constant times m^(-12). Working along this subsequence avoids
rounding real powers. All inequalities below are intended for large m.
-/

noncomputable section
namespace KSZ

/-- Per-cell data. The probability of the minimizer landing in the enlarged
cell is root^12. The remaining variables are the two contact probabilities,
their intersection, and the expected admissible length assigned to the cell.
The powers allow for all fixed constants and subpolynomial losses. -/
structure Cells (m : ℝ) where
  size : ℕ
  count : (size : ℝ) ≤ m^25
  root : Fin size → ℝ
  root_pos : ∀ i, 0 ≤ root i
  overlap : ∑ i, (root i)^12 ≤ m
  low : Fin size → ℝ
  high : Fin size → ℝ
  joint : Fin size → ℝ
  cost : Fin size → ℝ
  high_pos : ∀ i, 0 ≤ high i
  small : ∀ i, m^19 * low i ≤ 1
  shifted : ∀ i, m^22 * high i ≤ m^23 * (root i)^11 + 1
  opposite : ∀ i, joint i ≤ low i * high i
  window : ∀ i, m^23 * cost i ≤ joint i

/-- A threshold split at root = m^(-2) substitutes for summing by Hölder. -/
theorem splitRoot {m w : ℝ} (hm : 1 ≤ m) (hw : 0 ≤ w) :
    m^23 * w^11 ≤ m + m^25 * w^12 := by
  have hm0 : 0 ≤ m := by linarith
  by_cases h : m^2 * w ≤ 1
  · have hb : (m^2 * w)^11 ≤ (1:ℝ)^11 :=
      pow_le_pow_left₀ (mul_nonneg (sq_nonneg m) hw) h 11
    calc
      _ = m * (m^2 * w)^11 := by ring
      _ ≤ m * 1^11 := mul_le_mul_of_nonneg_left hb hm0
      _ ≤ _ := by
        rw [one_pow, mul_one]
        exact le_add_of_nonneg_right (mul_nonneg (pow_nonneg hm0 _) (pow_nonneg hw _))
  · calc
      _ ≤ m^23 * w^11 * (m^2 * w) :=
        le_mul_of_one_le_right (mul_nonneg (pow_nonneg hm0 _) (pow_nonneg hw _)) (le_of_not_ge h)
      _ = m^25 * w^12 := by ring
      _ ≤ _ := le_add_of_nonneg_left hm0

/-- The expected contribution of all close cells is at most 3 m^(-38),
uniformly in the position of the short slab in the telescope. -/
theorem Cells.bound {m : ℝ} (d : Cells m) (hm : 1 ≤ m) :
    m^38 * (∑ i, d.cost i) ≤ 3 := by
  have hm0 : 0 < m := by linarith
  have p (n : ℕ) : 0 ≤ m^n := pow_nonneg hm0.le _
  have hcell (i : Fin d.size) : m^64 * d.cost i ≤ 1 + m + m^25 * (d.root i)^12 := by
    calc
      _ = m^22 * (m^19 * (m^23 * d.cost i)) := by ring
      _ ≤ m^22 * (m^19 * (d.low i * d.high i)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          ((d.window i).trans (d.opposite i)) (p _)) (p _)
      _ = m^22 * ((m^19 * d.low i) * d.high i) := by ring
      _ ≤ m^22 * (1 * d.high i) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (d.small i) (d.high_pos i)) (p _)
      _ ≤ m^23 * (d.root i)^11 + 1 := by rw [one_mul]; exact d.shifted i
      _ ≤ _ := by linarith [splitRoot hm (d.root_pos i)]
  apply le_of_mul_le_mul_left _ (pow_pos hm0 26)
  calc
    _ = ∑ i, m^64 * d.cost i := by rw [← Finset.mul_sum]; ring
    _ ≤ ∑ i, (1 + m + m^25 * (d.root i)^12) := Finset.sum_le_sum fun i _ => hcell i
    _ = d.size * (1 + m) + m^25 * ∑ i, (d.root i)^12 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp
      ring
    _ ≤ m^25 * (1 + m) + m^25 * m :=
      add_le_add (mul_le_mul_of_nonneg_right d.count (by linarith))
        (mul_le_mul_of_nonneg_left d.overlap (p _))
    _ ≤ m^26 * 3 := by
      have hb := mul_le_mul_of_nonneg_left hm (p 25)
      linarith

/-- Contributions of both models, plus one remainder for localization,
discretization and the separated comparison. -/
structure Step (m x y : ℝ) where
  left : Cells m
  right : Cells m
  rest : ℝ
  negligible : m^38 * rest ≤ 1
  comparison : |x-y| ≤ ∑ i, left.cost i + ∑ i, right.cost i + rest

theorem Step.bound {m x y : ℝ} (s : Step m x y) (hm : 1 ≤ m) :
    m^38 * |x-y| ≤ 7 := by
  have h := mul_le_mul_of_nonneg_left s.comparison (pow_nonneg (by linarith : 0 ≤ m) 38)
  linarith [s.left.bound hm, s.right.bound hm, s.negligible]

/-- Sequence of hybrid expectations for n = m^36 steps. -/
structure Hybrid (m : ℕ) (a b : ℝ) where
  value : ℕ → ℝ
  first : value 0 = a
  last : value (m^36) = b
  adjacent : ∀ j < m^36, Step m (value j) (value (j+1))

theorem Hybrid.bound {m : ℕ} {a b : ℝ} (h : Hybrid m a b) (hm : 1 ≤ (m : ℝ)) :
    (m : ℝ)^2 * |a - b| ≤ 7 := by
  have hm0 : 0 < (m : ℝ) := by linarith
  have hsum (k : ℕ) (hk : k ≤ m^36) :
      (m : ℝ)^38 * |h.value 0 - h.value k| ≤ k * (7 : ℝ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h₁ := ih (Nat.le_of_succ_le hk)
      have h₂ := (h.adjacent k hk).bound hm
      have h₃ := mul_le_mul_of_nonneg_left
        (abs_sub_le (h.value 0) (h.value k) (h.value (k+1))) (pow_nonneg hm0.le 38)
      rw [Nat.cast_succ]
      linarith
  have hh := hsum (m^36) le_rfl
  rw [h.first, h.last, Nat.cast_pow] at hh
  apply le_of_mul_le_mul_left _ (pow_pos hm0 36)
  rw [← mul_assoc, ← pow_add]
  exact hh

/-- A smoothed test may require a large threshold depending on its density.
No uniform estimate as the support shrinks is used. -/
def Comparable (a b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a' b' : ℝ, |a-a'| ≤ ε ∧ |b-b'| ≤ ε ∧
    ∃ M : ℕ, ∀ m ≥ M, Nonempty (Hybrid m a' b')

theorem equal_smoothed {a b : ℝ} (M : ℕ)
    (h : ∀ m ≥ M, Nonempty (Hybrid m a b)) : a = b := by
  by_contra hne
  have hp : 0 < |a-b| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨m,hm⟩ := exists_nat_gt (max (M : ℝ) (max 1 (7 / |a-b|)))
  obtain ⟨hmM,hm'⟩ := max_lt_iff.mp hm
  obtain ⟨hm1,hm7⟩ := max_lt_iff.mp hm'
  obtain ⟨d⟩ := h m (by exact_mod_cast hmM.le)
  have hs := d.bound hm1.le
  have hs' : (m : ℝ) * |a-b| ≤ (m : ℝ)^2 * |a-b| :=
    mul_le_mul_of_nonneg_right (by nlinarith : (m : ℝ) ≤ (m : ℝ)^2) hp.le
  linarith [(div_lt_iff₀ hp).mp hm7]

theorem Comparable.eq {a b : ℝ} (h : Comparable a b) : a = b := by
  by_contra hne
  have hp : 0 < |a-b| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨a', b', ha, hb, M, hM⟩ := h (|a-b| / 3) (by linarith)
  have he := equal_smoothed M hM
  rw [he] at ha
  rw [abs_sub_comm] at hb
  linarith [abs_sub_le a b' b]

end KSZ

import KSZ.Counting

/-!
# Overlap of enlarged contact cells

A count in the integer index interval bounds the sum of indicators,
including points on the shared boundaries of closed cells.
-/

open Set
noncomputable section
namespace KSZ

/-- The indicator count for a point z can include both end cells of the
range of admissible indices. In particular the bound still holds at
shared cell endpoints and for the empty family. -/
theorem cover_cells (n : ℕ) (a δ η : ℝ) (hδ : 0 < δ) (z : ℝ) :
    ∑ i : Fin n, (Icc (a + (i.val : ℝ)*δ - η^2)
      (a + ((i.val : ℝ)+1)*δ + η^2)).indicator (fun _ => (1 : ℝ)) z ≤
        2 + 2 * η^2 / δ := by
  classical
  let D (i : Fin n) := Icc (a + (i.val : ℝ)*δ - η^2) (a + ((i.val : ℝ)+1)*δ + η^2)
  let S := Finset.univ.filter fun i : Fin n => z ∈ D i
  have eq : (∑ i : Fin n, (D i).indicator (fun _ => (1 : ℝ)) z) = (S.card : ℝ) := by
    simp only [Set.indicator, Finset.sum_boole, S]
  change (∑ i : Fin n, (D i).indicator (fun _ => (1 : ℝ)) z) ≤ _
  rw [eq]
  by_cases h : S.Nonempty
  · let i := S.min' h
    let j := S.max' h
    have hi : z ∈ D i := (Finset.mem_filter.mp (S.min'_mem h)).2
    have hj : z ∈ D j := (Finset.mem_filter.mp (S.max'_mem h)).2
    have hc : S.card ≤ (Finset.Icc i.val j.val).card := by
      refine Finset.card_le_card_of_injOn Fin.val ?_ (Fin.val_injective.injOn)
      intro k hk
      exact Finset.mem_Icc.mpr ⟨S.min'_le k hk, S.le_max' k hk⟩
    rw [Nat.card_Icc] at hc
    have hij : i.val ≤ j.val := S.min'_le j (S.max'_mem h)
    have hc' : (S.card : ℝ) ≤ (j.val : ℝ) + 1 - i.val := by
      have hu : (S.card : ℝ) ≤ ((j.val + 1 - i.val : ℕ) : ℝ) := by exact_mod_cast hc
      rw [Nat.cast_sub (by omega : i.val ≤ j.val + 1), Nat.cast_add, Nat.cast_one] at hu
      exact hu
    refine hc'.trans ?_
    rw [← sub_le_iff_le_add', le_div_iff₀ hδ]
    unfold D at hi hj
    linarith [hi.2, hj.1]
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty, Nat.cast_zero]
    positivity

/-- With cell width at least ρ²/2 and enlargement (ρr)² the overlap
is at most 2 + 4r², uniformly in the interval and the number of cells. -/
theorem cover_cells_scale (n : ℕ) (a δ ρ r : ℝ) (hρ : 0 < ρ) (hδ : ρ^2/2 ≤ δ) (z : ℝ) :
    ∑ i : Fin n, (Icc (a + (i.val : ℝ)*δ - (ρ*r)^2)
      (a + ((i.val : ℝ)+1)*δ + (ρ*r)^2)).indicator (fun _ => (1 : ℝ)) z ≤
        2 + 4*r^2 := by
  have hp : 0 < δ := (half_pos (pow_pos hρ 2)).trans_le hδ
  refine (cover_cells n a δ (ρ*r) hp z).trans (add_le_add le_rfl ?_)
  rw [div_le_iff₀ hp]
  linarith [mul_le_mul_of_nonneg_right hδ (sq_nonneg r)]

end KSZ

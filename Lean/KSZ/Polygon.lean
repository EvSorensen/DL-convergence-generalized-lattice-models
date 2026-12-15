import KSZ.PolygonProjection

/-!
# Polygon translations of two-sided Brownian motion

The second spatial differences of the Brownian covariance kernel are
triangular hats with a correction at the origin. For a pinned polygon
the correction vanishes. A finite sum realizes every required shift.
-/

noncomputable section
namespace KSZ

/-- The second difference of the absolute value is a triangular hat. -/
private theorem second_abs {δ : ℝ} (hδ : 0 < δ) (y : ℝ) :
    |y - δ| + |y + δ| - 2 * |y| = 2 * max (δ - |y|) 0 := by
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy, abs_of_nonneg (add_nonneg hy hδ.le)]
    rcases le_total y δ with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
      ring
  · rw [abs_of_nonpos hy, abs_of_nonpos (by linarith : y - δ ≤ 0)]
    rcases le_total 0 (y + δ) with h | h
    · rw [abs_of_nonneg h, max_eq_left (by linarith : 0 ≤ δ - -y)]
      ring
    · rw [abs_of_nonpos h, max_eq_right (by linarith : δ - -y ≤ 0)]
      ring

/-- The covariance kernel contains a linear correction enforcing the pin.
The second difference therefore subtracts the value of the hat at zero. -/
private theorem second_section {δ : ℝ} (hδ : 0 < δ) (z x : ℝ) :
    2 * covarianceSection z x - covarianceSection (z-δ) x - covarianceSection (z+δ) x =
    2 * (max (δ - |z-x|) 0 - max (δ - |z|) 0) := by
  simp only [show ∀ u : ℝ, covarianceSection u x = |u| + |x| - |u-x| from fun _ => rfl]
  rw [show z - δ - x = z - x - δ by ring, show z + δ - x = z - x + δ by ring]
  linarith [second_abs hδ (z-x), second_abs hδ z]

private def hatShift (δ : ℝ) (a : ℤ → ℝ) (i : ℤ) : Profile :=
  let z := (i : ℝ) * δ
  (a i / δ) • covarianceSection z +
    (-a i / (2*δ)) • covarianceSection (z-δ) +
    (-a i / (2*δ)) • covarianceSection (z+δ)

private theorem hatShift_apply {δ : ℝ} (hδ : 0 < δ) {a : ℤ → ℝ} (ha : a 0 = 0)
    (i : ℤ) (x : ℝ) :
    hatShift δ a i x = a i * max (1 - |(i : ℝ) - x/δ|) 0 := by
  by_cases h0 : i = 0
  · simp [hatShift, h0, ha]
  have hi : 1 ≤ |(i : ℝ)| := by
    have hp : (0 : ℤ) < |i| := abs_pos.mpr h0
    have hi' : (1 : ℤ) ≤ |i| := by omega
    exact_mod_cast hi'
  have hz : max (δ - |(i : ℝ) * δ|) 0 = 0 := by
    rw [abs_mul, abs_of_pos hδ]
    exact max_eq_right (sub_nonpos.mpr (le_mul_of_one_le_left hδ.le hi))
  have hs : max (δ - |(i : ℝ) * δ - x|) 0 = δ * max (1 - |(i : ℝ) - x/δ|) 0 := by
    rw [mul_max_of_nonneg _ _ hδ.le, mul_zero, mul_sub, mul_one,
      ← abs_of_pos hδ, ← abs_mul]
    simp only [abs_of_pos hδ, mul_sub, mul_div_cancel₀ _ hδ.ne', mul_comm δ (i : ℝ)]
  have h := second_section hδ ((i : ℝ)*δ) x
  rw [hs, hz, sub_zero] at h
  let z := (i : ℝ) * δ
  change (a i / δ) * covarianceSection z x +
    (-a i / (2*δ)) * covarianceSection (z-δ) x +
    (-a i / (2*δ)) * covarianceSection (z+δ) x = _
  suffices ∀ A B C D : ℝ, 2*A-B-C = 2*(δ*D) →
      a i / δ * A + -a i / (2*δ) * B + -a i / (2*δ) * C = a i * D by
    exact this _ _ _ _ h
  intro A B C D h'
  field_simp
  linear_combination a i * h'

/-- Only the two hats on the interval containing u contribute. -/
private theorem hat_sum (a : ℤ → ℝ) (s : Finset ℤ) (hs : ∀ i, i ∉ s → a i = 0) (u : ℝ) :
    ∑ i ∈ s, a i * max (1 - |(i : ℝ) - u|) 0 = Model.lin a u := by
  let k := ⌊u⌋
  let t : Finset ℤ := {k, k+1}
  let f (i : ℤ) := a i * max (1 - |(i : ℝ) - u|) 0
  have h₁ : (∑ i ∈ s, f i) = ∑ i ∈ s ∪ t, f i :=
    Finset.sum_subset Finset.subset_union_left fun i _ hi => by simp [f, hs i hi]
  have hL : (k : ℝ) ≤ u := Int.floor_le _
  have hU : u < (k : ℝ)+1 := Int.lt_floor_add_one _
  have h₂ : (∑ i ∈ t, f i) = ∑ i ∈ s ∪ t, f i := by
    refine Finset.sum_subset Finset.subset_union_right fun i _ hi => ?_
    have he : 1 ≤ |(i : ℝ)-u| := by
      simp only [t, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rcases (show i+1 ≤ k ∨ k+2 ≤ i by omega) with h | h
      · have hr : (i : ℝ)+1 ≤ k := by exact_mod_cast h
        linarith [neg_le_abs ((i : ℝ)-u)]
      · have hr : (k : ℝ)+2 ≤ i := by exact_mod_cast h
        linarith [le_abs_self ((i : ℝ)-u)]
    simp [f, max_eq_right (sub_nonpos.mpr he)]
  have h₃ : (∑ i ∈ t, f i) = f k + f (k+1) :=
    Finset.sum_pair (show k ≠ k+1 by omega)
  exact (h₁.trans h₂.symm).trans (h₃.trans (by
    dsimp [f]
    rw [Int.cast_add, Int.cast_one, abs_of_nonpos (sub_nonpos.mpr hL),
      abs_of_nonneg (sub_nonneg.mpr hU.le), max_eq_left (by linarith : 0 ≤ 1 - -((k : ℝ)-u)),
      max_eq_left (by linarith : 0 ≤ 1 - ((k : ℝ)+1-u))]
    dsimp only [k, Model.lin]
    ring))

/-- A compactly supported polygon pinned at zero is a finite sum of shifts
by Brownian covariance sections. -/
theorem TwoSided.polygon {W : ProfileLaw} (hw : TwoSided W) : PolygonAC W := by
  intro δ hδ a ha hs
  obtain ⟨R, hR⟩ := hs
  obtain ⟨N, hN⟩ := exists_nat_gt R
  let s := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hfin (i : ℤ) (hi : i ∉ s) : a i = 0 := by
    apply hR
    by_contra! h
    have hf : |i| ≤ (N : ℤ) := by exact_mod_cast (h.trans hN.le)
    exact hi (Finset.mem_Icc.mpr (abs_le.mp hf))
  have he : KSZ.polygon δ a = ∑ i ∈ s, hatShift δ a i := by
    ext x
    rw [ContinuousMap.sum_apply]
    simp only [hatShift_apply hδ ha]
    exact (hat_sum a s hfin (x/δ)).symm
  rw [he]
  apply ShiftAC.sum
  intro i
  exact ((hw.covarianceShift _ _).add (hw.covarianceShift _ _)).add (hw.covarianceShift _ _)

end KSZ

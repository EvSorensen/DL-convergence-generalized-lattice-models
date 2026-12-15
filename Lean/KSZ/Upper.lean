import KSZ.Forms

/-!
# Upper composition bound on the lattice

A supporting form at the full endpoint update gives a simultaneous upper
bound by contributions through all intermediate sites. The proof uses
zero extension on the two sides of each forward cone.
-/

noncomputable section
namespace KSZ.Model

variable {b : Boundary} {r : Rule} {γ : ℝ} {ω : Noise}
  (ev : ∀ (p : Site) (t : ℕ) (i : ℤ),
    Evaluates b r γ (ω (point p (t+1) i)) (Z r γ ω p t (i-1)) (Z r γ ω p t i)
      (Z r γ ω p (t+1) i))

include ev in
/-- Split at layer t. The form optimal for the full update is admissible for
each restricted update since both see exactly the same mark. -/
theorem Z_upper (p : Site) (t s : ℕ) (i : ℤ) :
    Z r γ ω p (t+s) i ≤ ∑ j ∈ Finset.range (t+1),
      Z r γ ω p t j * Z r γ ω (point p t j) s (i-j) := by
  induction s generalizing i with
  | zero =>
    by_cases hi : 0 ≤ i ∧ i ≤ t
    · have hmem : i.toNat ∈ Finset.range (t+1) := Finset.mem_range.mpr (by omega)
      calc
        Z r γ ω p (t+0) i =
            Z r γ ω p t i.toNat * Z r γ ω (point p t i.toNat) 0 (i - i.toNat) := by
              simp [Int.toNat_of_nonneg hi.1, Z_zero]
        _ ≤ _ := Finset.single_le_sum
          (f := fun j : ℕ => Z r γ ω p t j * Z r γ ω (point p t j) 0 (i-j))
          (fun _ _ => mul_nonneg (Z_nonneg _ _ _ _ _ _) (Z_nonneg _ _ _ _ _ _)) hmem
    · have hz : Z r γ ω p (t+0) i = 0 := by simp [Z, hi]
      rw [hz]
      exact Finset.sum_nonneg fun _ _ => mul_nonneg
        (Z_nonneg _ _ _ _ _ _) (Z_nonneg _ _ _ _ _ _)
  | succ s ih =>
    obtain ⟨c, d, hcd, he⟩ := (ev p (t+s) i).2
    rw [← Nat.add_assoc, ← he]
    refine (add_le_add (mul_le_mul_of_nonneg_left (ih (i-1)) hcd.west)
      (mul_le_mul_of_nonneg_left (ih i) hcd.south)).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have hmark : point (point p t j) (s+1) (i-j) = point p (t+s+1) i := by
      rw [point_add, ← Nat.add_assoc, add_sub_cancel]
    have hminor := (ev (point p t j) s (i-j)).1
    rw [hmark] at hminor
    rw [show i - 1 - (j : ℤ) = i - j - 1 by omega, mul_left_comm c, mul_left_comm d,
      ← mul_add]
    exact mul_le_mul_of_nonneg_left (hminor c d hcd) (Z_nonneg _ _ _ _ _ _)

private theorem Z_reachable (r : Rule) (γ : ℝ) (ω : Noise) (p : Site)
    {t i : ℕ} (hi : i ≤ t) :
    Z r γ ω p t i = Real.exp (γ * height r ω p t i) := by
  simp [Z, hi]

include ev in
/-- A maximizing summand is positive for a reachable endpoint. Thus it
gives a feasible intermediate site, with logarithmic error in height. -/
theorem height_upper (hγ : 0 < γ) (p : Site) (t s i : ℕ) (hi : i ≤ t+s) :
    ∃ j : ℕ, j ≤ t ∧ j ≤ i ∧ i-j ≤ s ∧ height r ω p (t+s) i ≤
      height r ω p t j + height r ω (point p t j) s (i-j) + Real.log ((t : ℝ)+1) / γ := by
  let f (j : ℕ) := Z r γ ω p t j * Z r γ ω (point p t j) s ((i : ℤ) - j)
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.range (t+1)) f
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  have hjt : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hub := (Z_upper ev p t s i).trans
    (Finset.sum_le_card_nsmul _ f (f j) hmax)
  rw [Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
    Z_reachable _ _ _ _ hi] at hub
  have ht : 0 < (t : ℝ) + 1 := by positivity
  have hp : 0 < f j := (mul_pos_iff_of_pos_left ht).mp ((Real.exp_pos _).trans_le hub)
  have hcone : 0 ≤ (i : ℤ) - j ∧ (i : ℤ) - j ≤ s := by
    by_contra hn
    have hz : Z r γ ω (point p t j) s ((i : ℤ)-j) = 0 := ite_eq_right hn
    simp [f, hz] at hp
  have hji : j ≤ i := by omega
  have hjs : i-j ≤ s := by omega
  refine ⟨j, hjt, hji, hjs, ?_⟩
  have hlog := Real.log_le_log (Real.exp_pos _) hub
  rw [Real.log_exp, Real.log_mul ht.ne' hp.ne'] at hlog
  unfold f at hlog
  rw [← Nat.cast_sub hji, Z_reachable _ _ _ _ hjt, Z_reachable _ _ _ _ hjs,
    ← Real.exp_add, Real.log_exp] at hlog
  apply (mul_le_mul_iff_right₀ hγ).mp
  rw [mul_add, mul_div_cancel₀ _ hγ.ne', mul_add]
  exact hlog.trans_eq (add_comm _ _)

end KSZ.Model

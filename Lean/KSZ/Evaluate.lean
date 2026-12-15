import KSZ.Forms
import KSZ.Minorant

/-!
# Attainment for every actual lattice update

At an interior site a supporting form realizes the full exponentiated
height and bounds every competing field, even a field with a missing
predecessor. The two pure forms handle the axes and unreachable sites.
-/
open MeasureTheory
noncomputable section
namespace KSZ.Model

variable {b : Boundary} {r : Rule} {γ u : ℝ} {ω : Noise}

theorem GoodMark.interior (hu : GoodMark b r u) (h : b.PC r) (hg : Rate b r γ)
    {a d : ℝ} (hv : d-a ∈ b.I) :
    Evaluates b r γ u (Real.exp (γ*a)) (Real.exp (γ*d))
      (Real.exp (γ*(a + r.θ u (d-a)))) := by
  have eq (c e : ℝ) :
      c * Real.exp (γ*a) + e * Real.exp (γ*d) =
      Real.exp (γ*a) * (c + e * Real.exp (γ*(d-a))) := by
    have hh : Real.exp (γ*a) * Real.exp (γ*(d-a)) = Real.exp (γ*d) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [mul_add (Real.exp _),mul_left_comm (Real.exp _) e, hh,mul_comm c]
  rw [mul_add,Real.exp_add]
  constructor
  · intro c e hm
    rw [eq]
    exact mul_le_mul_of_nonneg_left (hm.bulk _ hv) (Real.exp_pos _).le
  · obtain ⟨c,e,hc,he,ht,hf⟩ := h.minorant hg.pos hu.inside hv (hg.convex u hu.inside)
    exact ⟨c,e,Minor.from_bulk hg.pos hu.a hu.d hc he hf, by rw [eq,ht]⟩

/-- Simultaneous update identity for every source and station. -/
theorem evaluation (h : b.PC r) (hg : Rate b r γ)
    (hv : Gradients b r ω) (hm : Marks b r ω) (p : Site) (t : ℕ) (i : ℤ) :
    Evaluates b r γ (ω (point p (t+1) i))
      (Z r γ ω p t (i-1)) (Z r γ ω p t i) (Z r γ ω p (t+1) i) := by
  have hu := hm.good (point p (t+1) i)
  by_cases hi : 0 ≤ i ∧ i ≤ ↑(t+1:ℕ)
  · let n := i.toNat
    have hin : i = (n:ℤ) := by dsimp [n]; omega
    rw [hin] at hu ⊢
    have hn : n ≤ t+1 := by omega
    have hq : point p (t+1) n =
        (p.1 + n, p.2 + ((t+1:ℕ):ℤ) - n) := rfl
    unfold Z
    rw [ite_eq_left (show 0 ≤ (n:ℤ) ∧ (n:ℤ) ≤ ↑(t+1:ℕ) by omega),
      Int.toNat_natCast,height,← hq]
    by_cases h₀ : n = 0
    · rw [ite_eq_left h₀,ite_eq_right (show ¬ (0 ≤ (n:ℤ)-1 ∧ (n:ℤ)-1 ≤ t) by omega),
        ite_eq_left (show 0 ≤ (n:ℤ) ∧ (n:ℤ) ≤ t by omega),
        mul_add,Real.exp_add]
      rw [h₀] at hu ⊢
      exact hu.vertical hg (Real.exp_pos _).le
    rw [ite_eq_right h₀,
      ite_eq_left (show 0 ≤ (n:ℤ)-1 ∧ (n:ℤ)-1 ≤ t by omega),
      show ((n:ℤ)-1).toNat = n-1 by omega]
    by_cases h₁ : n = t+1
    · rw [ite_eq_left h₁,ite_eq_right (show ¬ (0 ≤ (n:ℤ) ∧ (n:ℤ) ≤ t) by omega),
        show n-1 = t by omega,mul_add,Real.exp_add]
      exact hu.horizontal hg (Real.exp_pos _).le
    rw [ite_eq_right h₁,ite_eq_left (show 0 ≤ (n:ℤ) ∧ (n:ℤ) ≤ t by omega)]
    exact hu.interior h hg (hv p t n (by omega) (by omega))
  · unfold Z
    rw [ite_eq_right (show ¬ (0 ≤ i-1 ∧ i-1 ≤ t) by omega),
      ite_eq_right (show ¬ (0 ≤ i ∧ i ≤ t) by omega), ite_eq_right hi]
    exact hu.zero hg

end KSZ.Model

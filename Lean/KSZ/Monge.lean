import KSZ.Lower
import KSZ.Curvature

/-!
# Monge inequality on the common feasible interval

The horizontal difference across two adjacent outputs splits at their
shared predecessor. The west increment at the right output is increasing
in the incoming spatial difference. The south increment at the left
output is decreasing in that difference. The edge infima give the same
comparison when a parent is absent.
-/
open MeasureTheory
noncomputable section
namespace KSZ.Model

variable {b : Boundary} {r : Rule} {ω : Noise}

private theorem update (r : Rule) (ω : Noise) (p : Site) (t i : ℕ) :
    height r ω p (t+1) i =
      if i = 0 then height r ω p t 0 + r.b (ω (arrive p (t+1) i))
      else if i = t+1 then height r ω p t t + r.a (ω (arrive p (t+1) i))
      else height r ω p t (i-1) + r.θ (ω (arrive p (t+1) i))
        (height r ω p t i - height r ω p t (i-1)) := by
  rw [height]
  rfl

/-- Compare adjacent spatial differences at a common pair of sites.
The sources are separated by d horizontal steps on the same layer. -/
theorem height_interlace (h : b.PC r) (hg : Gradients b r ω) (hm : Marks b r ω)
    (p q : Site) (d : ℕ) (hs : ∀ t j, arrive p t (d+j) = arrive q t j)
    (t j : ℕ) (hj : d+j+1 ≤ t) :
    height r ω p t (d+j+1) - height r ω p t (d+j) ≤
      height r ω q t (j+1) - height r ω q t j := by
  induction t generalizing j with
  | zero => omega
  | succ t ih =>
    have hw : height r ω p (t+1) (d+j+1) - height r ω p t (d+j) ≤
        height r ω q (t+1) (j+1) - height r ω q t j := by
      have he : arrive p (t+1) (d+j+1) = arrive q (t+1) (j+1) := hs _ (j+1)
      by_cases ht : d+j = t
      · have hw := west_le hg hm q t (j+1) (by omega) (by omega)
        rw [update r ω p,ite_eq_right (by omega : d+j+1 ≠ 0),
          ite_eq_left (by omega : d+j+1 = t+1),he,ht]
        rw [Nat.add_sub_cancel] at hw
        linarith
      · have h₁ := hg p t (d+j+1) (by omega) (by omega)
        have h₂ := hg q t (j+1) (by omega) (by omega)
        have hθ := (h.monoLip _ (hm (arrive q (t+1) (j+1))).1 _ h₁ _ h₂
          (ih j (by omega))).1
        rw [update r ω p,ite_eq_right (by omega : d+j+1 ≠ 0),
          ite_eq_right (by omega : d+j+1 ≠ t+1),he,
          update r ω q,ite_eq_right (by omega : j+1 ≠ 0),
          ite_eq_right (by omega : j+1 ≠ t+1)]
        simp only [Nat.add_sub_cancel] at hθ ⊢
        linarith
    have hv : height r ω q (t+1) j - height r ω q t j ≤
        height r ω p (t+1) (d+j) - height r ω p t (d+j) := by
      by_cases h0 : j = 0
      · subst j
        have hv := south_le hg hm p t (d+0) (by omega)
        rw [hs] at hv
        rw [update r ω q,ite_eq_left rfl]
        linarith
      · have h₁ := hg p t (d+j) (by omega) (by omega)
        have h₂ := hg q t j (by omega) (by omega)
        have hi := ih (j-1) (by omega)
        rw [show d+(j-1)+1 = d+j by omega,show d+(j-1) = d+j-1 by omega,
          show j-1+1 = j by omega] at hi
        have hθ := (h.monoLip _ (hm (arrive q (t+1) j)).1 _ h₁ _ h₂ hi).2
        rw [update r ω p,ite_eq_right (by omega : d+j ≠ 0),
          ite_eq_right (by omega : d+j ≠ t+1),hs,
          update r ω q,ite_eq_right h0,ite_eq_right (by omega : j ≠ t+1)]
        linarith
    linarith

/-- Telescoping preserves the comparison across any two common targets. -/
theorem height_monge (h : b.PC r) (hg : Gradients b r ω) (hm : Marks b r ω)
    (p q : Site) (d : ℕ) (hs : ∀ t j, arrive p t (d+j) = arrive q t j)
    (t j j' : ℕ) (hj : j ≤ j') (ht : d+j' ≤ t) :
    height r ω p t (d+j') + height r ω q t j ≤
      height r ω p t (d+j) + height r ω q t j' := by
  induction j' with
  | zero =>
    have he : j = 0 := by omega
    rw [he]
  | succ j' ih =>
    rcases hj.eq_or_lt with he|hl
    · rw [he]
    · have hw := height_interlace h hg hm p q d hs t j' (by omega)
      rw [← Nat.add_assoc]
      linarith [ih (by omega) (by omega)]

/-- The affine centering cancels in the four-point inequality. -/
theorem grid_monge_pointwise (h : b.PC r) (hg : Gradients b r ω) (hm : Marks b r ω)
    (c : Scales) (n : ℕ) (k i i' l j j' : ℤ) (hi : i ≤ i') (hj : j ≤ j')
    (h₁ : i' ≤ j) (h₂ : k-i ≤ l-j') :
    grid r c n ω k i l j' + grid r c n ω k i' l j ≤
      grid r c n ω k i l j + grid r c n ω k i' l j' := by
  have hs (t z : ℕ) : arrive (i,k-i) t ((i'-i).toNat+z) = arrive (i',k-i') t z := by
    ext <;> simp only [arrive] <;> omega
  have hx := height_monge h hg hm (i,k-i) (i',k-i') (i'-i).toNat hs (l-k).toNat
    (j-i').toNat (j'-i').toNat (by omega) (by omega)
  rw [show (i'-i).toNat + (j'-i').toNat = (j'-i).toNat by omega,
    show (i'-i).toNat + (j-i').toNat = (j-i).toNat by omega] at hx
  have hn : 0 < N n := by unfold N; positivity
  have hd : 0 < vertical c n := mul_pos c.ha (Real.rpow_pos_of_pos hn _)
  simp only [grid,ite_eq_left (by omega : i ≤ j' ∧ k-i ≤ l-j'),
    ite_eq_left (by omega : i' ≤ j ∧ k-i' ≤ l-j),
    ite_eq_left (by omega : i ≤ j ∧ k-i ≤ l-j),
    ite_eq_left (by omega : i' ≤ j' ∧ k-i' ≤ l-j')]
  rw [← add_div,← add_div]
  apply div_le_div_of_nonneg_right _ hd.le
  push_cast
  linarith

/-- A common event for all mesh sizes and all ordered feasible endpoints. -/
theorem grid_monge (b : Boundary) (r : Rule) (e : Environment) (h : b.PC r) :
    ∀ᵐ ω ∂(e.law : Measure Noise), ∀ (n : ℕ) (k i i' l j j' : ℤ),
      i ≤ i' → j ≤ j' → i' ≤ j → k-i ≤ l-j' →
        grid r (b.pcScales h) n ω k i l j' + grid r (b.pcScales h) n ω k i' l j ≤
          grid r (b.pcScales h) n ω k i l j + grid r (b.pcScales h) n ω k i' l j' := by
  filter_upwards [valid_of_PC b r e h, marks_ae b r e h] with ω hg hm
  exact grid_monge_pointwise h hg hm (b.pcScales h)

end KSZ.Model

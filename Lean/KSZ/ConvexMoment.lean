import Mathlib.Analysis.Convex.Function
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A strict quadratic moment inequality

Only the two moment cancellations and
convexity on a set of full measure enter the proof. The endpoints of the
negative interval may coincide and the measure may have atoms there.
-/

open MeasureTheory Filter Set

noncomputable section
namespace KSZ

private theorem moment_signs {M : Measure ℝ} {f : ℝ → ℝ}
    (hi : Integrable f M) (hz : (∫ x, f x ∂M) = 0) (hne : ¬ f =ᵐ[M] 0) :
    ¬ ((∀ᵐ x ∂M, 0 ≤ f x) ∨ (∀ᵐ x ∂M, f x ≤ 0)) := by
  rintro (hp | hn)
  · exact hne ((integral_eq_zero_iff_of_nonneg_ae hp hi).mp hz)
  · have hn' : ∀ᵐ x ∂M, 0 ≤ - f x := hn.mono fun _ h => neg_nonneg.mpr h
    have hz' : (∫ x, - f x ∂M) = 0 := by rw [integral_neg, hz, neg_zero]
    have he : (fun x => - f x) =ᵐ[M] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hn' hi.neg).mp hz'
    exact hne (he.mono fun x hx => neg_eq_zero.mp hx)

/-- A function supported at one point is of constant sign, including when
the point is an atom. -/
private theorem moment_singleton {M : Measure ℝ} {f : ℝ → ℝ} (c : ℝ)
    (he : ∀ᵐ x ∂M, x = c ∨ f x = 0) :
    (∀ᵐ x ∂M, 0 ≤ f x) ∨ (∀ᵐ x ∂M, f x ≤ 0) := by
  rcases le_total 0 (f c) with hp | hn
  · exact Or.inl (he.mono fun x hx => hx.elim (fun h => h.symm ▸ hp) Eq.ge)
  · exact Or.inr (he.mono fun x hx => hx.elim (fun h => h.symm ▸ hn) Eq.le)

/-- A nonzero convex function orthogonal to the constant and linear
functions has strictly positive pairing with the quadratic monomial. -/
theorem convex_moment_pos {M : Measure ℝ} {I : Set ℝ} {g : ℝ → ℝ}
    (hI : ∀ᵐ x ∂M, x ∈ I) (hc : ConvexOn ℝ I g)
    (h₀ : Integrable g M)
    (h₁ : Integrable (fun x => x * g x) M)
    (h₂ : Integrable (fun x => x ^ 2 * g x) M)
    (hz : (∫ x, g x ∂M) = 0)
    (hlin : (∫ x, x * g x ∂M) = 0)
    (hne : ¬ g =ᵐ[M] 0) :
    0 < ∫ x, x ^ 2 * g x ∂M := by
  -- For every c, the first two cancellations force (x-c)g to have both signs.
  have hs := moment_signs h₀ hz hne
  have hshift (c : ℝ) :
      ¬ ((∀ᵐ x ∂M, 0 ≤ (x - c) * g x) ∨ (∀ᵐ x ∂M, (x - c) * g x ≤ 0)) := by
    have he : (fun x => (x - c) * g x) = fun x => x * g x - c * g x :=
      funext fun _ => sub_mul _ _ _
    have hi : Integrable (fun x => (x - c) * g x) M := by
      rw [he]
      exact h₁.sub (h₀.const_mul c)
    have hw : (∫ x, (x - c) * g x ∂M) = 0 := by
      simp only [sub_mul]
      rw [integral_sub h₁ (h₀.const_mul c), integral_const_mul, hlin, hz, mul_zero, sub_zero]
    apply moment_signs hi hw
    intro hz'
    apply hs
    apply moment_singleton c
    exact hz'.mono fun x hx => (mul_eq_zero.mp hx).imp_left sub_eq_zero.mp
  -- The strict negative sublevel set is an interval. Any positive point
  -- must bound it on one side.
  let N := {x | x ∈ I ∧ g x < 0}
  have hN : N.Nonempty := by
    by_contra hn
    exact hs (Or.inl (hI.mono fun x hx => le_of_not_gt fun h => hn ⟨x, hx, h⟩))
  obtain ⟨z, _, hgz⟩ : ∃ x ∈ I, 0 < g x := by
    by_contra hp
    exact hs (Or.inr (hI.mono fun x hx => le_of_not_gt fun h => hp ⟨x, hx, h⟩))
  have hcN : N.OrdConnected := (hc.convex_lt 0).ordConnected
  have hext (x : ℝ) (hpos : 0 < g x) :
      x ∈ lowerBounds N ∨ x ∈ upperBounds N := by
    by_cases h : x ∈ lowerBounds N
    · exact Or.inl h
    obtain ⟨y, hy, hyx⟩ : ∃ y ∈ N, y < x := by
      by_contra e
      exact h fun y hy => le_of_not_gt fun h' => e ⟨y, hy, h'⟩
    right
    intro t ht
    exact le_of_not_gt fun h' => hpos.not_ge
      (show x ∈ N from hcN.out hy ht ⟨hyx.le, h'.le⟩).2.le
  -- Excluding a one-sided negative interval uses the first moment.
  have hlo : BddBelow N := by
    by_contra e
    have hup (x : ℝ) (hp : 0 < g x) : x ∈ upperBounds N :=
      (hext x hp).resolve_left fun h => e ⟨x, h⟩
    have hb : BddAbove N := ⟨z, hup z hgz⟩
    apply hshift (sSup N)
    left
    refine hI.mono fun x hx => ?_
    rcases lt_trichotomy (g x) 0 with hn | he | hp
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (le_csSup hb ⟨hx, hn⟩)) hn.le
    · simp [he]
    · exact mul_nonneg (sub_nonneg.mpr (csSup_le hN (hup x hp))) hp.le
  have hhi : BddAbove N := by
    by_contra e
    have hlow (x : ℝ) (hp : 0 < g x) : x ∈ lowerBounds N :=
      (hext x hp).resolve_right fun h => e ⟨x, h⟩
    apply hshift (sInf N)
    right
    refine hI.mono fun x hx => ?_
    rcases lt_trichotomy (g x) 0 with hn | he | hp
    · exact mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr (csInf_le hlo ⟨hx, hn⟩)) hn.le
    · simp [he]
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_csInf hN (hlow x hp))) hp.le
  -- Test against the monic quadratic vanishing at both endpoints.
  let a := sInf N
  let b := sSup N
  let q := fun x => (x - a) * (x - b) * g x
  have hq : ∀ᵐ x ∂M, 0 ≤ q x := by
    refine hI.mono fun x hx => ?_
    change 0 ≤ (x - a) * (x - b) * g x
    rcases lt_trichotomy (g x) 0 with hn | he | hp
    · have ha : a ≤ x := csInf_le hlo ⟨hx, hn⟩
      have hb : x ≤ b := le_csSup hhi ⟨hx, hn⟩
      exact mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha) (sub_nonpos.mpr hb)) hn.le
    · simp [he]
    · have hab : a ≤ b := by
        obtain ⟨t, ht⟩ := hN
        exact (csInf_le hlo ht).trans (le_csSup hhi ht)
      apply mul_nonneg _ hp.le
      rcases hext x hp with h | h
      · have ha : x ≤ a := le_csInf hN h
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ha) (sub_nonpos.mpr (ha.trans hab))
      · have hb : b ≤ x := csSup_le hN h
        exact mul_nonneg (sub_nonneg.mpr (hab.trans hb)) (sub_nonneg.mpr hb)
  have hpoly : q = fun x => x ^ 2 * g x - (a + b) * (x * g x) + (a * b) * g x := by
    funext x
    dsimp [q]
    ring
  have hsub : Integrable (fun x => x ^ 2 * g x - (a + b) * (x * g x)) M :=
    h₂.sub (h₁.const_mul (a + b))
  have hqi : Integrable q M := by
    rw [hpoly]
    exact hsub.add (h₀.const_mul (a * b))
  have hqint : (∫ x, q x ∂M) = ∫ x, x ^ 2 * g x ∂M := by
    rw [hpoly, integral_add hsub (h₀.const_mul (a * b)),
        integral_sub h₂ (h₁.const_mul (a + b)), integral_const_mul, integral_const_mul, hlin, hz]
    ring
  rw [← hqint]
  refine lt_of_le_of_ne (integral_nonneg_of_ae hq) ?_
  intro he
  have hzero := (integral_eq_zero_iff_of_nonneg_ae hq hqi).mp he.symm
  -- Equality would leave (x-a)g supported on a single point.
  apply hshift a
  apply moment_singleton b
  refine hzero.mono fun x hx => ?_
  have hprod : (x - b) * ((x - a) * g x) = 0 := by
    rw [← mul_assoc, mul_comm (x - b)]
    exact hx
  exact (mul_eq_zero.mp hprod).imp_left sub_eq_zero.mp

end KSZ

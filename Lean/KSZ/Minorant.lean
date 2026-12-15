import KSZ.Scales
import Mathlib.Analysis.Convex.Slope

/-!
# Positive supporting lines in exponential coordinates

At each point take the supremum of the left secant slopes together with
zero. The decreasing ratio of ordinate to abscissa bounds this supremum,
even at a right endpoint. Including zero handles a left endpoint or a
singleton without any convention about derivatives there.
-/

noncomputable section
namespace KSZ.Model.Boundary

private theorem supporting_line {J : Set ℝ} {f : ℝ → ℝ} (hc : ConvexOn ℝ J f)
    (hp : ∀ x ∈ J, 0 < x) (hf : ∀ x ∈ J, 0 ≤ f x) (hm : MonotoneOn f J)
    (hr : AntitoneOn (fun z => f z / z) J) {x : ℝ} (hx : x ∈ J) :
    ∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ c + d*x = f x ∧ ∀ y ∈ J, c + d*y ≤ f y := by
  let D := {d : ℝ | d = 0 ∨ ∃ y ∈ J, y < x ∧ d = (f x - f y) / (x - y)}
  have h0 : 0 ∈ D := Or.inl rfl
  have hne : D.Nonempty := ⟨0, h0⟩
  have ub : f x / x ∈ upperBounds D := by
    rintro d (rfl | ⟨y, hy, hyx, rfl⟩)
    · exact div_nonneg (hf x hx) (hp x hx).le
    · have h := (div_le_div_iff₀ (hp x hx) (hp y hy)).mp (hr hy hx hyx.le)
      apply (div_le_div_iff₀ (sub_pos.mpr hyx) (hp x hx)).mpr
      linarith
  have hb : BddAbove D := ⟨_, ub⟩
  have hd : sSup D * x ≤ f x := (le_div_iff₀ (hp x hx)).mp (csSup_le hne ub)
  refine ⟨f x - sSup D * x, sSup D, sub_nonneg.mpr hd, le_csSup hb h0,
    sub_add_cancel _ _, ?_⟩
  intro y hy
  rcases lt_trichotomy y x with hyx | rfl | hxy
  · have hl : (f x - f y) / (x - y) ≤ sSup D :=
      le_csSup hb (Or.inr ⟨y, hy, hyx, rfl⟩)
    linarith only [(div_le_iff₀ (sub_pos.mpr hyx)).mp hl]
  · exact (sub_add_cancel _ _).le
  · have hr' : sSup D ≤ (f y - f x) / (y - x) := by
      apply csSup_le hne
      rintro d (rfl | ⟨z, hz, hzx, rfl⟩)
      · exact div_nonneg (sub_nonneg.mpr (hm hx hy hxy.le)) (sub_nonneg.mpr hxy.le)
      · exact hc.slope_mono_adjacent hz hy hzx hxy
    linarith only [(le_div_iff₀ (sub_pos.mpr hxy)).mp hr']

/-- Nonnegative affine minorant of the transformed quantile, exact
at any prescribed support point for any admissible exponential rate. -/
theorem PC.minorant {b : Boundary} {r : Rule} (h : b.PC r) {γ u v : ℝ}
    (hγ : 0 < γ) (hu : u ∈ Set.Ioo (0:ℝ) 1) (hv : v ∈ b.I)
    (hc : ConvexOn ℝ ((fun w => Real.exp (γ*w)) '' b.I)
      (fun x => Real.exp (γ * r.θ u (Real.log x / γ)))) :
    ∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ c + d * Real.exp (γ*v) = Real.exp (γ * r.θ u v) ∧
      ∀ w ∈ b.I, c + d * Real.exp (γ*w) ≤ Real.exp (γ * r.θ u w) := by
  let J := (fun w => Real.exp (γ*w)) '' b.I
  let F := fun x => Real.exp (γ * r.θ u (Real.log x / γ))
  have hval (w : ℝ) : F (Real.exp (γ*w)) = Real.exp (γ * r.θ u w) := by
    unfold F
    rw [Real.log_exp, mul_div_cancel_left₀ _ hγ.ne']
  have hp : ∀ x ∈ J, 0 < x := by
    rintro _ ⟨w, _, rfl⟩
    exact Real.exp_pos _
  have hf : ∀ x ∈ J, 0 ≤ F x := fun _ _ => (Real.exp_pos _).le
  have hm : MonotoneOn F J := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hle
    have hxy := (mul_le_mul_iff_right₀ hγ).mp (Real.exp_le_exp.mp hle)
    rw [hval, hval, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left (sub_nonneg.mp (h.monoLip u hu x hx y hy hxy).1) hγ.le
  have hr : AntitoneOn (fun z => F z / z) J := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hle
    have hxy := (mul_le_mul_iff_right₀ hγ).mp (Real.exp_le_exp.mp hle)
    have hd := (h.monoLip u hu x hx y hy hxy).2
    dsimp only
    rw [hval, hval, ← Real.exp_sub, ← Real.exp_sub, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hd hγ.le]
  obtain ⟨c, d, hc₀, hd₀, he, hle⟩ := supporting_line (f := F) hc hp hf hm hr
    (show Real.exp (γ*v) ∈ J from ⟨v, hv, rfl⟩)
  refine ⟨c, d, hc₀, hd₀, he.trans (hval v), ?_⟩
  intro w hw
  exact (hle _ ⟨w, hw, rfl⟩).trans_eq (hval w)

end KSZ.Model.Boundary


import KSZ.Model
import KSZ.Moving
import KSZ.Round

/-! Rounded test points and the lower variational inequality for the law
of the interpolated field. No independence between overlapping cones is used. -/
open Filter Topology MeasureTheory
noncomputable section
namespace KSZ.Model

def rounded (c : Scales) (p : Times) (x y : ℚ) (n : ℕ) : Domain :=
  if h : (loc c n p.s x).1 < (loc c n p.t y).1 then
    ⟨(loc c n p.s x, loc c n p.t y), h⟩
  else p.pt x y

theorem rounded_lim (c : Scales) (p : Times) (x y : ℚ) :
    Tendsto (rounded c p x y) atTop (𝓝 (p.pt x y)) := by
  have hs := loc_lim c p.s x
  have ht := loc_lim c p.t y
  apply tendsto_subtype_rng.mpr
  apply (hs.prodMk_nhds ht).congr'
  filter_upwards [((continuous_fst.tendsto _).comp hs).eventually_lt
      ((continuous_fst.tendsto _).comp ht) p.lt] with n hn
  change (loc c n p.s x).1 < (loc c n p.t y).1 at hn
  simp [rounded, hn]

theorem rounded_eval (r : Rule) (c : Scales) (p : Times) (x y : ℚ) :
    ∀ᶠ n in atTop, ∀ ω,
      field r c n ω (rounded c p x y n) =
      grid r c n ω (rk n p.s) (ri c n p.s x) (rk n p.t) (ri c n p.t y) := by
  have hs := loc_lim c p.s x
  have ht := loc_lim c p.t y
  filter_upwards [((continuous_fst.tendsto _).comp hs).eventually_lt
      ((continuous_fst.tendsto _).comp ht) p.lt] with n hn ω
  unfold rounded
  change (loc c n p.s x).1 < (loc c n p.t y).1 at hn
  rw [dite_eq_left hn]
  exact at_grid r c n ω _ _ _ _

theorem gridLower_of_super (r : Rule) (c : Scales) (e : Environment)
    (hsuper : ∀ (n : ℕ) (k i l j m d : ℤ), (i ≤ j ∧ k-i ≤ l-j) →
      (j ≤ d ∧ l-j ≤ m-d) → ∀ᵐ ω ∂(e.law : Measure Noise),
      grid r c n ω k i l j + grid r c n ω l j m d ≤ grid r c n ω k i m d) :
    GridLower (laws r c e) := by
  intro p q t hp hq ht x z y
  refine ⟨rounded c p x z, rounded c q z y, rounded c t x y,
    rounded_lim _ _ _ _, rounded_lim _ _ _ _, rounded_lim _ _ _ _, ?_⟩
  filter_upwards [rounded_eval r c p x z, rounded_eval r c q z y, rounded_eval r c t x y,
    feasible c p.lt x z, feasible c q.lt z y] with n h₁ h₂ h₃ hpq hqt
  unfold laws
  rw [ProbabilityMeasure.toMeasure_map]
  apply (ae_map_iff (field_meas r c n).aemeasurable
    (measurableSet_le ((ContinuousMap.measurable_eval _).add
      (ContinuousMap.measurable_eval _)) (ContinuousMap.measurable_eval _))).mpr
  rw [hp] at hpq
  filter_upwards [hsuper n _ _ _ _ _ _ hpq.2 hqt.2] with ω h
  simp only [Pi.add_apply]
  rw [h₁, h₂, h₃, hp, hq, ht]
  exact h

end KSZ.Model

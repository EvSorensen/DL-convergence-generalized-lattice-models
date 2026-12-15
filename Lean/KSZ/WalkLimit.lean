import KSZ.WalkTrap
import KSZ.MongeTail

/-!
# Passage from recentered grid costs to a variational profile

After localizing one winning station we compare with every competitor
for every other terminal point. The resulting inequalities identify the
entire profile up to an additive constant, without a tightness estimate
for the absolute stationary height.
-/
open Filter Topology Set
noncomputable section
namespace KSZ.Model.Stationary
variable {r : Rule} {c : Scales} {ψ : ℕ → ℕ} {ω : ℕ → Noise} {K : Kernel}
  {γ R y : ℝ} {p : Times} {B U : ℕ → Profile} {F V : Profile}

theorem walk_witness (hn : Tendsto ψ atTop atTop)
    (hK : Tendsto (fun n => field r c (ψ n) (ω n)) atTop (𝓝 K))
    (hB : Tendsto B atTop (𝓝 F)) (hU : Tendsto U atTop (𝓝 V))
    (hg : 0 < γ)
    (h : ∀ᶠ n in atTop, ∃ j : ℤ, ri c (ψ n) p.s (-R) ≤ j ∧ j ≤ ri c (ψ n) p.s R ∧
      saving r c γ p y (ψ n) (ω n) (B n) (U n) j) :
    ∃ x : ℝ, ∀ v z : ℝ, F v + p.sectionAt K v z + V y ≤ F x + p.sectionAt K x y + V z := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  choose! j hj using hN
  have hb : ∀ᶠ n in atTop, coord c (ψ n) p.s (j n) ∈ Icc (-R-1) (R+1) := by
    filter_upwards [eventually_ge_atTop N,
      (coord_lim c hn p.s (-R)).eventually_const_lt (by linarith : -R-1 < -R),
      (coord_lim c hn p.s R).eventually_lt_const (by linarith : R < R+1)]
      with n hn h₁ h₂
    exact ⟨h₁.le.trans (coord_mono _ _ _ (hj n hn).1),
      (coord_mono _ _ _ (hj n hn).2.1).trans h₂.le⟩
  obtain ⟨x,_,φ,hφ,hx⟩ := isCompact_Icc.tendsto_subseq' hb.frequently
  have ht := hφ.tendsto_atTop
  have hs := hn.comp ht
  have h₁ := moving_grid_lim hs (hK.comp ht) p.lt
    (i := j ∘ φ) hx (coord_lim c hs p.t y)
  have he := (cutError_rounded c hg p).comp hs
  refine ⟨x,fun v z => ?_⟩
  have hlo := (((hB.comp ht).eval (coord_lim c hs p.s v)).add
    (fixed_grid_lim hs (hK.comp ht) p.lt v z)).add ((hU.comp ht).eval (recent_lim c hs p.t y))
  have hhi := ((((hB.comp ht).eval hx).add h₁).add
    ((hU.comp ht).eval (recent_lim c hs p.t z))).add he
  rw [add_zero] at hhi
  refine le_of_tendsto_of_tendsto hlo hhi ?_
  filter_upwards [ht.eventually (eventually_ge_atTop N),hs.eventually (feasible c p.lt v z)]
    with n hn hf
  exact (hj (φ n) hn).2.2 _ _ hf.2.1 hf.2.2

private theorem pinned_sup (a : ℝ → ℝ → ℝ) (V : ℝ → ℝ)
    (h : ∀ y, ∃ x, ∀ v z, a v z + V y ≤ a x y + V z) (y : ℝ) :
    (⨆ x, a x y) - (⨆ x, a x 0) = V y - V 0 := by
  have cmp (w z : ℝ) : (⨆ v, a v z) ≤ (⨆ v, a v w) + V z - V w := by
    obtain ⟨x,hx⟩ := h w
    have hb : BddAbove (range fun v => a v w) := by
      refine ⟨a x w,?_⟩
      rintro _ ⟨v,rfl⟩
      exact le_of_add_le_add_right (hx v w)
    refine ciSup_le fun v => ?_
    linarith only [hx v z, le_ciSup hb x]
  linarith only [cmp 0 y,cmp y 0]

theorem walk_limit (hn : Tendsto ψ atTop atTop)
    (hK : Tendsto (fun n => field r c (ψ n) (ω n)) atTop (𝓝 K))
    (hB : Tendsto B atTop (𝓝 F)) (hU : Tendsto U atTop (𝓝 V))
    (hc : ∀ᶠ n in atTop, WalkFrame r c γ p (ψ n) (ω n) (B n) (U n))
    (hg : 0 < γ)
    (ht : ∀ y : ℝ, ∃ R : ℕ, 1 ≤ R ∧
      V (y+1) + p.sectionAt K R y - p.sectionAt K R (y+1) < V y ∧
      V (y-1) + p.sectionAt K (-(R:ℝ)) y - p.sectionAt K (-(R:ℝ)) (y-1) < V y)
    (y : ℝ) :
    (⨆ x : ℝ, F x + p.sectionAt K x y) - (⨆ x : ℝ, F x + p.sectionAt K x 0) =
      V y - V 0 := by
  refine pinned_sup (fun v z => F v + p.sectionAt K v z) V ?_ y
  intro z
  obtain ⟨R,_,hb,ha⟩ := ht z
  exact walk_witness hn hK hB hU hg
    (walk_trapped (R := R) (p := p) (y := z) hn hK hU hc hg ha hb)

end KSZ.Model.Stationary

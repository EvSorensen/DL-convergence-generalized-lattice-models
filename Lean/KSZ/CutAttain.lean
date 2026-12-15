import KSZ.CutMoving

/-!
# Upper composition with no escape at a fixed cut

Compare the starting station with its two neighbors at macroscopic
distance one. The two strict gap tests are at fixed spatial points.
The lattice quadrangle inequality excludes every more distant witness.
-/
open Filter Topology Set
noncomputable section
namespace KSZ.Model

variable {r : Rule} {c : Scales} {ψ : ℕ → ℕ} {ω : ℕ → Noise} {K : Kernel}
  {s u t x y γ R : ℝ}

def piece (r : Rule) (c : Scales) (n : ℕ) (w : Noise) (s x t y : ℝ) :=
  grid r c n w (rk n s) (ri c n s x) (rk n t) (ri c n t y)

def saving (r : Rule) (c : Scales) (γ : ℝ) (n : ℕ) (w : Noise) (s x u t y : ℝ) (j : ℤ) :=
  piece r c n w s x t y ≤
    grid r c n w (rk n s) (ri c n s x) (rk n u) j +
    grid r c n w (rk n u) j (rk n t) (ri c n t y) +
    cutError c γ n (rk n u - rk n s).toNat

theorem trapped (hn : Tendsto ψ atTop atTop)
    (hK : Tendsto (fun n => field r c (ψ n) (ω n)) atTop (𝓝 K))
    (hc : ∀ n, CutSample r c γ (ω n)) (hg : 0 < γ)
    (p : Times) (hs : (p.s:ℝ) = s) (hu : (p.t:ℝ) = u)
    (hl : s < u) (hr : u < t)
    (ha : atPair (hl.trans hr) K (x-1) y + atPair hl K x (-R) -
      atPair hl K (x-1) (-R) < atPair (hl.trans hr) K x y)
    (hb : atPair (hl.trans hr) K (x+1) y + atPair hl K x R -
      atPair hl K (x+1) R < atPair (hl.trans hr) K x y) :
    ∀ᶠ n in atTop, ∃ j : ℤ, ri c (ψ n) u (-R) ≤ j ∧ j ≤ ri c (ψ n) u R ∧
      saving r c γ (ψ n) (ω n) s x u t y j := by
  have he := (cutError_rounded c hg p).comp hn
  rw [hs,hu] at he
  have aux (a z : ℝ) (h : atPair (hl.trans hr) K a y + atPair hl K x z -
      atPair hl K a z < atPair (hl.trans hr) K x y) :
      ∀ᶠ n in atTop, piece r c (ψ n) (ω n) s a t y +
        piece r c (ψ n) (ω n) s x u z - piece r c (ψ n) (ω n) s a u z +
        cutError c γ (ψ n) (rk (ψ n) u - rk (ψ n) s).toNat <
        piece r c (ψ n) (ω n) s x t y := by
    have hh := (((fixed_grid_lim hn hK (hl.trans hr) a y).add
      (fixed_grid_lim hn hK hl x z)).sub (fixed_grid_lim hn hK hl a z)).add he
    rw [add_zero] at hh
    exact hh.eventually_lt (fixed_grid_lim hn hK (hl.trans hr) x y) h
  filter_upwards [aux _ _ ha,aux _ _ hb,hn.eventually (feasible c (hl.trans hr) x y),
    hn.eventually (feasible c hl (x-1) (-R)),hn.eventually (feasible c hl (x+1) R),
    hn.eventually (feasible c hr R y)] with n h₁ h₂ h₀ h₃ h₄ h₅
  exact (hc n).trap _ _ _ _ _ _ _ _ _ _ ⟨h₃.1.le,h₅.1.le⟩ h₀.2
    (ri_mono _ _ _ (by linarith : x-1 ≤ x)) (ri_mono _ _ _ (by linarith : x ≤ x+1))
    h₃.2.2 h₄.2.1 h₁ h₂

theorem cut_witness (hn : Tendsto ψ atTop atTop)
    (hK : Tendsto (fun n => field r c (ψ n) (ω n)) atTop (𝓝 K))
    (p : Times) (hs : (p.s:ℝ) = s) (hu : (p.t:ℝ) = u)
    (hg : 0 < γ) (hl : s < u) (hr : u < t)
    (h : ∀ᶠ n in atTop, ∃ j : ℤ, ri c (ψ n) u (-R) ≤ j ∧ j ≤ ri c (ψ n) u R ∧
      saving r c γ (ψ n) (ω n) s x u t y j) :
    ∃ z : ℝ, atPair (hl.trans hr) K x y ≤ atPair hl K x z + atPair hr K z y := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  choose! j hj using hN
  have hb : ∀ᶠ n in atTop, coord c (ψ n) u (j n) ∈ Icc (-R-1) (R+1) := by
    filter_upwards [eventually_ge_atTop N,
      (coord_lim c hn u (-R)).eventually_const_lt (by linarith : -R-1 < -R),
      (coord_lim c hn u R).eventually_lt_const (by linarith : R < R+1)]
      with n hn h₁ h₂
    exact ⟨h₁.le.trans (coord_mono _ _ _ (hj n hn).1),
      (coord_mono _ _ _ (hj n hn).2.1).trans h₂.le⟩
  obtain ⟨z,_,φ,hφ,hz⟩ := isCompact_Icc.tendsto_subseq' hb.frequently
  have ht := hφ.tendsto_atTop
  have h₁ := moving_grid_lim (hn.comp ht) (hK.comp ht) hl
    (coord_lim c (hn.comp ht) s x) (j := j ∘ φ) hz
  have h₂ := moving_grid_lim (hn.comp ht) (hK.comp ht) hr
    (i := j ∘ φ) hz (coord_lim c (hn.comp ht) t y)
  have he := (cutError_rounded c hg p).comp (hn.comp ht)
  rw [hs,hu] at he
  have hsum := (h₁.add h₂).add he
  rw [add_zero] at hsum
  refine ⟨z,le_of_tendsto_of_tendsto ((fixed_grid_lim hn hK (hl.trans hr) x y).comp ht) hsum ?_⟩
  filter_upwards [ht.eventually (eventually_ge_atTop N)] with n h
  exact (hj (φ n) h).2.2

end KSZ.Model

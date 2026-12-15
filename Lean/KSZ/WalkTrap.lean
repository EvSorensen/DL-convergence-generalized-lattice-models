import KSZ.CutMoving

/-!
# Pinned comparisons at the stationary layer

The stationary output has an unknown absolute height. Two comparisons
with neighboring output stations eliminate it. The same offset also
cancels when comparing the winning source with an arbitrary competitor
for a different output station.
-/
open Filter Topology Set
noncomputable section
namespace KSZ.Model.Stationary

/-- A two-sided comparison after a common recentering of the outputs. -/
structure Frame (k l : ℤ) (G : ℤ → ℤ → ℝ) (A Y : ℤ → ℝ) (E : ℝ) : Prop where
  monge : ∀ i j a b : ℤ, i ≤ j → a ≤ b → j ≤ a → k-i ≤ l-b →
    G i b + G j a ≤ G i a + G j b
  cost : ∃ h : ℝ, ∀ d : ℤ,
    (∀ i : ℤ, i ≤ d → k-i ≤ l-d → A i + G i d ≤ Y d + h) ∧
    (∃ j : ℤ, j ≤ d ∧ k-j ≤ l-d ∧ Y d + h ≤ A j + G j d + E)

variable {k l : ℤ} {G : ℤ → ℤ → ℝ} {A Y : ℤ → ℝ} {E : ℝ}

theorem Frame.trap (f : Frame k l G A Y E) (a d b u v : ℤ)
    (ha : a ≤ d) (hb : d ≤ b) (hu : u ≤ a) (hv : k-v ≤ l-b)
    (h₁ : Y a + G u d - G u a + E < Y d)
    (h₂ : Y b + G v d - G v b + E < Y d) :
    ∃ j : ℤ, u ≤ j ∧ j ≤ v ∧
      ∀ i z : ℤ, i ≤ z → k-i ≤ l-z → A i + G i z + Y d ≤ A j + G j d + Y z + E := by
  obtain ⟨h,hh⟩ := f.cost
  obtain ⟨j,hj,hk,he⟩ := (hh d).2
  refine ⟨j,?_,?_,?_⟩
  · by_contra! hj'
    have hm := f.monge j u a d hj'.le ha hu hk
    have hlo := (hh a).1 j (by omega) (by omega)
    linarith only [hm,hlo,h₁,he]
  · by_contra! hj'
    have hm := f.monge v j d b hj'.le hb hj hv
    have hlo := (hh b).1 j (by omega) (by omega)
    linarith only [hm,hlo,h₂,he]
  · intro i z hi hz
    linarith only [(hh z).1 i hi hz,he]

variable {r : Rule} {c : Scales} {ψ : ℕ → ℕ} {ω : ℕ → Noise} {K : Kernel}
  {γ R y : ℝ} {p : Times} {B U : ℕ → Profile} {F V : Profile}

def recent (c : Scales) (n : ℕ) (t : ℝ) (i : ℤ) : ℝ :=
  coord c n t i - coord c n t (ri c n t 0)

theorem recent_lim (c : Scales) (hn : Tendsto ψ atTop atTop) (t x : ℝ) :
    Tendsto (fun n => recent c (ψ n) t (ri c (ψ n) t x)) atTop (𝓝 x) := by
  simpa only [recent, sub_zero] using (coord_lim c hn t x).sub (coord_lim c hn t 0)

def WalkFrame (r : Rule) (c : Scales) (γ : ℝ) (p : Times)
    (n : ℕ) (w : Noise) (B U : Profile) : Prop :=
  Frame (rk n p.s) (rk n p.t) (fun i => grid r c n w (rk n p.s) i (rk n p.t))
    (fun i => B (coord c n p.s i)) (fun d => U (recent c n p.t d))
    (cutError c γ n (rk n p.t - rk n p.s).toNat)

def saving (r : Rule) (c : Scales) (γ : ℝ) (p : Times) (y : ℝ)
    (n : ℕ) (w : Noise) (B U : Profile) (j : ℤ) : Prop :=
  let k := rk n p.s
  let l := rk n p.t
  let d := ri c n p.t y
  ∀ i z : ℤ, i ≤ z → k-i ≤ l-z →
    B (coord c n p.s i) + grid r c n w k i l z + U (recent c n p.t d) ≤
    B (coord c n p.s j) + grid r c n w k j l d + U (recent c n p.t z) +
      cutError c γ n (l-k).toNat

theorem walk_trapped (hn : Tendsto ψ atTop atTop)
    (hK : Tendsto (fun n => field r c (ψ n) (ω n)) atTop (𝓝 K))
    (hU : Tendsto U atTop (𝓝 V))
    (hc : ∀ᶠ n in atTop, WalkFrame r c γ p (ψ n) (ω n) (B n) (U n))
    (hg : 0 < γ)
    (ha : V (y-1) + p.sectionAt K (-R) y - p.sectionAt K (-R) (y-1) < V y)
    (hb : V (y+1) + p.sectionAt K R y - p.sectionAt K R (y+1) < V y) :
    ∀ᶠ n in atTop, ∃ j : ℤ, ri c (ψ n) p.s (-R) ≤ j ∧ j ≤ ri c (ψ n) p.s R ∧
      saving r c γ p y (ψ n) (ω n) (B n) (U n) j := by
  have he := (cutError_rounded c hg p).comp hn
  let val := fun n x => U n (recent c (ψ n) p.t (ri c (ψ n) p.t x))
  let g := fun n x z => grid r c (ψ n) (ω n) (rk (ψ n) p.s)
    (ri c (ψ n) p.s x) (rk (ψ n) p.t) (ri c (ψ n) p.t z)
  have aux (a z : ℝ) (h : V z + p.sectionAt K a y - p.sectionAt K a z < V y) :
      ∀ᶠ n in atTop, val n z + g n a y - g n a z +
        cutError c γ (ψ n) (rk (ψ n) p.t - rk (ψ n) p.s).toNat < val n y := by
    have hh := (((hU.eval (recent_lim c hn p.t z)).add
      (fixed_grid_lim hn hK p.lt a y)).sub (fixed_grid_lim hn hK p.lt a z)).add he
    rw [add_zero] at hh
    exact hh.eventually_lt (hU.eval (recent_lim c hn p.t y)) h
  filter_upwards [hc,aux _ _ ha,aux _ _ hb,
    hn.eventually (feasible c p.lt (-R) (y-1)),hn.eventually (feasible c p.lt R (y+1))]
    with n hf h₁ h₂ h₃ h₄
  exact Frame.trap hf _ _ _ _ _ (ri_mono _ _ _ (by linarith : y-1 ≤ y))
    (ri_mono _ _ _ (by linarith : y ≤ y+1)) h₃.2.1 h₄.2.2 h₁ h₂

end KSZ.Model.Stationary

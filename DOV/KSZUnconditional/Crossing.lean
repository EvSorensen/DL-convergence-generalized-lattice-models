import KSZUnconditional.Planarity
import KSZUnconditional.Walls

/-!
# Confinement at a moving intermediate time

Extend the interval being tested to an exterior interval with rational
endpoints a,b. If the intermediate position z is beyond R, the four-point
inequality bounds the score through z by the sum of the two crossed scores
on [a,b], less the vertical connections through R and the two extensions.
The resulting strict exclusion for a fixed R persists under perturbations.
-/

open Filter Topology Set KSZ.Model
noncomputable section
namespace KSZ.Unconditional

theorem value_lim (K : Kernel) {s t x y : ℝ} {S T X Y : ℕ → ℝ}
    (hst : s < t) (h : ∀ n, S n < T n)
    (hs : Tendsto S atTop (𝓝 s)) (ht : Tendsto T atTop (𝓝 t))
    (hx : Tendsto X atTop (𝓝 x)) (hy : Tendsto Y atTop (𝓝 y)) :
    Tendsto (fun n => atPair (h n) K (X n) (Y n)) atTop (𝓝 (atPair hst K x y)) :=
  (K.continuous.tendsto _).comp (tendsto_subtype_rng.mpr
    ((hs.prodMk_nhds hx).prodMk_nhds (ht.prodMk_nhds hy)))

variable {K : Kernel} {s u t : ℝ} {p : Times}

def Beyond (R z : ℝ) := (0 ≤ R ∧ R ≤ z) ∨ (z ≤ R ∧ R ≤ 0)

theorem crossing (h : Super K) (hm : Planar K) (ha : (p.s:ℝ) < s)
    (hs : s < u) (ht : u < t) (hb : t < (p.t:ℝ)) (x z y R : ℝ)
    (hz : Beyond R z) :
    atPair ha K 0 x + (atPair hs K x z + atPair ht K z y) + atPair hb K y 0 +
        (atPair (ha.trans hs) K R R + atPair (ht.trans hb) K R R) ≤
      p.sectionAt K 0 R + p.sectionAt K R 0 := by
  have h1 := h ha hs 0 x z
  have h2 := h ht hb z y 0
  have h3 := h (ha.trans hs) (ht.trans hb) R z 0
  have h4 := h (ha.trans hs) (ht.trans hb) 0 R R
  have hc : atPair (ha.trans hs) K 0 z + atPair (ha.trans hs) K R R ≤
      atPair (ha.trans hs) K 0 R + atPair (ha.trans hs) K R z := by
    rcases hz with ⟨hp,hz⟩ | ⟨hz,hp⟩
    · exact hm _ hp hz
    · rw [add_comm, add_comm (atPair _ K 0 R)]
      exact hm _ hp hz
  change _ ≤ atPair p.lt K 0 R + atPair p.lt K R 0
  linarith only [h1,h2,h3,h4,hc]

/-- The same compact interval works for any choices of the approximate
maximizers along these endpoint sequences. -/
theorem confine (h : Super K) (hm : Planar K) (hw : Walls K)
    (ha : (p.s:ℝ) < s) (hs : s < u) (ht : u < t) (hb : t < (p.t:ℝ))
    {x y : ℝ} {S U T X Z Y E : ℕ → ℝ}
    (a : ∀ n, (p.s:ℝ) < S n) (b : ∀ n, S n < U n)
    (c : ∀ n, U n < T n) (d : ∀ n, T n < (p.t:ℝ))
    (ls : Tendsto S atTop (𝓝 s)) (lu : Tendsto U atTop (𝓝 u))
    (lt : Tendsto T atTop (𝓝 t)) (lx : Tendsto X atTop (𝓝 x))
    (ly : Tendsto Y atTop (𝓝 y)) (le : Tendsto E atTop (𝓝 0))
    (hz : ∀ n, atPair ((b n).trans (c n)) K (X n) (Y n) - E n ≤
      atPair (b n) K (X n) (Z n) + atPair (c n) K (Z n) (Y n)) :
    ∃ l r : ℝ, ∀ᶠ n in atTop, Z n ∈ Icc l r := by
  let L := atPair ha K 0 x + atPair (hs.trans ht) K x y + atPair hb K y 0
  have side (v : ℝ) (hv : v = 1 ∨ v = -1) :
      ∃ R : ℝ, 0 < v*R ∧ ∀ᶠ n in atTop, ¬Beyond R (Z n) := by
    obtain ⟨R,hR,gap⟩ := hw p (ha.trans hs) (ht.trans hb) L v hv
    have f := value_lim K ha a tendsto_const_nhds ls (tendsto_const_nhds (x := 0)) lx
    have g := (value_lim K (hs.trans ht) (fun n => (b n).trans (c n)) ls lt lx ly).sub le
    rw [sub_zero] at g
    have k := value_lim K hb d lt tendsto_const_nhds ly (tendsto_const_nhds (x := 0))
    have w := (value_lim K (ha.trans hs) (fun n => (a n).trans (b n)) tendsto_const_nhds lu
      (tendsto_const_nhds (x := R)) (tendsto_const_nhds (x := R))).add
      (value_lim K (ht.trans hb) (fun n => (c n).trans (d n)) lu tendsto_const_nhds
        (tendsto_const_nhds (x := R)) (tendsto_const_nhds (x := R)))
    refine ⟨R,hR,?_⟩
    filter_upwards [(((f.add g).add k).add w).eventually_const_lt gap] with n hn he
    have hcross := crossing (p := p) h hm (a n) (b n) (c n) (d n) (X n) (Z n) (Y n) R he
    linarith only [hcross, hz n, hn]
  obtain ⟨l,hl,el⟩ := side (-1) (Or.inr rfl)
  obtain ⟨r,hr,er⟩ := side 1 (Or.inl rfl)
  refine ⟨l,r,?_⟩
  filter_upwards [el,er] with n hn hn'
  exact ⟨le_of_not_ge (fun e => hn (.inr ⟨e,by linarith⟩)),
    le_of_not_ge (fun e => hn' (.inl ⟨by linarith,e⟩))⟩

end KSZ.Unconditional

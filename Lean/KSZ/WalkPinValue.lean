import KSZ.WalkPinData

/-!
# Identification of the absolute output height

The centered output localizes a near-maximizer by Monge comparison.
A separate comparison at the terminal origin then identifies the
absolute pin and rules out both infinite endpoints.
-/

open Filter Topology Set MeasureTheory
noncomputable section
namespace KSZ.Model.Stationary

def PinFrame (r : Rule) (c : Scales) (γ : ℝ) (p : Times) (n : ℕ) (ω : Noise)
    (B : Profile) (h : ℝ) : Prop :=
  let k := rk n p.s
  let l := rk n p.t
  let d := ri c n p.t 0
  let value := fun i => B (coord c n p.s i) + grid r c n ω k i l d
  (∀ i, i ≤ d → k-i ≤ l-d → value i ≤ h) ∧
    ∃ i, i ≤ d ∧ k-i ≤ l-d ∧ h ≤ value i + cutError c γ n (l-k).toNat

private theorem initial (c : Scales) (p : Times) (hs : p.s = 0) (n : ℕ)
    (A : Layer) (i : ℤ) :
    walk c n A (coord c n p.s i) = scaled c n 0 (pinned A) i := by
  have he : coord c n p.s i = i / space c n := by simp [coord, vertexSpace, rk, hs]
  rw [he, walk_at, scaled, Nat.cast_zero]
  ring

theorem actual_pins (e : Environment) {b : Boundary} {r : Rule} (h : b.PC r)
    (p : Times) (hs : p.s = 0) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᵐ w ∂((iid ℤ b.diffLaw).prod (e.law : Measure Noise)),
      ∀ n : ℕ, rk n p.s < rk n p.t →
        PinFrame r (b.pcScales h) γ p n w.2 (walk (b.pcScales h) n w.1)
          (pin r (b.pcScales h) p n w) := by
  obtain ⟨γ,hg,hgrid⟩ := stationary_grid e h
  refine ⟨γ,hg.pos,?_⟩
  filter_upwards [hgrid] with w hw
  intro n hn
  let c := b.pcScales h
  let k := rk n p.s
  let l := rk n p.t
  let d := ri c n p.t 0
  let t := (l-k).toNat
  change k < l at hn
  have he : k + (t:ℤ) = l := by unfold t; omega
  have hf := hw n k t d
  dsimp only at hf
  rw [he] at hf
  constructor
  · intro i hi hi'
    change i ≤ d at hi
    change k-i ≤ l-d at hi'
    have hm : i ∈ Finset.Icc (d-(t:ℤ)) d := by rw [Finset.mem_Icc]; omega
    simp only [initial (b.pcScales h) p hs]
    exact hf.1 i hm
  · obtain ⟨j,hj,hu⟩ := hf.2
    rw [Finset.mem_Icc] at hj
    refine ⟨j,hj.2,show k-j ≤ l-d by omega,?_⟩
    simp only [initial (b.pcScales h) p hs]
    exact hu

variable {r : Rule} {c : Scales} {ψ : ℕ → ℕ} {ω : ℕ → Noise} {K : Kernel}
  {γ γ' R : ℝ} {p : Times} {B U : ℕ → Profile} {F : Profile}

private theorem pin_upper {n : ℕ} {w : Noise} {D Y : Profile} {a : ℝ} {j : ℤ}
    (hf : PinFrame r c γ' p n w D a)
    (hs : saving r c γ p 0 n w D Y j) :
    a ≤ D (coord c n p.s j) + grid r c n w (rk n p.s) j (rk n p.t) (ri c n p.t 0) +
      cutError c γ n (rk n p.t - rk n p.s).toNat +
      cutError c γ' n (rk n p.t - rk n p.s).toNat := by
  obtain ⟨i,hi,hi',he⟩ := hf.2
  have hh := hs i (ri c n p.t 0) hi hi'
  dsimp only at hh he
  linarith only [he,hh]

/-- Once a near-maximizer is trapped, lower bounds for all fixed sources
and the upper bound at a convergent subsequence of near-maximizers give a
finite height. The error in the pin comparison may use a different rate. -/
theorem identified_pin {u : ℕ → ℝ} {z : EReal} (hn : Tendsto ψ atTop atTop)
    (hK : Tendsto (fun n => field r c (ψ n) (ω n)) atTop (𝓝 K))
    (hB : Tendsto B atTop (𝓝 F))
    (hu : Tendsto (fun n => (u n : EReal)) atTop (𝓝 z))
    (hg : 0 < γ) (hg' : 0 < γ')
    (hf : ∀ᶠ n in atTop, PinFrame r c γ' p (ψ n) (ω n) (B n) (u n))
    (h : ∀ᶠ n in atTop, ∃ j : ℤ, ri c (ψ n) p.s (-R) ≤ j ∧ j ≤ ri c (ψ n) p.s R ∧
      saving r c γ p 0 (ψ n) (ω n) (B n) (U n) j) :
    z = (profileOut (p.sectionAt K) F 0 : EReal) := by
  have hlo (v : ℝ) : ((F v + p.sectionAt K v 0 : ℝ) : EReal) ≤ z := by
    have hv := (hB.eval (coord_lim c hn p.s v)).add (fixed_grid_lim hn hK p.lt v 0)
    refine le_of_tendsto_of_tendsto ((continuous_coe_real_ereal.tendsto _).comp hv) hu ?_
    filter_upwards [hf,hn.eventually (feasible c p.lt v 0)] with n hh hd
    exact EReal.coe_le_coe (hh.1 _ hd.2.1 hd.2.2)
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
  have hm := moving_grid_lim hs (hK.comp ht) p.lt
    (i := j ∘ φ) hx (coord_lim c hs p.t 0)
  have hv := ((((hB.comp ht).eval hx).add hm).add
    ((cutError_rounded c hg p).comp hs)).add ((cutError_rounded c hg' p).comp hs)
  rw [add_zero,add_zero] at hv
  have hhi : z ≤ ((F x + p.sectionAt K x 0 : ℝ) : EReal) := by
    refine le_of_tendsto_of_tendsto (hu.comp ht) ((continuous_coe_real_ereal.tendsto _).comp hv) ?_
    filter_upwards [ht.eventually (eventually_ge_atTop N),ht.eventually hf] with n hn' hfn
    exact EReal.coe_le_coe (pin_upper hfn (hj (φ n) hn').2.2)
  have hmax (v : ℝ) : F v + p.sectionAt K v 0 ≤ F x + p.sectionAt K x 0 :=
    EReal.coe_le_coe_iff.mp ((hlo v).trans hhi)
  have ht' : profileOut (p.sectionAt K) F 0 = F x + p.sectionAt K x 0 := by
    apply le_antisymm (ciSup_le hmax)
    exact le_ciSup ⟨_,by rintro _ ⟨v,rfl⟩; exact hmax v⟩ x
  rw [ht']
  exact le_antisymm hhi (hlo x)

end KSZ.Model.Stationary


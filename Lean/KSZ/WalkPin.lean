import KSZ.WalkPinCompact
import KSZ.WalkPinValue

/-!
# Joint convergence of stationary profiles with their absolute height

On almost every limiting realization, the same sequences of samples
identify both the centered output and the height of its terminal pin.
The limit is the joint law of the Brownian input, the centered output,
and the actual value of the output at zero.
-/

open Filter Topology MeasureTheory
noncomputable section
namespace KSZ.Model.Stationary

def forgetKernel (w : Marked) : (Profile × Profile) × EReal :=
  ((w.1.1.1,w.1.2),w.2)

theorem forgetKernel_cont : Continuous forgetKernel :=
  (continuous_fst.fst.fst.prodMk continuous_fst.snd).prodMk continuous_snd

variable {b : Boundary} {r : Rule} {e : Environment} {μ : Law} {W : ProfileLaw}
  {φ : ℕ → ℕ}

private theorem identify {c : Scales} {p : Times} {γ γ' : ℝ}
    (hs : p.s = 0) (T : Trial W μ p.t)
    {a : ℕ → ℕ} {u : ℕ → Layer × Noise} {z : Marked}
    (hn : Tendsto a atTop atTop)
    (hl : Tendsto (fun n => marked r c p (a n) (u n)) atTop (𝓝 z))
    (hg : 0 < γ) (hg' : 0 < γ')
    (hf : ∀ᶠ n in atTop, WalkFrame r c γ p (a n) (u n).2 (walk c (a n) (u n).1)
      (evolved r c p (a n) (u n)))
    (hp : ∀ᶠ n in atTop, PinFrame r c γ' p (a n) (u n).2 (walk c (a n) (u n).1)
      (pin r c p (a n) (u n)))
    (he : ∀ y, T.Y z.1.1 y = flowAt z.1.1.2 p.t z.1.1.1 y)
    (hz : z.1.2 0 = 0)
    (ht : ∀ y : ℝ, ∃ R : ℕ, 1 ≤ R ∧
      z.1.2 (y+1) + p.sectionAt z.1.1.2 R y - p.sectionAt z.1.1.2 R (y+1) < z.1.2 y ∧
      z.1.2 (y-1) + p.sectionAt z.1.1.2 (-(R:ℝ)) y -
        p.sectionAt z.1.1.2 (-(R:ℝ)) (y-1) < z.1.2 y) :
    forgetKernel z = trialPair T z.1.1 := by
  have hleft := (continuous_fst.fst.tendsto _).comp hl
  have hK : Tendsto (fun n => field r c (a n) (u n).2) atTop (𝓝 z.1.1.2) :=
    (continuous_snd.tendsto _).comp hleft
  have hB : Tendsto (fun n => walk c (a n) (u n).1) atTop (𝓝 z.1.1.1) :=
    (continuous_fst.tendsto _).comp hleft
  have hU : Tendsto (fun n => evolved r c p (a n) (u n)) atTop (𝓝 z.1.2) :=
    (continuous_fst.snd.tendsto _).comp hl
  have hpin : Tendsto (fun n => (pin r c p (a n) (u n) : EReal)) atTop (𝓝 z.2) :=
    (continuous_snd.tendsto _).comp hl
  refine Prod.ext (Prod.ext rfl ?_) ?_
  · ext y
    change z.1.2 y = T.Y z.1.1 y - T.Y z.1.1 0
    rw [he y,he 0,p.flowAt_eq hs]
    exact ((walk_limit hn hK hB hU hf hg ht y).trans (by rw [hz,sub_zero])).symm
  · change z.2 = (T.Y z.1.1 0 : EReal)
    rw [he 0,p.flowAt_eq hs]
    obtain ⟨R,_,hb,ha⟩ := ht 0
    exact identified_pin hn hK hB hpin hg hg' hp
      (walk_trapped (R := R) (p := p) (y := 0) hn hK hU hf hg ha hb)

/-- Convergence with the additive constant retained. Only the limiting
parabolic tails are needed in addition to the two marginal convergences. -/
theorem pin_limit (h : b.PC r) (htail : SquareTail μ) (hp : StrictMono φ)
    (hk : Tendsto (laws r (b.pcScales h) e ∘ φ) atTop (𝓝 μ))
    (hw : TwoSided W) (hi : Tendsto (walkLaw b (b.pcScales h)) atTop (𝓝 W))
    (p : Times) (hs : p.s = 0) (T : Trial W μ p.t) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun n => (sourceLaw b e).map (markedPair r (b.pcScales h) p (φ (ψ n)))) atTop
        (𝓝 ((W.prod μ).map (trialPair T))) := by
  let c := b.pcScales h
  let P := sourceLaw b e
  obtain ⟨ψ,π,hψ,hπ,h₁,h₂⟩ := marked_limit h p (hi.comp hp.tendsto_atTop) hk
  obtain ⟨γ,hγ,hframes⟩ := actual_frames e h p hs
  obtain ⟨γ',hγ',hpins⟩ := actual_pins e h p hs
  have ha := ae_approximate_map (ν := P) (μ := π)
    (fun n => marked_meas r c p (φ (ψ n))) hπ (hframes.and hpins)
  have ht := forwardTail htail p
  have hz : ∀ᵐ f ∂(W : Measure Profile), f 0 = 0 := by
    simpa using hw.1.eval_zero_ae_eq_zero
  have heq : π.map forgetKernel = (W.prod μ).map (trialPair T) := by
    apply Subtype.ext
    change (π : Measure Marked).map forgetKernel = (Window.inputLaw W μ).map (trialPair T)
    rw [← h₁.map_eq, Measure.map_map (trialPair_meas T) h₁.measurable]
    apply Measure.map_congr
    filter_upwards [ha,h₁.quasiMeasurePreserving.ae T.eq,
      h₁.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd.ae ht),
      h₂.quasiMeasurePreserving.ae hz] with z hap he hh hzero
    obtain ⟨g,u,hg,hu,hlim⟩ := hap
    let a := φ ∘ ψ ∘ g
    have hn : Tendsto a atTop atTop := hp.tendsto_atTop.comp (hψ.tendsto_atTop.comp hg)
    refine identify (r := r) (c := c) (p := p) (u := u) (z := z) hs T hn hlim hγ hγ'
      ?_ ?_ he hzero (hh z.1.2)
    · filter_upwards [hn.eventually (feasible c p.lt 0 0)] with n hn'
      exact (hu n).1 _ hn'.1
    · filter_upwards [hn.eventually (feasible c p.lt 0 0)] with n hn'
      exact (hu n).2 _ hn'.1
  refine ⟨ψ,hψ,?_⟩
  rw [← heq]
  have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hπ forgetKernel_cont
  refine hm.congr' (Eventually.of_forall fun n => ?_)
  apply Subtype.ext
  exact Measure.map_map forgetKernel_cont.measurable (marked_meas r c p (φ (ψ n)))

end KSZ.Model.Stationary


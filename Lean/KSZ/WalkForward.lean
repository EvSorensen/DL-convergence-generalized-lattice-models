import KSZ.WalkFrame
import KSZ.WalkLimit
import KSZ.JointLaw
import KSZ.Trial
import KSZ.SwitchMarginal

/-!
# Forward Brownian stationarity from the stationary walk limit

At finite size we keep the input, the field and the recentered output
on a common probability space. In a subsequential limit the first
two have product law and the last has the Brownian marginal. The
localized variational calculation identifies it pathwise.
-/
open MeasureTheory Filter Topology
noncomputable section
namespace KSZ.Model.Stationary
attribute [local instance] diff_probability

variable {b : Boundary} {r : Rule} {e : Environment} {μ : Law} {W : ProfileLaw}
  {φ : ℕ → ℕ}

def sourceLaw (b : Boundary) (e : Environment) : ProbabilityMeasure (Layer × Noise) :=
  ⟨(iid ℤ b.diffLaw).prod (e.law : Measure Noise), inferInstance⟩

def triple (r : Rule) (c : Scales) (p : Times) (n : ℕ) (w : Layer × Noise) :
    (Profile × Kernel) × Profile :=
  ((walk c n w.1, field r c n w.2), evolved r c p n w)

theorem joint_limit (h : b.PC r) (p : Times)
    (hi : Tendsto (walkLaw b (b.pcScales h) ∘ φ) atTop (𝓝 W))
    (hk : Tendsto (laws r (b.pcScales h) e ∘ φ) atTop (𝓝 μ)) :
    let c := b.pcScales h
    ∃ ψ : ℕ → ℕ, ∃ π : ProbabilityMeasure ((Profile × Kernel) × Profile),
      StrictMono ψ ∧
      Tendsto (fun n => (sourceLaw b e).map (triple r c p (φ (ψ n)))) atTop (𝓝 π) ∧
      MeasurePreserving Prod.fst (π : Measure ((Profile × Kernel) × Profile)) (Window.inputLaw W μ) ∧
      MeasurePreserving Prod.snd (π : Measure ((Profile × Kernel) × Profile)) (W : Measure Profile) := by
  intro c
  let P := sourceLaw b e
  have h₁ (n : ℕ) : MeasurePreserving (Prod.fst ∘ triple r c p n) (P : Measure (Layer × Noise))
      ((walkLaw b c n : Measure Profile).prod (laws r c e n : Measure Kernel)) :=
    (walk_law b c n).prod (show MeasurePreserving (field r c n) (e.law : Measure Noise)
      (laws r c e n : Measure Kernel) from ⟨field_meas r c n,rfl⟩)
  have h₂ (n : ℕ) : MeasurePreserving (Prod.snd ∘ triple r c p n) (P : Measure (Layer × Noise))
      (walkLaw b c n : Measure Profile) :=
    outputWalk_law e h.toConditionalQuantile c n _ _ _
  have hm (n : ℕ) : Measurable (triple r c p n) :=
    (h₁ n).measurable.prodMk (h₂ n).measurable
  refine joint_subseq (J := fun n => P.map (triple r c p (φ n))) hi hk ?_ ?_
  · intro n
    apply Subtype.ext
    exact (Measure.map_map measurable_fst (hm (φ n))).trans (h₁ (φ n)).map_eq
  · intro n
    apply Subtype.ext
    exact (Measure.map_map measurable_snd (hm (φ n))).trans (h₂ (φ n)).map_eq

theorem walk_forward (h : b.PC r) (hd : VertexSharp r (b.pcScales h) e)
    (hp : StrictMono φ) (hk : Tendsto (laws r (b.pcScales h) e ∘ φ) atTop (𝓝 μ))
    (hw : TwoSided W) (hi : Tendsto (walkLaw b (b.pcScales h)) atTop (𝓝 W))
    (p : Times) (hs : p.s = 0) (T : Trial W μ p.t) : T.Forward := by
  let c := b.pcScales h
  let P := sourceLaw b e
  obtain ⟨ψ,π,hψ,hπ,h₁,h₂⟩ := joint_limit h p (hi.comp hp.tendsto_atTop) hk
  obtain ⟨γ,hγ,hframes⟩ := actual_frames e h p hs
  have hm (n : ℕ) : Measurable (triple r c p n) :=
    ((walk_meas c n).prodMap (field_meas r c n)).prodMk
      (outputWalk_law e h.toConditionalQuantile c n (rk n p.s)
        (rk n p.t - rk n p.s).toNat (ri c n p.t 0)).measurable
  have ha := ae_approximate_map (ν := P) (μ := π)
    (fun n => hm (φ (ψ n))) hπ hframes
  have htail := forwardTail (hd.interpolate.squareTail hp hk) p
  have hz : ∀ᵐ f ∂(W : Measure Profile), f 0 = 0 := by
    simpa using hw.1.eval_zero_ae_eq_zero
  unfold Trial.Forward
  rw [← h₁.map_eq,Measure.map_map T.centered_meas measurable_fst,← h₂.map_eq]
  apply Measure.map_congr
  filter_upwards [ha,h₁.quasiMeasurePreserving.ae T.eq,
    h₁.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd.ae htail),
    h₂.quasiMeasurePreserving.ae hz] with w hap he hh hzero
  obtain ⟨g,u,hg,hu,hlim⟩ := hap
  let a := φ ∘ ψ ∘ g
  have hn : Tendsto a atTop atTop := hp.tendsto_atTop.comp (hψ.tendsto_atTop.comp hg)
  have hf : ∀ᶠ n in atTop, WalkFrame r c γ p (a n) (u n).2 (walk c (a n) (u n).1)
      (evolved r c p (a n) (u n)) := by
    filter_upwards [hn.eventually (feasible c p.lt 0 0)] with n hn'
    exact hu n _ hn'.1
  have hleft := (continuous_fst.tendsto _).comp hlim
  have hlim' := walk_limit hn ((continuous_snd.tendsto _).comp hleft)
    ((continuous_fst.tendsto _).comp hleft) ((continuous_snd.tendsto _).comp hlim)
    hf hγ (hh w.2)
  ext y
  change T.Y w.1 y - T.Y w.1 0 = w.2 y
  rw [he y,he 0,p.flowAt_eq hs]
  exact (hlim' y).trans (by rw [hzero,sub_zero])

end KSZ.Model.Stationary

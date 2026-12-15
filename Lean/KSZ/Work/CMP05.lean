import KSZ.WalkPin
import KSZ.Work.CMP04
import KSZ.Work.CMP80
import KSZ.Work.REF06

/-!
# Forward equilibrium with the output height retained (§5.2)

The prelimit boundary law varies with the lattice size, while the
centering plane, the scales and the supporting rate stay fixed. A
joint subsequential limit carries the absolute pin in the compact
extended line. The Monge comparison with neighboring targets both
identifies the limiting profiles and rules out infinite pin values.

To handle real durations, change the lattice index so that the rounded
slab is a unit slab. The resulting limit is the dilation of the given
law. No scale invariance of a candidate is needed.
-/

open Filter Topology TopologicalSpace MeasureTheory Set
noncomputable section
namespace KSZ.Work.CMP05
open KSZ.Model KSZ.Model.Stationary KSZ.Model.Stationary.MovingTilt KSZ.SectionCopies
open KSZ.Window

variable {b : Boundary} {r : Rule} {e : Environment} {μ : Law} {W : ProfileLaw}
  {φ : ℕ → ℕ}

/-- The input layer changes with the row, independently of the noise. -/
def sampleLaw (h : b.PC r) (e : Environment) (θ : ℝ) (n : ℕ) :=
  sourceLaw (row b (b.pcScales h) (b.α * θ) n) e

private theorem walk_initial (c : Scales) (p : Times) (hs : p.s = 0) (n : ℕ)
    (A : Layer) (i : ℤ) :
    walk c n A (coord c n p.s i) = scaled c n 0 (pinned A) i := by
  have he : coord c n p.s i = i / space c n := by simp [coord, vertexSpace, rk, hs]
  rw [he, walk_at, scaled, Nat.cast_zero]
  ring

-- Use the same grid event for WalkFrame and PinFrame. In contrast with
-- actual_frames and actual_pins, the scales still refer to the original law.
private theorem frames (e : Environment) (h : b.PC r) (θ : ℝ) (p : Times) (hs : p.s = 0) :
    let c := b.pcScales h
    ∃ γ : ℝ, 0 < γ ∧ ∀ n : ℕ, ∀ᵐ w ∂(sampleLaw h e θ n : Measure (Layer × Noise)),
      rk n p.s < rk n p.t →
        WalkFrame r c γ p n w.2 (walk c n w.1) (evolved r c p n w) ∧
        PinFrame r c γ p n w.2 (walk c n w.1) (pin r c p n w) := by
  intro c
  obtain ⟨γ,hg,_⟩ := stationary_grid e h
  refine ⟨γ,hg.pos,fun n => ?_⟩
  let d := row b c (b.α * θ) n
  have hp : d.PC r := row_pc h c _ n
  have hi : d.I = b.I := by
    classical
    unfold d row
    split
    · exact b.tilt_I _
    · rfl
  have hr : Rate d r γ := ⟨hg.pos, fun u hu => by rw [hi]; exact hg.convex u hu⟩
  change ∀ᵐ w ∂((iid ℤ d.diffLaw).prod (e.law : Measure Noise)), _
  filter_upwards [valid_layer e hp, Measure.quasiMeasurePreserving_snd.ae (valid_of_PC d r e hp),
    Measure.quasiMeasurePreserving_snd.ae (marks_ae d r e hp)] with w hl hv hm hn
  have hstat := stationary_grid_pointwise hp hr hv hm hl c n
  have hmon := grid_monge_pointwise hp hv hm c n
  let k := rk n p.s
  let l := rk n p.t
  let t := (l-k).toNat
  change k < l at hn
  have he : k + (t:ℤ) = l := by unfold t; omega
  have score (j : ℤ) := hstat k t j
  dsimp only at score
  rw [he] at score
  constructor
  · refine ⟨fun i j a d => hmon k i j l a d,
      scaled c n t (H r w k t) (ri c n p.t 0), fun j => ?_⟩
    have hd := evolved_at r c p n w j
    dsimp only at hd
    constructor
    · intro i hi hz
      have hj : i ∈ Finset.Icc (j-(t:ℤ)) j := by
        rw [Finset.mem_Icc]
        change k-i ≤ l-j at hz
        omega
      rw [walk_initial c p hs, hd]
      exact (score j).1 i hj
    · obtain ⟨i, hi, hu⟩ := (score j).2
      rw [Finset.mem_Icc] at hi
      refine ⟨i, hi.2, show k-i ≤ l-j by omega, ?_⟩
      rw [walk_initial c p hs, hd]
      exact hu
  · let j := ri c n p.t 0
    constructor
    · intro i hi hi'
      change i ≤ j at hi
      change k-i ≤ l-j at hi'
      have hmem : i ∈ Finset.Icc (j-(t:ℤ)) j := by rw [Finset.mem_Icc]; omega
      simp only [walk_initial c p hs]
      exact (score j).1 i hmem
    · obtain ⟨i,hi,hu⟩ := (score j).2
      rw [Finset.mem_Icc] at hi
      refine ⟨i,hi.2,show k-i ≤ l-j by omega,?_⟩
      simp only [walk_initial c p hs]
      exact hu

attribute [local instance] diff_probability

-- WalkForward and WalkPinCompact with row-dependent source measures.
private theorem moving_joint (h : b.PC r) (θ : ℝ) (p : Times)
    (hi : Tendsto (MovingTilt.law h θ ∘ φ) atTop (𝓝 W))
    (hk : Tendsto (laws r (b.pcScales h) e ∘ φ) atTop (𝓝 μ)) :
    let c := b.pcScales h
    ∃ ψ : ℕ → ℕ, ∃ π : ProbabilityMeasure ((Profile × Kernel) × Profile),
      StrictMono ψ ∧
      Tendsto (fun n => (sampleLaw h e θ (φ (ψ n))).map (triple r c p (φ (ψ n)))) atTop (𝓝 π) ∧
      MeasurePreserving Prod.fst (π : Measure ((Profile × Kernel) × Profile)) (Window.inputLaw W μ) ∧
      MeasurePreserving Prod.snd (π : Measure ((Profile × Kernel) × Profile)) (W : Measure Profile) := by
  intro c
  let P := sampleLaw h e θ
  let d := row b c (b.α * θ)
  have h₁ (n : ℕ) : MeasurePreserving (Prod.fst ∘ triple r c p n) (P n : Measure (Layer × Noise))
      ((walkLaw (d n) c n : Measure Profile).prod (laws r c e n : Measure Kernel)) :=
    (walk_law (d n) c n).prod (show MeasurePreserving (field r c n) (e.law : Measure Noise)
      (laws r c e n : Measure Kernel) from ⟨field_meas r c n,rfl⟩)
  have h₂ (n : ℕ) : MeasurePreserving (Prod.snd ∘ triple r c p n) (P n : Measure (Layer × Noise))
      (walkLaw (d n) c n : Measure Profile) :=
    outputWalk_law e (row_pc h c (b.α * θ) n).toConditionalQuantile c n _ _ _
  have hm (n : ℕ) : Measurable (triple r c p n) :=
    (h₁ n).measurable.prodMk (h₂ n).measurable
  refine joint_subseq (J := fun n => (P (φ n)).map (triple r c p (φ n))) hi hk ?_ ?_
  · intro n
    apply Subtype.ext
    exact (Measure.map_map measurable_fst (hm (φ n))).trans (h₁ (φ n)).map_eq
  · intro n
    apply Subtype.ext
    exact (Measure.map_map measurable_snd (hm (φ n))).trans (h₂ (φ n)).map_eq

private theorem tight_triples {ρ : ℕ → ProbabilityMeasure ((Profile × Kernel) × Profile)}
    {ν : ProbabilityMeasure ((Profile × Kernel) × Profile)}
    (hw : Tendsto ρ atTop (𝓝 ν)) :
    IsTightMeasureSet {((P : ProbabilityMeasure ((Profile × Kernel) × Profile)) :
      Measure ((Profile × Kernel) × Profile)) | P ∈ range ρ} := by
  let _ := UniformSpace.metricSpace ((Profile × Kernel) × Profile)
  exact isTightMeasureSet_of_isCompact_closure (S := range ρ)
    (hw.isCompact_insert_range.closure_of_subset (Set.subset_insert _ _))

private theorem lift_limit (J : ℕ → ProbabilityMeasure Marked)
    {π : ProbabilityMeasure ((Profile × Kernel) × Profile)}
    (hj : Tendsto (fun n => (J n).map Prod.fst) atTop (𝓝 π)) :
    ∃ ψ : ℕ → ℕ, ∃ ξ : ProbabilityMeasure Marked,
      StrictMono ψ ∧ Tendsto (J ∘ ψ) atTop (𝓝 ξ) ∧
      MeasurePreserving Prod.fst (ξ : Measure Marked)
        (π : Measure ((Profile × Kernel) × Profile)) := by
  have ht : IsTightMeasureSet
      {((P : ProbabilityMeasure Marked) : Measure Marked) | P ∈ range J} := by
    apply IsTightMeasureSet.prodMk
    · apply (tight_triples hj).subset
      rintro _ ⟨_,⟨_,⟨n,rfl⟩,rfl⟩,rfl⟩
      exact ⟨(J n).map Prod.fst,⟨n,rfl⟩,rfl⟩
    · exact IsTightMeasureSet.of_compactSpace
  have hc := isCompact_closure_of_isTightMeasureSet (S := range J) ht
  obtain ⟨ξ,_,ψ,hψ,hξ⟩ := hc.tendsto_subseq (x := J)
    (fun n => subset_closure (Set.mem_range_self n))
  have he : ξ.map Prod.fst = π := tendsto_nhds_unique
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hξ continuous_fst)
    (hj.comp hψ.tendsto_atTop)
  exact ⟨ψ,ξ,hψ,hξ,measurable_fst,congrArg ProbabilityMeasure.toMeasure he⟩

private theorem moving_marked (h : b.PC r) (θ : ℝ) (p : Times)
    (hi : Tendsto (MovingTilt.law h θ ∘ φ) atTop (𝓝 W))
    (hk : Tendsto (laws r (b.pcScales h) e ∘ φ) atTop (𝓝 μ)) :
    let c := b.pcScales h
    ∃ ψ : ℕ → ℕ, ∃ ξ : ProbabilityMeasure Marked,
      StrictMono ψ ∧
      Tendsto (fun n => (sampleLaw h e θ (φ (ψ n))).map (marked r c p (φ (ψ n)))) atTop (𝓝 ξ) ∧
      MeasurePreserving (fun z => z.1.1) (ξ : Measure Marked) (Window.inputLaw W μ) ∧
      MeasurePreserving (fun z => z.1.2) (ξ : Measure Marked) (W : Measure Profile) := by
  intro c
  obtain ⟨ψ,π,hψ,hπ,h₁,h₂⟩ := moving_joint h θ p hi hk
  let J := fun n => (sampleLaw h e θ (φ (ψ n))).map (marked r c p (φ (ψ n)))
  have hj : Tendsto (fun n => (J n).map Prod.fst) atTop (𝓝 π) := by
    refine hπ.congr' (Eventually.of_forall fun n => ?_)
    apply Subtype.ext
    exact (Measure.map_map measurable_fst (marked_meas r c p _)).symm
  obtain ⟨g,ξ,hg,hξ,h₀⟩ := lift_limit J hj
  exact ⟨ψ ∘ g,ξ,hψ.comp hg,hξ,h₁.comp h₀,h₂.comp h₀⟩

-- The closed-tail argument of ae_approximate_map with a different
-- full-measure set and sampling measure at each index.
private theorem moving_approximate {X Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
    [HasOuterApproxClosed X] [FirstCountableTopology X]
    {ν : ℕ → ProbabilityMeasure Ω} {μ : ProbabilityMeasure X}
    {f : ℕ → Ω → X} (hf : ∀ n, Measurable (f n))
    (hw : Tendsto (fun n => (ν n).map (f n)) atTop (𝓝 μ))
    {P : ℕ → Ω → Prop} (hg : ∀ n, ∀ᵐ ω ∂(ν n : Measure Ω), P n ω) :
    ∀ᵐ x ∂(μ : Measure X), ∃ (ψ : ℕ → ℕ) (ω : ℕ → Ω),
      Tendsto ψ atTop atTop ∧ (∀ n, P (ψ n) (ω n)) ∧
      Tendsto (fun n => f (ψ n) (ω n)) atTop (𝓝 x) := by
  let S : ℕ → Set X := fun N => {x | ∃ n ≥ N, ∃ ω, P n ω ∧ f n ω = x}
  have hs : ∀ᵐ x ∂(μ : Measure X), ∀ N, x ∈ closure (S N) := by
    apply ae_all_iff.mpr
    intro N
    have ho : IsOpen (closure (S N))ᶜ := isClosed_closure.isOpen_compl
    apply ae_iff.mpr
    change (μ : Measure X) (closure (S N))ᶜ = 0
    refine nonpos_iff_eq_zero.mp ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto hw ho).trans ?_)
    refine (liminf_le_limsup).trans (limsup_le_of_le (h := ?_))
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (hf n) ho.measurableSet]
    apply le_of_eq
    refine measure_mono_null ?_ (ae_iff.mp (hg n))
    intro ω hω hgood
    exact hω (subset_closure (show f n ω ∈ S N from ⟨n, hn, ω, hgood, rfl⟩))
  filter_upwards [hs] with x hx
  obtain ⟨U, hU⟩ := (𝓝 x).exists_antitone_basis
  have hadm (N : ℕ) : ∃ n ≥ N, ∃ ω, P n ω ∧ f n ω ∈ U N := by
    obtain ⟨_, hu, n, hn, ω, hw, rfl⟩ :=
      mem_closure_iff_nhds.mp (hx N) (U N) (hU.mem N)
    exact ⟨n, hn, ω, hw, hu⟩
  choose ψ hψ ω hgω hω using hadm
  exact ⟨ψ, ω, tendsto_atTop_mono hψ tendsto_id, hgω, hU.tendsto hω⟩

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
    z.1.2 = T.centered z.1.1 ∧ z.2 = (T.Y z.1.1 0 : EReal) := by
  have hleft := (continuous_fst.fst.tendsto _).comp hl
  have hK : Tendsto (fun n => field r c (a n) (u n).2) atTop (𝓝 z.1.1.2) :=
    (continuous_snd.tendsto _).comp hleft
  have hB : Tendsto (fun n => walk c (a n) (u n).1) atTop (𝓝 z.1.1.1) :=
    (continuous_fst.tendsto _).comp hleft
  have hU : Tendsto (fun n => evolved r c p (a n) (u n)) atTop (𝓝 z.1.2) :=
    (continuous_fst.snd.tendsto _).comp hl
  have hpin : Tendsto (fun n => (pin r c p (a n) (u n) : EReal)) atTop (𝓝 z.2) :=
    (continuous_snd.tendsto _).comp hl
  constructor
  · ext y
    change z.1.2 y = T.Y z.1.1 y - T.Y z.1.1 0
    rw [he y,he 0,p.flowAt_eq hs]
    exact ((walk_limit hn hK hB hU hf hg ht y).trans (by rw [hz,sub_zero])).symm
  · rw [he 0,p.flowAt_eq hs]
    obtain ⟨R,_,hb,ha⟩ := ht 0
    exact identified_pin hn hK hB hpin hg hg' hp
      (walk_trapped (R := R) (p := p) (y := 0) hn hK hU hf hg ha hb)

/-- A marked weak limit records the whole centered continuous output and
the absolute height at the origin jointly with the independent inputs.
Every point in a set of full measure is on the variational graph. -/
theorem marked_graph (h : b.PC r) (htail : SquareTail μ) (hp : StrictMono φ)
    (hk : Tendsto (laws r (b.pcScales h) e ∘ φ) atTop (𝓝 μ))
    (hw : TwoSided W) (θ : ℝ) (p : Times) (hs : p.s = 0)
    (T : Trial (W.map (addSlope (2 * (b.α * θ)))) μ p.t) :
    let c := b.pcScales h
    let V := W.map (addSlope (2 * (b.α * θ)))
    ∃ ψ : ℕ → ℕ, ∃ π : ProbabilityMeasure Marked, StrictMono ψ ∧
      Tendsto (fun n => (sampleLaw h e θ (φ (ψ n))).map (marked r c p (φ (ψ n)))) atTop (𝓝 π) ∧
      MeasurePreserving (fun z => z.1.1) (π : Measure Marked) (inputLaw V μ) ∧
      MeasurePreserving (fun z => z.1.2) (π : Measure Marked) (V : Measure Profile) ∧
      ∀ᵐ z ∂(π : Measure Marked), z.1.2 = T.centered z.1.1 ∧ z.2 = (T.Y z.1.1 0 : EReal) := by
  intro c V
  have hi := (MovingTilt.convergence h hw θ).comp hp.tendsto_atTop
  obtain ⟨ψ,π,hψ,hπ,h₁,h₂⟩ := moving_marked h θ p hi hk
  refine ⟨ψ,π,hψ,hπ,h₁,h₂,?_⟩
  obtain ⟨γ,hγ,hframes⟩ := frames e h θ p hs
  have ha := moving_approximate (ν := fun n => sampleLaw h e θ (φ (ψ n))) (μ := π)
    (fun n => marked_meas r c p (φ (ψ n))) hπ (fun n => hframes (φ (ψ n)))
  have ht := forwardTail htail p
  have hz : ∀ᵐ f ∂(V : Measure Profile), f 0 = 0 := by
    have hm : Measurable (addSlope (2 * (b.α * θ))) :=
      (continuous_addSlope.comp (continuous_const.prodMk continuous_id)).measurable
    apply (ae_map_iff hm.aemeasurable
      (measurableSet_eq_fun (ContinuousMap.measurable_eval (0:ℝ)) measurable_const)).2
    simpa [addSlope] using hw.1.eval_zero_ae_eq_zero
  filter_upwards [ha,h₁.quasiMeasurePreserving.ae T.eq,
    h₁.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd.ae ht),
    h₂.quasiMeasurePreserving.ae hz] with z hap he hh hzero
  obtain ⟨g,u,hg,hu,hlim⟩ := hap
  let a := φ ∘ ψ ∘ g
  have hn : Tendsto a atTop atTop := hp.tendsto_atTop.comp (hψ.tendsto_atTop.comp hg)
  refine identify (r := r) (c := c) (p := p) (u := u) (z := z) hs T hn hlim hγ hγ
    ?_ ?_ he hzero (hh z.1.2)
  · filter_upwards [hn.eventually (feasible c p.lt 0 0)] with n hn'
    exact (hu n hn'.1).1
  · filter_upwards [hn.eventually (feasible c p.lt 0 0)] with n hn'
    exact (hu n hn'.1).2

private theorem unique_subseq {X : Type*} [TopologicalSpace X] {u : ℕ → X} {x : X}
    (h : ∀ a : ℕ → ℕ, StrictMono a → ∃ ψ : ℕ → ℕ,
      Tendsto (fun n => u (a (ψ n))) atTop (𝓝 x)) :
    Tendsto u atTop (𝓝 x) := by
  rw [tendsto_def]
  intro s hmem
  by_contra hb
  obtain ⟨a,ha,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hb)
  obtain ⟨ψ,hψ⟩ := h a ha
  obtain ⟨n,hn⟩ := (hψ.eventually hmem).exists
  exact hbad (ψ n) hn

/-- Record the two inputs, stationary increments and absolute pin. -/
def graph {t : ℝ} (T : Trial W μ t) (v : LocalSample) : Marked :=
  ((v, T.centered v), (T.Y v 0 : EReal))

private theorem graph_law {t : ℝ} (T : Trial W μ t) (π : ProbabilityMeasure Marked)
    (h₁ : MeasurePreserving (fun z => z.1.1) (π : Measure Marked) (inputLaw W μ))
    (hg : ∀ᵐ z ∂(π : Measure Marked), z.1.2 = T.centered z.1.1 ∧ z.2 = (T.Y z.1.1 0 : EReal)) :
    π = (W.prod μ).map (graph T) := by
  have hm : Measurable (graph T) := (measurable_id.prodMk T.centered_meas).prodMk
    ((ContinuousMap.measurable_eval (0:ℝ)).comp T.meas).coe_real_ereal
  apply Subtype.ext
  change (π : Measure Marked) = (inputLaw W μ).map (graph T)
  rw [← h₁.map_eq, Measure.map_map hm h₁.measurable]
  refine (Measure.map_id (μ := (π : Measure Marked))).symm.trans (Measure.map_congr ?_)
  filter_upwards [hg] with z hz
  change z = ((z.1.1, T.centered z.1.1), (T.Y z.1.1 0 : EReal))
  exact Prod.ext (Prod.ext rfl hz.1) hz.2

/-- The extra subsequence disappears because the graph has a unique law.
The profile coordinates carry the compact-open topology. -/
theorem joint (h : b.PC r) (htail : SquareTail μ) (hp : StrictMono φ)
    (hk : Tendsto (laws r (b.pcScales h) e ∘ φ) atTop (𝓝 μ))
    (hw : TwoSided W) (θ : ℝ) (p : Times) (hs : p.s = 0)
    (T : Trial (W.map (addSlope (2 * (b.α * θ)))) μ p.t) :
    let V := W.map (addSlope (2 * (b.α * θ)))
    Tendsto (fun n => (sampleLaw h e θ (φ n)).map (marked r (b.pcScales h) p (φ n))) atTop
      (𝓝 ((V.prod μ).map (graph T))) := by
  intro V
  let J := fun n => (sampleLaw h e θ n).map (marked r (b.pcScales h) p n)
  refine unique_subseq (u := J ∘ φ) (x := (V.prod μ).map (graph T)) fun a ha => ?_
  have hk' : Tendsto (laws r (b.pcScales h) e ∘ (φ ∘ a)) atTop (𝓝 μ) := by
    rw [← Function.comp_assoc]
    exact hk.comp ha.tendsto_atTop
  obtain ⟨ψ,π,_,hπ,h₁,_,hg⟩ :=
    marked_graph h htail (hp.comp ha) hk' hw θ p hs T
  rw [graph_law T π h₁ hg] at hπ
  exact ⟨ψ,hπ⟩

/-- Completing the square puts the linear slope into the kernel, with a
deterministic affine correction in the output coordinate. -/
private theorem tilted_continuous {K : ℝ → ℝ → ℝ} (hk : ParabolicUpper K)
    (hc : Continuous (Function.uncurry K)) {f : Profile} {m : ℝ}
    (hf : PairBounds.Slow (addSlope (-m) f)) :
    Continuous (profileOut K f) ∧ ∀ y, BddAbove (range fun x => f x + K x y) := by
  obtain ⟨h, C, hh, hC, hK⟩ := hk
  let g := addSlope (-m) f
  let L := fun x y => K x y + m * (x-y) - h*m^2/2
  let a := fun y => m*y + h*m^2/2
  have hL : ParabolicUpper L := by
    refine ⟨2*h, C, by positivity, hC, fun x y => le_trans ?_ (hK x y)⟩
    unfold L
    field_simp
    nlinarith [sq_nonneg (x-y-h*m)]
  have hg : Probe.Mild g := by
    obtain ⟨A, hA⟩ := hf
    exact ⟨A, fun x => by unfold g; linarith [hA x, abs_nonneg x]⟩
  have hco := Probe.coercive hL hg
  have he (x y : ℝ) : f x + K x y = g x + L x y + a y := by
    simp only [g, L, a, addSlope, ContinuousMap.coe_mk]
    ring
  constructor
  · have eq : profileOut K f = fun y => profileOut L g y + a y := by
      funext y
      symm
      refine ((OrderIso.addRight (a y)).map_ciSup (hco.boundedAbove y)).trans ?_
      apply congrArg iSup
      funext x
      exact (he x y).symm
    rw [eq]
    have hLc : Continuous (Function.uncurry L) :=
      (hc.add (continuous_const.mul (continuous_fst.sub continuous_snd))).sub continuous_const
    exact (hco.output_continuous hLc g.continuous).add (by unfold a; fun_prop)
  · intro y
    obtain ⟨M, hM⟩ := hco.boundedAbove y
    refine ⟨M + a y, forall_mem_range.mpr fun x => ?_⟩
    rw [he]
    exact add_le_add_left (hM (mem_range_self x)) _

/-- Rational evaluations recover an entire continuous path measurably. -/
private theorem profile_reading :
    MeasurableEmbedding (fun f : Profile => fun r : ℚ => f r) := by
  have hm : Measurable (fun f : Profile => fun r : ℚ => f r) :=
    Measurable.of_eval fun r => ContinuousMap.measurable_eval (r:ℝ)
  apply hm.measurableEmbedding
  intro f g h
  ext x
  exact Rat.denseRange_cast.induction_on (p := fun z : ℝ => f z = g z) x
    (isClosed_eq f.continuous g.continuous) (fun r => congrFun h r)

/-- A single continuous version works simultaneously at all destinations. -/
theorem tilted_trial {μ : Law} {W : ProfileLaw} (hw : TwoSided W) (hu : UpperLaw μ)
    (q : Times) (hs : q.s = 0) (m : ℝ) :
    Nonempty (Trial (W.map (addSlope m)) μ (q.t:ℝ)) ∧
    ∀ᵐ p ∂inputLaw (W.map (addSlope m)) μ,
      ∀ y, BddAbove (range fun x => p.1 x + q.sectionAt p.2 x y) := by
  have hm : Measurable (addSlope m) :=
    (continuous_addSlope.comp (continuous_const.prodMk continuous_id)).measurable
  have he : MeasurableEmbedding (addSlope m) := by
    apply hm.measurableEmbedding
    intro f g h
    ext x
    exact add_right_cancel (show f x + m*x = g x + m*x from congrArg (fun F : Profile => F x) h)
  have hf : ∀ᵐ f ∂(W.map (addSlope m) : Measure Profile), PairBounds.Slow (addSlope (-m) f) := by
    rw [ProbabilityMeasure.toMeasure_map, he.ae_map_iff]
    filter_upwards [PairBounds.slow hw] with f h
    have eq : addSlope (-m) (addSlope m f) = f := by
      ext x
      simp [addSlope]
    rwa [eq]
  have hc : ∀ᵐ p ∂inputLaw (W.map (addSlope m)) μ,
      Continuous (profileOut (q.sectionAt p.2) p.1) ∧
      ∀ y, BddAbove (range fun x => p.1 x + q.sectionAt p.2 x y) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hf,
      Measure.quasiMeasurePreserving_snd.ae (hu q)] with p hb hk
    exact tilted_continuous hk (q.continuous p.2) hb
  let F := fun p : LocalSample => atRationals q p.1 p.2
  have hF : Measurable F := measurable_transition_family q
    (f := fun p : LocalSample => p.1) (K := Prod.snd) (fun p => p.1.continuous)
    (fun x => (ContinuousMap.measurable_eval x).comp measurable_fst) measurable_snd
  refine ⟨⟨⟨profile_reading.invFun ∘ F, profile_reading.measurable_invFun.comp hF, ?_⟩⟩,
    hc.mono fun _ h => h.2⟩
  filter_upwards [hc] with p hp y
  let Y : Profile := ⟨profileOut (q.sectionAt p.2) p.1, hp.1⟩
  have eq : profile_reading.invFun (F p) = Y := profile_reading.leftInverse_invFun Y
  rw [Function.comp_apply, eq, q.flowAt_eq hs]
  rfl

/-! ### Scaling a subsequential limit by reindexing the lattice -/

private def scaleEndpoints (h : Duration) (d : Domain) : Domain :=
  ⟨(((h : ℝ) * d.val.1.1, (h : ℝ) ^ (2/3 : ℝ) * d.val.1.2),
    ((h : ℝ) * d.val.2.1, (h : ℝ) ^ (2/3 : ℝ) * d.val.2.2)),
    mul_lt_mul_of_pos_left (show d.val.1.1 < d.val.2.1 from d.property) h.property⟩

private theorem scale_continuous :
    Continuous (fun p : (Duration × Kernel) × Domain =>
      (p.1.1 : ℝ) ^ (-(1/3) : ℝ) * p.1.2 (scaleEndpoints p.1.1 p.2)) := by
  have ht : Continuous (fun p : (Duration × Kernel) × Domain => (p.1.1 : ℝ)) := by fun_prop
  have hs := ht.rpow_const (p := (2/3 : ℝ)) fun p => Or.inl (ne_of_gt p.1.1.property)
  have he : Continuous (fun p : (Duration × Kernel) × Domain => scaleEndpoints p.1.1 p.2) := by
    have hc : Continuous (fun p : (Duration × Kernel) × Domain => p.2.val) := by fun_prop
    exact (((ht.mul hc.fst.fst).prodMk (hs.mul hc.fst.snd)).prodMk
      ((ht.mul hc.snd.fst).prodMk (hs.mul hc.snd.snd))).subtype_mk _
  exact (ht.rpow_const (fun p => Or.inl (ne_of_gt p.1.1.property))).mul
    ((continuous_snd.comp continuous_fst).eval he)

private def scaleMap : C(Duration × Kernel, Kernel) :=
  (⟨_, scale_continuous⟩ : C((Duration × Kernel) × Domain, ℝ)).curry

/-- View the whole kernel on a time scale of length h. -/
def dilate (h : Duration) (K : Kernel) : Kernel := scaleMap (h, K)

theorem dilate_apply (h : Duration) (K : Kernel) (d : Domain) :
    dilate h K d = (h : ℝ) ^ (-(1/3) : ℝ) *
      K ⟨(((h : ℝ) * d.val.1.1, (h : ℝ) ^ (2/3 : ℝ) * d.val.1.2),
        ((h : ℝ) * d.val.2.1, (h : ℝ) ^ (2/3 : ℝ) * d.val.2.2)),
        mul_lt_mul_of_pos_left (show d.val.1.1 < d.val.2.1 from d.property) h.property⟩ := rfl

theorem dilate_meas (h : Duration) : Measurable (dilate h) :=
  (scaleMap.continuous.comp (continuous_const.prodMk continuous_id)).measurable

private theorem lin_smul (v : ℝ) (f : ℤ → ℝ) (x : ℝ) :
    lin (fun i => v * f i) x = v * lin f x := by
  unfold lin
  ring

/-- The stencil is unchanged at a rescaled integer size. This includes the
zero filling on infeasible pairs and the interpolation between layers. -/
private theorem dilate_field (r : Rule) (c : Scales) {n m : ℕ} (h : Duration)
    (hm : N m = N n * (h : ℝ)) (ω : Noise) :
    dilate h (field r c n ω) = field r c m ω := by
  have hn : 0 < N n := by unfold N; positivity
  have hs (k : ℤ) (x : ℝ) :
      station c m k x = station c n k ((h : ℝ) ^ (2/3 : ℝ) * x) := by
    simp only [station, space, hm, Real.mul_rpow hn.le h.property.le, mul_assoc]
  have hv : vertical c m = vertical c n * (h : ℝ) ^ (1/3 : ℝ) := by
    simp only [vertical, hm, Real.mul_rpow hn.le h.property.le, mul_assoc]
  have hg (k i l j : ℤ) : grid r c m ω k i l j =
      (h : ℝ) ^ (-(1/3) : ℝ) * grid r c n ω k i l j := by
    unfold grid
    split
    · rw [hv, Real.rpow_neg h.property.le, inv_mul_eq_div, div_div]
    · rw [mul_zero]
  ext d
  rw [dilate_apply]
  change (h : ℝ) ^ (-(1/3) : ℝ) * interp r c n ω
    ((h : ℝ) * d.val.1.1) ((h : ℝ) ^ (2/3 : ℝ) * d.val.1.2)
    ((h : ℝ) * d.val.2.1) ((h : ℝ) ^ (2/3 : ℝ) * d.val.2.2) =
      interp r c m ω d.val.1.1 d.val.1.2 d.val.2.1 d.val.2.2
  simp only [interp, hs, hg, lin_smul, hm, mul_assoc (N n)]

private theorem dilate_laws (r : Rule) (c : Scales) (e : Environment)
    {n m : ℕ} (h : Duration) (hm : N m = N n * (h : ℝ)) :
    (laws r c e n).map (dilate h) = laws r c e m := by
  apply Subtype.ext
  change ((e.law : Measure Noise).map (field r c n)).map (dilate h) =
    (e.law : Measure Noise).map (field r c m)
  rw [Measure.map_map (dilate_meas _) (field_meas _ _ _)]
  have he : dilate h ∘ field r c n = field r c m := funext (dilate_field r c h hm)
  rw [he]

private theorem size_change (h : Duration) :
    ∀ᶠ n in atTop, N ((rk n h).toNat - 1) = N n * (SectionCopies.rounded h n : ℝ) := by
  filter_upwards [rounded_eventually h] with n hn
  rw [hn.2, mul_div_cancel₀ _ (show 0 < N n by unfold N; positivity).ne']
  have he : (((rk n h).toNat - 1 : ℕ) : ℤ) + 1 = rk n h := by omega
  unfold N
  exact_mod_cast he

private theorem index_tendsto (h : Duration) :
    Tendsto (fun n => (rk n h).toNat - 1) atTop atTop := by
  have hN : Tendsto N atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hk : Tendsto (fun n => rk n h) atTop atTop :=
    tendsto_floor_atTop.comp (hN.atTop_mul_const h.property)
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [hk.eventually (eventually_ge_atTop ((b : ℤ) + 1))] with n hn
  omega

/-- Dilation of any subsequential limit is another subsequential limit for
the same environment and scales. No scale invariance is assumed. -/
theorem reindex {r : Rule} {c : Scales} {e : Environment} {μ : Law} {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (hl : Tendsto (laws r c e ∘ φ) atTop (𝓝 μ)) (h : Duration) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (laws r c e ∘ ψ) atTop (𝓝 (μ.map (dilate h))) := by
  let m := fun n => (rk (φ n) h).toNat - 1
  have hm : Tendsto m atTop atTop := (index_tendsto h).comp hφ.tendsto_atTop
  have hw := moving_map hl ((rounded_tendsto h).comp hφ.tendsto_atTop)
    (f := fun p : Duration × Kernel => dilate p.1 p.2) scaleMap.continuous
  have hlim : Tendsto (laws r c e ∘ m) atTop (𝓝 (μ.map (dilate h))) := by
    refine hw.congr' ?_
    filter_upwards [hφ.tendsto_atTop.eventually (size_change h)] with n hn
    exact dilate_laws r c e (SectionCopies.rounded h (φ n)) hn
  obtain ⟨ψ, hψ, hψ'⟩ := strictMono_subseq_of_tendsto_atTop hm
  refine ⟨m ∘ ψ, hψ', ?_⟩
  rw [← Function.comp_assoc]
  exact hlim.comp hψ.tendsto_atTop

/-- Measurable variational realization with the specified stationary increments. -/
structure Output (W : ProfileLaw) (μ : Law) (t : ℝ) (ht : 0 < t) (m : ℝ)
    (Y : LocalSample → Profile) : Prop where
  meas : Measurable Y
  realises : ∀ᵐ p ∂inputLaw W μ, ∀ y : ℝ,
    BddAbove (range fun x => addSlope m p.1 x + timeSlice ht p.2 x y) ∧
    Y p y = flowAt p.2 t (addSlope m p.1) y
  invariant : MeasurePreserving (REF06.repin ∘ Y) (inputLaw W μ)
    ((W : Measure Profile).map (addSlope m))

private def down (h : Duration) (a : ℝ) : LocalSample → LocalSample :=
  Prod.map (REF06.scaleB a⁻¹) (dilate h)

private theorem down_score (h : Duration) {a : ℝ} (ha : 0 < a)
    (he : a = (h : ℝ) ^ (1/3 : ℝ)) (m : ℝ) (p : LocalSample) (x y : ℝ) :
    a * (addSlope (a*m) (down h a p).1 (x / a^2) +
      timeSlice zero_lt_one (down h a p).2 (x / a^2) (y / a^2)) =
        addSlope m p.1 x + timeSlice h.property p.2 x y := by
  have hs : (h : ℝ) ^ (2/3 : ℝ) = a^2 := by
    rw [he, ← Real.rpow_mul_natCast h.property.le]
    norm_num
  have hk : timeSlice zero_lt_one (down h a p).2 (x / a^2) (y / a^2) =
      a⁻¹ * timeSlice h.property p.2 x y := by
    change timeSlice zero_lt_one (dilate h p.2) (x / a^2) (y / a^2) = _
    simp only [timeSlice, dilate_apply, Real.rpow_neg h.property.le, ← he, hs, mul_zero,
      mul_one, mul_div_cancel₀ _ (pow_ne_zero 2 ha.ne')]
  rw [hk]
  change a * (a⁻¹ * p.1 (x / a^2 / (a⁻¹)^2) + a*m*(x / a^2) +
    a⁻¹ * timeSlice h.property p.2 x y) = p.1 x + m*x + _
  rw [inv_pow, div_inv_eq_mul, div_mul_cancel₀ _ (pow_ne_zero 2 ha.ne')]
  field_simp

private theorem down_flow (h : Duration) {a : ℝ} (ha : 0 < a)
    (he : a = (h : ℝ) ^ (1/3 : ℝ)) (m : ℝ) (p : LocalSample) (y : ℝ) :
    a * flowAt (down h a p).2 1 (addSlope (a*m) (down h a p).1) (y / a^2) =
      flowAt p.2 h (addSlope m p.1) y := by
  rw [flowAt, dite_eq_left zero_lt_one, flowAt, dite_eq_left (show 0 < (h : ℝ) from h.property),
    Real.mul_iSup_of_nonneg ha.le]
  symm
  refine Function.Surjective.iSup_congr (fun x : ℝ => x / a^2) ?_ (down_score h ha he m p · y)
  exact fun z => ⟨z * a^2, mul_div_cancel_right₀ _ (by positivity)⟩

private theorem scale_drift {W : ProfileLaw} (hw : TwoSided W) {a : ℝ} (ha : 0 < a) (m : ℝ) :
    MeasurePreserving (REF06.scaleB a) ((W : Measure Profile).map (addSlope (a*m)))
      ((W : Measure Profile).map (addSlope m)) := by
  have hlin (z : ℝ) : Measurable (addSlope z) :=
    (continuous_addSlope.comp (continuous_const.prodMk continuous_id)).measurable
  have hscale := REF06.scaleB_preserving hw ha
  have hs : REF06.scaleB a ∘ addSlope (a*m) = addSlope m ∘ REF06.scaleB a := by
    funext f
    ext x
    change a * (f (x / a^2) + a*m*(x / a^2)) = a * f (x / a^2) + m*x
    rw [mul_add]
    field_simp
  refine ⟨hscale.measurable, ?_⟩
  rw [Measure.map_map hscale.measurable (hlin _), hs,
    ← Measure.map_map (hlin _) hscale.measurable, hscale.map_eq]

/-- Return a unit-time output for the dilated law to time `h`.
The same output transports the first moment once it is known at time one. -/
theorem scale_output {W : ProfileLaw} {μ : Law} (hw : TwoSided W) (h : Duration) (m : ℝ)
    {Y : LocalSample → Profile}
    (ho : Output W (μ.map (dilate h)) 1 zero_lt_one ((h : ℝ) ^ (1/3 : ℝ) * m) Y) :
    ∃ V, Output W μ h.val h.property m V ∧
      ((Integrable (fun p => Y p 0) (inputLaw W (μ.map (dilate h))) ∧
        (∫ p, Y p 0 ∂inputLaw W (μ.map (dilate h))) = ((h : ℝ) ^ (1/3 : ℝ) * m)^2 / 4) →
       Integrable (fun p => V p 0) (inputLaw W μ) ∧
       (∫ p, V p 0 ∂inputLaw W μ) = (h : ℝ) * m ^ 2 / 4) := by
  let a := (h : ℝ) ^ (1/3 : ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos h.property _
  have hc : a ^ 3 = (h : ℝ) := by
    rw [show a = (h : ℝ) ^ (1/3 : ℝ) from rfl, ← Real.rpow_mul_natCast h.property.le]
    norm_num
  have hk : MeasurePreserving (dilate h) (μ : Measure Kernel)
      (μ.map (dilate h) : Measure Kernel) := ⟨dilate_meas h, rfl⟩
  have hr : MeasurePreserving (down h a) (inputLaw W μ) (inputLaw W (μ.map (dilate h))) :=
    (REF06.scaleB_preserving hw (inv_pos.mpr ha)).prod hk
  let V := REF06.scaleB a ∘ Y ∘ down h a
  refine ⟨V, ⟨(REF06.scaleB_preserving hw ha).measurable.comp
    (ho.meas.comp hr.measurable), ?_, ?_⟩, ?_⟩
  · filter_upwards [hr.quasiMeasurePreserving.ae ho.realises] with p hp y
    obtain ⟨⟨M,hM⟩, hy⟩ := hp (y / a^2)
    constructor
    · refine ⟨a * M, ?_⟩
      rintro _ ⟨x, rfl⟩
      change addSlope m p.1 x + timeSlice h.property p.2 x y ≤ _
      rw [← down_score h ha rfl m p x y]
      exact mul_le_mul_of_nonneg_left (hM (mem_range_self _)) ha.le
    · change a * Y (down h a p) (y / a^2) = _
      rw [hy, down_flow h ha rfl m p y]
  · have hv : REF06.repin ∘ V = REF06.scaleB a ∘ (REF06.repin ∘ Y) ∘ down h a := by
      funext p
      ext x
      change a * Y (down h a p) (x / a^2) - a * Y (down h a p) (0 / a^2) =
        a * (Y (down h a p) (x / a^2) - Y (down h a p) 0)
      rw [zero_div, mul_sub]
    rw [hv]
    exact (scale_drift hw ha m).comp (ho.invariant.comp hr)
  · rintro ⟨hi, hmean⟩
    have hz : (fun p => V p 0) = fun p => a * Y (down h a p) 0 := by
      funext p
      change a * Y (down h a p) (0 / a^2) = _
      rw [zero_div]
    have he : (∫ p, Y (down h a p) 0 ∂inputLaw W μ) =
        ∫ p, Y p 0 ∂inputLaw W (μ.map (dilate h)) := by
      rw [← hr.map_eq, integral_map hr.measurable.aemeasurable
        (by rw [hr.map_eq]; exact hi.aestronglyMeasurable)]
    rw [hz]
    refine ⟨(hr.integrable_comp_of_integrable hi).const_mul a, ?_⟩
    rw [integral_const_mul, he, hmean]
    change a * ((a*m)^2 / 4) = _
    rw [← hc]
    ring

/-- Retain the pin law for the expectation calculation. Here the
unshifted Brownian motion and the kernel are independent. -/
theorem rational_output (pc : b.PC r) (hd : VertexSharp r (b.pcScales pc) e)
    (hφ : StrictMono φ) (hl : Tendsto (laws r (b.pcScales pc) e ∘ φ) atTop (𝓝 μ))
    (hw : TwoSided W) (θ : ℝ) (p : Times) (hs : p.s = 0) (ht : 0 < (p.t : ℝ)) :
    ∃ Y, Output W μ p.t ht (2 * (b.α * θ)) Y ∧
      ∃ a : ℕ → ℕ, StrictMono a ∧
        Tendsto (fun n => (sampleLaw pc e θ (a n)).map
          (fun w => (Stationary.pin r (b.pcScales pc) p (a n) w : EReal))) atTop
          (𝓝 ((W.prod μ).map (fun v => (Y v 0 : EReal)))) := by
  let c := b.pcScales pc
  let m := 2 * (b.α * θ)
  let V := W.map (addSlope m)
  have hu := (hd.interpolate.dyadic.limit hφ hl).upperLaw
  obtain ⟨⟨T⟩,hb⟩ := tilted_trial hw hu p hs m
  obtain ⟨ψ,π,hψ,hπ,h₁,h₂,hg⟩ :=
    marked_graph pc (hd.interpolate.squareTail hφ hl) hφ hl hw θ p hs T
  have he : T.Forward := by
    unfold Trial.Forward
    rw [← h₁.map_eq, Measure.map_map T.centered_meas h₁.measurable, ← h₂.map_eq]
    exact Measure.map_congr (hg.mono fun _ hz => hz.1.symm)
  let F : LocalSample → LocalSample := Prod.map (addSlope m) id
  have hm : Measurable (addSlope m) :=
    (continuous_addSlope.comp (continuous_const.prodMk continuous_id)).measurable
  have hF : MeasurePreserving F (inputLaw W μ) (inputLaw V μ) :=
    (show MeasurePreserving (addSlope m) (W : Measure Profile) (V : Measure Profile)
      from ⟨hm,rfl⟩).prod (MeasurePreserving.id _)
  refine ⟨T.Y ∘ F,⟨T.meas.comp hF.measurable,?_,?_⟩,φ ∘ ψ,hφ.comp hψ,?_⟩
  · filter_upwards [hF.quasiMeasurePreserving.ae hb,
      hF.quasiMeasurePreserving.ae T.eq] with w hbw htw y
    refine ⟨?_,htw y⟩
    have eq (x : ℝ) : p.sectionAt w.2 x y = timeSlice ht w.2 x y := by
      unfold Times.sectionAt timeSlice
      congr 2
      simp [hs]
    simp_rw [← eq]
    exact hbw y
  · exact (show MeasurePreserving T.centered (inputLaw V μ) (V : Measure Profile)
      from ⟨T.centered_meas,he⟩).comp hF
  · have hpin : Measurable (fun v => (T.Y v 0 : EReal)) :=
      ((ContinuousMap.measurable_eval (0:ℝ)).comp T.meas).coe_real_ereal
    have heq : π.map Prod.snd = (W.prod μ).map (fun v => (T.Y (F v) 0 : EReal)) := by
      apply Subtype.ext
      change (π : Measure Marked).map Prod.snd =
        (inputLaw W μ).map ((fun v => (T.Y v 0 : EReal)) ∘ F)
      rw [← Measure.map_map hpin hF.measurable,hF.map_eq]
      change _ = (inputLaw (W.map (addSlope (2 * (b.α * θ)))) μ).map _
      rw [← h₁.map_eq, Measure.map_map hpin h₁.measurable]
      exact Measure.map_congr (hg.mono fun _ hz => hz.2)
    have hlim := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hπ continuous_snd
    rw [heq] at hlim
    refine hlim.congr' (Eventually.of_forall fun n => ?_)
    apply Subtype.ext
    exact Measure.map_map measurable_snd (marked_meas r c p (φ (ψ n)))

/-- Convert an arbitrary continuum slope to the coefficient of the
moving exponential tilt. -/
theorem slope (pc : b.PC r) (m : ℝ) : ∃ θ : ℝ, 2 * (b.α * θ) = m := by
  have ha := b.α_pos pc.C3_pos
  exact ⟨m / (2 * b.α), by field_simp⟩

/-- Stationary increments and finite unpinned output at every real duration
and slope. CMP-06 will also compute the expectation of the pin. -/
theorem forward (pc : b.PC r) (hd : VertexSharp r (b.pcScales pc) e)
    (hφ : StrictMono φ) (hl : Tendsto (laws r (b.pcScales pc) e ∘ φ) atTop (𝓝 μ))
    (hw : TwoSided W) (t : ℝ) (ht : 0 < t) (m : ℝ) :
    ∃ Y, Output W μ t ht m Y := by
  let h : Duration := ⟨t,ht⟩
  obtain ⟨ψ,hψ,hk⟩ := reindex hφ hl h
  obtain ⟨θ,hθ⟩ := slope pc ((h : ℝ) ^ (1/3 : ℝ) * m)
  let p : Times := ⟨0,1,by norm_num⟩
  obtain ⟨Y,ho,_⟩ := rational_output pc hd hψ hk hw θ p rfl (by norm_num [p])
  have hy : Output W (μ.map (dilate h)) 1 zero_lt_one ((h : ℝ) ^ (1/3 : ℝ) * m) Y := by
    simpa [p,hθ] using ho
  obtain ⟨V,hv,_⟩ := scale_output hw h m hy
  exact ⟨V,hv⟩

end KSZ.Work.CMP05

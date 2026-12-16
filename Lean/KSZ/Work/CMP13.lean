import KSZ.Work.CMP09
import KSZ.Work.CMP12
import KSZ.PaperEstimates

/-!
# From dyadic slope laws to both short evolutions (§§6.2–6.4)

First fix a sequence for each law and duration. All finite center sets
use its index-zero marginal. Only the coupling witnesses depend on the
chosen finite set. The radius and moment constants are shared by both
evolutions before any window or subdivision is chosen.

The last theorem checks the passage through site laws, Fourier comparison
and deterministic switching, starting with the same finite-data estimates.
-/

open MeasureTheory ProbabilityTheory Filter Topology
noncomputable section
namespace KSZ.Work.CMP13
open KSZ.Window KSZ.SectionCopies KSZ.Work.CMP08 KSZ.Model.Stationary.MovingTilt

variable {W : ProfileLaw} {μ ν : Law} {r K : ℝ}

/-- The fixed sequence is exactly the one used by the first-radius readings. -/
theorem radius_data {A b : ℝ} (H : CMP11.Control W μ A b r K)
    (h : Duration) (hR : 1 ≤ slopeRadius h) :
    RadiusData h r K (dyadic W μ h hR) :=
  CMP12.radius_data H h hR (CMP09.doubling H.brownian H.estimates h hR)

/-- In particular, changing the requested centers cannot change the site law. -/
theorem first {A b : ℝ} (H : CMP11.Control W μ A b r K)
    (h : Duration) (hR : 1 ≤ slopeRadius h) {σ : ProbabilityMeasure ℝ}
    {d : Window W σ} {C : ℝ} (hd : d.Paper h C) (t : Trial W μ h) (G : Finset ℝ) :
    ∃ c : Copies W μ, d.LocalCopies c G ∧
      (∀ x ∈ G, d.sampleLaw c h x = dyadic W μ h hR 0) ∧
      ∀ x ∈ G, (c.law : Measure LocalizedSample).real
        {w | w.2 (d.physical x) ≠ t.Y w.1 (d.physical x)} ≤ slopeError (slopeRadius h) r K := by
  rw [dyadic_zero]
  exact H.estimates.first h hR d hd t G

/-- All short evolutions, with no restriction to a particular cut or test. -/
def Finite (W : ProfileLaw) (μ : Law) (r K : ℝ) : Prop :=
  ∀ (h : Duration), 1 ≤ slopeRadius h →
    ∀ {σ : ProbabilityMeasure ℝ} {d : Window W σ} {C : ℝ},
      d.Paper h C → ∀ t : Trial W μ h, d.FiniteData t r K

theorem finite {A b : ℝ} (H : CMP11.Control W μ A b r K) : Finite W μ r K :=
  fun h hR _ _ _ hd t => ⟨dyadic W μ h hR, radius_data H h hR, first H h hR hd t⟩

/-- The lower bound on the initial radius holds along the actual time mesh. -/
theorem eventually_radius (D : Test W) :
    ∀ᶠ m : ℕ in atTop, 0 < D.duration m ∧ 1 ≤ slopeRadius (D.duration m) := by
  have hn : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0 : ℕ),
      (Real.tendsto_log_atTop.comp hn).eventually_ge_atTop (|Real.log D.t| + 2)] with m hm hl
  change |Real.log D.t| + 2 ≤ Real.log (m:ℝ) at hl
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  have ht := D.positive
  refine ⟨D.duration_pos hm, ?_⟩
  have h : 2 ≤ Real.log (1/D.duration m) := by
    rw [Test.duration, Real.log_div one_ne_zero (by positivity), Real.log_one,
      Real.log_div ht.ne' (by positivity), Real.log_pow]
    push_cast
    linarith [le_abs_self (Real.log D.t), abs_nonneg (Real.log D.t)]
  unfold slopeRadius
  nlinarith

/-- The two finite-data clauses in the probability estimates, uniformly
over the switching index, shift law, window and choice of trial versions. -/
def Both (W : ProfileLaw) (μ ν : Law) (r K : ℝ) : Prop :=
  ∀ D : Test W, ∀ᶠ m : ℕ in atTop, ∀ {σ : ProbabilityMeasure ℝ} {d : Window W σ} {C : ℝ},
    d.Paper (D.duration m) C →
      ∀ (t : Trial W μ (D.duration m)) (u : Trial W ν (D.duration m)),
        d.FiniteData t r K ∧ d.FiniteData u r K

theorem both (H : Finite W μ r K) (G : Finite W ν r K) : Both W μ ν r K := by
  intro D
  filter_upwards [eventually_radius D] with m hm σ d C hd t u
  let h : Duration := ⟨D.duration m, hm.1⟩
  exact ⟨H h hm.2 hd t, G h hm.2 hd u⟩

theorem comparison {q : Model.Rule} {s : Model.Scales} {e : Model.Environment}
    {D c : ℝ} {φ : ℕ → ℕ} (hg : CMP07.GridBoxes q s e D c) (hD : 0 < D)
    (hc : 0 < c) (hφ : StrictMono φ) (hl : Tendsto (Model.laws q s e ∘ φ) atTop (𝓝 μ))
    (ht : TranslationInvariant μ) (hs : SectionCopies.T4 μ)
    {S : IN02.SheetLaw} (dov : IN02.Source S) (dv : IN03.Source (REF01.DL dov))
    (hw : TwoSided W) (he : REF06.BrownianEvolution W μ) :
    ∃ r K : ℝ, 0 < r ∧ 1 ≤ K ∧ Both W μ (REF01.DL dov) r K := by
  obtain ⟨A, b, r, K, _, _, hr, hK, H, G⟩ :=
    CMP11.comparison hg hD hc hφ hl ht hs dov dv hw he
  exact ⟨r, K, hr, hK, both (finite H) (finite G)⟩

/-- Repinning any version of the zero-slope trial gives the input law. -/
theorem forward (he : REF06.BrownianEvolution W μ) {δ : ℝ} (hδ : 0 < δ)
    (t : Trial W μ δ) : t.Forward := by
  obtain ⟨Y, _, hy, hp, _, _⟩ := he δ hδ 0
  have hz : addSlope 0 = id := by
    funext f
    ext x
    simp [addSlope]
  rw [hz, Measure.map_id] at hp
  have heq : t.Y =ᵐ[Window.inputLaw W μ] Y := by
    filter_upwards [t.eq, hy] with w hw hw'
    ext x
    rw [hw x, (hw' x).2, hz, id_eq]
  unfold Trial.Forward
  refine (Measure.map_congr ?_).trans hp.map_eq
  exact heq.mono fun w h => congrArg REF06.repin h

/-- The comparison needs no extra assumption on adaptive observations.
The existing Fourier argument uses the two site laws on each deterministic
center set and then supplies all the switching tests. -/
theorem Both.switching (H : Both W μ ν r K) (hr : 0 < r) (hK : 1 ≤ K)
    (hμ : REF06.BrownianEvolution W μ) (hν : REF06.BrownianEvolution W ν)
    (D : Test W) (C : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ {σ : ProbabilityMeasure ℝ} {d : Window W σ},
      d.Paper (D.duration m) C →
        ∀ (t : Trial W μ (D.duration m)) (u : Trial W ν (D.duration m)),
          d.Observations t u m ∧ d.Switches t u m := by
  filter_upwards [H D, D.duration_small,
    Window.eventually_siteLaws D.positive hr (zero_le_one.trans hK),
    Window.eventually_observations D.positive (show 0 < r/4 by positivity),
    Window.eventually_switches D.t C D.positive] with m hf hm hsite hobs hsw σ d hd t u
  obtain ⟨ht, hu⟩ := hf hd t u
  have ho := hobs hd (forward hμ hm.1 t) (forward hν hm.1 u) (hsite hd ht) (hsite hd hu)
  exact ⟨ho, hsw hd ho⟩

end KSZ.Work.CMP13

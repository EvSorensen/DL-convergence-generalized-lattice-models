import KSZ.Curvature
import KSZ.Tilts
import KSZ.Approximation
import KSZ.PairBounds
import KSZ.BrownianLaw
import KSZ.VertexSharp
import KSZ.Invariance
import KSZ.PaperEstimates
import KSZ.CutLaw
import KSZ.RoundedCut
import KSZ.Slabs
import KSZ.Tightness
import KSZ.Transition
import KSZ.Determine
import KSZ.Support
import KSZ.Envelope
import KSZ.WalkForward
import KSZ.WalkDonsker

/-!
# Conditional convergence of the conditional-quantile lattice field

The field in this theorem is the law of the recursion in Model.lean with
the scale constants derived from the two boundary distributions. All
remaining analytical and probabilistic inputs are explicit parameters.
-/
open Filter Topology MeasureTheory
open scoped ENNReal
noncomputable section
namespace KSZ

/-- The remaining probability estimates from the midpoint argument.
The limit in the lattice size n is taken first, at fixed depth j. -/
def Midpoints (laws : ℕ → Law) : Prop :=
  ∀ D : Set Domain, IsCompact D → ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ (M C q : ℝ) (e : ℕ → ℕ → ℝ), 0 ≤ q ∧ q < 1 ∧
      (∀ j, Tendsto (e j) atTop (𝓝 0)) ∧
      ∀ᶠ j : ℕ in atTop, ∀ᶠ n in atTop,
        (laws n : Measure Kernel)
          (boundedOn D M ∩ oscillationOn D ((1/4 : ℝ)^j)
            (C * ((1 + (j : ℝ)) * q^j) + e j n))ᶜ ≤ ε

/-- Two properties of the reference landscape, including the pinned
form of its Brownian detailed balance. -/
structure ReferenceInputs (DL : Law) : Prop where
  semigroup : SectionSemigroup DL
  balance : ∀ W : ProfileLaw, TwoSided W → ReferenceBalance W DL

/-- Probability estimates for the local observations. The candidate
needs no detailed balance and no transpose stationarity. -/
def BarrierInputs (μ DL : Law) : Prop :=
  ∀ W : ProfileLaw, TwoSided W → ∀ d : Test W, d.ProbabilityEstimates μ DL

theorem TwoSided.regularPair {W : ProfileLaw} {μ : Law} (hw : TwoSided W)
    (hu : UpperLaw μ) (ho : OriginMoment μ) (d : Test W) : RegularPair μ d := by
  obtain ⟨t,ht⟩ := d.rational
  let q : Times := ⟨0,t,by rw [Rat.cast_zero,← ht]; exact d.positive⟩
  exact regularPair_of_upper hw hu ho q rfl d ht

/-- Equality of Brownian pairings determines the required profiles. -/
theorem TwoSided.recover {W : ProfileLaw} {μ DL : Law} (hw : TwoSided W)
    (hu : UpperLaw μ) (hd : UpperLaw DL) (ho : OriginMoment μ) (ho' : OriginMoment DL)
    (ht : TranslationInvariant μ) (ht' : TranslationInvariant DL) :
    Recovery W μ DL :=
  ⟨hu.regular measurable_transition, hd.regular measurable_transition, hw.smallBall.support,
    fun he => (Probe.determine hw (Probe.admissible hw hu ho) (Probe.admissible hw hd ho')
      (Probe.testApproximation hw hu hd ho ho' ht ht'
        (hw.regularPair hu ho) (hw.regularPair hd ho')) he).disintegrate⟩

theorem BarrierInputs.steps {μ DL : Law} (h : BarrierInputs μ DL)
    (fwd : ∀ W : ProfileLaw, TwoSided W → ForwardEquilibrium W μ)
    (semigroup : SectionSemigroup μ) (ref : ReferenceInputs DL)
    (hu : UpperLaw μ) (hd : UpperLaw DL) (ho : OriginMoment μ) (ho' : OriginMoment DL)
    (ht : TranslationInvariant μ) (ht' : TranslationInvariant DL) :
    ∃ W : ProfileLaw, TwoSided W ∧ (∀ d : Test W, ShortSteps μ DL d) ∧ Recovery W μ DL := by
  obtain ⟨W,hw⟩ := twoSided_exists
  refine ⟨W,hw,?_,hw.recover hu hd ho ho' ht ht'⟩
  intro d
  obtain ⟨A⟩ := barrierOrbit_exists hw hd d.domL ref.semigroup
  obtain ⟨B⟩ := barrierOrbit_exists hw hu d.domV semigroup
  exact ((h W hw d).experiments hw (fwd W hw) (ref.balance W hw)).short hw hu hd (ref.balance W hw)
    (hw.regularPair hu ho d) (hw.regularPair hd ho' d) A B

/-- Conditional one-sided identification. No symmetry or Brownian
invariance of the transposed candidate kernel is used. -/
theorem oneSidedIdentification {μ DL : Law}
    (dz : Characterization DL) (hu : UpperLaw μ) (hd : UpperLaw DL)
    (ho : OriginMoment μ) (ho' : OriginMoment DL)
    (ht : TranslationInvariant μ) (ht' : TranslationInvariant DL)
    (indep : SlabIndependent μ)
    (cut : ∀ᵐ K ∂(μ : Measure Kernel), SuperadditiveAtCuts K)
    (upper : ∀ᵐ K ∂(μ : Measure Kernel), UpperAtCuts K)
    (fwd : ∀ W : ProfileLaw, TwoSided W → ForwardEquilibrium W μ)
    (ref : ReferenceInputs DL) (tests : BarrierInputs μ DL) : μ = DL := by
  have sg := sectionSemigroup ht indep cut upper
  obtain ⟨W,_,hs,hr⟩ := tests.steps fwd sg ref hu hd ho ho' ht ht'
  exact identifyLaw dz indep cut (sameWedges hs hr)

namespace Model

/-- For a subsequential KSZ limit the zero-drift property follows from
the lattice recursion and the two-sided parabolic estimate. -/
theorem forwardEquilibrium {b : Boundary} {r : Rule} {e : Environment} {μ : Law}
    {φ : ℕ → ℕ} (h : b.PC r) (sharp : VertexSharp r (b.pcScales h) e)
    (hφ : StrictMono φ) (ht : Tendsto (laws r (b.pcScales h) e ∘ φ) atTop (𝓝 μ))
    (W : ProfileLaw) (hw : TwoSided W) : ForwardEquilibrium W μ := by
  rintro δ hδ ⟨q,rfl⟩ T
  let p : Times := ⟨0,q,by rw [Rat.cast_zero]; exact hδ⟩
  exact Stationary.walk_forward h sharp hφ ht hw (Stationary.donsker h hw) p rfl T

/-- Conditional KSZ convergence in the compact-open topology.
The finite-field estimates control oscillation, parabolic excess, and
the origin. The local comparison is needed at subsequential limits.
Translation invariance, independence, both cut inequalities and
zero-drift Brownian equilibrium are
derived from the lattice model and the fixed-window estimates. -/
theorem kszConvergence (b : Boundary) (r : Rule) (e : Environment) (h : b.PC r)
    (DL : Law) (dz : Characterization DL) (hd : DyadicTail DL)
    (hod : OriginMoment DL) (htd : TranslationInvariant DL) (ref : ReferenceInputs DL)
    (midpoints : Midpoints (laws r (b.pcScales h) e))
    (sharp : VertexSharp r (b.pcScales h) e)
    (estimates : ∀ μ : Law, (∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (laws r (b.pcScales h) e ∘ φ) atTop (𝓝 μ)) →
        BarrierInputs μ DL) :
    Tendsto (laws r (b.pcScales h) e) atTop (𝓝 DL) := by
  refine directedLandscapeConvergence _ _ (KernelControls.of_midpoints midpoints).tight ?_ ?_
  · intro μ hμ
    have hest := estimates μ hμ
    obtain ⟨φ,hφ,ht⟩ := hμ
    have bounds := sharp.interpolate
    exact hest.steps (forwardEquilibrium h sharp hφ ht) (sectionLaw h sharp hφ ht) ref
      (bounds.dyadic.limit hφ ht).upperLaw hd.upperLaw (bounds.origin.limit hφ ht) hod
      (translationInvariant r (b.pcScales h) e hφ ht) htd
  · rintro μ ⟨φ,hφ,hw⟩ same
    have hl := gridLower_of_super r (b.pcScales h) e (grid_super b r e h h.C3_pos)
    exact identifyLaw dz (slabIndependent r (b.pcScales h) e hφ hw) (hl.limit hφ hw) same

/-- Every interior exponential tilt uses the same update rule and its own
characteristic direction, curvature and rescaling. -/
theorem kszConvergence_tilt (b : Boundary) (r : Rule) (e : Environment) (h : b.PC r)
    {c : ℝ} (hc : b.TiltDomain c)
    (DL : Law) (dz : Characterization DL) (hd : DyadicTail DL)
    (hod : OriginMoment DL) (htd : TranslationInvariant DL) (ref : ReferenceInputs DL)
    (midpoints : Midpoints (laws r ((b.tilt hc).pcScales (h.tilt hc)) e))
    (sharp : VertexSharp r ((b.tilt hc).pcScales (h.tilt hc)) e)
    (estimates : ∀ μ : Law, (∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (laws r ((b.tilt hc).pcScales (h.tilt hc)) e ∘ φ) atTop (𝓝 μ)) →
        BarrierInputs μ DL) :
    Tendsto (laws r ((b.tilt hc).pcScales (h.tilt hc)) e) atTop (𝓝 DL) :=
  kszConvergence (b.tilt hc) r e (h.tilt hc) DL dz hd hod htd ref midpoints sharp estimates

end Model
end KSZ

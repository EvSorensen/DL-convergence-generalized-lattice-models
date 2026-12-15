import KSZ.WindowRate
import KSZ.WindowRegularity
import KSZ.UniformShift

/-!
# From local probability inputs to equality of Brownian pairings

At a fixed test, choose an arbitrarily small smoothing shift. The two
barrier distributions at every cut come from the two given kernels.
The intermediate sequence, the cell families and the per-step bound
are conclusions of the construction.
-/
open MeasureTheory Filter
noncomputable section
namespace KSZ
variable {W : ProfileLaw} {μ ν : Law}

namespace Test
variable (D : Test W) (A : BarrierOrbit D.L ν) (B : BarrierOrbit D.V μ)

/-- Data at one cut. Each exceptional probability concerns one of the
two models. Only the selected stretch laws are compared across models. -/
structure Experiment (σ : ProbabilityMeasure ℝ) (C : ℝ) (m j : ℕ)
    (t : Trial W μ (D.duration m)) (u : Trial W ν (D.duration m)) where
  d : Window W σ
  cut : D.AtCut A B d m j
  design : d.Design m C
  lower : d.LowerControl m
  first : d.Regularity t m
  second : d.Regularity u m
  switches : d.Switches t u m

/-- These are local estimates at fixed smoothing law. They can be
verified at any choice of the two continuous versions. -/
def Experiments (D : Test W) (μ ν : Law) : Prop :=
  ∀ (A : BarrierOrbit D.L ν) (B : BarrierOrbit D.V μ),
  ∀ (σ : ProbabilityMeasure ℝ) (ε C : ℝ), 0 < ε → (∀ᵐ s ∂(σ : Measure ℝ), |s| ≤ ε) →
    0 ≤ C → Cell.IntervalBound (σ : Measure ℝ) C →
    ∀ᶠ m : ℕ in atTop, ∀ j < m^36, ∀ (t : Trial W μ (D.duration m))
      (u : Trial W ν (D.duration m)), Nonempty (D.Experiment A B σ C m j t u)

variable {D}

theorem Experiments.short (h : D.Experiments μ ν) (hw : TwoSided W)
    (hu : UpperLaw μ) (hv : UpperLaw ν) (hb : ReferenceBalance W ν)
    (hl : RegularPair μ D) (hr : RegularPair ν D)
    (A : BarrierOrbit D.L ν) (B : BarrierOrbit D.V μ) : ShortSteps μ ν D := by
  refine ⟨hl,hr,?_⟩
  intro ε hε
  obtain ⟨σ,hσ,C,hC,hd⟩ := shift_exists hε
  refine ⟨σ,hσ,?_⟩
  apply eventually_atTop.mp
  filter_upwards [h A B σ ε C hε hσ hC hd, Window.eventually_control,
    Window.eventually_design C, eventually_ge_atTop (4:ℕ)] with m hex hc hs hm
  have hp : 0 < m := by omega
  obtain ⟨t⟩ := trial_exists hw hu (D.duration_pos hp) (D.duration_rat m)
  obtain ⟨u⟩ := trial_exists hw hv (D.duration_pos hp) (D.duration_rat m)
  refine ⟨⟨D.bridge A B σ m, D.bridge_first A B hw hu hl σ hp,
    D.bridge_last A B hw hv hr hb σ hp,?_⟩⟩
  intro j hj
  let e := Classical.choice (hex j hj t u)
  have hsc := hs e.design e.lower
  exact Classical.choice (e.cut.adjacent hp hj hu hv hb hsc.1 hsc.2
    (Classical.choice (hc e.first)) (Classical.choice (hc e.second))
    (by positivity) e.switches.tests (e.design.remainder (by exact_mod_cast hm)))

end Test
end KSZ

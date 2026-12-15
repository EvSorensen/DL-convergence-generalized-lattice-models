import KSZ.Procedure
import KSZ.SwitchGaussian
import KSZ.SwitchMarginal

/-!
# The static inputs for switching at the manuscript scales

The pin, the common barrier pair and the chronological order in which
the observations are read do not occur in the input below.
-/
open MeasureTheory Filter
noncomputable section
namespace KSZ.Window

variable {W : ProfileLaw} {σ : ProbabilityMeasure ℝ} {μ ν : Law}

/-- At each deterministic set of centers use one pair of couplings
for every subinterval. The comparisons concern ordinary output vectors,
including their two input connectors. -/
structure Observations (d : Window W σ) {δ : ℝ} (t : Trial W μ δ) (u : Trial W ν δ)
    (m : ℕ) : Prop where
  candidate : t.Forward
  reference : u.Forward
  compare : ∀ F : Finset ℝ, F.card ≤ m^370 →
    ∃ (c : Copies W μ) (c' : Copies W ν),
      d.LocalCopies c F ∧ d.LocalCopies c' F ∧
      d.LocalErrors t c F m ∧ d.LocalErrors u c' F m ∧
      d.Observation c c' F (((m:ℝ)^140)⁻¹)

theorem eventually_switches (r C : ℝ) (hr : 0 < r) :
    ∀ᶠ m : ℕ in atTop, ∀ {W : ProfileLaw} {σ : ProbabilityMeasure ℝ}
      {μ ν : Law} {d : Window W σ} {t : Trial W μ (r/(m:ℝ)^36)}
      {u : Trial W ν (r/(m:ℝ)^36)}, d.Paper (r/(m:ℝ)^36) C →
        d.Observations t u m → d.Switches t u m := by
  filter_upwards [switch_sizes r C hr, eventually_gaussian hr, eventually_ge_atTop (4:ℕ)]
    with m size tail hm W σ μ ν d t u hd h
  obtain ⟨ts,hs,hn,hc⟩ := size d hd
  intro S _ hS L U s _ z
  obtain ⟨c,c',hl,hl',he,he',ho⟩ := h.compare _ (hc S hS)
  exact ho.control hl hl' (he.exceptions h.candidate hd.pin hm (tail hd))
    (he'.exceptions h.reference hd.pin hm (tail hd)) hm hd.pin hs hn (hc S hS) L U s z

end KSZ.Window

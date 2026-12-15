import KSZ.Work.CMP16

/-!
# Uniform path regularity on the literal subdivision (§6.5)

The lower transfer and all sixteen tests are simultaneous conclusions
for the same window and trial versions. Intersect the eventual bounds
before choosing an orbit, cut, or trial. No joint coupling of the two
trial outputs is needed.
-/

open MeasureTheory Filter Topology
noncomputable section
namespace KSZ.Work.CMP17

variable {W : ProfileLaw} {μ ν : Law}

/-- For an admissible window these estimates use only bounded support of
the shift. The window itself retains its interval bound for later use. -/
def Uniform (D : Test W) (μ ν : Law) : Prop :=
  ∀ (σ : ProbabilityMeasure ℝ) (ε : ℝ), (∀ᵐ s ∂(σ : Measure ℝ), |s| ≤ ε) →
  ∀ᶠ m : ℕ in atTop, ∀ (O : BarrierOrbit D.L ν) (Q : BarrierOrbit D.V μ),
    ∀ j < m^36, ∀ (t : Trial W μ (D.duration m)) (u : Trial W ν (D.duration m))
      (d : Window W σ) {C : ℝ}, D.AtCut O Q d m j → d.Paper (D.duration m) C →
        d.LowerControl m ∧ d.Regularity t m ∧ d.Regularity u m

/-- The nonlocal estimates include the second moment. Their complement
among the path tests is exactly the six local estimates. -/
theorem comparison {q : Model.Rule} {s : Model.Scales} {e : Model.Environment}
    {M c : ℝ} {φ : ℕ → ℕ} (hg : CMP07.GridBoxes q s e M c) (hM : 0 < M)
    (hc : 0 < c) (hφ : StrictMono φ) (hl : Tendsto (Model.laws q s e ∘ φ) atTop (𝓝 μ))
    {S : IN02.SheetLaw} (dov : IN02.Source S) (dv : IN03.Source (REF01.DL dov))
    (hw : TwoSided W) (he : ForwardEquilibrium W μ) (D : Test W) :
    Uniform D μ (REF01.DL dov) := by
  intro σ ε hs
  filter_upwards [CMP14.comparison hg hM hc hφ hl dov hw D ε hs,
    CMP16.comparison hg hM hc hφ hl dov dv hw he D] with m hext hloc O Q j hj t u d C hcut hp
  obtain ⟨ht, hu⟩ := hext O Q j hj t u d hcut hp
  obtain ⟨hL, ht', hu'⟩ := hloc O Q j hj t u d hcut hp
  exact ⟨hL, ht.regularity ht', hu.regularity hu'⟩

/-- Both exceptional-set estimates fit the pin-length comparison with
the stronger power 48, on a common range of subdivisions. -/
theorem Uniform.errors {D : Test W} (H : Uniform D μ ν)
    (σ : ProbabilityMeasure ℝ) (ε : ℝ) (hs : ∀ᵐ s ∂(σ : Measure ℝ), |s| ≤ ε) :
    ∀ᶠ m : ℕ in atTop, ∀ (O : BarrierOrbit D.L ν) (Q : BarrierOrbit D.V μ),
      ∀ j < m^36, ∀ (t : Trial W μ (D.duration m)) (u : Trial W ν (D.duration m))
        (d : Window W σ) {C : ℝ}, D.AtCut O Q d m j → d.Paper (D.duration m) C →
          d.LowerControl m ∧ Nonempty (d.ErrorControl t (((m:ℝ)^48)⁻¹)) ∧
            Nonempty (d.ErrorControl u (((m:ℝ)^48)⁻¹)) := by
  filter_upwards [H σ ε hs, eventually_ge_atTop (16:ℕ)] with m h hm O Q j hj t u d C hd hp
  obtain ⟨hL, ht, hu⟩ := h O Q j hj t u d hd hp
  exact ⟨hL, ht.sharp_control d t hm, hu.sharp_control d u hm⟩

end KSZ.Work.CMP17

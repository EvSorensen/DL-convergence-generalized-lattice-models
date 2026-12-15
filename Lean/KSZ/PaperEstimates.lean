import KSZ.Experiments
import KSZ.PaperScale
import KSZ.PaperWindow
import KSZ.FiniteData
import KSZ.ReferenceForward

/-!
# The parameters of the manuscript

The remaining estimates concern only the specified pair of random
barriers and short evolutions. Both partitions, the exterior pin and
the numerical inequalities are constructed in the proof.
-/
open MeasureTheory Filter Topology
noncomputable section
namespace KSZ
variable {W : ProfileLaw} {μ ν : Law}

/-- The zero-drift part of forward equilibrium at rational times. -/
def ForwardEquilibrium (W : ProfileLaw) (μ : Law) : Prop :=
  ∀ δ : ℝ, 0 < δ → (∃ q : ℚ, δ = (q:ℝ)) → ∀ t : Trial W μ δ, t.Forward

namespace Test
variable (D : Test W)

theorem duration_small :
    ∀ᶠ m : ℕ in atTop, 0 < D.duration m ∧ D.duration m ≤ 1 / Real.exp 1 := by
  have hm : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1:ℕ),hm.eventually_ge_atTop (D.t * Real.exp 1)]
    with m h₁ h₂
  refine ⟨D.duration_pos h₁,?_⟩
  have hp : 1 ≤ (m:ℝ) := by exact_mod_cast h₁
  unfold duration
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact h₂.trans (le_self_pow₀ hp (by decide))

theorem paper_design (C : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ {σ : ProbabilityMeasure ℝ} (d : Window W σ),
      d.Paper (D.duration m) C → d.Design m C := by
  filter_upwards [paper_scale D.t D.positive,paper_sizes D.t D.positive] with m hs hb
  intro σ d h
  obtain ⟨h₁,h₂,h₃⟩ := hs d.P.w h.width_min h.width_max
  refine ⟨?_,?_,?_,?_,h.density.le,?_,?_⟩
  · rw [h.eta]
    exact h₁
  · rw [h.eta]
    exact h₂
  · rw [h.eta]
    exact h₃
  · have hn : (d.P.n:ℝ) = 2*(Real.log (1/D.duration m))^2/d.P.w := by
      rw [eq_div_iff d.P.hw.ne']
      have he := h.right
      unfold Partition.b at he
      linarith [h.left]
    rw [hn]
    exact hb.1 _ h.width_min
  · rw [h.box]
    exact hb.2.1
  · rw [h.tol]
    exact hb.2.2

/-- The local estimates are required at the literal scale of the
paper, uniformly in the switching index. No family of contact cells
or constants for the telescoping sum is part of this assumption. -/
def ProbabilityEstimates (μ ν : Law) : Prop :=
  ∀ (A : BarrierOrbit D.L ν) (B : BarrierOrbit D.V μ),
  ∀ (σ : ProbabilityMeasure ℝ) (ε C : ℝ), 0 < ε → (∀ᵐ s ∂(σ : Measure ℝ), |s| ≤ ε) →
    0 ≤ C → Cell.IntervalBound (σ : Measure ℝ) C →
    ∃ r K : ℝ, 0 < r ∧ 0 ≤ K ∧ ∀ᶠ m : ℕ in atTop, ∀ j < m^36,
      ∀ (t : Trial W μ (D.duration m)) (u : Trial W ν (D.duration m)) (d : Window W σ),
      D.AtCut A B d m j → d.Paper (D.duration m) C →
      d.LowerControl m ∧ d.Regularity t m ∧ d.Regularity u m ∧
        d.FiniteData t r K ∧ d.FiniteData u r K

variable {D}

theorem ProbabilityEstimates.experiments (h : D.ProbabilityEstimates μ ν) (hw : TwoSided W)
    (hfwd : ForwardEquilibrium W μ) (hb : ReferenceBalance W ν) : D.Experiments μ ν := by
  intro A B σ ε C hε hs hC hd
  obtain ⟨r,K,hr,hK,hest⟩ := h A B σ ε C hε hs hC hd
  filter_upwards [hest,D.duration_small,D.paper_design C,
    Window.eventually_siteLaws D.positive hr hK,
    Window.eventually_observations D.positive (show 0 < r/4 by positivity),
    Window.eventually_switches D.t C D.positive] with m he hm hdesign hsite hobs hsw
  intro j hj t u
  let V := B.law (D.clock m (m^36-(j+1)))
  let neg : Profile → Profile := fun f => -f
  have hn : Measurable neg := measurable_id.neg
  let U : ProfileLaw := V.map neg
  obtain ⟨d,hl,hu,hp⟩ := Window.paper_exists hw (A.law (D.clock m j)) U hC hd hm.1 hm.2
  have hc : D.AtCut A B d m j := by
    refine ⟨hl,hn,?_⟩
    rw [hu]
    unfold U
    rw [ProbabilityMeasure.toMeasure_map]
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := he j hj t u d hc hp
  have hf := hfwd _ hm.1 (D.duration_rat m) t
  have hu' := hb.forward hw hm.1 (D.duration_rat m) u
  have ho := hobs hp hf hu' (hsite hp h₄) (hsite hp h₅)
  exact ⟨⟨d,hc,hdesign d hp,h₁,h₂,h₃,hsw hp ho⟩⟩

end Test
end KSZ

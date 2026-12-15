import KSZ.WindowError
import KSZ.AverageTests
import KSZ.WindowCount

/-!
# A comparison obtained from short tests

The separated estimate is applied at fixed barriers. Thus the selection
of the upper barrier mesh never requires conditioning on test outcomes.
-/

open MeasureTheory Set Filter
noncomputable section
namespace KSZ.Window
variable {W : ProfileLaw} {σ : ProbabilityMeasure ℝ} {μ ν : Law}
variable {δ e a b m : ℝ}
variable (d : Window W σ) (t : Trial W μ δ) (u : Trial W ν δ)

def FiniteTests (e : ℝ) : Prop :=
  ∀ S : Finset ℝ, (S : Set ℝ) ⊆ d.P.J → S.card ≤ d.Q.n + 1 →
    ∀ (L U : Profile) (s : ℝ), d.separated L U s → ∀ z : ℝ,
      |d.prob t S L U s z - d.prob u S L U s z| ≤ e

variable {d t u}

theorem ErrorControl.conditional (h : d.ErrorControl t a) (L U : Profile) (s : ℝ)
    (hf : Integrable (fun ω => full t ((L,U),ω,s)) (inputLaw W μ))
    (hb : Integrable (fun ω => h.budget ((L,U),ω,s)) (inputLaw W μ)) :
    |(∫ ω, full t ((L,U),ω,s) ∂inputLaw W μ) -
      (∫ ω, d.clipped t (d.mesh U) L U s ω ∂inputLaw W μ)| ≤
      (∫ ω, h.budget ((L,U),ω,s) ∂inputLaw W μ) + 4*d.fine := by
  have hi := d.clipped_integrable t (d.mesh U) L U s
  rw [← integral_sub hf hi]
  refine abs_integral_le_integral_abs.trans ?_
  have hc := integral_mono (hf.sub hi).abs (hb.add (integrable_const (4*d.fine)))
    (fun ω => h.grid ((L,U),ω,s))
  simp only [Pi.add_apply,Pi.sub_apply] at hc
  rw [integral_add hb (integrable_const _)] at hc
  simpa only [integral_const,probReal_univ,one_smul] using hc

theorem ErrorControl.compare (h : d.ErrorControl t a) (k : d.ErrorControl u b)
    (he : 0 ≤ e) (ht : d.FiniteTests t u e) :
    |d.value t - d.value u| ≤
      (∫ p, h.budget p ∂d.law μ) + (∫ p, k.budget p ∂d.law ν) +
      (8*d.fine + 2*d.radius*e) := by
  apply common_variables (P := d.barriers) (μ := inputLaw W μ) (ν := inputLaw W ν)
    (σ := (σ : Measure ℝ)) h.full_integrable k.full_integrable
    h.budget_integrable k.budget_integrable
  rintro ⟨L,U⟩ s hf hg ha hb
  by_cases hs : d.separated L U s
  · have hp := abs_le.mp (d.pin_comparison t u (d.mesh U) L U s
      (ht (d.Q.net U) (d.mesh_sub U) (d.Q.net_card U) L U s hs))
    have hh := abs_le.mp (h.conditional L U s hf ha)
    have hk := abs_le.mp (k.conditional L U s hg hb)
    rw [abs_le]
    constructor <;> linarith
  · have hl := integral_mono hf ha (fun ω => h.near ((L,U),ω,s) hs)
    have hr := integral_mono hg hb (fun ω => k.near ((L,U),ω,s) hs)
    have hn : 0 ≤ ∫ ω, full t ((L,U),ω,s) ∂inputLaw W μ :=
      integral_nonneg fun _ => Passes.nonneg
    have hn' : 0 ≤ ∫ ω, full u ((L,U),ω,s) ∂inputLaw W ν :=
      integral_nonneg fun _ => Passes.nonneg
    have hc : 0 ≤ 8*d.fine + 2*d.radius*e := by
      have := d.fpos
      have := d.rpos
      positivity
    rw [abs_le]
    constructor <;> linarith

/-- Both ensembles and the bound on the difference are constructed
from the two short evolutions on the common barrier laws. -/
def measuredStep (sc : d.Scaled m) (hl : d.Localized m)
    (h : d.ErrorControl t a) (k : d.ErrorControl u b)
    (he : 0 ≤ e) (ht : d.FiniteTests t u e)
    (hr : m^38*(a+b+8*d.fine+2*d.radius*e) ≤ 1) :
    MeasuredStep m (d.value t) (d.value u) where
  left := d.family t sc hl
  right := d.family u sc hl
  rest := a+b+8*d.fine+2*d.radius*e
  negligible := hr
  comparison := by
    change _ ≤ (∑ i, (d.data t i).cost) + (∑ i, (d.data u i).cost) + _
    linarith [h.compare k he ht,h.budget_le,k.budget_le]

end KSZ.Window

import KSZ.HybridStep
import KSZ.WindowScale
import KSZ.SwitchLaw

/-!
# Numerical margin in the one-step estimate

These bounds leave room to enlarge logarithmic factors by small
powers of the subdivision parameter. A fixed shift density is used
throughout a subdivision.
-/
open MeasureTheory Filter
noncomputable section
namespace KSZ.Window

variable {W : ProfileLaw} {σ : ProbabilityMeasure ℝ} {μ ν : Law} {m : ℕ}
variable {δ C : ℝ} {d : Window W σ} {t : Trial W μ δ} {u : Trial W ν δ}

structure Design (d : Window W σ) (m : ℕ) (C : ℝ) : Prop where
  gaussian : (88 * Real.log (m:ℝ)) * d.P.w ≤ d.η^2
  height : d.η^2 ≤ (m:ℝ) ^ (-119/5:ℝ)
  overlap : d.η^2 ≤ (m:ℝ) ^ (1/5:ℝ) * d.P.w
  count : (d.P.n:ℝ) ≤ (m:ℝ)^25
  density : d.c ≤ C
  box : d.radius ≤ (m:ℝ)^37
  fine : d.fine ≤ ((m:ℝ)^40)⁻¹

def LowerControl (d : Window W σ) (m : ℕ) : Prop :=
  ∀ i, ∃ H e, Transfer W d.L (d.P.center i) H e ∧
    H ≤ Real.sqrt m ∧ e ≤ ((m:ℝ)^24)⁻¹

def Switches (d : Window W σ) (t : Trial W μ δ) (u : Trial W ν δ) (m : ℕ) : Prop :=
  ∀ S : Finset ℝ, (S : Set ℝ) ⊆ d.P.J → S.card ≤ d.Q.n+1 →
    ∀ (L U : Profile) (s : ℝ), d.separated L U s →
      ∀ z : ℝ, d.SwitchControl t u S L U s z (((m:ℝ)^80)⁻¹)

theorem Switches.tests (h : d.Switches t u m) :
    d.FiniteTests t u (((m:ℝ)^80)⁻¹) :=
  fun S hs hn L U s hl z => (h S hs hn L U s hl z).bound hs hl

theorem eventually_design (C : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ {W : ProfileLaw} {σ : ProbabilityMeasure ℝ} {d : Window W σ},
      d.Design m C → d.LowerControl m → d.Scaled m ∧ d.Localized m := by
  filter_upwards [eventually_scaled_localized C] with m hm
  intro W σ d hd hl
  exact hm d hd.gaussian hd.height hd.overlap hd.count hd.density hl

theorem Design.remainder (h : d.Design m C) (hm : 4 ≤ (m:ℝ)) :
    (m:ℝ)^38 * ((((m:ℝ)^40)⁻¹) + (((m:ℝ)^40)⁻¹) + 8*d.fine +
      2*d.radius*(((m:ℝ)^80)⁻¹)) ≤ 1 := by
  have hp : 0 < (m:ℝ) := by linarith
  have h1 : (1:ℝ) ≤ m := by linarith
  have hc : d.radius * (((m:ℝ)^80)⁻¹) ≤ ((m:ℝ)^40)⁻¹ := by
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    apply h.box.trans
    rw [show (m:ℝ)^80 = (m:ℝ)^40 * (m:ℝ)^40 by ring,← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]
    exact pow_le_pow_right₀ h1 (by decide)
  calc
    _ ≤ (m:ℝ)^38 * (12 * (((m:ℝ)^40)⁻¹)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [h.fine]
    _ = 12 / (m:ℝ)^2 := by
      rw [show (m:ℝ)^40 = (m:ℝ)^38 * (m:ℝ)^2 by ring]
      field_simp
    _ ≤ 1 := by rw [div_le_iff₀ (by positivity)]; nlinarith

end KSZ.Window

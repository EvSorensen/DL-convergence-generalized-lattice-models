import KSZ.RadiusData
import KSZ.ResponseTail
import KSZ.Multipliers

/-!
# From finite real experiments to the switching inputs

The one-site law includes the two neighboring Brownian increments.
It is shared by all centers and all choices of the finite coupling.
The two models may use entirely different such laws.
-/
open MeasureTheory Filter Set
noncomputable section
namespace KSZ.Window
open Endpoints

variable {W : ProfileLaw} {σ : ProbabilityMeasure ℝ} {μ : Law}
variable {d : Window W σ} {c : Copies W μ} {F : Finset ℝ}
variable {δ r K C : ℝ} {t : Trial W μ δ} {m : ℕ}

/-- Information at finite radii for one model. In the second clause,
the same localized outputs must have the specified one-site marginal
and agree with the true observations with high probability. -/
def FiniteData (d : Window W σ) (t : Trial W μ δ) (r K : ℝ) : Prop :=
  ∃ A : ℕ → SlopeLaw, RadiusData δ r K A ∧
    ∀ G : Finset ℝ, ∃ c : Copies W μ, d.LocalCopies c G ∧
      (∀ x ∈ G, d.sampleLaw c δ x = A 0) ∧
      ∀ x ∈ G, (c.law : Measure LocalizedSample).real
        {w | w.2 (d.physical x) ≠ t.Y w.1 (d.physical x)} ≤
          slopeError (slopeRadius δ) r K

private theorem slope_small (hδ : 0 < δ) (hr : 0 < r) {ξ : ℝ}
    (hξ : |ξ| ≤ cutoff δ (r/4)) : ‖(Endpoints.slope δ ξ : ℂ)*Complex.I‖ < r := by
  have hp := Real.rpow_pos_of_pos hδ (1/3:ℝ)
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,Endpoints.slope,
    abs_mul,abs_mul,abs_neg,abs_of_pos hp,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [hr,(le_div_iff₀ hp).mp hξ]

theorem Paper.slope_estimate (h : d.Paper δ C) (hδ : 0 < δ) (hr : 0 < r)
    {A : ℕ → SlopeLaw}
    (hs : SlopeSequence (transformAt δ A) r (((m:ℝ)^260)⁻¹))
    (hc : ∀ x ∈ d.expanded F, d.sampleLaw c δ x = A 0) :
    d.SlopeEstimate c F δ (r/4) m := by
  refine ⟨SlopeSequence.limit (transformAt δ A),r,hs.analytic,by linarith,?_⟩
  intro x hx ξ hξ
  have hz : ‖(0:ℂ)‖ < r := by simpa using hr
  have hp := slope_small hδ hr hξ
  rw [h.left_transform hδ,h.right_transform hδ,hc _ (d.outerLeft_mem hx),
    hc _ (d.outerRight_mem hx)]
  constructor
  · simpa only [transformAt,grow_zero,pow_zero,mul_one] using hs.error hz hp 0
  · simpa only [transformAt,grow_zero,pow_zero,mul_one] using hs.error hp hz 0

theorem eventually_siteLaws {s : ℝ} (hs : 0 < s) (hr : 0 < r) (hK : 0 ≤ K) :
    ∀ᶠ m : ℕ in atTop, ∀ {W : ProfileLaw} {σ : ProbabilityMeasure ℝ} {μ : Law}
      {d : Window W σ} {C : ℝ} {t : Trial W μ (s/(m:ℝ)^36)},
      d.Paper (s/(m:ℝ)^36) C → d.FiniteData t r K → d.SiteLaws t (r/4) m := by
  filter_upwards [eventually_gt_atTop (0:ℕ),eventually_localErrors (C := K) hs hr,
    RadiusData.eventually_sequence hs hr hK] with m hm err seq W σ μ d C t hd h
  obtain ⟨A,hA,h⟩ := h
  intro F _
  obtain ⟨c,hl,hc,he⟩ := h (d.expanded F)
  have h₀ := hA.response 0
  rw [grow_zero] at h₀
  exact ⟨c,hl,err hd h₀ hc he,hd.slope_estimate (by positivity) hr (seq hA) hc⟩

end KSZ.Window

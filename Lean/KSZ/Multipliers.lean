import KSZ.Ratios
import KSZ.GaussianRead
import KSZ.ConnectorTails
import KSZ.StaticSwitch

/-!
# Two separate one-site estimates imply the vector comparison

Each model supplies its own approximation to the two-slope transform.
There is no joint comparison assumption about the models. The all-output
target is the same because of the forward increment laws.
-/
open MeasureTheory Filter Set
noncomputable section
namespace KSZ.Window
open Endpoints

variable {W : ProfileLaw} {σ : ProbabilityMeasure ℝ} {μ ν : Law}
variable {d : Window W σ} {c : Copies W μ} {c' : Copies W ν}
variable {δ k : ℝ} {t : Trial W μ δ} {u : Trial W ν δ}
variable {F : Finset ℝ} {a b : ℝ} {m : ℕ}

def SlopeEstimate (d : Window W σ) (c : Copies W μ) (F : Finset ℝ)
    (δ k : ℝ) (m : ℕ) : Prop :=
  ∃ (J : ℂ → ℂ → ℂ) (r : ℝ), TwoSlope J r ∧ 2*k < r ∧
    ∀ x ∈ F, ∀ ξ : ℝ, |ξ| ≤ cutoff δ k →
      ‖d.leftRatio c x ξ - J 0 ((slope δ ξ : ℂ)*Complex.I)‖ ≤ ((m:ℝ)^260)⁻¹ ∧
      ‖d.rightRatio c x ξ - J ((slope δ ξ : ℂ)*Complex.I) 0‖ ≤ ((m:ℝ)^260)⁻¹

/-- The local data for a single evolution. Only the single-site
estimates refer to the output. Locality uses the whole coupling. -/
def SiteLaws (d : Window W σ) (t : Trial W μ δ) (k : ℝ) (m : ℕ) : Prop :=
  ∀ F : Finset ℝ, F.card ≤ m^370 → ∃ c : Copies W μ,
    d.LocalCopies c (d.expanded F) ∧ d.LocalErrors t c (d.expanded F) m ∧
    d.SlopeEstimate c F δ k m

private theorem slope_le {x : ℝ} (hδ : 0 < δ) (hx : |x| ≤ cutoff δ k) :
    |slope δ x| ≤ 2*k := by
  have hp := Real.rpow_pos_of_pos hδ (1/3:ℝ)
  rw [Endpoints.slope,abs_mul,abs_mul,abs_neg,abs_of_pos hp,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have he := (le_div_iff₀ hp).mp hx
  linarith only [he]

theorem SlopeEstimate.corrected (h : d.SlopeEstimate c F δ k m) (hδ : 0 < δ)
    (hm : 4 ≤ m) (hc : F.card ≤ m^370) (ha : a ∈ F) (hb : b ∈ F) (hab : a ≤ b)
    (hl : d.LocalCopies c (d.expanded F)) (he : d.LocalErrors t c (d.expanded F) m)
    (hf : t.Forward) {ψ : Middle → ℝ} (hψ : UnitTest ψ)
    {q : Plane} (hq : q ∈ square (cutoff δ k)) :
    Corrected (slope δ q.1) (slope δ q.2)
      (transform (c.law : Measure LocalizedSample) (d.outputVector F a b) ψ q)
      (transform (W : Measure Profile) (fun B => d.fullVector F a b B) ψ q)
      (((m:ℝ)^260)⁻¹) := by
  obtain ⟨J,r,hJ,hk,hr⟩ := h
  have hx : |q.1| ≤ cutoff δ k := abs_le.mpr ⟨hq.1.1,hq.2.1⟩
  have hy : |q.2| ≤ cutoff δ k := abs_le.mpr ⟨hq.1.2,hq.2.2⟩
  refine ⟨J,r,hJ,(slope_le hδ hx).trans_lt hk,(slope_le hδ hy).trans_lt hk,
    d.leftRatio c a q.1,d.rightRatio c b q.2,(hr a ha _ hx).1,(hr b hb _ hy).2,?_⟩
  rw [hl.ratios ha hb hab hψ q]
  exact he.full_transform hf hm hc ha hb hψ q

theorem eventually_observations {r : ℝ} (hr : 0 < r) (hk : 0 < k) :
    ∀ᶠ m : ℕ in atTop, ∀ {W : ProfileLaw} {σ : ProbabilityMeasure ℝ}
      {μ ν : Law} {d : Window W σ} {C : ℝ} {t : Trial W μ (r/(m:ℝ)^36)}
      {u : Trial W ν (r/(m:ℝ)^36)}, d.Paper (r/(m:ℝ)^36) C →
      t.Forward → u.Forward → d.SiteLaws t k m → d.SiteLaws u k m → d.Observations t u m := by
  filter_upwards [eventually_ge_atTop (4:ℕ),eventually_connector hr,eventually_frequency hr hk]
    with m hm tail freq W σ μ ν d C t u hd hf hf' h h'
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hδ : 0 < r/(m:ℝ)^36 := by positivity
  refine ⟨hf,hf',?_⟩
  intro F hc
  obtain ⟨c,hl,he,hs⟩ := h F hc
  obtain ⟨c',hl',he',hs'⟩ := h' F hc
  have h₁ := hl.restrict (d.subset_expanded F)
  have h₂ := hl'.restrict (d.subset_expanded F)
  have e₁ := he.restrict (d.subset_expanded F)
  have e₂ := he'.restrict (d.subset_expanded F)
  refine ⟨c,c',h₁,h₂,e₁,e₂,by positivity,?_⟩
  intro a ha b hb hab g hg
  obtain ⟨M,hM⟩ := h₁.smooth hd ha hb hab
  obtain ⟨N,hN⟩ := h₂.smooth hd ha hb hab
  have hm' := d.outputVector_meas F a b
  refine smooth_compare hm hm' hM hN (tail hd e₁ a ha b hb) (tail hd e₂ a ha b hb) ?_ hg
  intro ψ hψ p
  refine freq.compare hm hψ ?_ p
  intro q hq
  have eM := hM.transform_eq freq.variance_pos hm' hψ q
  have eN := hN.transform_eq freq.variance_pos hm' hψ q
  change _ = coeff M _ ψ q at eM
  change _ = coeff N _ ψ q at eN
  rw [← eM,← eN]
  exact ⟨_,hs.corrected hδ hm hc ha hb hab hl he hf hψ hq,
    hs'.corrected hδ hm hc ha hb hab hl' he' hf' hψ hq⟩

end KSZ.Window

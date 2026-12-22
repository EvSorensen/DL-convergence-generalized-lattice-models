import KSZUnconditional.Tests

/-! # Vanishing source weight and deterministic bounds on moving events -/

open Filter Topology MeasureTheory KSZ.Model KSZ.Model.Exponential KSZ.Work.REF04
open scoped Classical ENNReal
noncomputable section
namespace KSZ.Unconditional.Particles
open KPZDirectedLandscape.TASEP

variable {k m : ℕ} (h : PackedWedge k) (t : Positive) (ξ a : Fin m → ℝ)

def largeSources (δ : ℝ) (n : ℕ) : Set Noise :=
  {ω | ∃ p ∈ Finset.univ.image (fromPeak h n), δ * unitHeight n < mark (ω p)}

theorem largeSources_zero {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => env (largeSources h δ n)) atTop (𝓝 0) := by
  apply endpoint_tail (fun n => Finset.univ.image (fromPeak h n)) ((k:ℝ)+1) 0 (by positivity)
    _ δ hδ
  refine Eventually.of_forall fun n => ?_
  rw [pow_zero,mul_one]
  have hu := Finset.card_image_le (s := Finset.univ) (f := fromPeak h n)
  rw [Finset.card_univ,Fintype.card_fin] at hu
  exact_mod_cast hu

variable {φ : ℕ → ℕ} {ω : ℕ → Noise} {K : Kernel}

theorem upper_event (hφ : Tendsto φ atTop atTop)
    (hl : Tendsto (fun r => kernel (φ r) (ω r)) atTop (𝓝 K))
    (ha : ∀ r, ω r ∈ success h t ξ a (φ r))
    (hn : ∀ r, ∀ p, 0 ≤ mark (ω r p)) : K ∈ observed h t ξ a := by
  intro i l
  apply sub_nonpos.mp
  refine le_of_tendsto (discrepancy_limit h t ξ a hφ hl i l) ?_
  filter_upwards [hφ.eventually (all_pairs h t ξ a)] with r hr
  have he := (charged_iff (φ r) (ω r) (hr i l).1 t.val).mp (ha r i l)
  have hu := unit_pos (φ r)
  have hw := div_nonneg (hn r (fromPeak h (φ r) i)) (by positivity : (0:ℝ) ≤ 2 * unitHeight (φ r))
  unfold discrepancy
  linarith only [he,hw]

theorem lower_event {δ : ℝ} (hδ : 0 < δ) (hφ : Tendsto φ atTop atTop)
    (hl : Tendsto (fun r => kernel (φ r) (ω r)) atTop (𝓝 K))
    (ha : ∀ r, ω r ∉ success h t ξ (fun l => a l + δ) (φ r))
    (hn : ∀ r, ω r ∉ largeSources h δ (φ r)) : K ∉ observed h t ξ a := by
  intro hK
  let b := fun l => a l + δ
  have small : ∀ᶠ r in atTop, ∀ i l, discrepancy h t ξ b i l (φ r) (ω r) < -(δ/2) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun l => ?_
    apply (discrepancy_limit h t ξ b hφ hl i l).eventually_lt_const
    unfold b
    linarith only [hK i l,hδ]
  obtain ⟨r,hr,hs⟩ := ((hφ.eventually (all_pairs h t ξ b)).and small).exists
  apply ha r
  intro i l
  have hmark : mark (ω r (fromPeak h (φ r) i)) ≤ δ * unitHeight (φ r) := by
    apply le_of_not_gt
    exact fun he => hn r ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ i),he⟩
  have hu := unit_pos (φ r)
  have hw : mark (ω r (fromPeak h (φ r) i)) / (2 * unitHeight (φ r)) ≤ δ / 2 := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 2 * unitHeight (φ r))]
    linarith only [hmark]
  apply (charged_iff (φ r) (ω r) (hr i l).1 t.val).mpr
  have hd := hs i l
  unfold discrepancy at hd
  linarith only [hd,hw]

end KSZ.Unconditional.Particles

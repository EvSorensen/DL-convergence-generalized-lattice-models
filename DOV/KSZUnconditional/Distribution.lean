import KSZUnconditional.Margins

/-! # Equality of the finite-wedge distribution functions

Use the closed-set bound twice, once for the success event and once
for failure at slightly larger thresholds. Continuity from above is
applied only to the reference measure. No density or atomlessness of
the unknown limiting law is required.
-/

open Filter Topology MeasureTheory Set KSZ.Model KSZ.Model.Exponential KSZ.Work.REF04
open scoped Classical ENNReal
noncomputable section
namespace KSZ.Unconditional.Particles
open KPZDirectedLandscape.TASEP

variable {k m : ℕ} (h : PackedWedge k) (t : Positive) (ξ : Fin m → ℝ)
    {φ : ℕ → ℕ} {μ ν : Law}

private theorem as_measure {A : ℕ → Set Noise} {C : Set Kernel}
    (hp : Tendsto (fun n => env.real (A n)) atTop (𝓝 (ν.toMeasure.real C))) :
    Tendsto (fun n => env (A n)) atTop (𝓝 (ν.toMeasure C)) := by
  have hs := ENNReal.tendsto_ofReal hp
  rw [ofReal_measureReal (measure_ne_top ν.toMeasure C)] at hs
  exact hs.congr fun n => ofReal_measureReal (measure_ne_top env (A n))

theorem cdf_bounds (a : Fin m → ℝ)
    (hφ : Tendsto φ atTop atTop)
    (hl : Tendsto (fun r => kernels (φ r)) atTop (𝓝 μ))
    (hp : Tendsto (fun n => env.real (success h t ξ a n)) atTop
      (𝓝 (ν.toMeasure.real (observed h t ξ a)))) :
    ν.toMeasure (observed h t ξ a) ≤ μ.toMeasure (observed h t ξ a) := by
  let B := {ω : Noise | ¬ ∀ p, 0 ≤ mark (ω p)}
  have hb : env B = 0 := ae_iff.mp ae_mark_nonneg
  refine moving_bound (B := fun _ => B) hφ hl (as_measure hp)
    (by rw [hb]; exact tendsto_const_nhds) ?_
  intro ψ ω K hψ hK he hn
  exact upper_event h t ξ a hψ hK he (fun r => not_not.mp (hn r))

theorem cdf_shift (a : Fin m → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hφ : Tendsto φ atTop atTop)
    (hl : Tendsto (fun r => kernels (φ r)) atTop (𝓝 μ))
    (hp : ∀ b, Tendsto (fun n => env.real (success h t ξ b n)) atTop
      (𝓝 (ν.toMeasure.real (observed h t ξ b)))) :
    μ.toMeasure (observed h t ξ a) ≤ ν.toMeasure (observed h t ξ (fun l => a l + δ)) := by
  let b := fun l => a l + δ
  have hc : Tendsto (fun n => env.real (success h t ξ b n)ᶜ) atTop
      (𝓝 (ν.toMeasure.real (observed h t ξ b)ᶜ)) := by
    simp_rw [probReal_compl_eq_one_sub (success_measurable h t ξ b _),
      probReal_compl_eq_one_sub (observed_measurable h t ξ b)]
    exact (hp b).const_sub 1
  have hh : ν.toMeasure (observed h t ξ b)ᶜ ≤ μ.toMeasure (observed h t ξ a)ᶜ := by
    refine moving_bound (A := fun n => (success h t ξ b n)ᶜ) hφ hl
      (as_measure hc) (largeSources_zero h hδ) ?_
    intro ψ ω K hψ hK he hn
    exact lower_event h t ξ a hδ hψ hK he hn
  have hr := ENNReal.toReal_mono (measure_ne_top _ _) hh
  change ν.toMeasure.real (observed h t ξ b)ᶜ ≤ μ.toMeasure.real (observed h t ξ a)ᶜ at hr
  rw [probReal_compl_eq_one_sub (observed_measurable h t ξ b),
    probReal_compl_eq_one_sub (observed_measurable h t ξ a)] at hr
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change μ.toMeasure.real (observed h t ξ a) ≤ ν.toMeasure.real (observed h t ξ b)
  linarith only [hr]

theorem distribution (a : Fin m → ℝ) (hξ : Function.Injective ξ)
    (hφ : Tendsto φ atTop atTop)
    (hl : Tendsto (fun r => kernels (φ r)) atTop (𝓝 μ))
    (hp : ∀ b, Tendsto (fun n => packedCdf h (spacing n) t ξ b) atTop
      (𝓝 (ν.toMeasure.real (observed h t ξ b)))) :
    μ.toMeasure (observed h t ξ a) = ν.toMeasure (observed h t ξ a) := by
  have hs (b) : Tendsto (fun n => env.real (success h t ξ b n)) atTop
      (𝓝 (ν.toMeasure.real (observed h t ξ b))) :=
    (hp b).congr' (finite_event h t ξ b Environment.iidUniform hξ)
  refine le_antisymm ?_ (cdf_bounds h t ξ a hφ hl (hs a))
  let b := fun (n : ℕ) (l : Fin m) => a l + 1 / ((n:ℝ) + 1)
  let C := fun n => observed h t ξ (b n)
  have hC : Antitone C := by
    intro i j hij K hK r l
    exact (hK r l).trans (add_le_add_right (one_div_le_one_div_of_le
      (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)) _)
  have ht := tendsto_measure_iInter_atTop (μ := ν.toMeasure) (s := C)
    (fun n => (observed_measurable h t ξ (b n)).nullMeasurableSet) hC ⟨0,measure_ne_top _ _⟩
  refine (ge_of_tendsto ht (Eventually.of_forall fun n =>
    cdf_shift h t ξ a (by positivity : 0 < 1 / ((n:ℝ) + 1)) hφ hl hs)).trans (measure_mono ?_)
  intro K hK i l
  have lim : Tendsto (fun n => b n l) atTop (𝓝 (a l)) := by
    simpa only [add_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (a l)
  exact ge_of_tendsto lim (Eventually.of_forall fun n => mem_iInter.mp hK n i l)

end KSZ.Unconditional.Particles

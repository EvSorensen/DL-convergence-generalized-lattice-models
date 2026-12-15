import KSZ.Window

/-!
# Averaging conditional comparisons

The outer barrier pair and shift have the same law in both tests. At
fixed barriers and shift, each test may use a different input space.
-/
open MeasureTheory Set Filter
noncomputable section
namespace KSZ

theorem integrate_difference {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f g a b : Ω → ℝ} {k : ℝ}
    (hf : Integrable f P) (hg : Integrable g P) (ha : Integrable a P) (hb : Integrable b P)
    (h : ∀ᵐ x ∂P, |f x - g x| ≤ a x + b x + k) :
    |(∫ x, f x ∂P) - (∫ x, g x ∂P)| ≤ (∫ x, a x ∂P) + (∫ x, b x ∂P) + k := by
  rw [← integral_sub hf hg]
  refine abs_integral_le_integral_abs.trans ?_
  have hm := integral_mono_ae (hf.sub hg).abs ((ha.add hb).add (integrable_const k)) h
  change _ ≤ ∫ x, (a+b) x + k ∂P at hm
  rw [integral_add (ha.add hb) (integrable_const k)] at hm
  simp only [Pi.add_apply] at hm
  rw [integral_add ha hb] at hm
  simpa only [integral_const,probReal_univ,one_smul,Pi.sub_apply] using hm

theorem common_variables {X S A B : Type*}
    [MeasurableSpace X] [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace B]
    {P : Measure X} {σ : Measure S} {μ : Measure A} {ν : Measure B}
    [IsProbabilityMeasure P] [IsProbabilityMeasure σ]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f a : X × A × S → ℝ} {g b : X × B × S → ℝ} {k : ℝ}
    (hf : Integrable f (P.prod (μ.prod σ))) (hg : Integrable g (P.prod (ν.prod σ)))
    (ha : Integrable a (P.prod (μ.prod σ))) (hb : Integrable b (P.prod (ν.prod σ)))
    (h : ∀ x s,
      Integrable (fun i => f (x,i,s)) μ → Integrable (fun j => g (x,j,s)) ν →
      Integrable (fun i => a (x,i,s)) μ → Integrable (fun j => b (x,j,s)) ν →
      |(∫ i, f (x,i,s) ∂μ) - (∫ j, g (x,j,s) ∂ν)| ≤
        (∫ i, a (x,i,s) ∂μ) + (∫ j, b (x,j,s) ∂ν) + k) :
    |(∫ p, f p ∂P.prod (μ.prod σ)) - (∫ p, g p ∂P.prod (ν.prod σ))| ≤
      (∫ p, a p ∂P.prod (μ.prod σ)) + (∫ p, b p ∂P.prod (ν.prod σ)) + k := by
  rw [integral_prod _ hf,integral_prod _ hg,integral_prod _ ha,integral_prod _ hb]
  apply integrate_difference hf.integral_prod_left hg.integral_prod_left
    ha.integral_prod_left hb.integral_prod_left
  filter_upwards [hf.prod_right_ae,hg.prod_right_ae,ha.prod_right_ae,hb.prod_right_ae]
    with x hf' hg' ha' hb'
  rw [integral_prod_symm _ hf',integral_prod_symm _ hg',integral_prod_symm _ ha',
    integral_prod_symm _ hb']
  apply integrate_difference hf'.integral_prod_right hg'.integral_prod_right
    ha'.integral_prod_right hb'.integral_prod_right
  filter_upwards [hf'.prod_left_ae,hg'.prod_left_ae,ha'.prod_left_ae,hb'.prod_left_ae]
    with s h₁ h₂ h₃ h₄
  exact h x s h₁ h₂ h₃ h₄

end KSZ

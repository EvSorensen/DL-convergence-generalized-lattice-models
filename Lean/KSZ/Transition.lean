import KSZ.Limit

/-!
# Continuity of the transition law at bounded deterministic inputs

A quadratic penalty allows linear perturbations of the initial condition.
The stability constant depends on the kernel and the target. We pass to
expectations using bounded observables without integrating this constant.
-/
open Filter Topology MeasureTheory
noncomputable section
namespace KSZ

def UpperLaw (μ : Law) : Prop :=
  ∀ q : Times, ∀ᵐ K ∂(μ : Measure Kernel), ParabolicUpper (q.sectionAt K)

/-- A stronger coercive estimate than boundedness of the section. -/
theorem ParabolicUpper.linear {K : ℝ → ℝ → ℝ} (h : ParabolicUpper K) (y : ℝ) :
    ∃ M : ℝ, ∀ x, K x y + 2*(1+|x|) ≤ M := by
  obtain ⟨t,C,ht,hC,hK⟩ := h
  refine ⟨C*(1+2*|y|) + 2*(1+|y|) + (C+2)^2*t/4, ?_⟩
  intro x
  have hxy : |x| ≤ |x-y| + |y| := by simpa using (abs_add_le (x-y) y)
  have hlog : Real.log (2 + |x| + |y|) ≤ 1+2*|y|+|x-y| := by
    refine (Real.log_le_sub_one_of_pos ?_).trans ?_
    · linarith [abs_nonneg x, abs_nonneg y]
    · linarith
  have hquad : (C+2)*|x-y| - (C+2)^2*t/4 ≤ (x-y)^2/t := by
    apply (le_div_iff₀ ht).mpr
    have ht' := sq_nonneg (2*|x-y|-(C+2)*t)
    nlinarith [sq_abs (x-y)]
  linarith [hK x y, mul_le_mul_of_nonneg_left hlog hC]

private theorem sup_stable {F G : ℝ → ℝ} {M r : ℝ} (hr : 0 ≤ r)
    (hf : ∀ x, F x + (1+|x|) ≤ M) (hg : ∀ x, G x + (1+|x|) ≤ M)
    (h : ∀ x, F x - G x ≤ r*(1+|x|)) :
    (⨆ x, F x) ≤ (⨆ x, G x) + r*(M - G 0) := by
  have hG : BddAbove (Set.range G) := by
    refine ⟨M,?_⟩
    rintro _ ⟨x,rfl⟩
    linarith [hg x, abs_nonneg x]
  apply ciSup_le
  intro x
  by_cases hx : G 0 ≤ F x
  · have hw : 1+|x| ≤ M - G 0 := by linarith [hf x]
    linarith [le_ciSup hG x, h x, mul_le_mul_of_nonneg_left hw hr]
  · have hpos : 0 ≤ M - G 0 := by linarith [hg 0, abs_nonneg (0:ℝ)]
    linarith [le_ciSup hG 0, mul_nonneg hr hpos]

theorem profile_stable {K : ℝ → ℝ → ℝ} (hp : ParabolicUpper K)
    {f : ℝ → ℝ} (hb : bounded f) (y : ℝ) :
    ∃ C : ℝ, ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ∀ b, nearInput f r b →
      |profileOut K (input b) y - profileOut K f y| ≤ r*C := by
  obtain ⟨M,hM⟩ := hp.linear y
  obtain ⟨_,N,hN⟩ := hb
  refine ⟨M+N-(f 0+K 0 y)+1,?_⟩
  intro r hr hr' b hn
  let F := fun x => f x + K x y
  let G := fun x => input b x + K x y
  have hF (x : ℝ) : F x + (1+|x|) ≤ M+N := by
    dsimp [F]
    linarith [hM x, (hN x).2, abs_nonneg x]
  have hG (x : ℝ) : G x + (1+|x|) ≤ M+N := by
    dsimp [G]
    have hx := mul_le_mul_of_nonneg_right hr' (show 0 ≤ 1+|x| by positivity)
    linarith [(abs_le.mp (hn x)).2, (hN x).2, hM x]
  have h₁ := sup_stable hr hF hG (fun x => by
    dsimp [F,G]
    linarith [(abs_le.mp (hn x)).1])
  have h₂ := sup_stable hr hG hF (fun x => by
    dsimp [F,G]
    linarith [(abs_le.mp (hn x)).2])
  have hc : M+N-G 0 ≤ M+N-F 0+1 := by
    have hh := (abs_le.mp (hn 0)).1
    rw [abs_zero] at hh
    dsimp [F,G]
    linarith
  change |(⨆ x, G x) - (⨆ x, F x)| ≤ r*(M+N-F 0+1)
  rw [abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_left hc hr]

theorem UpperLaw.regular {μ : Law} (hu : UpperLaw μ)
    (hmeas : ∀ q : Times, ∀ {f : ℝ → ℝ}, Continuous f → Measurable (atRationals q f)) :
    RegularTransition μ := by
  refine ⟨hu, fun q _ hf _ => (hmeas q hf).aemeasurable, ?_⟩
  intro q ψ f _ hb ε hε
  by_contra! hbad
  let r : ℕ → ℝ := fun n => 1 / ((n:ℝ)+1)
  have hr (n : ℕ) : 0 < r n := by unfold r; positivity
  have hur (n : ℕ) : r n ≤ 1 := by
    unfold r
    rw [div_le_iff₀ (by positivity : 0 < (n:ℝ) + 1)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hzero : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose b hn he using fun n : ℕ => hbad (r n) (hr n)
  let F (n : ℕ) (K : Kernel) := atRationals q (input (b n)) K
  have hlim : ∀ᵐ K ∂(μ : Measure Kernel),
      Tendsto (fun n => F n K) atTop (𝓝 (atRationals q f K)) := by
    filter_upwards [hu q] with K hK
    apply tendsto_pi_nhds.mpr
    intro y
    obtain ⟨C,hC⟩ := profile_stable hK hb y
    apply Metric.tendsto_nhds.mpr
    intro a ha
    have hsmall : Tendsto (fun n => r n * C) atTop (𝓝 0) := by
      simpa only [zero_mul] using hzero.mul_const C
    filter_upwards [hsmall.eventually_lt_const ha] with n hn'
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hC (r n) (hr n).le (hur n) (b n) (hn n)) hn'
  have hh : Tendsto (fun n => expectation μ q ψ (input (b n))) atTop
      (𝓝 (expectation μ q ψ f)) := by
    unfold expectation
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖ψ‖) ?_
      (integrable_const _) ?_ ?_
    · intro n
      have hcont : Continuous (input (b n)) :=
        continuous_const.add (b n).2.continuous
      exact (ψ.continuous.measurable.comp (hmeas q hcont)).aestronglyMeasurable
    · exact fun n => ae_of_all _ fun K => ψ.norm_coe_le_norm (F n K)
    · filter_upwards [hlim] with K hK
      exact (ψ.continuous.tendsto _).comp hK
  obtain ⟨n,hn'⟩ := (Metric.tendsto_nhds.mp hh ε hε).exists
  rw [dist_comm, Real.dist_eq] at hn'
  exact (he n).not_ge hn'.le

end KSZ

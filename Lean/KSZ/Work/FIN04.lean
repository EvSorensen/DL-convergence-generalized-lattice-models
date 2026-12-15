import KSZ.Work.FIN03

/-!
# Joint finite-source convergence (Theorem 1.1)

A single landscape is the first coordinate of the limit and supplies all
the finite maxima. The prelimit vector uses the actual mass evolutions
driven by the same noise as the point kernel. To compare their laws we test
by bounded continuous functions. The error vanishes uniformly on compact
sets of kernels by a sequential argument. Tightness controls the complement.
-/

open TopologicalSpace MeasureTheory Filter Topology Set KSZ.Model
open KSZ.Work.FIN01 KSZ.Work.FIN01.Input
noncomputable section
namespace KSZ.Work.FIN04

variable {J : Type} {ι : J → Type} [∀ j, Fintype (ι j)] [∀ j, Nonempty (ι j)]
  {b : Boundary} {r : Rule} {γ : ℝ} {c : Scales} {e : Environment} {DL : Law}
  {d : ℕ → ∀ j, Input (ι j)} {t : J → ℝ} {x a : ∀ j, ι j → ℝ}

abbrev Family (t : J → ℝ) := Kernel × (∀ j, Output (t j))

def limit (t : J → ℝ) (x a : ∀ j, ι j → ℝ) (K : Kernel) : Family t :=
  FIN02.joint t (K,fun j => (t j,x j,a j))

theorem limit_continuous (t : J → ℝ) (x a : ∀ j, ι j → ℝ) :
    Continuous (limit t x a) :=
  (FIN02.joint_continuous (ι := ι) t).comp (continuous_id.prodMk continuous_const)

theorem limit_fst (t : J → ℝ) (x a : ∀ j, ι j → ℝ) (K : Kernel) :
    (limit t x a K).1 = K := rfl

/-- No midpoint cap remains in the limiting formula. -/
theorem limit_apply (t : J → ℝ) (x a : ∀ j, ι j → ℝ) (K : Kernel)
    (j : J) (p : Future (t j)) :
    (limit t x a K).2 j p = Finset.univ.sup' Finset.univ_nonempty fun i =>
      a j i + K ⟨((t j,x j i),p.val),p.property⟩ :=
  FIN02.exact_value K (t j,x j,a j) p (by dsimp; linarith [p.property])

/-- Continuous convergence along any subsequence of good samples. The
rescaled kernels may vary with the samples. Compactness here comes just
from convergence of this deterministic sequence. -/
theorem joint_seq (hd : Converges c d t x a)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (w : ℕ → Noise)
    (hw : ∀ i, FIN03.VertexControl b r γ (w i)) {K : Kernel}
    (hk : Tendsto (fun i => field r c (φ i) (w i)) atTop (𝓝 K)) :
    Tendsto (fun i => joint b r γ c (φ i) t (d (φ i)) (w i)) atTop (𝓝 (limit t x a K)) := by
  refine hk.prodMk_nhds (tendsto_pi_nhds.mpr fun j => ?_)
  have hdj : Converges c (fun n (_ : Unit) => d n j) (fun _ => t j)
      (fun _ => x j) (fun _ => a j) :=
    tendsto_pi_nhds.mpr fun _ => tendsto_pi_nhds.mp hd j
  have hlim := ((FIN02.profile_cont (I := ι j) (t j)).tendsto (K,t j,x j,a j)).comp
    (hk.prodMk_nhds ((tendsto_pi_nhds.mp hd j).comp hφ.tendsto_atTop))
  apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
  intro D hD
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_
  have he' : 0 < ε/2 := half_pos he
  have h₁ := Metric.tendstoUniformlyOn_iff.mp
    (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hlim D hD) _ he'
  have h₂ := hφ.tendsto_atTop.eventually (FIN03.uniform_error b r γ hdj
    hk.isCompact_insert_range (fun _ => D) (fun _ => hD) he')
  filter_upwards [h₁,h₂] with i hi hi' p hp
  have h₃ := hi' (w i) (hw i) (mem_insert_of_mem _ ⟨i,rfl⟩) () p hp
  have h₄ := hi p hp
  refine lt_of_le_of_lt (dist_triangle _ _ _) ((add_lt_add h₄ ?_).trans_eq (add_halves ε))
  rw [dist_comm,Real.dist_eq]
  exact h₃

def outputLaw (b : Boundary) (r : Rule) (γ : ℝ) (c : Scales) (e : Environment)
    (t : J → ℝ) (d : ℕ → ∀ j, Input (ι j)) (n : ℕ) : ProbabilityMeasure (Family t) :=
  e.law.map (joint b r γ c n t (d n))

def limitLaw (DL : Law) (t : J → ℝ) (x a : ∀ j, ι j → ℝ) : ProbabilityMeasure (Family t) :=
  DL.map (limit t x a)

/-- Compare two bounded tests on the good set and pay the global bound
only on its complement. -/
private theorem split_bound {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P)
    {C ε δ : ℝ} (hC : 0 ≤ C) (he : 0 ≤ ε) (hb : ∀ w, |f w - g w| ≤ C)
    {S : Set Ω} (hS : MeasurableSet S) (he' : ∀ᵐ w ∂P, w ∈ S → |f w - g w| ≤ ε)
    (hδ : P.real Sᶜ ≤ δ) :
    |(∫ w, f w ∂P) - ∫ w, g w ∂P| ≤ ε + C * δ := by
  have hi : Integrable (Sᶜ.indicator fun _ => C) P :=
    (integrable_const C).indicator hS.compl
  have hh : ∀ᵐ w ∂P, ‖f w - g w‖ ≤ ε + Sᶜ.indicator (fun _ => C) w := by
    filter_upwards [he'] with w hw
    rw [Real.norm_eq_abs]
    by_cases h : w ∈ S
    · rw [Set.indicator_of_notMem (show w ∉ Sᶜ from fun hn => hn h), add_zero]
      exact hw h
    · rw [Set.indicator_of_mem (show w ∈ Sᶜ from h)]
      exact (hb w).trans (le_add_of_nonneg_left he)
  rw [← integral_sub hf hg, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_ae (hf.sub hg).norm ((integrable_const ε).add hi) hh).trans ?_
  rw [integral_add' (integrable_const ε) hi, integral_const, probReal_univ, one_smul,
    integral_indicator_const _ hS.compl, smul_eq_mul, mul_comm]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hδ hC)

private theorem containment {r : Rule} {c : Scales} {e : Environment} {DL : Law}
    (hk : Tendsto (laws r c e) atTop (𝓝 DL)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : Set Kernel, IsCompact S ∧ ∀ n, (e.law : Measure Noise).real (field r c n ⁻¹' S)ᶜ ≤ δ := by
  let _ := UniformSpace.metricSpace Kernel
  have ht := isTightMeasureSet_of_isCompact_closure (S := range (laws r c e))
    (hk.isCompact_insert_range.closure_of_subset (subset_insert _ _))
  obtain ⟨S, hS, hQ⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht
    (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ)
  refine ⟨S, hS, fun n => ?_⟩
  have hn : (laws r c e n : Measure Kernel) Sᶜ ≤ ENNReal.ofReal δ :=
    hQ _ ⟨_, mem_range_self n, rfl⟩
  rw [laws, ProbabilityMeasure.map_apply' _ (field_meas r c n).aemeasurable hS.measurableSet.compl,
      preimage_compl] at hn
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hn).trans_eq (ENNReal.toReal_ofReal hδ.le)

/-- Uniformity on a compact kernel set follows from the sequential form,
even when a different good sample is used at each scale. -/
private theorem uniform_of_seq {X Ω : Type} [TopologicalSpace X] [FirstCountableTopology X]
    {S : Set X} (hS : IsCompact S) (K : ℕ → Ω → X) (good : Ω → Prop) (err : ℕ → Ω → ℝ)
    (hseq : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ w : ℕ → Ω, (∀ i, good (w i)) →
      ∀ x : X, Tendsto (fun i => K (φ i) (w i)) atTop (𝓝 x) →
      Tendsto (fun i => err (φ i) (w i)) atTop (𝓝 0)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ w, good w → K n w ∈ S → |err n w| < ε := by
  by_contra h
  have bad : ∀ N, ∃ n > N, ∃ w, good w ∧ K n w ∈ S ∧ ε ≤ |err n w| := by
    intro N
    by_contra! hN
    exact h ((eventually_gt_atTop N).mono fun n hn => hN n hn)
  obtain ⟨φ, hφ, hbad⟩ := Nat.exists_strictMono_subsequence bad
  choose w hw using hbad
  obtain ⟨x, _, ψ, hψ, hx⟩ := hS.tendsto_subseq (x := fun i => K (φ i) (w i))
    (fun i => (hw i).2.1)
  have ht := hseq (φ ∘ ψ) (hφ.comp hψ) (w ∘ ψ) (fun i => (hw (ψ i)).1) x hx
  obtain ⟨i, hi⟩ := (ht.abs.eventually_lt_const (by simpa using he : |(0 : ℝ)| < ε)).exists
  exact hi.not_ge (hw (ψ i)).2.2

private theorem uniform_test (b : Boundary) (r : Rule) (γ : ℝ) (hd : Converges c d t x a)
    (f : BoundedContinuousFunction (Family t) ℝ) {S : Set Kernel} (hS : IsCompact S)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ w, FIN03.VertexControl b r γ w → field r c n w ∈ S →
      |f (joint b r γ c n t (d n) w) - f (limit t x a (field r c n w))| < ε := by
  refine uniform_of_seq hS (field r c) (FIN03.VertexControl b r γ)
    (fun n w => f (joint b r γ c n t (d n) w) - f (limit t x a (field r c n w))) ?_ he
  intro φ hφ w hw K hk
  have h₁ := (f.continuous.tendsto _).comp (joint_seq hd hφ w hw hk)
  have h₂ := ((f.continuous.comp (limit_continuous t x a)).tendsto K).comp hk
  simpa only [Function.comp_apply, sub_self] using h₁.sub h₂

variable [Finite J]

private theorem test_error (pc : b.PC r) (hg : Rate b r γ) (hd : Converges c d t x a)
    (hk : Tendsto (laws r c e) atTop (𝓝 DL)) (f : BoundedContinuousFunction (Family t) ℝ) :
    Tendsto (fun n => (∫ z, f z ∂(outputLaw b r γ c e t d n : Measure (Family t))) -
      ∫ z, f z ∂(limitLaw (laws r c e n) t x a : Measure (Family t))) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let C := 2 * ‖f‖
  have hC : 0 ≤ C := by unfold C; positivity
  let δ := (ε/2)/(C+1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨S,hS,hsmall⟩ := containment hk hδ
  filter_upwards [uniform_test b r γ hd f hS (half_pos he)] with n hn
  have h₁ : MeasurePreserving (joint b r γ c n t (d n)) (e.law : Measure Noise)
      (outputLaw b r γ c e t d n : Measure (Family t)) :=
    ⟨joint_meas pc γ c n t (d n),rfl⟩
  have h₂ : MeasurePreserving (limit t x a ∘ field r c n) (e.law : Measure Noise)
      (limitLaw (laws r c e n) t x a : Measure (Family t)) := by
    have hK : MeasurePreserving (field r c n) (e.law : Measure Noise)
        (laws r c e n : Measure Kernel) := ⟨field_meas _ _ _,rfl⟩
    have hL : MeasurePreserving (limit t x a) (laws r c e n : Measure Kernel)
        (limitLaw (laws r c e n) t x a : Measure (Family t)) :=
      ⟨(limit_continuous t x a).measurable,rfl⟩
    exact hL.comp hK
  rw [Real.dist_eq,sub_zero,← h₁.hasLaw.integral_comp (f := f) f.continuous.aestronglyMeasurable,
    ← h₂.hasLaw.integral_comp (f := f) f.continuous.aestronglyMeasurable]
  refine lt_of_le_of_lt (split_bound (h₁.integrable_comp_of_integrable (f.integrable _))
    (h₂.integrable_comp_of_integrable (f.integrable _)) hC (half_pos he).le ?_
    ((field_meas r c n) hS.measurableSet) ?_ (hsmall n)) ?_
  · intro w
    rw [← Real.norm_eq_abs]
    refine (norm_sub_le _ _).trans ?_
    rw [show C = ‖f‖ + ‖f‖ from two_mul _]
    exact add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _)
  · filter_upwards [FIN03.control_ae pc hg e] with w hw hK
    exact (hn w hw hK).le
  · have hlt : C * δ < ε/2 :=
      (mul_lt_mul_of_pos_right (lt_add_one C) hδ).trans_eq
        (mul_div_cancel₀ _ (by positivity : C+1 ≠ 0))
    linarith

/-- Joint convergence of the point kernel and the whole finite family
of evolved profiles, conditional only on convergence of the kernel
laws under the same scaling. -/
theorem joint_tendsto (pc : b.PC r) (hg : Rate b r γ) (hd : Converges c d t x a)
    (hk : Tendsto (laws r c e) atTop (𝓝 DL)) :
    Tendsto (outputLaw b r γ c e t d) atTop (𝓝 (limitLaw DL t x a)) := by
  have hp : Tendsto (fun n => limitLaw (laws r c e n) t x a) atTop (𝓝 (limitLaw DL t x a)) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hk (limit_continuous t x a)
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f => ?_
  have h := (test_error pc hg hd hk f).add
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hp f)
  simpa only [zero_add,sub_add_cancel] using h

/-- Choose the rate before the environment, scaling and initial data.
The joint conclusion then holds for every fixed finite family. -/
theorem finite_sources (pc : b.PC r) :
    ∃ γ, Rate b r γ ∧ ∀ {e : Environment} {c : Scales} {DL : Law},
      Tendsto (laws r c e) atTop (𝓝 DL) →
      ∀ {J : Type} [Finite J] {ι : J → Type} [∀ j, Fintype (ι j)] [∀ j, Nonempty (ι j)]
        {d : ℕ → ∀ j, Input (ι j)} {t : J → ℝ} {x a : ∀ j, ι j → ℝ},
        Converges c d t x a →
        Tendsto (outputLaw b r γ c e t d) atTop (𝓝 (limitLaw DL t x a)) := by
  obtain ⟨γ,hg⟩ := pc.rate
  refine ⟨γ,hg,?_⟩
  intro e c DL hk J _ ι _ _ d t x a hd
  exact joint_tendsto pc hg hd hk

end KSZ.Work.FIN04

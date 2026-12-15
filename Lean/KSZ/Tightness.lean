import KSZ.Limit
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
A probabilistic Arzelà–Ascoli argument for the actual compact-open
kernel space used in the convergence theorem. The two stochastic
hypotheses are separate tail estimates on each compact subset of
strictly ordered endpoint pairs. Both need hold only eventually in n.
-/

open Filter Topology TopologicalSpace MeasureTheory
open scoped NNReal ENNReal
noncomputable section
namespace KSZ

/-- Uniform bound on a compact set of endpoint pairs. -/
def boundedOn (D : Set Domain) (M : ℝ) : Set Kernel :=
  {K | ∀ x ∈ D, |K x| ≤ M}

/-- Uniform modulus at a single resolution in the product metric. -/
def oscillationOn (D : Set Domain) (δ η : ℝ) : Set Kernel :=
  {K | ∀ x ∈ D, ∀ y ∈ D, dist x y ≤ δ → dist (K x) (K y) ≤ η}

/-- An asymptotic version of boundedness and equicontinuity in
probability. The cutoffs, including the threshold in n, can depend on
the requested probability and compact set. -/
structure KernelControls (laws : ℕ → Law) : Prop where
  bounded : ∀ D : Set Domain, IsCompact D → ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : ℝ,
    ∀ᶠ n in atTop, (laws n : Measure Kernel) (boundedOn D M)ᶜ ≤ ε
  oscillation : ∀ D : Set Domain, IsCompact D → ∀ η : ℝ, 0 < η →
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n in atTop, (laws n : Measure Kernel) (oscillationOn D δ η)ᶜ ≤ ε

namespace KernelControls

private def scale (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)

private lemma scale_pos (m : ℕ) : 0 < scale m :=
  one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos)

private lemma scale_lim : Tendsto scale atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- One event controlling both tails. Increasing m weakens the tests. -/
private def block (D : Set Domain) (η : ℝ) (m : ℕ) : Set Kernel :=
  boundedOn D m ∩ oscillationOn D (scale m) η

private lemma block_mono (D : Set Domain) (η : ℝ) : Monotone (block D η) := by
  intro m n h K hK
  have hmn : (m : ℝ) ≤ n := Nat.cast_le.mpr h
  have hs : scale n ≤ scale m :=
    one_div_le_one_div_of_le (add_pos_of_nonneg_of_pos (Nat.cast_nonneg m) one_pos)
      (add_le_add_left hmn 1)
  exact ⟨fun x hx => (hK.1 x hx).trans hmn,
    fun x hx y hy hxy => hK.2 x hx y hy (hxy.trans hs)⟩

private lemma block_closed (D : Set Domain) (η : ℝ) (m : ℕ) :
    IsClosed (block D η m) := by
  have h (x : Domain) : Continuous (fun K : Kernel => K x) :=
    continuous_eval_const x
  apply IsClosed.inter
  · simp only [boundedOn, Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_le (h x).abs continuous_const
  · simp only [oscillationOn, Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_iInter fun y => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_le ((h x).dist (h y)) continuous_const

/-- Continuity handles each of the finitely many early laws, even when
the asymptotic modulus estimates give no information at those indices. -/
private lemma fixed_law {D : Set Domain} (hD : IsCompact D)
    {η : ℝ} (hη : 0 < η) (μ : Law) :
    Tendsto (fun m => (μ : Measure Kernel) (block D η m)ᶜ) atTop (𝓝 0) := by
  have hempty : (⋂ m : ℕ, (block D η m)ᶜ) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro K hK
    obtain ⟨M,hM⟩ := hD.bddAbove_image K.continuous.abs.continuousOn
    obtain ⟨δ,hδ,hmod⟩ := Metric.uniformContinuousOn_iff_le.mp
      (hD.uniformContinuousOn_of_continuous K.continuous.continuousOn) η hη
    have hg : ∀ᶠ m : ℕ in atTop, K ∈ block D η m := by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop M),
        scale_lim.eventually_lt_const hδ] with m hm hr
      exact ⟨fun x hx => le_trans (hM (Set.mem_image_of_mem _ hx)) hm,
        fun x hx y hy hxy => hmod x hx y hy (hxy.trans hr.le)⟩
    obtain ⟨m,hm⟩ := hg.exists
    exact Set.mem_iInter.mp hK m hm
  have ht := tendsto_measure_iInter_atTop (μ := (μ : Measure Kernel))
    (s := fun m => (block D η m)ᶜ)
    (fun m => (block_closed D η m).isOpen_compl.measurableSet.nullMeasurableSet)
    (fun _ _ h => Set.compl_subset_compl.mpr (block_mono D η h))
    ⟨0, measure_ne_top _ _⟩
  rw [hempty, measure_empty] at ht
  exact ht

private lemma uniform_block {laws : ℕ → Law} (h : KernelControls laws)
    {D : Set Domain} (hD : IsCompact D) {η : ℝ} (hη : 0 < η)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ m, ∀ n, (laws n : Measure Kernel) (block D η m)ᶜ ≤ ε := by
  obtain ⟨M,hM⟩ := h.bounded D hD (ε/2) (ENNReal.half_pos hε.ne')
  obtain ⟨δ,hδ,hmod⟩ := h.oscillation D hD η hη (ε/2) (ENNReal.half_pos hε.ne')
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hM.and hmod)
  have hsmall : ∀ᶠ m in atTop, ∀ n ∈ Finset.range N,
      (laws n : Measure Kernel) (block D η m)ᶜ < ε := by
    exact (Finset.eventually_all _).mpr fun n _ =>
      (fixed_law hD hη (laws n)).eventually_lt_const hε
  have hlarge : ∀ᶠ m : ℕ in atTop, M ≤ (m : ℝ) ∧ scale m < δ :=
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop M)).and
      (scale_lim.eventually_lt_const hδ)
  obtain ⟨m,hsm,hm,hr⟩ := (hsmall.and hlarge).exists
  refine ⟨m,?_⟩
  intro n
  rcases lt_or_ge n N with hn | hn
  · exact (hsm n (Finset.mem_range.mpr hn)).le
  have hs : boundedOn D M ∩ oscillationOn D δ η ⊆ block D η m := by
    intro K hK
    exact ⟨fun x hx => (hK.1 x hx).trans hm,
      fun x hx y hy hxy => hK.2 x hx y hy (hxy.trans hr.le)⟩
  refine (measure_mono (Set.compl_subset_compl.mpr hs)).trans ?_
  rw [Set.compl_inter]
  exact (measure_union_le _ _).trans
    ((add_le_add (hN n hn).1 (hN n hn).2).trans_eq (ENNReal.add_halves ε))

/-- A diagonal choice of tolerances on a compact exhaustion gives one
relatively compact set, independent of the sampled laws. -/
private theorem compact_controls (E : CompactExhaustion Domain) (m : ℕ → ℕ) :
    IsCompact (closure (⋂ j, block (E j) (scale j) (m j))) := by
  let S := ⋂ j, block (E j) (scale j) (m j)
  have equi : Equicontinuous (fun K : S => (K.val : Domain → ℝ)) := by
    intro x
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    obtain ⟨i,hi⟩ := E.exists_mem x
    obtain ⟨j,hj,hscale⟩ :=
      ((eventually_ge_atTop (i+1)).and (scale_lim.eventually_lt_const hε)).exists
    have hnb : E j ∈ 𝓝 x :=
      Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp (E.subset_interior_succ i hi))
        (E.subset hj)
    obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hnb
    refine ⟨min r (scale (m j)),lt_min hr (scale_pos _),?_⟩
    intro y hy K
    obtain ⟨hyr,hys⟩ := lt_min_iff.mp hy
    have hx : x ∈ E j := mem_of_mem_nhds hnb
    have hy' : y ∈ E j := hball (Metric.mem_ball.mpr hyr)
    have hK := Set.mem_iInter.mp K.property j
    rw [dist_comm] at hys
    exact (hK.2 x hx y hy' hys.le).trans_lt hscale
  let _ : T2Space (UniformOnFun Domain ℝ {D | IsCompact D}) :=
    UniformOnFun.t2Space_of_covering (Set.eq_univ_iff_forall.mpr fun x =>
      Set.mem_sUnion_of_mem (Set.mem_singleton x) isCompact_singleton)
  apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
    (F := fun K : Kernel => (K : Domain → ℝ)) (𝔖 := {D | IsCompact D})
    (fun _ hD => hD)
    ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
  · exact fun D _ => equi.equicontinuousOn D
  · intro D _ x _
    obtain ⟨j,hj⟩ := E.exists_mem x
    refine ⟨Set.Icc (-(m j : ℝ)) (m j : ℝ),isCompact_Icc,?_⟩
    exact fun K hK => abs_le.mp ((Set.mem_iInter.mp hK j).1 x hj)

/-- The asymptotic compact-window probability bounds yield tightness of
all the laws, including every finite prefix, in the compact-open topology. -/
theorem tight {laws : ℕ → Law} (h : KernelControls laws) :
    IsTightMeasureSet {((μ : Law) : Measure Kernel) | μ ∈ Set.range laws} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  let E := CompactExhaustion.choice Domain
  obtain ⟨p,hp,hsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ℕ
  choose m hm using fun j => h.uniform_block (E.isCompact j) (scale_pos j) (hp j)
  refine ⟨_,compact_controls E m,?_⟩
  rintro μ ⟨ν,⟨n,rfl⟩,rfl⟩
  refine (measure_mono (Set.compl_subset_compl.mpr subset_closure)).trans ?_
  rw [Set.compl_iInter]
  exact (measure_iUnion_le _).trans
    ((tsum_le_tsum fun j => hm j n).trans hsum.le)

/-- The shape of the midpoint estimate in the paper. First n tends to
infinity at fixed depth j, then j increases. The error need not converge
uniformly over depths. The paper uses q equal to the inverse cube root of 2. -/
theorem of_midpoints {laws : ℕ → Law}
    (h : ∀ D : Set Domain, IsCompact D → ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ (M C q : ℝ) (e : ℕ → ℕ → ℝ), 0 ≤ q ∧ q < 1 ∧
        (∀ j, Tendsto (e j) atTop (𝓝 0)) ∧
        ∀ᶠ j : ℕ in atTop, ∀ᶠ n in atTop,
          (laws n : Measure Kernel)
            (boundedOn D M ∩ oscillationOn D ((1/4 : ℝ)^j)
              (C * ((1 + (j : ℝ)) * q^j) + e j n))ᶜ ≤ ε) :
    KernelControls laws := by
  constructor
  · intro D hD ε hε
    obtain ⟨M,C,q,e,_,_,_,hgood⟩ := h D hD ε hε
    obtain ⟨j,hj⟩ := hgood.exists
    refine ⟨M,?_⟩
    filter_upwards [hj] with n hn
    exact le_trans (measure_mono (Set.compl_subset_compl.mpr Set.inter_subset_left)) hn
  · intro D hD η hη ε hε
    obtain ⟨M,C,q,e,hq,hq',he,hgood⟩ := h D hD ε hε
    have ht : Tendsto (fun j : ℕ => C * ((1+(j:ℝ))*q^j)) atTop (𝓝 0) := by
      simpa only [add_mul, one_mul, zero_add, mul_zero] using
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').add
          (tendsto_self_mul_const_pow_of_lt_one hq hq')).const_mul C
    obtain ⟨j,hj,hsmall⟩ := (hgood.and (ht.eventually_lt_const hη)).exists
    refine ⟨(1/4 : ℝ)^j,pow_pos (by norm_num) _,?_⟩
    have hmargin : 0 < η - C * ((1 + (j:ℝ)) * q^j) := sub_pos.mpr hsmall
    filter_upwards [hj,(he j).eventually_lt_const hmargin] with n hn hr
    refine le_trans (measure_mono (Set.compl_subset_compl.mpr ?_)) hn
    intro K hK x hx y hy hxy
    exact (hK.2 x hx y hy hxy).trans (by linarith)

end KernelControls

end KSZ

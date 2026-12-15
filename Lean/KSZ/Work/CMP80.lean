import KSZ.JointLaw
import KSZ.Slabs
import KSZ.Moving
import KSZ.Round

/-!
# Weak limits of localized section copies

This file proves the limit step of §5.1 for condition (T4) of §1.3.

* `transfer` extracts one joint law from convergent marginals. Independence is
  closed under weak limits by product factorization. Portmanteau controls the
  open events of positive discrepancy, separately for each center.
* `localized_of_approximation` reads normalized sections at the rounded slab
  duration. `Localized.spec` gives the agreement event and disjointness
  condition in the notation of (T4).
* `localized_of_resampling` is an alternative input for copies of entire fields.
  If only the restricted sections are independent across separated groups,
  use `localized_of_approximation` directly.
* `t4_of_approximations` reduces (T4) to finite-scale estimates for large radii.
  The lattice resampling construction and deletion estimates enter as hypotheses.

Each finite family has its own coupling. Only the exponential constants
are shared across durations, radii and families.
-/

open Filter Topology TopologicalSpace MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace KSZ.SectionCopies

variable {ι : Type} [Fintype ι]
variable {X : Type} [UniformSpace X] [T2Space X] [CompleteSpace X]
  [IsCountablyGenerated (uniformity X)] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
variable {Y : Type} [MetricSpace Y] [CompleteSpace Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y]
variable {T : Type} [MetricSpace T] [SecondCountableTopology T] [MeasurableSpace T] [BorelSpace T]

/-- A field and one copy per index, on the same probability space. -/
abbrev Joint (X ι Y : Type) := X × (ι → Y)

/-- A single copy, without the field. -/
def copy (i : ι) (p : Joint X ι Y) : Y := p.2 i

/-- The subfamily observed by a group of centers. -/
def block (A : Set ι) (p : Joint X ι Y) (i : A) : Y := p.2 i.val

/-- Separation is required only across distinct groups. -/
def Separated (sep : ι → ι → Prop) {n : ℕ} (G : Fin n → Set ι) : Prop :=
  ∀ a b, a ≠ b → ∀ i ∈ G a, ∀ j ∈ G b, sep i j

/-- Mutual independence of every finite collection of separated groups. -/
def Groups (sep : ι → ι → Prop) (P : ProbabilityMeasure (Joint X ι Y)) : Prop :=
  ∀ (n : ℕ) (G : Fin n → Set ι), Separated sep G →
    iIndepFun (fun k => block (X := X) (Y := Y) (G k)) (P : Measure (Joint X ι Y))

/-! ### Weak limits of the joint laws -/

omit [CompleteSpace X] [IsCountablyGenerated (uniformity X)] in
/-- A deterministic moving parameter can be adjoined by taking the product
with its Dirac law. No continuity of the maps uniformly in the field is needed. -/
theorem moving_map {Z : Type} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {P : ℕ → ProbabilityMeasure X} {π : ProbabilityMeasure X} {t : ℕ → T} {a : T}
    (hw : Tendsto P atTop (𝓝 π)) (ht : Tendsto t atTop (𝓝 a)) {f : T × X → Z}
    (hf : Continuous f) :
    Tendsto (fun n => (P n).map (fun p => f (t n, p))) atTop (𝓝 (π.map (fun p => f (a, p)))) := by
  have eq (s : T) (Q : ProbabilityMeasure X) :
      ((diracProba s).prod Q).map f = Q.map (fun p => f (s, p)) := by
    apply Subtype.ext
    change ((Measure.dirac s).prod (Q : Measure X)).map f = _
    have hm : Measurable (Prod.mk s : X → T × X) := measurable_const.prodMk measurable_id
    rw [Measure.dirac_prod, Measure.map_map hf.measurable hm]
    rfl
  have hp : Tendsto (fun n => (diracProba (t n)).prod (P n)) atTop
      (𝓝 ((diracProba a).prod π)) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
      ((continuous_diracProba.continuousAt.tendsto.comp ht).prodMk_nhds hw)
  simpa only [eq] using ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hp hf

private theorem compact_of_tendsto {Z : Type} [UniformSpace Z] [T2Space Z] [CompleteSpace Z]
    [IsCountablyGenerated (uniformity Z)] [SecondCountableTopology Z]
    [MeasurableSpace Z] [BorelSpace Z] {Q : ℕ → ProbabilityMeasure Z} {q : ProbabilityMeasure Z}
    (h : Tendsto Q atTop (𝓝 q)) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K : Set Z, IsCompact K ∧ ∀ n, (Q n : Measure Z) Kᶜ ≤ ε := by
  let _ := UniformSpace.metricSpace Z
  have ht := isTightMeasureSet_of_isCompact_closure (S := range Q)
    (h.isCompact_insert_range.closure_of_subset (subset_insert _ _))
  obtain ⟨K, hK, hQ⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht ε hε
  exact ⟨K, hK, fun n => hQ _ ⟨_, mem_range_self n, rfl⟩⟩

/-- Convergent marginal laws give joint tightness for a finite collection of copies. -/
theorem joint_subseq {P : ℕ → ProbabilityMeasure (Joint X ι Y)}
    {μ : ProbabilityMeasure X} {ν : ι → ProbabilityMeasure Y}
    (h₁ : Tendsto (fun n => (P n).map Prod.fst) atTop (𝓝 μ))
    (h₂ : ∀ i, Tendsto (fun n => (P n).map (copy i)) atTop (𝓝 (ν i))) :
    ∃ ψ : ℕ → ℕ, ∃ π : ProbabilityMeasure (Joint X ι Y),
      StrictMono ψ ∧ Tendsto (P ∘ ψ) atTop (𝓝 π) := by
  classical
  have ht : IsTightMeasureSet
      {((Q : ProbabilityMeasure (Joint X ι Y)) : Measure (Joint X ι Y)) | Q ∈ range P} := by
    apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
    intro ε hε
    let d : ℝ≥0∞ := (Fintype.card ι : ℝ≥0∞) + 1
    have d₀ : d ≠ 0 := by simp [d]
    have dtop : d ≠ ⊤ := by simp [d]
    have hδ := ENNReal.div_pos hε.ne' dtop
    obtain ⟨K, hK, hPK⟩ := compact_of_tendsto h₁ hδ
    choose L hL hPL using fun i => compact_of_tendsto (h₂ i) hδ
    refine ⟨K ×ˢ univ.pi L, hK.prod (isCompact_univ_pi hL), ?_⟩
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    have hsub : (K ×ˢ univ.pi L)ᶜ ⊆ Prod.fst ⁻¹' Kᶜ ∪ ⋃ i, (copy i) ⁻¹' (L i)ᶜ := by
      intro p hp
      by_cases h : p.1 ∈ K
      · simpa [copy, Set.mem_prod, Set.mem_pi, h] using hp
      · exact Or.inl h
    have hx : (P n : Measure (Joint X ι Y)) (Prod.fst ⁻¹' Kᶜ) ≤ ε/d := by
      rw [← (P n).map_apply' measurable_fst.aemeasurable hK.measurableSet.compl]
      exact hPK n
    have hy (i : ι) : (P n : Measure (Joint X ι Y)) ((copy i) ⁻¹' (L i)ᶜ) ≤ ε/d := by
      rw [← (P n).map_apply' (f := copy i) ((measurable_pi_apply i).comp measurable_snd).aemeasurable
        (hL i).measurableSet.compl]
      exact hPL i n
    calc
      _ ≤ _ := measure_mono hsub
      _ ≤ _ := measure_union_le _ _
      _ ≤ ε/d + ∑' i : ι, ε/d :=
        add_le_add hx ((measure_iUnion_le _).trans (tsum_le_tsum hy))
      _ = ε := by
        rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← one_add_mul,
          add_comm 1, ENNReal.mul_div_cancel d₀ dtop]
  have hc := isCompact_closure_of_isTightMeasureSet (S := range P) ht
  obtain ⟨π, _, ψ, hψ, hπ⟩ := hc.tendsto_subseq (x := P)
    (fun n => subset_closure (mem_range_self n))
  exact ⟨ψ, π, hψ, hπ⟩

omit [T2Space X] [CompleteSpace X] [IsCountablyGenerated (uniformity X)]
  [SecondCountableTopology X] [CompleteSpace Y] in
/-- Joint independence of separated groups of section copies persists under weak limits. -/
theorem groups_limit {P : ℕ → ProbabilityMeasure (Joint X ι Y)}
    {π : ProbabilityMeasure (Joint X ι Y)} {sep : ι → ι → Prop}
    (hw : Tendsto P atTop (𝓝 π)) (hi : ∀ᶠ n in atTop, Groups sep (P n)) : Groups sep π := by
  classical
  intro n G hs
  let read (k : Fin n) := block (X := X) (Y := Y) (G k)
  have hc (k : Fin n) : Continuous (read k) :=
    continuous_pi fun i => (continuous_apply i.val).comp continuous_snd
  let allRead := fun p : Joint X ι Y => fun k => read k p
  have ha : Continuous allRead := continuous_pi hc
  let marg (Q : ProbabilityMeasure (Joint X ι Y)) (k : Fin n) := Q.map (read k)
  have hj := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hw ha
  have hm : Tendsto (fun j => marg (P j)) atTop (𝓝 (marg π)) :=
    tendsto_pi_nhds.mpr fun k =>
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hw (hc k)
  have hp := ProbabilityMeasure.continuous_pi.continuousAt.tendsto.comp hm
  have he : π.map allRead = ProbabilityMeasure.pi (marg π) := by
    apply tendsto_nhds_unique_of_eventuallyEq hj hp
    filter_upwards [hi] with j h
    apply Subtype.ext
    exact (h n G hs).map_fun_eq_pi_map (fun k => (hc k).measurable.aemeasurable)
  exact (iIndepFun_iff_map_fun_eq_pi_map (fun k => (hc k).measurable.aemeasurable)).2
    (congrArg ProbabilityMeasure.toMeasure he)

omit [Fintype ι] [UniformSpace X] [T2Space X] [CompleteSpace X]
  [IsCountablyGenerated (uniformity X)] [SecondCountableTopology X] [BorelSpace X]
  [MetricSpace Y] [CompleteSpace Y] [SecondCountableTopology Y] [BorelSpace Y] in
/-- The two-group specialization for a relation with both cross-directions supplied. -/
theorem Groups.pair {sep : ι → ι → Prop} {P : ProbabilityMeasure (Joint X ι Y)}
    (h : Groups sep P) (A B : Set ι)
    (hab : ∀ i ∈ A, ∀ j ∈ B, sep i j) (hba : ∀ i ∈ B, ∀ j ∈ A, sep i j) :
    IndepFun (block (X := X) (Y := Y) A) (block B) (P : Measure (Joint X ι Y)) := by
  let G : Fin 2 → Set ι := ![A, B]
  have hs : Separated sep G := by
    intro a b hab'
    fin_cases a <;> fin_cases b <;> first | exact (hab' rfl).elim | exact hab | exact hba
  exact (h 2 G hs).indepFun (i := 0) (j := 1) (by decide)

omit [CompleteSpace X] [IsCountablyGenerated (uniformity X)] [CompleteSpace Y] in
/-- Bounds for every positive tolerance pass to exact agreement in the joint limit. -/
theorem agreement_limit {P : ℕ → ProbabilityMeasure (Joint X ι Y)}
    {π : ProbabilityMeasure (Joint X ι Y)}
    {t : ℕ → T} {a : T} (hw : Tendsto P atTop (𝓝 π)) (ht : Tendsto t atTop (𝓝 a))
    {f : T × X → Y} (hf : Continuous f) (i : ι) {ε : ℝ≥0∞}
    (he : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop,
      (P n : Measure (Joint X ι Y)) {p | η < dist (f (t n, p.1)) (copy i p)} ≤ ε) :
    (π : Measure (Joint X ι Y)) {p | f (a, p.1) ≠ copy i p} ≤ ε := by
  let d (u : T × Joint X ι Y) := dist (f (u.1, u.2.1)) (copy i u.2)
  have hd : Continuous d :=
    (hf.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).dist
      ((continuous_apply i).comp (continuous_snd.comp continuous_snd))
  have hd' (u : T) : Continuous (fun p => d (u, p)) :=
    hd.comp (continuous_const.prodMk continuous_id)
  have hw' := moving_map hw ht hd
  have hlim (η : ℝ) (hη : 0 < η) : (π : Measure (Joint X ι Y)) {p | η < d (a, p)} ≤ ε := by
    have ho := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hw' (isOpen_Ioi (a := η))
    rw [ProbabilityMeasure.map_apply' π (hd' a).measurable.aemeasurable measurableSet_Ioi] at ho
    refine ho.trans ((liminf_le_limsup).trans (limsup_le_of_le (h := ?_)))
    filter_upwards [he η hη] with n hn
    rw [ProbabilityMeasure.map_apply' (P n) (hd' (t n)).measurable.aemeasurable measurableSet_Ioi]
    exact hn
  let E (n : ℕ) := {p : Joint X ι Y | 1 / ((n : ℝ) + 1) < d (a, p)}
  have hm : Monotone E := by
    intro j k hjk p hp
    have hden : (j : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hjk 1
    exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) hden) hp
  have hsub : {p : Joint X ι Y | f (a, p.1) ≠ copy i p} ⊆ ⋃ n, E n := by
    intro p hp
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.mpr hp)
    exact mem_iUnion.mpr ⟨n, hn⟩
  have hlimE := tendsto_measure_iUnion_atTop (μ := (π : Measure (Joint X ι Y))) hm
  refine (measure_mono hsub).trans (le_of_tendsto hlimE ?_)
  exact Eventually.of_forall fun n => hlim _ (by positivity : 0 < 1 / ((n : ℝ) + 1))

/-! ### From resampled fields to approximate copies -/

/-- Read the required section from each copy and retain the original coordinate. -/
def readCopies (s : ι → X → Y) (p : Joint X ι X) : Joint X ι Y :=
  (p.1, fun i => s i (p.2 i))

omit [Fintype ι] [T2Space X] [CompleteSpace X] [IsCountablyGenerated (uniformity X)]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [CompleteSpace Y]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- Simultaneous coordinatewise readings are continuous in the product topology. -/
theorem read_continuous {s : ι → X → Y} (hs : ∀ i, Continuous (s i)) : Continuous (readCopies s) :=
  continuous_fst.prodMk (continuous_pi fun i =>
    (hs i).comp ((continuous_apply i).comp continuous_snd))

omit [Fintype ι] [T2Space X] [CompleteSpace X] [IsCountablyGenerated (uniformity X)]
  [SecondCountableTopology X] [CompleteSpace Y] [SecondCountableTopology Y] in
/-- A reading at each index preserves the joint independence of separated groups. -/
theorem read_groups {sep : ι → ι → Prop} {P : ProbabilityMeasure (Joint X ι X)}
    (h : Groups sep P) {s : ι → X → Y} (hs : ∀ i, Continuous (s i)) :
    Groups sep (P.map (readCopies s)) := by
  intro n G hsep
  let B (k : Fin n) := block (X := X) (Y := Y) (G k)
  let S (k : Fin n) (v : G k → X) (j : G k) := s j.val (v j)
  have hm (k : Fin n) : Measurable (S k) :=
    Measurable.of_eval fun j => (hs j.val).measurable.comp (measurable_pi_apply j)
  have hb (k : Fin n) : Measurable (B k) :=
    Measurable.of_eval fun j => (measurable_pi_apply j.val).comp measurable_snd
  have hr : Measurable (readCopies s) := measurable_fst.prodMk
    (Measurable.of_eval fun i =>
      (hs i).measurable.comp ((measurable_pi_apply i).comp measurable_snd))
  have hi : iIndepFun (fun k => B k ∘ readCopies s) (P : Measure (Joint X ι X)) :=
    (h n G hsep).comp S hm
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun k => (hb k).aemeasurable)).2
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_map (Measurable.of_eval hb) hr]
  refine (hi.map_fun_eq_pi_map (fun k => ((hb k).comp hr).aemeasurable)).trans ?_
  congrm Measure.pi fun k => ?_
  exact (Measure.map_map (hb k) hr).symm

/-- Approximate copies, before taking the weak limit. The exception bound
is eventual at each positive tolerance. No common good event across centers
or common coupling across sample sizes is required. -/
structure Approximation (μn : ℕ → ProbabilityMeasure X) (s : ℕ → ι → X → Y)
    (sep : ι → ι → Prop) (ε : ι → ℝ≥0∞)
    (P : ℕ → ProbabilityMeasure (Joint X ι Y)) : Prop where
  original : ∀ᶠ n in atTop, (P n).map Prod.fst = μn n
  marginal : ∀ i, ∀ᶠ n in atTop, (P n).map (copy i) = (μn n).map (s n i)
  groups : ∀ᶠ n in atTop, Groups sep (P n)
  error : ∀ i, ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop,
    (P n : Measure (Joint X ι Y)) {p | η < dist (s n i p.1) (copy i p)} ≤ ε i

omit [T2Space X] [CompleteSpace X] [IsCountablyGenerated (uniformity X)] [CompleteSpace Y] in
/-- Build the approximation from resampled fields. The bound δ may depend
on the center, and the failure probability is not enlarged. -/
theorem of_resampling {μn : ℕ → ProbabilityMeasure X} {Q : ℕ → ProbabilityMeasure (Joint X ι X)}
    {s : ℕ → ι → X → Y} {sep : ι → ι → Prop} {ε : ι → ℝ≥0∞} {δ : ι → ℕ → ℝ}
    (hs : ∀ n i, Continuous (s n i))
    (h₁ : ∀ᶠ n in atTop, (Q n).map Prod.fst = μn n)
    (h₂ : ∀ i, ∀ᶠ n in atTop, (Q n).map (copy i) = μn n)
    (hi : ∀ᶠ n in atTop, Groups sep (Q n))
    (hδ : ∀ i, Tendsto (δ i) atTop (𝓝 0))
    (he : ∀ i, ∀ᶠ n in atTop, (Q n : Measure (Joint X ι X))
      {p | δ i n < dist (s n i p.1) (s n i (copy i p))} ≤ ε i) :
    Approximation μn s sep ε (fun n => (Q n).map (readCopies (s n))) := by
  have hr (n : ℕ) := (read_continuous (hs n)).measurable
  have hm (i : ι) : Measurable (copy (X := X) (Y := X) i) :=
    (measurable_pi_apply i).comp measurable_snd
  have hc (i : ι) : Measurable (copy (X := X) (Y := Y) i) :=
    (measurable_pi_apply i).comp measurable_snd
  refine ⟨?_, ?_, hi.mono fun n hn => read_groups hn (hs n), ?_⟩
  · filter_upwards [h₁] with n hn
    rw [← hn]
    apply Subtype.ext
    exact Measure.map_map measurable_fst (hr n)
  · intro i
    filter_upwards [h₂ i] with n hn
    rw [← hn]
    apply Subtype.ext
    exact (Measure.map_map (hc i) (hr n)).trans
      (Measure.map_map (hs n i).measurable (hm i)).symm
  · intro i η hη
    filter_upwards [he i, (hδ i).eventually_lt_const hη] with n hn hlt
    have hg : MeasurableSet {p : Joint X ι Y | η < dist (s n i p.1) (copy i p)} :=
      measurableSet_lt measurable_const (((hs n i).measurable.comp measurable_fst).dist (hc i))
    rw [ProbabilityMeasure.map_apply' (Q n) (hr n).aemeasurable hg]
    exact (measure_mono (fun p hp => lt_trans hlt hp)).trans hn

/-! ### The transfer theorem -/

/-- A coupling on the whole finite product. Each failure bound applies to
one center. There is no requirement that copies be independent of the field. -/
structure Coupling (μ : ProbabilityMeasure X) (s : ι → X → Y) (sep : ι → ι → Prop)
    (ε : ι → ℝ≥0∞) (π : ProbabilityMeasure (Joint X ι Y)) : Prop where
  original : π.map Prod.fst = μ
  marginal : ∀ i, π.map (copy i) = μ.map (s i)
  groups : Groups sep π
  failure : ∀ i, (π : Measure (Joint X ι Y)) {p | s i p.1 ≠ copy i p} ≤ ε i

/-- Weak-limit transfer for a finite collection of copies with a moving
parameter. All assertions hold for the same subsequence and coupling. -/
theorem transfer {μn : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    {P : ℕ → ProbabilityMeasure (Joint X ι Y)} {sep : ι → ι → Prop} {ε : ι → ℝ≥0∞}
    {t : ℕ → T} {a : T} (hw : Tendsto μn atTop (𝓝 μ)) (ht : Tendsto t atTop (𝓝 a))
    {f : ι → T × X → Y} (hf : ∀ i, Continuous (f i))
    (h : Approximation μn (fun n i p => f i (t n, p)) sep ε P) :
    ∃ (ψ : ℕ → ℕ) (π : ProbabilityMeasure (Joint X ι Y)),
      StrictMono ψ ∧ Tendsto (P ∘ ψ) atTop (𝓝 π) ∧
        Coupling μ (fun i p => f i (a, p)) sep ε π := by
  obtain ⟨h₁, h₂, hi, he⟩ := h
  have hfst : Tendsto (fun n => (P n).map Prod.fst) atTop (𝓝 μ) :=
    hw.congr' (h₁.mono fun _ hn => hn.symm)
  have hcopy (i : ι) : Tendsto (fun n => (P n).map (copy i)) atTop
      (𝓝 (μ.map (fun p => f i (a, p)))) :=
    (moving_map hw ht (hf i)).congr' ((h₂ i).mono fun _ hn => hn.symm)
  obtain ⟨ψ, π, hψ, hπ⟩ := joint_subseq hfst hcopy
  have htop := hψ.tendsto_atTop
  refine ⟨ψ, π, hψ, hπ, ?_, ?_, groups_limit hπ (htop.eventually hi), ?_⟩
  · exact tendsto_nhds_unique
      (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hπ continuous_fst)
      (hfst.comp htop)
  · intro i
    exact tendsto_nhds_unique (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
      _ _ hπ (show Continuous (copy (X := X) (Y := Y) i) from
        (continuous_apply i).comp continuous_snd)) ((hcopy i).comp htop)
  · intro i
    exact agreement_limit hπ (ht.comp htop) (hf i) i fun η hη => htop.eventually (he i η hη)

/-! ### The normalized sections in (T4) -/

/-- The spatial window carries its usual compact topology. Consequently
the metric on paths here is the uniform metric, including both endpoints. -/
abbrev Segment (R : ℝ) := ↥(Icc (-(R / 2)) (R / 2))
abbrev Path (R : ℝ) := C(Segment R, ℝ)
abbrev Duration := ↥(Ioi (0 : ℝ))

def endpoints (h : Duration) (y w : ℝ) : Domain :=
  ⟨((0, (h : ℝ) ^ (2/3 : ℝ) * (y + w)), (h, (h : ℝ) ^ (2/3 : ℝ) * y)), h.property⟩

private theorem path_continuous (R y : ℝ) :
    Continuous (fun p : (Duration × Kernel) × Segment R =>
      (p.1.1 : ℝ) ^ (-1/3 : ℝ) * p.1.2 (endpoints p.1.1 y p.2)) := by
  have ht : Continuous (fun p : (Duration × Kernel) × Segment R => (p.1.1 : ℝ)) := by
    fun_prop
  have hs := ht.rpow_const (p := (2/3 : ℝ)) fun p => Or.inl (ne_of_gt p.1.1.property)
  have he : Continuous (fun p : (Duration × Kernel) × Segment R =>
      endpoints p.1.1 y p.2) := by
    exact ((continuous_const.prodMk (hs.mul (continuous_const.add
      (continuous_subtype_val.comp continuous_snd)))).prodMk
        (ht.prodMk (hs.mul continuous_const))).subtype_mk _
  exact (ht.rpow_const (fun p => Or.inl (ne_of_gt p.1.1.property))).mul
    ((continuous_snd.comp continuous_fst).eval he)

/-- The path w ↦ k_h(y+w,y), with the time parameter and the whole
unscaled field kept together. -/
def sectionPath (R y : ℝ) : C(Duration × Kernel, Path R) :=
  (⟨_, path_continuous R y⟩ : C((Duration × Kernel) × Segment R, ℝ)).curry

theorem sectionPath_apply (R y : ℝ) (h : Duration) (K : Kernel) (w : Segment R) :
    sectionPath R y (h, K) w =
      (h : ℝ) ^ (-1/3 : ℝ) * K (endpoints h y w) := rfl

theorem sectionPath_weak {μn : ℕ → Law} {μ : Law} {t : ℕ → Duration} {h : Duration}
    (hw : Tendsto μn atTop (𝓝 μ)) (ht : Tendsto t atTop (𝓝 h)) (R y : ℝ) :
    Tendsto (fun n => (μn n).map (fun K => sectionPath R y (t n, K))) atTop
      (𝓝 (μ.map (fun K => sectionPath R y (h, K)))) :=
  moving_map hw ht (sectionPath R y).continuous

/-- Two closed strips are disjoint precisely when the center separation
is strictly greater than twice the radius. -/
def apart (R : ℝ) (c : ι → ℝ) (i j : ι) : Prop := 2 * R < |c i - c j|

/-- The union of the closed strips around the centers in a group. -/
def enlarged (R : ℝ) (c : ι → ℝ) (A : Set ι) : Set ℝ :=
  {z | ∃ i ∈ A, |z - c i| ≤ R}

omit [Fintype ι] in
theorem apart_iff_disjoint {R : ℝ} {c : ι → ℝ} {A B : Set ι} :
    (∀ i ∈ A, ∀ j ∈ B, apart R c i j) ↔ Disjoint (enlarged R c A) (enlarged R c B) := by
  rw [Set.disjoint_left]
  constructor
  · rintro h z ⟨i, hi, hzi⟩ ⟨j, hj, hzj⟩
    have hl := abs_sub_le (c i) z (c j)
    rw [abs_sub_comm (c i) z] at hl
    exact (not_lt.mpr (by linarith : |c i - c j| ≤ 2 * R)) (h i hi j hj)
  · intro h i hi j hj
    by_contra hbad
    have hb := abs_le.mp (le_of_not_gt (show ¬ 2 * R < |c i - c j| from hbad))
    exact h (a := (c i + c j) / 2)
      ⟨i, hi, abs_le.mpr ⟨by linarith, by linarith⟩⟩
      ⟨j, hj, abs_le.mpr ⟨by linarith, by linarith⟩⟩

omit [Fintype ι] in
theorem separated_iff {R : ℝ} {c : ι → ℝ} {m : ℕ} {G : Fin m → Set ι} :
    Separated (apart R c) G ↔ Pairwise (fun i j =>
      Disjoint (enlarged R c (G i)) (enlarged R c (G j))) :=
  ⟨fun h i j hij => apart_iff_disjoint.mp (h i j hij),
    fun h _ _ hij => apart_iff_disjoint.mpr (h hij)⟩

/-! ### The layer mesh -/

open Model

/-- At the finitely many indices where the slab has no layer we use h.
All hypotheses on the lattice approximations are eventual. -/
def rounded (h : Duration) (n : ℕ) : Duration :=
  if ht : 0 < (rk n h : ℝ) / N n then ⟨(rk n h : ℝ) / N n, ht⟩ else h

private theorem floor_tendsto (h : Duration) :
    Tendsto (fun n => (rk n h : ℝ) / N n) atTop (𝓝 (h : ℝ)) := by
  have hn : Tendsto N atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n => (h : ℝ) - 1 / N n) atTop (𝓝 (h : ℝ)) := by
    simpa only [Pi.inv_apply, one_div, sub_zero] using
      (tendsto_const_nhds (x := (h : ℝ))).sub hn.inv_tendsto_atTop
  have hp (n : ℕ) : 0 < N n := by unfold N; positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds ?_ ?_
  · intro n
    apply (le_div_iff₀ (hp n)).mpr
    rw [sub_mul, one_div_mul_cancel (hp n).ne']
    unfold rk
    linarith [Int.lt_floor_add_one (N n * (h : ℝ))]
  · intro n
    apply (div_le_iff₀ (hp n)).mpr
    rw [mul_comm]
    exact Int.floor_le _

theorem rounded_eventually (h : Duration) :
    ∀ᶠ n in atTop, 0 < rk n h ∧ (rounded h n : ℝ) = (rk n h : ℝ) / N n := by
  filter_upwards [(floor_tendsto h).eventually_const_lt (show 0 < (h : ℝ) from h.property)] with n hn
  have hp : 0 < N n := by unfold N; positivity
  have hr := (lt_div_iff₀ hp).mp hn
  rw [zero_mul] at hr
  exact ⟨by exact_mod_cast hr, by rw [rounded, dite_eq_left hn]⟩

theorem rounded_tendsto (h : Duration) : Tendsto (rounded h) atTop (𝓝 h) := by
  apply tendsto_subtype_rng.mpr
  exact (floor_tendsto h).congr' ((rounded_eventually h).mono fun _ hn => hn.2.symm)

/-- Read each section at the rounded duration of the selected lattice size. -/
def readings (k : ℕ → ℕ) (h : Duration) (R : ℝ) (c : ι → ℝ)
    (n : ℕ) (i : ι) (K : Kernel) : Path R :=
  sectionPath R (c i) (rounded h (k n), K)

/-- The coupling in (T4) at one radius, duration and finite list of centers. -/
def Localized (μ : Law) (h : Duration) (R : ℝ) (c : ι → ℝ) (ε : ℝ≥0∞) : Prop :=
  ∃ π : ProbabilityMeasure (Joint Kernel ι (Path R)),
    Coupling μ (fun i K => sectionPath R (c i) (h, K)) (apart R c) (fun _ => ε) π

/-- The weak-limit step of the copies proposition in §5.1, with the original
four-coordinate kernel retained in the coupling. -/
theorem localized_of_approximation {μn : ℕ → Law} {μ : Law} {k : ℕ → ℕ}
    (hw : Tendsto μn atTop (𝓝 μ)) (hk : Tendsto k atTop atTop)
    {h : Duration} {R : ℝ} {c : ι → ℝ} {ε : ℝ≥0∞}
    {P : ℕ → ProbabilityMeasure (Joint Kernel ι (Path R))}
    (ha : Approximation μn (readings k h R c) (apart R c) (fun _ => ε) P) :
    Localized μ h R c ε := by
  obtain ⟨_, π, _, _, hπ⟩ := transfer hw ((rounded_tendsto h).comp hk)
    (f := fun i => sectionPath R (c i)) (fun i => (sectionPath R (c i)).continuous) ha
  exact ⟨π, hπ⟩

/-- A direct reading of (T4). The event concerns simultaneous agreement
on the whole closed interval. -/
theorem Localized.spec {μ : Law} {h : Duration} {R : ℝ} {c : ι → ℝ} {ε : ℝ≥0∞}
    (hl : Localized μ h R c ε) :
    ∃ π : ProbabilityMeasure (Joint Kernel ι (Path R)),
      π.map Prod.fst = μ ∧
      (∀ i, π.map (copy i) = μ.map (fun K => sectionPath R (c i) (h, K))) ∧
      (∀ i, 1 - ε ≤ (π : Measure (Joint Kernel ι (Path R))) {p |
        ∀ w : Segment R, (h : ℝ) ^ (-1/3 : ℝ) * p.1 (endpoints h (c i) w) = copy i p w}) ∧
      (∀ (m : ℕ) (G : Fin m → Set ι),
        Pairwise (fun i j => Disjoint (enlarged R c (G i)) (enlarged R c (G j))) →
        iIndepFun (fun k => block (G k)) (π : Measure (Joint Kernel ι (Path R)))) := by
  obtain ⟨π, hπ⟩ := hl
  refine ⟨π, hπ.original, hπ.marginal, fun i => ?_,
    fun m G hg => hπ.groups m G (separated_iff.mpr hg)⟩
  let A := {p : Joint Kernel ι (Path R) | sectionPath R (c i) (h, p.1) ≠ copy i p}
  have hm : MeasurableSet A := by
    exact (isClosed_eq ((sectionPath R (c i)).continuous.comp
      (continuous_const.prodMk continuous_fst))
      ((continuous_apply i).comp continuous_snd)).measurableSet.compl
  have he : {p : Joint Kernel ι (Path R) |
      ∀ w : Segment R, (h : ℝ) ^ (-1/3 : ℝ) * p.1 (endpoints h (c i) w) = copy i p w} = Aᶜ := by
    ext p
    change (∀ w, sectionPath R (c i) (h, p.1) w = copy i p w) ↔ ¬ _ ≠ _
    rw [not_not, ContinuousMap.ext_iff]
  rw [he, measure_compl hm (measure_ne_top _ _), measure_univ]
  exact tsub_le_tsub_left (hπ.failure i) 1

/-- Sufficient lattice input for the coupling of one finite family. The
centers need not have independent copies when their enlarged strips meet. -/
theorem localized_of_resampling {μn : ℕ → Law} {μ : Law} {k : ℕ → ℕ}
    (hw : Tendsto μn atTop (𝓝 μ)) (hk : Tendsto k atTop atTop)
    {h : Duration} {R : ℝ} {c : ι → ℝ} {ε : ℝ≥0∞}
    {Q : ℕ → ProbabilityMeasure (Joint Kernel ι Kernel)} {δ : ι → ℕ → ℝ}
    (h₁ : ∀ᶠ n in atTop, (Q n).map Prod.fst = μn n)
    (h₂ : ∀ i, ∀ᶠ n in atTop, (Q n).map (copy i) = μn n)
    (hi : ∀ᶠ n in atTop, Groups (apart R c) (Q n))
    (hδ : ∀ i, Tendsto (δ i) atTop (𝓝 0))
    (he : ∀ i, ∀ᶠ n in atTop, (Q n : Measure (Joint Kernel ι Kernel))
      {p | ∃ w : Segment R,
        δ i n < |readings k h R c n i p.1 w - readings k h R c n i (copy i p) w|} ≤ ε) :
    Localized μ h R c ε := by
  have hs : ∀ n i, Continuous (readings k h R c n i) :=
    fun n i => (sectionPath R (c i)).continuous.comp (continuous_const.prodMk continuous_id)
  apply localized_of_approximation hw hk
    (P := fun n => (Q n).map (readCopies (readings k h R c n)))
  refine of_resampling hs h₁ h₂ hi (δ := fun i n => |δ i n|) (fun i => ?_) (fun i => ?_)
  · simpa only [abs_zero] using (hδ i).abs
  · filter_upwards [he i] with n hn
    refine le_trans (measure_mono ?_) hn
    intro p hp
    by_contra hbad
    change |δ i n| < dist (readings k h R c n i p.1) (readings k h R c n i (copy i p)) at hp
    apply not_le.mpr hp
    refine (ContinuousMap.dist_le (abs_nonneg _)).mpr fun w => ?_
    rw [Real.dist_eq]
    exact (le_of_not_gt fun hw => hbad ⟨w, hw⟩).trans (le_abs_self _)

/-! ### The quantifiers and constants of (T4) -/

/-- Independent copies provide the marginal and group laws without an agreement requirement. -/
theorem independent_joint {ι X : Type} [MeasurableSpace X] (μ : ProbabilityMeasure X)
    (sep : ι → ι → Prop) (hirr : ∀ i, ¬sep i i) :
    ∃ Q : ProbabilityMeasure (Joint X ι X), Q.map Prod.fst = μ ∧
      (∀ i, Q.map (copy i) = μ) ∧ Groups sep Q := by
  let η : ProbabilityMeasure (ι → X) :=
    ⟨Measure.infinitePi (fun _ : ι => (μ : Measure X)), inferInstance⟩
  let Q := μ.prod η
  have hs : MeasurePreserving Prod.snd (Q : Measure (Joint X ι X)) (η : Measure (ι → X)) :=
    measurePreserving_snd
  have restrict_law {α : Type} {g : α → ι} (hg : Function.Injective g) :
      (Q : Measure (Joint X ι X)).map (fun p j => p.2 (g j)) =
        Measure.infinitePi (fun _ : α => (μ : Measure X)) := by
    change (Q : Measure (Joint X ι X)).map ((fun (f : ι → X) j => f (g j)) ∘ Prod.snd) = _
    rw [← Measure.map_map (Measurable.of_eval fun j => measurable_pi_apply _) measurable_snd,
      hs.map_eq]
    exact Measure.map_infinitePi_infinitePi_of_inj hg
  refine ⟨Q, Subtype.ext measurePreserving_fst.map_eq, fun i => ?_, ?_⟩
  · exact Subtype.ext
      ((measurePreserving_eval_infinitePi (fun _ : ι => (μ : Measure X)) i).comp hs).map_eq
  · intro n G hG
    -- Flatten the blocks. No center occurs in two distinct groups.
    let T := fun k => ↥(G k)
    let e := fun z : (k : Fin n) × T k => (z.2 : ι)
    have he : Function.Injective e := by
      rintro ⟨i, u⟩ ⟨j, v⟩ huv
      change (u : ι) = (v : ι) at huv
      by_cases h : i = j
      · subst j
        rw [Subtype.ext huv]
      · exact (hirr _ (hG i j h _ u.property _ (huv.symm ▸ v.property))).elim
    let curry := MeasurableEquiv.piCurry (fun (k : Fin n) (_ : T k) => X)
    have hb (k : Fin n) : Measurable (block (X := X) (Y := X) (G k)) :=
      Measurable.of_eval fun j => (measurable_pi_apply _).comp measurable_snd
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hb]
    change (Q : Measure _).map
      (curry ∘ (fun (p : Joint X ι X) (z : (k : Fin n) × T k) => p.2 (e z))) = _
    rw [← Measure.map_map curry.measurable
      (Measurable.of_eval fun j => (measurable_pi_apply _).comp measurable_snd), restrict_law he]
    change (Measure.infinitePi _).map (MeasurableEquiv.piCurry _) = _
    rw [Measure.infinitePi_map_piCurry (fun (k : Fin n) (_ : T k) => (μ : Measure X))]
    congrm Measure.infinitePi fun k => ?_
    exact (restrict_law (g := fun j : G k => (j : ι)) Subtype.val_injective).symm

/-- The failure budget for one center at radius R. -/
def budget (C c R : ℝ) : ℝ≥0∞ := ENNReal.ofReal (C * Real.exp (-c * R))

/-- Property (T4) in §1.3. Each coupling includes the full field. The
constants are common to all durations, radii, centers and finite sets. -/
def T4 (μ : Law) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (h : Duration) (R : ℝ), 1 ≤ R →
    ∀ F : Finset ℝ, Localized μ h R (fun i : F => (i : ℝ)) (budget C c R)

omit [Fintype ι] in
theorem Localized.mono {μ : Law} {h : Duration} {R : ℝ} {a : ι → ℝ} {ε ε' : ℝ≥0∞}
    (hl : Localized μ h R a ε) (he : ε ≤ ε') : Localized μ h R a ε' := by
  obtain ⟨π, hπ⟩ := hl
  exact ⟨π, hπ.original, hπ.marginal, hπ.groups, fun i => (hπ.failure i).trans he⟩

/-- Bounded radii require the correct independent group laws even when
the allowed failure probability is at least one. -/
theorem localized_of_one_le (μ : Law) (h : Duration) {R : ℝ} (hR : 0 ≤ R) (a : ι → ℝ)
    {ε : ℝ≥0∞} (he : 1 ≤ ε) : Localized μ h R a ε := by
  have hirr : ∀ i, ¬ apart R a i i := by
    intro i
    rw [apart, sub_self, abs_zero]
    linarith
  obtain ⟨Q, hQ, hm, hi⟩ := independent_joint μ (apart R a) hirr
  let s := fun i K => sectionPath R (a i) (h, K)
  have hs : ∀ i, Continuous (s i) :=
    fun i => (sectionPath R (a i)).continuous.comp (continuous_const.prodMk continuous_id)
  have hr := (read_continuous hs).measurable
  refine ⟨Q.map (readCopies s), ?_, fun i => ?_, read_groups hi hs,
    fun _ => prob_le_one.trans he⟩
  · rw [← hQ]
    exact Subtype.ext (Measure.map_map measurable_fst hr)
  · rw [← hm i]
    have hcopy : Measurable (copy (X := Kernel) (Y := Kernel) i) :=
      (measurable_pi_apply i).comp measurable_snd
    exact Subtype.ext ((Measure.map_map ((measurable_pi_apply i).comp measurable_snd) hr).trans
      (Measure.map_map (hs i).measurable hcopy).symm)

/-- Uniform per-center estimates only have to be proved above a fixed
radius. Keep the same exponent and enlarge the prefactor once. -/
theorem t4_of_large_radii {μ : Law} {C c R₀ : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hl : ∀ (h : Duration) (R : ℝ), 1 ≤ R → R₀ ≤ R →
      ∀ F : Finset ℝ, Localized μ h R (fun i : F => (i : ℝ)) (budget C c R)) :
    T4 μ := by
  refine ⟨max C (Real.exp (c * R₀)), c, hC.trans_le (le_max_left _ _), hc, ?_⟩
  intro h R hr F
  rcases le_total R₀ R with hlarge | hsmall
  · exact (hl h R hr hlarge F).mono (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
  apply localized_of_one_le μ h (zero_le_one.trans hr)
  rw [budget, ← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  calc
    (1 : ℝ) ≤ Real.exp (c * R₀) * Real.exp (-c * R) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      linarith [mul_le_mul_of_nonneg_left hsmall hc.le]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-- The final weak-limit implication in §5.1. The input is approximate
couplings at the lattice scale, before any passage to a limit. -/
theorem t4_of_approximations {μn : ℕ → Law} {μ : Law} {k : ℕ → ℕ}
    (hw : Tendsto μn atTop (𝓝 μ)) (hk : Tendsto k atTop atTop)
    {C c R₀ : ℝ} (hC : 0 < C) (hc : 0 < c)
    (ha : ∀ (h : Duration) (R : ℝ), 1 ≤ R → R₀ ≤ R → ∀ F : Finset ℝ,
      ∃ P : ℕ → ProbabilityMeasure (Joint Kernel F (Path R)),
        Approximation μn (readings k h R (fun i : F => (i : ℝ)))
          (apart R (fun i : F => (i : ℝ))) (fun _ => budget C c R) P) :
    T4 μ := by
  apply t4_of_large_radii (R₀ := R₀) hC hc
  intro h R hr hR F
  obtain ⟨P, hP⟩ := ha h R hr hR F
  exact localized_of_approximation hw hk hP

end KSZ.SectionCopies

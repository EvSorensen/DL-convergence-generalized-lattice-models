import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.PiSystem
open MeasureTheory

namespace KSZ


private def cyl {ι : Type*} (s : Finset ι) (a : ι → ℝ) : Set (ι → ℝ) :=
  {v | ∀ i ∈ s, a i ≤ v i}

private def cyls (ι : Type*) : Set (Set (ι → ℝ)) :=
  {E | ∃ (s : Finset ι) (a : ι → ℝ), E = cyl s a}

private theorem cyl_inter {ι : Type*} [DecidableEq ι] (s t : Finset ι) (a b : ι → ℝ) :
    ∃ c : ι → ℝ, cyl s a ∩ cyl t b = cyl (s ∪ t) c := by
  refine ⟨fun i => if i ∈ s then if i ∈ t then max (a i) (b i) else a i else b i, ?_⟩
  ext v
  constructor
  · rintro ⟨h, h'⟩ i hi
    by_cases hs : i ∈ s
    · by_cases ht : i ∈ t
      · simpa only [ite_eq_left hs, ite_eq_left ht] using max_le (h i hs) (h' i ht)
      · simpa only [ite_eq_left hs, ite_eq_right ht] using h i hs
    · have ht := (Finset.mem_union.mp hi).resolve_left hs
      simpa only [ite_eq_right hs] using h' i ht
  · intro h
    constructor
    · intro i hs
      have hi := h i (Finset.mem_union_left t hs)
      simp only [ite_eq_left hs] at hi
      by_cases ht : i ∈ t
      · rw [ite_eq_left ht] at hi
        exact (max_le_iff.mp hi).1
      · simpa only [ite_eq_right ht] using hi
    · intro i ht
      have hi := h i (Finset.mem_union_right s ht)
      simp only [ite_eq_left ht] at hi
      by_cases hs : i ∈ s
      · rw [ite_eq_left hs] at hi
        exact (max_le_iff.mp hi).2
      · simpa only [ite_eq_right hs] using hi

private theorem cyl_pi (ι : Type*) : IsPiSystem (cyls ι) := by
  classical
  rintro _ ⟨s, a, rfl⟩ _ ⟨t, b, rfl⟩ _
  exact ⟨s ∪ t, cyl_inter s t a b⟩

private theorem cyl_meas {ι : Type*} [Countable ι] (s : Finset ι) (a : ι → ℝ) :
    MeasurableSet (cyl s a) := by
  simp only [cyl, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurableSet_le measurable_const (measurable_pi_apply i)

private theorem cyl_gen (ι : Type*) [Countable ι] :
    (inferInstance : MeasurableSpace (ι → ℝ)) = MeasurableSpace.generateFrom (cyls ι) := by
  classical
  apply le_antisymm
  · change (⨆ i : ι, MeasurableSpace.comap (fun v : ι → ℝ => v i)
      (inferInstance : MeasurableSpace ℝ)) ≤ _
    refine iSup_le fun i => measurable_iff_comap_le.mp ?_
    apply measurable_of_Ici
    intro y
    apply MeasurableSpace.measurableSet_generateFrom
    refine ⟨{i}, fun _ => y, ?_⟩
    ext v
    simp [cyl]
  · apply MeasurableSpace.generateFrom_le
    rintro _ ⟨s, a, rfl⟩
    exact cyl_meas s a

/-- Finite laws on a countable real product are determined by all finite upper orthants. -/
theorem cylinders_unique {ι : Type*} [Countable ι] {μ ν : Measure (ι → ℝ)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (s : Finset ι) (a : ι → ℝ),
      μ {v | ∀ i ∈ s, a i ≤ v i} = ν {v | ∀ i ∈ s, a i ≤ v i}) : μ = ν := by
  have hu : μ Set.univ = ν Set.univ := by simpa using h ∅ (fun _ => 0)
  refine Measure.ext_of_generateFrom_of_cover (cyl_gen ι) (Set.countable_singleton Set.univ)
    (cyl_pi ι) (by simp) (fun _ _ => measure_ne_top _ _) ?_ ?_
  · rintro _ rfl _ ⟨s, a, rfl⟩
    rw [Set.inter_univ]
    exact h s a
  · rintro _ rfl
    exact hu

/-- For possibly infinite laws it suffices to test cylinders constraining two fixed
coordinates, provided every such cylinder has finite mass. -/
theorem cylinders_unique_pair {ι : Type*} [Countable ι] [DecidableEq ι]
    {μ ν : Measure (ι → ℝ)} (i j : ι)
    (h : ∀ (s : Finset ι) (a : ι → ℝ), i ∈ s → j ∈ s →
      μ {v | ∀ l ∈ s, a l ≤ v l} = ν {v | ∀ l ∈ s, a l ≤ v l} ∧
      μ {v | ∀ l ∈ s, a l ≤ v l} ≠ ⊤) : μ = ν := by
  let E : ℕ → Set (ι → ℝ) := fun n => cyl {i, j} (fun _ => -(n : ℝ))
  have hU : ⋃ n, E n = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro v
    obtain ⟨n, hn⟩ := exists_nat_gt (max (-(v i)) (-(v j)))
    obtain ⟨hi, hj⟩ := max_lt_iff.mp hn
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    intro l hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact neg_le.mpr hi.le
    · exact neg_le.mpr hj.le
  have hE : Monotone E := by
    intro m n hmn v hv l hl
    exact (neg_le_neg (Nat.cast_le.mpr hmn)).trans (hv l hl)
  have hrest (n : ℕ) : μ.restrict (E n) = ν.restrict (E n) := by
    have he : μ (E n) = ν (E n) ∧ μ (E n) ≠ ⊤ :=
      h {i, j} (fun _ => -(n : ℝ)) (by simp) (by simp)
    let : IsFiniteMeasure (μ.restrict (E n)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr he.2⟩
    let : IsFiniteMeasure (ν.restrict (E n)) :=
      ⟨by rw [Measure.restrict_apply_univ, ← he.1]; exact lt_top_iff_ne_top.mpr he.2⟩
    apply cylinders_unique
    intro s a
    have hm := cyl_meas s a
    obtain ⟨c, hc⟩ := cyl_inter s {i, j} a (fun _ => -(n : ℝ))
    change μ.restrict (E n) (cyl s a) = ν.restrict (E n) (cyl s a)
    rw [Measure.restrict_apply hm, Measure.restrict_apply hm]
    unfold E
    rw [hc]
    exact (h (s ∪ {i, j}) c (by simp) (by simp)).1
  ext S hS
  have hmon : Monotone (fun n => S ∩ E n) :=
    fun _ _ hmn => Set.inter_subset_inter_right S (hE hmn)
  have hS' : S = ⋃ n, S ∩ E n := by rw [← Set.inter_iUnion, hU, Set.inter_univ]
  have heq : (⇑μ ∘ fun n => S ∩ E n) = (⇑ν ∘ fun n => S ∩ E n) := by
    funext n
    simp only [Function.comp_apply, ← Measure.restrict_apply hS, hrest]
  rw [hS']
  have hμ := tendsto_measure_iUnion_atTop (μ := μ) hmon
  rw [heq] at hμ
  exact tendsto_nhds_unique hμ (tendsto_measure_iUnion_atTop (μ := ν) hmon)

end KSZ

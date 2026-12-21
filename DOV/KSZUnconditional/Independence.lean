import KSZUnconditional.Wedges

/-!
# Independent spatial slices at real times

A disjoint family of closed intervals has positive pairwise gaps. Thus
all sufficiently accurate rational approximations are disjoint. We use
the continuity of the sampled field twice, first in the time variables
and then to reconstruct each spatial slice from a countable set.
-/

open Filter Topology MeasureTheory ProbabilityTheory Set
noncomputable section
namespace KSZ.Unconditional

abbrev Slice := C(ℝ × ℝ, ℝ)

def slice {s t : ℝ} (hst : s < t) (K : Kernel) : Slice :=
  K.comp ⟨fun z => ⟨((s,z.1),(t,z.2)),hst⟩, by fun_prop⟩

theorem slice_meas {s t : ℝ} (hst : s < t) : Measurable (slice hst) :=
  ContinuousMap.measurable_iff_eval.mpr fun _ => ContinuousMap.measurable_eval _

private def rationalRead (u : Slice) (z : ℚ × ℚ) : ℝ := u (z.1,z.2)

private theorem reading_embedding : MeasurableEmbedding rationalRead := by
  have hm : Measurable rationalRead :=
    Measurable.of_eval fun q => ContinuousMap.measurable_eval ((q.1 : ℝ),(q.2 : ℝ))
  apply hm.measurableEmbedding
  intro f g e
  have hd : DenseRange ((↑) : ℚ → ℝ) := Rat.denseRange_cast
  ext p
  exact (hd.prodMap hd).induction_on (p := fun z => f z = g z) p
    (isClosed_eq f.continuous g.continuous) (fun q => congrFun e q)

/-- This uses only the independently sampled arrays in the KSZ comparison. -/
theorem real_independence {μ : Law} (h : SlabIndependent μ)
    {k : ℕ} (s t : Fin k → ℝ) (hst : ∀ i, s i < t i)
    (hd : Pairwise fun i j => Disjoint (Icc (s i) (t i)) (Icc (s j) (t j))) :
    iIndepFun (β := fun _ => Slice) (fun i => slice (hst i)) (μ : Measure Kernel) := by
  choose q hs ht using fun i => timeApprox (hst i)
  have apart : ∀ᶠ n in atTop, ∀ i j, i ≠ j →
      (q i n).t ≤ (q j n).s ∨ (q j n).t ≤ (q i n).s := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact .of_forall fun _ hne => (hne hij).elim
    have gap : t i < s j ∨ t j < s i := by
      by_contra! he
      exact Set.disjoint_left.mp (hd hij)
        (show max (s i) (s j) ∈ Icc (s i) (t i) from
          ⟨le_max_left _ _, max_le (hst i).le he.1⟩)
        ⟨le_max_right _ _, max_le he.2 (hst j).le⟩
    rcases gap with hij' | hji'
    · filter_upwards [(ht i).eventually_lt (hs j) hij'] with n hn _
      exact Or.inl (Rat.cast_lt.mp hn).le
    · filter_upwards [(ht j).eventually_lt (hs i) hji'] with n hn _
      exact Or.inr (Rat.cast_lt.mp hn).le
  let d : Slabs.Locations k := fun i z => ⟨((s i,(z.1:ℝ)),(t i,(z.2:ℝ))),hst i⟩
  have he : Tendsto (fun n => Slabs.positions (fun i => q i n)) atTop (𝓝 d) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun z =>
      tendsto_subtype_rng.mpr ?_
    exact ((hs i).prodMk_nhds tendsto_const_nhds).prodMk_nhds
      ((ht i).prodMk_nhds tendsto_const_nhds)
  have hi : iIndepFun (Slabs.readAt d) (μ : Measure Kernel) :=
    Slabs.independent_limit he (tendsto_const_nhds (x := μ))
      (apart.mono fun n hn => h k (fun i => q i n) hn)
  obtain ⟨restore,hm,hr⟩ := reading_embedding.exists_measurable_extend
    (measurable_id (α := Slice)) (fun _ => ⟨0⟩)
  have eq : (fun i => restore ∘ Slabs.readAt d i) = (fun i => slice (hst i)) := by
    funext i K
    exact congrFun hr (slice (hst i) K)
  rw [← eq]
  exact hi.comp (fun _ => restore) (fun _ => hm)

end KSZ.Unconditional

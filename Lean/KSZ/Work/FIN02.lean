import KSZ.Limit

/-!
# Moving finite maxima (Theorem 1.1, last paragraph)

On the fixed open domain after s, cap a moving initial time at the
midpoint between s and the target time. On each compact target window
this cap eventually has no effect. The extension makes the joint map
continuous everywhere, even for inputs far from the limiting data.
-/
open Filter Topology Set
noncomputable section
namespace KSZ.Work.FIN02

abbrev Target (s : ℝ) := {p : ℝ × ℝ // s < p.1}
abbrev Data (I : Type) := ℝ × (I → ℝ) × (I → ℝ)

variable {I : Type} {s : ℝ}

def point (d : Data I) (i : I) (p : Target s) : Domain :=
  ⟨((min d.1 ((s+p.val.1)/2), d.2.1 i), p.val),
    show min d.1 ((s+p.val.1)/2) < p.val.1 from
      lt_of_le_of_lt (min_le_right _ _) (by linarith [p.property])⟩

theorem point_cont (i : I) :
    Continuous (fun z : Data I × Target s => point z.1 i z.2) := by
  unfold point
  fun_prop

variable [Fintype I] [Nonempty I]

def value (K : Kernel) (d : Data I) (p : Target s) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => d.2.2 i + K (point d i p)

theorem value_cont (s : ℝ) :
    Continuous (fun z : (Kernel × Data I) × Target s => value z.1.1 z.1.2 z.2) := by
  apply Continuous.finset_sup'_apply (f := fun i (z : (Kernel × Data I) × Target s) =>
    z.1.2.2.2 i + z.1.1 (point z.1.2 i z.2))
  intro i _
  exact ((continuous_apply i).comp continuous_fst.snd.snd.snd).add
    (continuous_fst.fst.eval ((point_cont i).comp (continuous_fst.snd.prodMk continuous_snd)))

def profile (s : ℝ) (z : Kernel × Data I) : C(Target s, ℝ) :=
  ⟨value z.1 z.2, (value_cont s).comp (continuous_const.prodMk continuous_id)⟩

theorem profile_cont (s : ℝ) : Continuous (profile (I := I) s) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (value_cont s)

variable {J : Type} {ι : J → Type} [∀ j, Fintype (ι j)] [∀ j, Nonempty (ι j)]

def joint (r : J → ℝ) (z : Kernel × (∀ j, Data (ι j))) :
    Kernel × (∀ j, C(Target (r j), ℝ)) :=
  (z.1,fun j => profile (r j) (z.1,z.2 j))

theorem joint_continuous (r : J → ℝ) : Continuous (joint (ι := ι) r) :=
  continuous_fst.prodMk (continuous_pi fun j =>
    (profile_cont (r j)).comp (continuous_fst.prodMk ((continuous_apply j).comp continuous_snd)))


/-- A start approaching s is eventually below every midpoint on a compact window. -/
theorem below {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 s))
    {D : Set (Target s)} (hD : IsCompact D) :
    ∀ᶠ n in atTop, ∀ p ∈ D, u n ≤ (s+p.val.1)/2 := by
  rcases D.eq_empty_or_nonempty with h|h
  · simp [h]
  obtain ⟨q,_,hq⟩ := hD.exists_isMinOn h
    (show Continuous (fun p : Target s => p.val.1) by fun_prop).continuousOn
  filter_upwards [hu.eventually (gt_mem_nhds
    (show s < (s+q.val.1)/2 by linarith [q.property]))] with n hn p hp
  have he : q.val.1 ≤ p.val.1 := hq hp
  change u n < _ at hn
  linarith

def actual (K : Kernel) (d : Data I) (p : Target s) (h : d.1 < p.val.1) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i =>
    d.2.2 i + K ⟨((d.1,d.2.1 i),p.val),h⟩

theorem exact_value (K : Kernel) (d : Data I) (p : Target s)
    (h : d.1 ≤ (s+p.val.1)/2) :
    value K d p = actual K d p (by linarith [p.property]) := by
  simp only [value,actual,point,min_eq_left h]

/-- One index works for the entire family. All maxima use the same kernel. -/
theorem compact_error [Finite J] {r : J → ℝ} {K : ℕ → Kernel} {L : Kernel}
    {d : ℕ → ∀ j, Data (ι j)} {b : ∀ j, Data (ι j)}
    (hK : Tendsto K atTop (𝓝 L)) (hd : Tendsto d atTop (𝓝 b))
    (hs : ∀ j, (b j).1 = r j)
    (D : ∀ j, Set (Target (r j))) (hD : ∀ j, IsCompact (D j))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ j, ∀ p ∈ D j,
      ∃ h : (d n j).1 < p.val.1, ∃ g : (b j).1 < p.val.1,
        |actual (K n) (d n j) p h - actual L (b j) p g| < ε := by
  apply eventually_all.mpr
  intro j
  have hdj := tendsto_pi_nhds.mp hd j
  have hu : Tendsto (fun n => (d n j).1) atTop (𝓝 (r j)) := by
    rw [← hs j]
    exact (continuous_fst.tendsto (b j)).comp hdj
  have hp := ((profile_cont (r j)).tendsto (L,b j)).comp (hK.prodMk_nhds hdj)
  have he := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hp _ (hD j)
  filter_upwards [below hu (hD j), Metric.tendstoUniformlyOn_iff.mp he ε hε] with n hn he p h
  have h₁ := hn p h
  have h₂ : (b j).1 ≤ (r j+p.val.1)/2 := by linarith [hs j,p.property]
  refine ⟨by linarith [p.property], by linarith [p.property], ?_⟩
  rw [← exact_value _ _ _ h₁, ← exact_value _ _ _ h₂, ← Real.dist_eq]
  rw [dist_comm]
  exact he p h

omit [∀ j, Nonempty (ι j)] in
/-- The union of the moving evaluation points and the limiting ones fits
in one compact subset of the open kernel domain for all profiles. -/
theorem compact_enlargement [Finite J] {r : J → ℝ}
    {d : ℕ → ∀ j, Data (ι j)} {b : ∀ j, Data (ι j)}
    (hd : Tendsto d atTop (𝓝 b))
    (D : ∀ j, Set (Target (r j))) (hD : ∀ j, IsCompact (D j)) :
    ∃ A : Set Domain, IsCompact A ∧ ∀ j, ∀ i : ι j, ∀ p ∈ D j,
      point (b j) i p ∈ A ∧ ∀ n, point (d n j) i p ∈ A := by
  let S j := insert (b j) (range fun n => d n j)
  let E (j : J) (i : ι j) := (fun z : Data (ι j) × Target (r j) => point z.1 i z.2) ''
    (S j ×ˢ D j)
  refine ⟨⋃ j, ⋃ i, E j i, isCompact_iUnion fun j => isCompact_iUnion fun i => ?_, ?_⟩
  · have hc : IsCompact (S j) := (tendsto_pi_nhds.mp hd j).isCompact_insert_range
    exact (hc.prod (hD j)).image (point_cont i)
  · intro j i p hp
    have inc (a : Data (ι j)) (ha : a ∈ S j) : point a i p ∈ ⋃ j, ⋃ i, E j i :=
      mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨i, ⟨(a,p),⟨ha,hp⟩,rfl⟩⟩⟩
    exact ⟨inc _ (mem_insert _ _),fun n => inc _ (mem_insert_of_mem _ ⟨n,rfl⟩)⟩

end KSZ.Work.FIN02

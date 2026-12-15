import KSZ.BrownianIncrements

/-!
# The first crossing bound for continuous paths

Use the first sampled value strictly above a threshold. On any path
whose terminal value exceeds the threshold, this first sampled value
is strictly below the terminal value on every sufficiently fine mesh.
Thus a one-half upper bound for the conditional probability of a further
strict increase suffices. This argument includes a first crossing at
the terminal point and needs no theorem about random stopping times.
-/

open Filter Topology MeasureTheory Set
noncomputable section
namespace KSZ.Crossing

def node (n i : ℕ) := (i:ℝ) / ((n:ℝ) + 1)

theorem node_mono (n : ℕ) : Monotone (node n) :=
  fun _ _ h => div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)

theorem node_zero (n : ℕ) : node n 0 = 0 := by simp [node]

theorem node_end (n : ℕ) : node n (n+1) = 1 := by
  unfold node
  rw [Nat.cast_add, Nat.cast_one, div_self (by positivity)]

theorem node_mem {n i : ℕ} (hi : i ≤ n+1) : node n i ∈ Icc (0:ℝ) 1 :=
  ⟨(node_zero n).symm.le.trans (node_mono n (Nat.zero_le _)),
    (node_mono n hi).trans_eq (node_end n)⟩

/-- For large enough n the first crossing on the grid is strictly below
the terminal value. The mesh depends on the entire fixed path. -/
theorem overshoot {f : ℝ → ℝ} (hf : Continuous f) {a : ℝ} (h0 : f 0 ≤ a) (h : a < f 1) :
    ∀ᶠ n : ℕ in atTop, ∃ i ≤ n+1, (a < f (node n i) ∧ ∀ j < i, f (node n j) ≤ a) ∧
      f (node n i) < f 1 := by
  classical
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (s := Icc (0:ℝ) 1) hf.continuousOn) (f 1 - a) (sub_pos.mpr h)
  have hn : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) := by
    simp only [one_div]
    exact hn.inv_tendsto_atTop
  filter_upwards [hl.eventually_lt_const hδ] with n hn'
  have hend : a < f (node n (n+1)) := by rwa [node_end]
  have hex : ∃ i, a < f (node n i) := ⟨_,hend⟩
  let i := Nat.find hex
  have hi : i ≤ n+1 := Nat.find_min' hex hend
  have ha : a < f (node n i) := Nat.find_spec hex
  have hj : ∀ j < i, f (node n j) ≤ a := fun _ hj => le_of_not_gt (Nat.find_min hex hj)
  have hpos : i ≠ 0 := by
    intro hz
    rw [hz, node_zero] at ha
    exact h0.not_gt ha
  refine ⟨i,hi,⟨ha,hj⟩,?_⟩
  have hd : dist (node n i) (node n (i-1)) < δ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (node_mono n (Nat.sub_le _ _)))]
    unfold node
    rw [← sub_div, Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one, sub_sub_cancel]
    exact hn'
  have hv := hu _ (node_mem hi) _ (node_mem (by omega)) hd
  rw [Real.dist_eq, abs_lt] at hv
  linarith [hv.2, hj (i-1) (by omega)]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

def survive (F : ℝ → Ω → ℝ) (a : ℝ) : Set Ω :=
  {w | ∀ t ∈ Icc (0:ℝ) 1, F t w ≤ a}

def first (F : ℝ → Ω → ℝ) (a : ℝ) (n i : ℕ) : Set Ω :=
  {w | a < F (node n i) w ∧ ∀ j < i, F (node n j) w ≤ a}

def nextUp (F : ℝ → Ω → ℝ) (n i : ℕ) : Set Ω :=
  {w | F (node n i) w < F 1 w}

private theorem first_meas {F : ℝ → Ω → ℝ} (hm : ∀ t, Measurable (F t))
    (a : ℝ) (n i : ℕ) : MeasurableSet (first F a n i) := by
  unfold first
  rw [ofPred_and]
  simp only [ofPred_forall]
  exact (measurableSet_lt measurable_const (hm _)).inter
    (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_le (hm _) measurable_const)

omit [MeasurableSpace Ω] in
private theorem first_disjoint (F : ℝ → Ω → ℝ) (a : ℝ) (n : ℕ) :
    Pairwise (Function.onFun Disjoint (first F a n)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro w hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact hi.1.not_ge (hj.2 i h)
  · exact hj.1.not_ge (hi.2 j h)

/-- The one-sided reflection inequality, in a form that allows atoms
in the residual increment and therefore time grids including the endpoint. -/
theorem reflection {F : ℝ → Ω → ℝ} {a : ℝ}
    (hc : ∀ w, Continuous fun t => F t w) (hm : ∀ t, Measurable (F t))
    (h0 : ∀ w, F 0 w ≤ a) (hs : MeasurableSet (survive F a))
    (hfair : ∀ n i, i ≤ n+1 →
      2 * P.real (first F a n i ∩ nextUp F n i) ≤ P.real (first F a n i)) :
    P.real (survive F a) + 2 * P.real {w | a < F 1 w} ≤ 1 := by
  let I (n : ℕ) := Finset.range (n+2)
  let A (n : ℕ) := ⋃ i ∈ I n, first F a n i ∩ nextUp F n i
  have hb (n : ℕ) : 2 * P.real (A n) ≤ P.real (survive F a)ᶜ := by
    have hd : Set.PairwiseDisjoint (↑(I n)) (first F a n) :=
      fun _ _ _ _ hij => first_disjoint F a n hij
    calc
      _ ≤ 2 * ∑ i ∈ I n, P.real (first F a n i ∩ nextUp F n i) :=
        mul_le_mul_of_nonneg_left (measureReal_biUnion_finset_le _ _) (by norm_num)
      _ ≤ ∑ i ∈ I n, P.real (first F a n i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i hi
        exact hfair n i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
      _ = P.real (⋃ i ∈ I n, first F a n i) :=
        (measureReal_biUnion_finset hd (fun i _ => first_meas hm a n i)).symm
      _ ≤ _ := by
        refine measureReal_mono ?_ (measure_ne_top P _)
        intro w hw hno
        obtain ⟨i, hi, hwi⟩ := mem_iUnion₂.mp hw
        exact hwi.1.not_ge (hno _ (node_mem (Nat.le_of_lt_succ (Finset.mem_range.mp hi))))
  let G (m : ℕ) := ⋂ n ≥ m, A n
  have hG : Monotone G := by
    intro i j hij w hw
    exact mem_iInter₂.mpr fun n hn => mem_iInter₂.mp hw n (hij.trans hn)
  have ht : Tendsto (fun m => P.real (G m)) atTop (𝓝 (P.real (⋃ m, G m))) :=
    (ENNReal.tendsto_toReal (measure_ne_top P _)).comp (tendsto_measure_iUnion_atTop hG)
  have hbound : 2 * P.real (⋃ m, G m) ≤ P.real (survive F a)ᶜ := by
    refine le_of_tendsto ((tendsto_const_nhds (x := (2:ℝ))).mul ht) ?_
    filter_upwards with m
    have hsub : G m ⊆ A m := fun _ hw => mem_iInter₂.mp hw m le_rfl
    exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top P _))
      (by norm_num : (0:ℝ) ≤ 2)).trans
      (hb m)
  have hsub : {w | a < F 1 w} ⊆ ⋃ m, G m := by
    intro w hw
    obtain ⟨m,h⟩ := eventually_atTop.mp (overshoot (hc w) (h0 w) hw)
    refine mem_iUnion.mpr ⟨m,mem_iInter₂.mpr ?_⟩
    intro n hn
    obtain ⟨i,hi,hi',hi''⟩ := h n hn
    exact mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le hi),hi',hi''⟩
  rw [probReal_compl_eq_one_sub hs] at hbound
  linarith [measureReal_mono hsub (measure_ne_top P _)]

end KSZ.Crossing


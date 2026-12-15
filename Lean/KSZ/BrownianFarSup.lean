import KSZ.ReflectedGrid
import KSZ.ReflectedIncrements
import KSZ.BadBound
import KSZ.BarrierBalance

/-!
# Maximal inequality on arbitrary Brownian intervals

At the first sampled crossing the remaining increment is independent
of the sampled past. With probability at least one half it is nonnegative,
including a first crossing at the final sample. Refinement and continuity
transfer the inequality from the finite grid to the whole interval.
-/
open Filter Topology MeasureTheory ProbabilityTheory Set
noncomputable section
namespace KSZ
namespace BrownianFar
open Crossing
variable {W : ProfileLaw} {p : ℝ → ℝ} {b r : ℝ}

private def value (p : ℝ → ℝ) (t : ℝ) (B : Profile) := B (p t) - B (p 0)
private def history (p : ℝ → ℝ) (n i : ℕ) (B : Profile) (j : Fin (i+1)) :=
  value p (node n j.val) B
private def crossing (b : ℝ) (i : ℕ) : Set (Fin (i+1) → ℝ) :=
  {v | b < v (Fin.last i) ∧ ∀ j : Fin i, v j.castSucc ≤ b}
private def drop (p : ℝ → ℝ) (n i : ℕ) (B : Profile) := B (p (node n i)) - B (p 1)

private lemma crossing_meas (b : ℝ) (i : ℕ) : MeasurableSet (crossing b i) := by
  simp only [crossing, ofPred_and, ofPred_forall]
  exact (measurableSet_lt measurable_const (measurable_pi_apply _)).inter
    (MeasurableSet.iInter fun j => measurableSet_le (measurable_pi_apply _) measurable_const)

private lemma first_eq (p : ℝ → ℝ) (b : ℝ) (n i : ℕ) :
    first (value p) b n i = history p n i ⁻¹' crossing b i := by
  ext B
  constructor
  · rintro ⟨h,h'⟩
    exact ⟨h, fun j => h' j.val j.isLt⟩
  · rintro ⟨h,h'⟩
    exact ⟨h, fun j hj => h' ⟨j,hj⟩⟩

private lemma independent (hw : TwoSided W) (hp : Monotone p ∨ Antitone p)
    {n i : ℕ} (hi : i ≤ n+1) :
    IndepFun (history p n i) (drop p n i) (W : Measure Profile) := by
  have h := node_mem hi
  have hji (j : Fin (i+1)) : node n j.val ≤ node n i :=
    node_mono n (Nat.le_of_lt_succ j.isLt)
  have hu : IndepFun (history p n i) (fun (B : Profile) (_ : Unit) =>
      B (p (node n i)) - B (p 1)) (W : Measure Profile) := by
    rcases hp with hm | hm
    · exact hw.independentBlocks (fun _ : Fin (i+1) => p 0) (fun j => p (node n j.val))
        (fun _ : Unit => p 1) (fun _ => p (node n i)) (p (node n i))
        (fun j => ⟨hm h.1, hm (hji j)⟩) (fun _ => ⟨hm h.2, le_rfl⟩)
    · exact (hw.independentBlocks (fun _ : Unit => p 1) (fun _ => p (node n i))
        (fun _ : Fin (i+1) => p 0) (fun j => p (node n j.val)) (p (node n i))
        (fun _ => ⟨hm h.2, le_rfl⟩) (fun j => ⟨hm h.1,hm (hji j)⟩)).symm
  exact hu.comp measurable_id (measurable_pi_apply ())

private def kept (p : ℝ → ℝ) (b : ℝ) (n i : ℕ) :=
  first (value p) b n i ∩ drop p n i ⁻¹' Iic 0

private lemma drop_meas (p : ℝ → ℝ) (n i : ℕ) : Measurable (drop p n i) :=
  (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)

private lemma kept_meas (p : ℝ → ℝ) (b : ℝ) (n i : ℕ) : MeasurableSet (kept p b n i) := by
  have hm : Measurable (history p n i) := Measurable.of_eval fun j =>
    (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  rw [kept, first_eq]
  exact (hm (crossing_meas _ _)).inter (drop_meas _ _ _ measurableSet_Iic)

private lemma half (hw : TwoSided W) (hp : Monotone p ∨ Antitone p) (b : ℝ)
    {n i : ℕ} (hi : i ≤ n+1) :
    (W : Measure Profile).real (first (value p) b n i) ≤
      2 * (W : Measure Profile).real (kept p b n i) := by
  have hh := positive_half (drop_meas p n i) (hw.increment_law _ _)
  have hY : 1 ≤ 2 * (W : Measure Profile).real (drop p n i ⁻¹' Iic 0) := by
    rw [← compl_Ioi, preimage_compl, probReal_compl_eq_one_sub
      (drop_meas p n i measurableSet_Ioi)]
    change 2 * (W : Measure Profile).real (drop p n i ⁻¹' Ioi 0) ≤ 1 at hh
    linarith
  rw [kept, first_eq, indep_real (independent hw hp hi) (crossing_meas _ _)
    measurableSet_Iic, mul_left_comm]
  exact le_mul_of_one_le_right measureReal_nonneg hY

private def sampled (p : ℝ → ℝ) (b : ℝ) (n : ℕ) :=
  ⋃ i ∈ Finset.range (n+2), first (value p) b n i

private theorem grid (hw : TwoSided W) (hp : Monotone p ∨ Antitone p) (b : ℝ) (n : ℕ) :
    (W : Measure Profile).real (sampled p b n) ≤
      2 * (W : Measure Profile).real {B | b < value p 1 B} := by
  let P := (W : Measure Profile)
  let I := Finset.range (n+2)
  have hd : Set.PairwiseDisjoint (↑I) (kept p b n) := by
    intro i _ j _ hij
    apply Set.disjoint_left.mpr
    intro w hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact hi.1.1.not_ge (hj.1.2 i h)
    · exact hj.1.1.not_ge (hi.1.2 j h)
  have hs : (⋃ i ∈ I, kept p b n i) ⊆ {B | b < value p 1 B} := by
    intro B h
    obtain ⟨i,_,hi,hk⟩ := mem_iUnion₂.mp h
    change B (p (node n i)) - B (p 1) ≤ 0 at hk
    exact hi.1.trans_le (sub_le_sub_right (sub_nonpos.mp hk) _)
  calc
    _ ≤ ∑ i ∈ I, P.real (first (value p) b n i) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ i ∈ I, 2 * P.real (kept p b n i) := Finset.sum_le_sum fun i hi =>
      half hw hp b (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    _ = 2 * P.real (⋃ i ∈ I, kept p b n i) := by
      rw [← Finset.mul_sum, measureReal_biUnion_finset hd (fun i _ => kept_meas _ _ _ _)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (measureReal_mono hs) (by norm_num)

private lemma sample_continuous {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hp : Continuous p) {B : Profile} (h : b < value p t B) :
    ∀ᶠ n in atTop, B ∈ sampled p b n := by
  classical
  let j := fun n : ℕ => ⌊t * ((n:ℝ)+1)⌋₊
  have hj (n : ℕ) : (j n : ℝ) ≤ t * ((n:ℝ)+1) :=
    Nat.floor_le (mul_nonneg ht.1 (by positivity))
  have hlim : Tendsto (fun n => node n (j n)) atTop (𝓝 t) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ => dist_nonneg) ?_ tendsto_one_div_add_atTop_nhds_zero_nat
    intro n
    have hlt : t * ((n:ℝ)+1) < (j n : ℝ)+1 := Nat.lt_floor_add_one _
    rw [Real.dist_eq, node, abs_le]
    constructor <;> field_simp <;> linarith [hj n]
  have hc : Continuous (fun s => value p s B) := (B.continuous.comp hp).sub continuous_const
  filter_upwards [((hc.tendsto t).comp hlim).eventually_const_lt h] with n hn
  have hb : j n ≤ n+1 := by
    apply (Nat.cast_le (α := ℝ)).mp
    push_cast
    exact (hj n).trans (mul_le_of_le_one_left (by positivity) ht.2)
  have he : ∃ i, b < value p (node n i) B := ⟨j n,hn⟩
  let i := Nat.find he
  have hi : i ≤ n+1 := (Nat.find_min' he hn).trans hb
  exact mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), Nat.find_spec he,
    fun _ hk => le_of_not_gt (Nat.find_min he hk)⟩

private theorem path (hw : TwoSided W) (hm : Monotone p ∨ Antitone p) (hc : Continuous p)
    (hr : 0 < r) (hd : |p 1-p 0| ≤ r) (hb : 0 ≤ b) :
    (W : Measure Profile).real {B | ∃ t ∈ Icc (0:ℝ) 1, b < B (p t) - B (p 0)} ≤
      2 * Real.exp (-(b^2)/(4*r)) := by
  let P := (W : Measure Profile)
  let G (m : ℕ) := ⋂ n ≥ m, sampled p b n
  have hG : Monotone G := by
    intro i j hij w hw
    exact mem_iInter₂.mpr fun n hn => mem_iInter₂.mp hw n (hij.trans hn)
  have ht : Tendsto (fun m => P.real (G m)) atTop (𝓝 (P.real (⋃ m, G m))) :=
    (ENNReal.tendsto_toReal (measure_ne_top P _)).comp (tendsto_measure_iUnion_atTop hG)
  have hsub : {B : Profile | ∃ t ∈ Icc (0:ℝ) 1, b < B (p t) - B (p 0)} ⊆ ⋃ m, G m := by
    rintro B ⟨t,ht',h⟩
    obtain ⟨m,hm'⟩ := eventually_atTop.mp (sample_continuous ht' hc h)
    exact mem_iUnion.mpr ⟨m, mem_iInter₂.mpr hm'⟩
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans (le_of_tendsto ht ?_)
  filter_upwards with n
  have hs : G n ⊆ sampled p b n := fun _ hw => mem_iInter₂.mp hw n le_rfl
  have he : {B : Profile | b < value p 1 B} ⊆ {B | B (p 0) - B (p 1) < -b} := by
    intro B h
    change b < B (p 1) - B (p 0) at h
    change B (p 0) - B (p 1) < -b
    linarith
  refine (measureReal_mono hs (measure_ne_top _ _)).trans ((grid hw hm b n).trans ?_)
  exact mul_le_mul_of_nonneg_left ((measureReal_mono he (measure_ne_top _ _)).trans
    (hw.increment_tail hb hr ((abs_sub_comm _ _).le.trans hd))) (by norm_num)

private theorem upper (hw : TwoSided W) (x : ℝ) (hr : 0 < r) (hb : 0 ≤ b) :
    (W : Measure Profile).real {B | ∃ y, |y-x| ≤ r ∧ b < B y - B x} ≤
      4 * Real.exp (-(b^2)/(4*r)) := by
  let p := fun t : ℝ => x + r*t
  let q := fun t : ℝ => x - r*t
  let E := fun p : ℝ → ℝ => {B : Profile | ∃ t ∈ Icc (0:ℝ) 1, b < B (p t) - B (p 0)}
  have hsub : {B : Profile | ∃ y, |y-x| ≤ r ∧ b < B y - B x} ⊆ E p ∪ E q := by
    rintro B ⟨y,hy,h⟩
    rw [abs_le] at hy
    rcases le_total x y with hxy | hxy
    · refine Or.inl ⟨(y-x)/r, ⟨div_nonneg (sub_nonneg.mpr hxy) hr.le,
        (div_le_one hr).mpr hy.2⟩, ?_⟩
      simpa [p, mul_div_cancel₀ _ hr.ne'] using h
    · refine Or.inr ⟨(x-y)/r, ⟨div_nonneg (sub_nonneg.mpr hxy) hr.le,
        (div_le_one hr).mpr (by linarith)⟩, ?_⟩
      simpa [q, mul_div_cancel₀ _ hr.ne'] using h
  have hp : Monotone p := fun _ _ h => add_le_add_right (mul_le_mul_of_nonneg_left h hr.le) _
  have hq : Antitone q := fun _ _ h => sub_le_sub_left (mul_le_mul_of_nonneg_left h hr.le) _
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans ?_)
  have h₁ := path hw (.inl hp) (by unfold p; fun_prop) hr (by simp [p, abs_of_pos hr]) hb
  have h₂ := path hw (.inr hq) (by unfold q; fun_prop) hr (by simp [q, abs_of_pos hr]) hb
  exact (add_le_add h₁ h₂).trans_eq (by ring)

end BrownianFar

/-- A Brownian maximum bound uniform in the center and radius. -/
theorem TwoSided.sup_tail {W : ProfileLaw} (hw : TwoSided W) (x : ℝ) {r b : ℝ}
    (hr : 0 < r) (hb : 0 ≤ b) :
    (W : Measure Profile).real {B | ∃ y, |y-x| ≤ r ∧ b < |B y - B x|} ≤
      8 * Real.exp (-(b^2)/(4*r)) := by
  let A := {B : Profile | ∃ y, |y-x| ≤ r ∧ b < B y - B x}
  let P := (W : Measure Profile)
  let neg : Profile → Profile := fun B => -B
  have hsub : {B : Profile | ∃ y, |y-x| ≤ r ∧ b < |B y - B x|} ⊆ A ∪ (neg ⁻¹' A) := by
    rintro B ⟨y,hy,h⟩
    rcases lt_abs.mp h with h | h
    · exact Or.inl ⟨y,hy,h⟩
    · refine Or.inr ⟨y,hy,?_⟩
      change b < -B y - -B x
      linarith
  have hneg : P.real (neg ⁻¹' A) ≤ P.real A := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    exact (Measure.le_map_apply hw.sign.measurable.aemeasurable A).trans_eq
      (congrArg (fun M : Measure Profile => M A) hw.sign.map_eq)
  have hu := BrownianFar.upper hw x hr hb
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans ?_)
  exact (add_le_add hu (hneg.trans hu)).trans_eq (by ring)

end KSZ


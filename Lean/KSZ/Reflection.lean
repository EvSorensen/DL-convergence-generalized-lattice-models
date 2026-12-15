import KSZ.ReflectedGrid
import KSZ.ReflectedIncrements

/-!
# The Brownian lower-contact probability

On each side of the contact center apply the first crossing bound and
the Gaussian endpoint density estimate. The two one-sided tests are
independent because the centered paths use disjoint intervals. Their
product has a quadratic bound, also for a difference of two paths.
-/

open Filter Topology TopologicalSpace MeasureTheory ProbabilityTheory Set
noncomputable section
namespace KSZ
namespace Crossing

variable {W : ProfileLaw}

private def walk (p : ℝ → ℝ) (t : ℝ) (w : Profile) := w (p t) - w (p 0)

private theorem walk_meas (p : ℝ → ℝ) (t : ℝ) : Measurable (walk p t) :=
  (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)

private theorem walk_cont {p : ℝ → ℝ} (hp : Continuous p) (w : Profile) :
    Continuous fun t => walk p t w := (w.continuous.comp hp).sub continuous_const

private def history (p : ℝ → ℝ) (n i : ℕ) (w : Profile) (j : Fin (i+1)) :=
  walk p (node n j.val) w

private def cross (a : ℝ) (i : ℕ) : Set (Fin (i+1) → ℝ) :=
  {v | a < v (Fin.last i) ∧ ∀ j : Fin i, v j.castSucc ≤ a}

private theorem cross_meas (a : ℝ) (i : ℕ) : MeasurableSet (cross a i) := by
  simp only [cross,ofPred_and,ofPred_forall]
  exact (measurableSet_lt measurable_const (measurable_pi_apply _)).inter
    (MeasurableSet.iInter fun j => measurableSet_le (measurable_pi_apply _) measurable_const)

private theorem first_prefix (p : ℝ → ℝ) (a : ℝ) (n i : ℕ) :
    first (walk p) a n i = history p n i ⁻¹' cross a i := by
  ext w
  constructor
  · rintro ⟨h,h'⟩
    exact ⟨h, fun j => h' j.val j.isLt⟩
  · rintro ⟨h,h'⟩
    exact ⟨h, fun j hj => h' ⟨j,hj⟩⟩

private theorem indep_remaining (hw : TwoSided W) (p : ℝ → ℝ)
    (hp : Monotone p ∨ Antitone p) {n i : ℕ} (hi : i ≤ n+1) :
    IndepFun (history p n i) (fun w : Profile => w (p 1) - w (p (node n i)))
      (W : Measure Profile) := by
  have h := node_mem hi
  have hji (j : Fin (i+1)) : node n j.val ≤ node n i :=
    node_mono n (Nat.le_of_lt_succ j.isLt)
  have hu : IndepFun (history p n i) (fun (w : Profile) (_ : Unit) =>
      w (p 1) - w (p (node n i))) (W : Measure Profile) := by
    rcases hp with hm | hm
    · exact hw.independentBlocks (fun _ : Fin (i+1) => p 0) (fun j => p (node n j.val))
        (fun _ : Unit => p (node n i)) (fun _ => p 1) (p (node n i))
        (fun j => ⟨hm h.1, hm (hji j)⟩) (fun _ => ⟨le_rfl,hm h.2⟩)
    · exact (hw.independentBlocks (fun _ : Unit => p (node n i)) (fun _ => p 1)
        (fun _ : Fin (i+1) => p 0) (fun j => p (node n j.val)) (p (node n i))
        (fun _ => ⟨le_rfl,hm h.2⟩) (fun j => ⟨hm h.1,hm (hji j)⟩)).symm
  exact hu.comp measurable_id (measurable_pi_apply ())

private theorem fair (hw : TwoSided W) (p : ℝ → ℝ)
    (hp : Monotone p ∨ Antitone p) (a : ℝ) (n i : ℕ) (hi : i ≤ n+1) :
    2 * (W : Measure Profile).real (first (walk p) a n i ∩ nextUp (walk p) n i) ≤
      (W : Measure Profile).real (first (walk p) a n i) := by
  let Y (w : Profile) := w (p 1) - w (p (node n i))
  have hm : Measurable Y := (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  have he : nextUp (walk p) n i = Y ⁻¹' Ioi 0 := by
    ext w
    change w (p (node n i)) - w (p 0) < w (p 1) - w (p 0) ↔
      0 < w (p 1) - w (p (node n i))
    rw [sub_lt_sub_iff_right, sub_pos]
  have hY : 2 * (W : Measure Profile).real (Y ⁻¹' Ioi 0) ≤ 1 :=
    positive_half hm (hw.increment_law _ _)
  have hI : IndepFun (history p n i) Y (W : Measure Profile) := indep_remaining hw p hp hi
  rw [first_prefix, he, indep_real hI (cross_meas _ _) measurableSet_Ioi, mul_left_comm]
  exact mul_le_of_le_one_right measureReal_nonneg hY

private abbrev UnitSegment := ↥(Icc (0:ℝ) 1)
private instance : Nonempty UnitSegment := ⟨⟨0, le_rfl, zero_le_one⟩⟩

private def gridSample (p : ℝ → ℝ) (w : Profile) (i : ℕ) :=
  walk p (denseSeq UnitSegment i) w

private def below (a : ℝ) : Set (ℕ → ℝ) := {v | ∀ i, v i ≤ a}

private theorem below_meas (a : ℝ) : MeasurableSet (below a) := by
  rw [below, ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_le (measurable_pi_apply i) measurable_const

private theorem survive_grid {p : ℝ → ℝ} (hp : Continuous p) (a : ℝ) :
    survive (walk p) a = gridSample p ⁻¹' below a := by
  ext w
  constructor
  · exact fun h i => h _ (denseSeq UnitSegment i).property
  · intro h t ht
    exact (denseRange_denseSeq UnitSegment).induction_on
      (p := fun z : UnitSegment => walk p z w ≤ a) ⟨t,ht⟩
      (isClosed_le ((walk_cont hp w).comp continuous_subtype_val) continuous_const) h

private theorem survive_meas {p : ℝ → ℝ} (hp : Continuous p) (a : ℝ) :
    MeasurableSet (survive (walk p) a) := by
  rw [survive_grid hp]
  exact (below_meas a).preimage (Measurable.of_eval fun _ => walk_meas _ _)

private theorem side_le (hw : TwoSided W) {p : ℝ → ℝ} (hp : Continuous p)
    (ho : Monotone p ∨ Antitone p) (hd : |p 1 - p 0| = 1) {a : ℝ} (ha : 0 ≤ a) :
    (W : Measure Profile).real (survive (walk p) a) ≤ 2 * peak * a := by
  have h₀ (w : Profile) : walk p 0 w ≤ a := by simpa [walk] using ha
  have hr := reflection (walk_cont hp) (walk_meas p) h₀ (survive_meas hp a) (fair hw p ho a)
  have hg : HasLaw (walk p 1) (gaussianReal 0 2) (W : Measure Profile) := by
    have h := hw.increment_law (p 0) (p 1)
    rw [hd, mul_one] at h
    simp only [Real.toNNReal_ofNat] at h
    exact h
  linarith only [hr, terminal (walk_meas _ _) hg ha]

private def left (x t : ℝ) := x - t
private def right (x t : ℝ) := x + t

private theorem left_cont (x : ℝ) : Continuous (left x) :=
  continuous_const.sub continuous_id
private theorem right_cont (x : ℝ) : Continuous (right x) :=
  continuous_const.add continuous_id

theorem two_sides (x a : ℝ) :
    {w : Profile | ∀ z ∈ Icc (x-1) (x+1), w z - w x ≤ a} =
      survive (walk (left x)) a ∩ survive (walk (right x)) a := by
  ext w
  constructor
  · intro h
    constructor
    · intro t ht
      simpa only [walk,left,sub_zero] using
        h (x-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
    · intro t ht
      simpa only [walk,right,add_zero] using
        h (x+t) ⟨by linarith [ht.1],by linarith [ht.2]⟩
  · rintro ⟨hl,hr⟩ z hz
    rcases le_total z x with h | h
    · have hh := hl (x-z) ⟨by linarith, by linarith [hz.1]⟩
      simpa [walk,left] using hh
    · have hh := hr (z-x) ⟨by linarith, by linarith [hz.2]⟩
      simpa [walk,right] using hh

theorem interval_meas (x a : ℝ) :
    MeasurableSet {w : Profile | ∀ z ∈ Icc (x-1) (x+1), w z - w x ≤ a} := by
  rw [two_sides]
  exact (survive_meas (left_cont _) _).inter (survive_meas (right_cont _) _)

theorem interval_le (hw : TwoSided W) (x : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    (W : Measure Profile).real {w | ∀ z ∈ Icc (x-1) (x+1), w z - w x ≤ a} ≤
      (2 * peak * a)^2 := by
  have hl := side_le hw (left_cont x) (Or.inr (fun _ _ h => sub_le_sub_left h x))
    (by simp [left]) ha
  have hr := side_le hw (right_cont x) (Or.inl (fun _ _ h => add_le_add le_rfl h))
    (by simp [right]) ha
  have hi : IndepFun (gridSample (left x)) (gridSample (right x)) (W : Measure Profile) := by
    apply hw.independentBlocks (fun _ : ℕ => left x 0)
      (fun i => left x (denseSeq UnitSegment i)) (fun _ : ℕ => right x 0)
      (fun j => right x (denseSeq UnitSegment j)) x
    · intro i
      exact ⟨by simp [left], sub_le_self _ (denseSeq UnitSegment i).property.1⟩
    · intro j
      exact ⟨by simp [right], le_add_of_nonneg_right (denseSeq UnitSegment j).property.1⟩
  rw [two_sides, survive_grid (left_cont _), survive_grid (right_cont _),
    indep_real hi (below_meas _) (below_meas _), ← survive_grid (left_cont _),
    ← survive_grid (right_cont _), sq]
  exact mul_le_mul hl hr measureReal_nonneg (measureReal_nonneg.trans hl)

end Crossing

def reflectionConstant : ℝ := (26 * Crossing.peak)^2

theorem reflectionConstant_pos : 0 < reflectionConstant :=
  pow_pos (mul_pos (by norm_num) Crossing.peak_pos) _

variable {W : ProfileLaw}

/-- The unit neighborhood of an arbitrary center has a quadratic
probability bound for lower contact. -/
theorem TwoSided.reflection (hw : TwoSided W) (x : ℝ) {η : ℝ} (hη : 0 ≤ η) :
    (W : Measure Profile).real
      {w | ∀ z ∈ Icc (x-1) (x+1), w z - w x ≤ 13*η} ≤ reflectionConstant * η^2 := by
  refine (Crossing.interval_le hw x (show 0 ≤ 13*η by positivity)).trans_eq ?_
  unfold reflectionConstant
  ring

/-- The event in the Brownian replacement step uses the increments
of the first path minus those of an independent second path. -/
theorem TwoSided.reflection_difference (hw : TwoSided W) (x : ℝ) {η : ℝ} (hη : 0 ≤ η) :
    ((W : Measure Profile).prod (W : Measure Profile)).real
      {p | ∀ z ∈ Icc (x-1) (x+1), p.1 z - p.1 x - (p.2 z - p.2 x) ≤ 13*η} ≤
      reflectionConstant * η^2 := by
  let A := {w : Profile | ∀ z ∈ Icc (x-1) (x+1), w z - w x ≤ 13*η}
  have hA : MeasurableSet A := Crossing.interval_meas x _
  have law : ((W : Measure Profile).prod (W : Measure Profile)).real
      (scaledDifference ⁻¹' A) = (W : Measure Profile).real A := by
    exact congrArg ENNReal.toReal (hw.difference.measure_preimage hA.nullMeasurableSet)
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    (law.le.trans (hw.reflection x hη))
  intro p hp z hz
  change (p.1 z - p.2 z) / Real.sqrt 2 - (p.1 x - p.2 x) / Real.sqrt 2 ≤ 13*η
  rw [← sub_div, div_le_iff₀ (by positivity : 0 < Real.sqrt 2)]
  have hs : 1 ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  linarith only [hp z hz, mul_le_mul_of_nonneg_left hs hη]

end KSZ


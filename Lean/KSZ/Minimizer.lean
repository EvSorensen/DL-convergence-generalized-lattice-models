import KSZ.Counting

/-!
# The leftmost minimizer on a closed bounded interval

The selector applies both to the upper barrier on one cell and to the
difference of the upper barrier and the Brownian path on the full window.
-/

open Set MeasureTheory
noncomputable section
namespace KSZ

variable {a b : ℝ}

private theorem exists_leftmost (hab : a ≤ b) (f : Profile) :
    ∃ x ∈ Icc a b, (∀ z ∈ Icc a b, f x ≤ f z) ∧
      ∀ z ∈ Icc a b, f z ≤ f x → x ≤ z := by
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) f.continuous.continuousOn
  have hc : IsCompact (Icc a b ∩ {z | f z ≤ f x}) :=
    isCompact_Icc.inter_right (isClosed_le f.continuous continuous_const)
  obtain ⟨y, hy, hfirst⟩ := hc.exists_isLeast ⟨x, hx, show f x ≤ f x from le_rfl⟩
  have hxy : f y ≤ f x := hy.2
  exact ⟨y, hy.1, fun z hz => hxy.trans (hmin hz), fun z hz h => hfirst ⟨hz, h.trans hxy⟩⟩

/-- The least minimizer of a continuous profile on a nonempty compact interval. -/
def leftmost (hab : a ≤ b) (f : Profile) : ℝ :=
  Classical.choose (exists_leftmost hab f)

theorem leftmost_spec (hab : a ≤ b) (f : Profile) :
    leftmost hab f ∈ Icc a b ∧ ∀ z ∈ Icc a b, f (leftmost hab f) ≤ f z :=
  ⟨(Classical.choose_spec (exists_leftmost hab f)).1,
    (Classical.choose_spec (exists_leftmost hab f)).2.1⟩

theorem leftmost_le (hab : a ≤ b) (f : Profile) {z : ℝ} (hz : z ∈ Icc a b)
    (h : f z ≤ f (leftmost hab f)) : leftmost hab f ≤ z :=
  (Classical.choose_spec (exists_leftmost hab f)).2.2 z hz h

/-- The least minimizer is lower semicontinuous. If it lies strictly to the
right of t, its value beats every value on the closed interval up to t.
The strict separation on that compact interval persists in an open set. -/
theorem leftmost_open (hab : a ≤ b) (t : ℝ) :
    IsOpen (leftmost hab ⁻¹' Ioi t) := by
  apply isOpen_iff_forall_mem_open.mpr
  intro f hf
  let x := leftmost hab f
  let F (g : Profile) : Profile :=
    ⟨fun z => g z - g x, g.continuous.sub continuous_const⟩
  have hc : Continuous F := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (continuous_fst.eval continuous_snd).sub ((continuous_eval_const x).comp continuous_fst)
  let S := Icc a b ∩ Iic t
  have hS : IsCompact S := isCompact_Icc.inter_right isClosed_Iic
  let U := {g : Profile | MapsTo (⇑(F g)) S (Ioi 0)}
  have ho : IsOpen U :=
    (ContinuousMap.isOpen_setOfPred_mapsTo hS isOpen_Ioi).preimage hc
  refine ⟨U, ?_, ho, ?_⟩
  · intro g hg
    change t < leftmost hab g
    apply lt_of_not_ge
    intro hy
    have hz : 0 < g (leftmost hab g) - g x := hg ⟨(leftmost_spec hab g).1, hy⟩
    exact (sub_pos.mp hz).not_ge ((leftmost_spec hab g).2 x (leftmost_spec hab f).1)
  · intro z hz
    change 0 < f z - f x
    apply sub_pos.mpr
    exact lt_of_not_ge fun h => (show t < x from hf).not_ge ((leftmost_le hab f hz.1 h).trans hz.2)

theorem leftmost_meas (hab : a ≤ b) : Measurable (leftmost hab) :=
  measurable_of_Ioi fun t => (leftmost_open hab t).measurableSet

/-- Version valued in any larger domain, for the cell selector in CellData. -/
def leftmostIn {D : Set ℝ} (hab : a ≤ b) (hD : Icc a b ⊆ D) (f : Profile) : D :=
  ⟨leftmost hab f, hD (leftmost_spec hab f).1⟩

theorem leftmostIn_meas {D : Set ℝ} (hab : a ≤ b) (hD : Icc a b ⊆ D) :
    Measurable (leftmostIn hab hD) := (leftmost_meas hab).subtype_mk

/-- A single common minimizer for all the contact cells. -/
def leftmostGap (hab : a ≤ b) (p : PairSample) := leftmost hab (p.1 - p.2)

theorem leftmostGap_spec (hab : a ≤ b) (p : PairSample) :
    leftmostGap hab p ∈ Icc a b ∧ ∀ z ∈ Icc a b,
      p.1 (leftmostGap hab p) - p.2 (leftmostGap hab p) ≤ p.1 z - p.2 z :=
  leftmost_spec hab (p.1 - p.2)

theorem leftmostGap_meas (hab : a ≤ b) : Measurable (leftmostGap hab) :=
  (leftmost_meas hab).comp (continuous_fst.sub continuous_snd).measurable

end KSZ

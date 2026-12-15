import KSZ.Work.CMP01
import KSZ.Work.REF02
import KSZ.BrownianFarSup

/-!
# Local changes and remote maximizers (§6.2)

The fixed-cut estimate from §4.3 is the only lattice bound needed here. We
carry it from feasible vertices through interpolation and weak convergence
to (T2). For the reference, REF-02 already supplies (T2) at all durations.

Given (T2), a single summation over the start boxes yields a quadratic
upper bound on the score and a lower bound at the diagonal. These hold
simultaneously for all targets in a unit interval and all drifts with a
fixed Lipschitz bound. Only the two marginal laws enter this argument.

* `control_tail` gives the common event for either orientation.
* `Bound.estimates` gives the two displayed estimates.
* `Bound.ae_realized` and `Bound.half_window` justify the variational
  supremum and its restriction before the section resampling in CMP-08.
* `comparison` gives common constants for a candidate and the reference.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal
noncomputable section
namespace KSZ.Work.CMP07

/-- The normalized kernel at duration h. The reverse orientation swaps only space. -/
def sectionValue {h : ℝ} (hh : 0 < h) (rev : Bool) (K : Kernel) (x y : ℝ) : ℝ :=
  if rev then h ^ (-1/3 : ℝ) * timeSlice hh K (h ^ (2/3 : ℝ) * y) (h ^ (2/3 : ℝ) * x)
  else h ^ (-1/3 : ℝ) * timeSlice hh K (h ^ (2/3 : ℝ) * x) (h ^ (2/3 : ℝ) * y)

/-- The hypothesis (T2) with uniform constants and the parabola restored. -/
def Boxes (μ : Law) (C c : ℝ) : Prop :=
  ∀ h : ℝ, ∀ hh : 0 < h, ∀ i j a : ℝ, 1 ≤ a →
    (μ : Measure Kernel) (REF02.box (REF02.normalized hh) i j 1 a) ≤
      ENNReal.ofReal (C * Real.exp (-c*a))

/-- The score compared with the input value at the target. -/
def score {h : ℝ} (hh : 0 < h) (rev : Bool) (g : ℝ → ℝ) (p : LocalSample) (x y : ℝ) : ℝ :=
  (p.1 x + g x + sectionValue hh rev p.2 x y) - (p.1 y + g y)

/-- Supremum of the recentered scores. See `Bound.ae_realized` for the
simultaneous identification with the variational output minus the input. -/
def change {h : ℝ} (hh : 0 < h) (rev : Bool) (g : ℝ → ℝ) (p : LocalSample) (y : ℝ) : ℝ :=
  ⨆ x : ℝ, score hh rev g p x y

/-- A diagonal lower bound and a quadratic upper bound for all competitors. -/
def Control {h : ℝ} (hh : 0 < h) (rev : Bool) (g : ℝ → ℝ) (p : LocalSample) (z L : ℝ) : Prop :=
  ∀ y ∈ Icc z (z+1), -L ≤ score hh rev g p y y ∧
    ∀ x : ℝ, score hh rev g p x y ≤ L - (x-y)^2/2

/-! ### The fixed-cut bound passes to subsequential limits -/

/-- The final estimate of §4.3, in normalized coordinates for interpolated laws.
The positive durations may be rounded. Both the rounding and the threshold
index for any prescribed error may depend on the fixed duration. -/
def FixedCutBoxes (ν : ℕ → Law) (C c : ℝ) : Prop :=
  ∀ h : SectionCopies.Duration, ∃ t : ℕ → SectionCopies.Duration, Tendsto t atTop (𝓝 h) ∧
    ∀ i j a : ℝ, 1 ≤ a → ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      (ν n : Measure Kernel)
        (REF02.box (REF02.normalized (t n).property) i j 1 (C*a + δ)) ≤
          ENNReal.ofReal (C * Real.exp (-c*a))

private theorem fixed_cut_open (i j a : ℝ) :
    IsOpen (REF02.box (fun p : SectionCopies.Duration × Kernel =>
      REF02.normalized p.1.property p.2) i j 1 a) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro p ⟨x, hx, y, hy, hv⟩
  have ht : Continuous (fun p : SectionCopies.Duration × Kernel => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hs := ht.rpow_const (p := (2/3 : ℝ)) fun p => Or.inl (ne_of_gt p.1.property)
  have he : Continuous (fun p : SectionCopies.Duration × Kernel =>
      (⟨((0, (p.1 : ℝ) ^ (2/3 : ℝ) * x), ((p.1 : ℝ), (p.1 : ℝ) ^ (2/3 : ℝ) * y)),
        p.1.property⟩ : Domain)) :=
    ((continuous_const.prodMk (hs.mul continuous_const)).prodMk
      (ht.prodMk (hs.mul continuous_const))).subtype_mk _
  have hn : Continuous (fun p : SectionCopies.Duration × Kernel =>
      REF02.normalized p.1.property p.2 x y) :=
    ((ht.rpow_const (fun p => Or.inl (ne_of_gt p.1.property))).mul
      (continuous_snd.eval he)).add continuous_const
  exact Filter.mem_of_superset ((isOpen_lt continuous_const hn.abs).mem_nhds hv)
    (fun _ h' => ⟨x, hx, y, hy, h'⟩)

private theorem fixed_cut_limit {ν : ℕ → Law} {μ : Law}
    {h : SectionCopies.Duration} {t : ℕ → SectionCopies.Duration}
    (hw : Tendsto ν atTop (𝓝 μ)) (ht : Tendsto t atTop (𝓝 h))
    {i j a : ℝ} {M : ℝ≥0∞}
    (hb : ∀ᶠ n in atTop, (ν n : Measure Kernel)
      (REF02.box (REF02.normalized (t n).property) i j 1 a) ≤ M) :
    (μ : Measure Kernel) (REF02.box (REF02.normalized h.property) i j 1 a) ≤ M := by
  let U := REF02.box (fun p : SectionCopies.Duration × Kernel =>
    REF02.normalized p.1.property p.2) i j 1 a
  have ho : IsOpen U := fixed_cut_open i j a
  have he (u : SectionCopies.Duration) (ρ : Law) :
      (ρ.map (Prod.mk u) : Measure (SectionCopies.Duration × Kernel)) U =
        (ρ : Measure Kernel) (REF02.box (REF02.normalized u.property) i j 1 a) := by
    have hm : Measurable (Prod.mk u : Kernel → SectionCopies.Duration × Kernel) :=
      measurable_const.prodMk measurable_id
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hm ho.measurableSet]
    rfl
  have ht' : Tendsto (fun n => (ν n).map (Prod.mk (t n))) atTop (𝓝 (μ.map (Prod.mk h))) :=
    SectionCopies.moving_map hw ht (f := id) continuous_id
  rw [← he]
  refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht' ho).trans ?_
  refine (liminf_le_limsup).trans (limsup_le_of_le (h := ?_))
  filter_upwards [hb] with n hn
  exact (he (t n) (ν n)).le.trans hn

/-- For every subsequential limit of the interpolated laws, the normalized
fixed-cut bound implies (T2) uniformly in all real durations and translates.
The deterministic rounding error is absorbed before passing to the limit. -/
theorem boxes_of_tendsto {ν : ℕ → Law} {μ : Law} {φ : ℕ → ℕ} {C c : ℝ}
    (hC : 0 < C) (hc : 0 < c) (hb : FixedCutBoxes ν C c)
    (hφ : StrictMono φ) (hw : Tendsto (ν ∘ φ) atTop (𝓝 μ)) :
    ∃ A b : ℝ, 0 < A ∧ 0 < b ∧ Boxes μ A b := by
  refine ⟨max C (Real.exp c), c/(2*C), hC.trans_le (le_max_left _ _), by positivity, ?_⟩
  intro h hh i j a ha
  have he : -(c/(2*C))*a = -c*(a/(2*C)) := by ring
  rw [he]
  by_cases hlarge : 1 ≤ a/(2*C)
  · obtain ⟨t, ht, htB⟩ := hb ⟨h, hh⟩
    have hne : 0 < a/2 := by linarith
    have hl := hφ.tendsto_atTop.eventually (htB i j (a/(2*C)) hlarge (a/2) hne)
    rw [show C*(a/(2*C)) + a/2 = a by field_simp; ring] at hl
    exact (fixed_cut_limit hw (ht.comp hφ.tendsto_atTop) hl).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
  · refine prob_le_one.trans (ENNReal.one_le_ofReal.mpr ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
    rw [← Real.exp_add, Real.one_le_exp_iff]
    nlinarith only [mul_nonneg hc.le (sub_nonneg.mpr (le_of_not_ge hlarge))]

/-! ### From feasible grid vertices to the interpolated fixed-cut estimate -/

section Lattice

open KSZ.Model KSZ.SectionCopies KSZ.StripResampling

/-- At the rounded cut, the exceptional event on one product of normalized
unit intervals. Only feasible pairs of lattice sites are tested. -/
def gridBox (r : Rule) (s : Scales) (h : Duration) (n : ℕ) (u v z : ℝ) : Set Noise :=
  let H := rk n h
  {ω | ∃ i j : ℤ, i ≤ j ∧ -i ≤ H - j ∧
    StripResampling.coord s H (vertex 0 i) ∈ Icc u (u+1) ∧
    StripResampling.coord s H (vertex H j) ∈ Icc v (v+1) ∧
    z < |(rounded h n : ℝ)^(-1/3 : ℝ) * grid r s n ω 0 i H j +
      (StripResampling.coord s H (vertex 0 i) - StripResampling.coord s H (vertex H j))^2|}

/-- Fixed-cut input from §4.3. All coordinates and errors are in slab units.
The onset of the estimate need not be uniform in the cuts or the translates. -/
def GridBoxes (r : Rule) (s : Scales) (e : Environment) (C c : ℝ) : Prop :=
  ∀ (h : Duration) (u v a : ℝ), 1 ≤ a → ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
    (e.law : Measure Noise) (gridBox r s h n u v (C*a + δ)) ≤
      ENNReal.ofReal (C * Real.exp (-c*a))

private theorem lin_scaled {f : ℤ → ℝ} {x d A M : ℝ}
    (h : ∀ i, Neighbor x i → |d * f i + A| ≤ M) :
    |d * lin f x + A| ≤ M := by
  let a := x - (⌊x⌋ : ℝ)
  have ha : 0 ≤ a := sub_nonneg.mpr (Int.floor_le x)
  have hb : 0 ≤ 1 - a := by
    change 0 ≤ 1 - (x - (⌊x⌋ : ℝ))
    linarith [Int.lt_floor_add_one x]
  have he : d * lin f x + A =
      (1-a)*(d*f ⌊x⌋ + A) + a*(d*f (⌊x⌋+1) + A) := by
    unfold lin
    dsimp [a]
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hb, abs_of_nonneg ha]
  linarith only [mul_le_mul_of_nonneg_left (h _ (Or.inl rfl)) hb,
    mul_le_mul_of_nonneg_left (h _ (Or.inr rfl)) ha]

private theorem grid_correction {R x y X Y η δ : ℝ} (hxy : |x-y| ≤ R)
    (hx : |X-x| ≤ η) (hy : |Y-y| ≤ η) (he : η ≤ 1/2) (hd : 2*η*(2*R+1) ≤ δ) :
    |(x-y)^2 - (X-Y)^2| ≤ δ := by
  obtain ⟨hl, hr⟩ := abs_le.mp hxy
  obtain ⟨hx₁, hx₂⟩ := abs_le.mp hx
  obtain ⟨hy₁, hy₂⟩ := abs_le.mp hy
  rw [sq_sub_sq, abs_mul, mul_comm]
  refine (mul_le_mul ?_ ?_ (abs_nonneg _) ?_).trans hd
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
  · linarith

private theorem grid_cover {x u X η : ℝ} (hx : x ∈ Icc u (u+1)) (h : |X-x| ≤ η)
    (he : η ≤ 1/2) : X ∈ Icc (u-1/2) (u-1/2+1) ∨ X ∈ Icc (u+1/2) (u+1/2+1) := by
  obtain ⟨hl, hr⟩ := abs_le.mp h
  rcases le_total X (u+1/2) with hX | hX
  · left; constructor <;> linarith [hx.1]
  · right; exact ⟨hX, by linarith [hx.2]⟩

private theorem field_box_subset (r : Rule) (s : Scales) (h : Duration) (u v M : ℝ)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n in atTop, field r s n ⁻¹'
        REF02.box (REF02.normalized (rounded h n).property) u v 1 (M + δ) ⊆
      (gridBox r s h n (u-1/2) (v-1/2) M ∪ gridBox r s h n (u-1/2) (v+1/2) M) ∪
      (gridBox r s h n (u+1/2) (v-1/2) M ∪ gridBox r s h n (u+1/2) (v+1/2) M) := by
  let R := |u-v|+1
  let η := fun n => 1 / slabSpace s (rk n h)
  have he : Tendsto η atTop (𝓝 0) := by
    refine (slabSpace_tendsto s h).inv_tendsto_atTop.congr' ?_
    exact Eventually.of_forall fun n => by simp only [η, Pi.inv_apply, one_div]
  have he' : Tendsto (fun n => 2 * η n * (2*R+1)) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (he.const_mul 2).mul_const (2*R+1)
  filter_upwards [rounded_eventually h, rounded_section r s h, neighbors_feasible s h (2*R),
    he.eventually_le_const (by norm_num : (0 : ℝ) < 1/2), he'.eventually_le_const hd]
    with n hn hsec hf hη hδ
  rintro ω ⟨x, hx, y, hy, hv⟩
  by_contra hbad
  have hxy : |x-y| ≤ R := by
    unfold R
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2, le_abs_self (u-v), neg_le_abs (u-v)]
  let w : Segment (2*R) := ⟨x-y, by
    obtain ⟨hl, hr⟩ := abs_le.mp hxy
    constructor <;> linarith⟩
  have hw : y+(w : ℝ) = x := by change y+(x-y) = x; ring
  have hsec' := hsec ω (2*R) y w
  rw [sectionPath_apply, endpoints, hw] at hsec'
  apply hv.not_ge
  unfold REF02.normalized timeSlice
  rw [hsec']
  refine lin_scaled fun i hi => lin_scaled fun j hj => ?_
  have hfe := hf y w i j (by rwa [hw]) hj
  have h₁ := neighbor_coord hn.1 hi
  have h₂ := neighbor_coord hn.1 hj
  have hcor := grid_correction hxy h₁ h₂ hη hδ
  let A := (rounded h n : ℝ)^(-1/3 : ℝ) * grid r s n ω 0 i (rk n h) j
  let X := StripResampling.coord s (rk n h) (vertex 0 i)
  let Y := StripResampling.coord s (rk n h) (vertex (rk n h) j)
  have hmain : |A + (X-Y)^2| ≤ M := by
    by_contra! hlt
    apply hbad
    rcases grid_cover hx h₁ hη with hl|hl <;> rcases grid_cover hy h₂ hη with hr|hr
    · exact Or.inl (Or.inl ⟨i, j, hfe.1, hfe.2, hl, hr, hlt⟩)
    · exact Or.inl (Or.inr ⟨i, j, hfe.1, hfe.2, hl, hr, hlt⟩)
    · exact Or.inr (Or.inl ⟨i, j, hfe.1, hfe.2, hl, hr, hlt⟩)
    · exact Or.inr (Or.inr ⟨i, j, hfe.1, hfe.2, hl, hr, hlt⟩)
  change |A + (x-y)^2| ≤ _
  rw [show A + (x-y)^2 = A + (X-Y)^2 + ((x-y)^2 - (X-Y)^2) by ring]
  exact (abs_add_le _ _).trans (add_le_add hmain hcor)

private theorem four_grid_events {P : Measure Noise} {A B D E : Set Noise} {C t : ℝ}
    (hC : 0 < C) (ht : 0 < t)
    (h₁ : P A ≤ ENNReal.ofReal (C * t)) (h₂ : P B ≤ ENNReal.ofReal (C * t))
    (h₃ : P D ≤ ENNReal.ofReal (C * t)) (h₄ : P E ≤ ENNReal.ofReal (C * t)) :
    P ((A ∪ B) ∪ (D ∪ E)) ≤ ENNReal.ofReal (4*C*t) := by
  refine (measure_union_le _ _).trans ((add_le_add
    ((measure_union_le _ _).trans (add_le_add h₁ h₂))
    ((measure_union_le _ _).trans (add_le_add h₃ h₄))).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)

private theorem field_box_measure (r : Rule) (s : Scales) (e : Environment)
    (h : Duration) (n : ℕ) (u v a : ℝ) :
    (laws r s e n : Measure Kernel) (REF02.box (REF02.normalized h.property) u v 1 a) =
      (e.law : Measure Noise) (field r s n ⁻¹' REF02.box (REF02.normalized h.property) u v 1 a) := by
  have hm : MeasurableSet (REF02.box (REF02.normalized h.property) u v 1 a) :=
    (fixed_cut_open u v a).measurableSet.preimage
      (show Measurable (Prod.mk h : Kernel → Duration × Kernel) from
        measurable_const.prodMk measurable_id)
  rw [laws, ProbabilityMeasure.toMeasure_map, Measure.map_apply (field_meas _ _ _) hm]

/-- Four products of shifted unit intervals cover all spatial interpolation
neighbors for large n. The time cut is rounded, so no other layers are used. -/
theorem GridBoxes.fixedCut {r : Rule} {s : Scales} {e : Environment} {C c : ℝ}
    (hb : GridBoxes r s e C c) (hC : 0 < C) :
    FixedCutBoxes (laws r s e) (4*C) c := by
  intro h
  refine ⟨rounded h, rounded_tendsto h, ?_⟩
  intro u v a ha δ hd
  have hd' := half_pos hd
  filter_upwards [field_box_subset r s h u v (C*a + δ/2) hd',
    hb h (u-1/2) (v-1/2) a ha _ hd', hb h (u-1/2) (v+1/2) a ha _ hd',
    hb h (u+1/2) (v-1/2) a ha _ hd', hb h (u+1/2) (v+1/2) a ha _ hd']
    with n hs h₁ h₂ h₃ h₄
  rw [field_box_measure]
  refine (measure_mono (Set.Subset.trans ?_ hs)).trans
    (four_grid_events hC (Real.exp_pos _) h₁ h₂ h₃ h₄)
  rintro ω ⟨x, hx, y, hy, hv⟩
  refine ⟨x, hx, y, hy, lt_of_le_of_lt ?_ hv⟩
  nlinarith only [mul_nonneg hC.le (show 0 ≤ a by linarith)]

/-- The normalized estimate (T2) for any subsequential limit of the actual
lattice laws, given only the fixed-cut grid estimate from §4.3. -/
theorem GridBoxes.limit {r : Rule} {s : Scales} {e : Environment} {C c : ℝ}
    {μ : Law} {φ : ℕ → ℕ} (hb : GridBoxes r s e C c) (hC : 0 < C) (hc : 0 < c)
    (hφ : StrictMono φ) (hw : Tendsto (laws r s e ∘ φ) atTop (𝓝 μ)) :
    ∃ A b : ℝ, 0 < A ∧ 0 < b ∧ Boxes μ A b :=
  boxes_of_tendsto (by positivity : 0 < 4*C) hc (hb.fixedCut hC) hφ hw

end Lattice

/-! ### Deterministic consequences of the parabolic bound -/

namespace Control

variable {h : ℝ} {hh : 0 < h} {rev : Bool} {g : ℝ → ℝ} {p : LocalSample}
  {z L : ℝ} (hc : Control hh rev g p z L)

include hc

private theorem score_upper {y : ℝ} (hy : y ∈ Icc z (z+1)) (x : ℝ) :
    score hh rev g p x y ≤ L :=
  ((hc y hy).2 x).trans (sub_le_self _ (by positivity))

/-- The supremum defining the change bounds each competitor. -/
theorem score_le {y : ℝ} (hy : y ∈ Icc z (z+1)) (x : ℝ) :
    score hh rev g p x y ≤ change hh rev g p y := by
  apply le_ciSup (f := fun u => score hh rev g p u y) _ x
  exact ⟨L, forall_mem_range.mpr (hc.score_upper hy)⟩

/-- Testing the diagonal gives the complementary lower bound. -/
theorem change_le : ∀ y ∈ Icc z (z+1), |change hh rev g p y| ≤ L := by
  intro y hy
  exact abs_le.mpr ⟨(hc y hy).1.trans (hc.score_le hy y), ciSup_le (hc.score_upper hy)⟩

/-- Every competitor at least as good as the diagonal, including every maximizer,
lies within the same deterministic distance of the target. -/
theorem near : ∀ y ∈ Icc z (z+1), ∀ x : ℝ,
    score hh rev g p y y ≤ score hh rev g p x y → |x-y|^2 ≤ 4*L := by
  intro y hy x hx
  rw [sq_abs]
  linarith [(hc y hy).1, (hc y hy).2 x]

/-- The normalized change is the true variational output minus its input.
The quadratic bound ensures that the real supremum is finite. -/
theorem change_eq {y : ℝ} (hy : y ∈ Icc z (z+1)) :
    change hh rev g p y =
      profileOut (sectionValue hh rev p.2) (fun x => p.1 x + g x) y - (p.1 y + g y) := by
  let F (x : ℝ) := p.1 x + g x + sectionValue hh rev p.2 x y
  have hb : BddAbove (range F) :=
    ⟨L + (p.1 y + g y), forall_mem_range.mpr
      (fun x => sub_le_iff_le_add.mp (hc.score_upper hy x))⟩
  apply le_antisymm
  · apply ciSup_le
    exact fun x => sub_le_sub (le_ciSup hb x) le_rfl
  · apply sub_le_iff_le_add.mpr
    exact ciSup_le fun x => sub_le_iff_le_add.mp (hc.score_le hy x)

/-- A sufficiently wide centered window gives exactly the full change. -/
theorem window {y a : ℝ} (hy : y ∈ Icc z (z+1)) (ha : 0 ≤ a) (hL : 4*L ≤ a^2) :
    change hh rev g p y =
      ⨆ w : Icc (-a) a, score hh rev g p (y + (w : ℝ)) y := by
  let w₀ : Icc (-a) a := ⟨0, neg_nonpos.mpr ha, ha⟩
  let : Nonempty (Icc (-a) a) := ⟨w₀⟩
  let F (w : Icc (-a) a) := score hh rev g p (y + (w : ℝ)) y
  have hb : BddAbove (range F) :=
    ⟨L, forall_mem_range.mpr (fun _ => hc.score_upper hy _)⟩
  refine le_antisymm (ciSup_le fun x => ?_) (ciSup_le fun _ => hc.score_le hy _)
  rcases le_total (score hh rev g p x y) (score hh rev g p y y) with hx | hx
  · exact hx.trans (by simpa only [F, w₀, add_zero] using le_ciSup hb w₀)
  · have hd : |x-y| ≤ a := by nlinarith [(hc.near y hy x hx).trans hL]
    let w : Icc (-a) a := ⟨x-y, abs_le.mp hd⟩
    simpa only [F, w, add_sub_cancel] using le_ciSup hb w

/-- For continuous input drift, the variational supremum is attained at every
target of the interval. This also covers ties. -/
theorem attained (hg : Continuous g) {y : ℝ} (hy : y ∈ Icc z (z+1)) :
    ∃ x : ℝ, score hh rev g p x y = change hh rev g p y := by
  have hs : Continuous (fun x => sectionValue hh rev p.2 x y) := by
    cases rev <;> simp only [sectionValue, Bool.false_eq_true, ite_false, ite_true, timeSlice] <;>
      exact continuous_const.mul (p.2.continuous.comp (by fun_prop))
  have hf : Continuous (fun x => score hh rev g p x y) :=
    ((p.1.continuous.add hg).add hs).sub continuous_const
  let a := Real.sqrt (4*L)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hL : 4*L ≤ a^2 :=
    (Real.sq_sqrt (mul_nonneg (by norm_num) ((abs_nonneg _).trans (hc.change_le y hy)))).symm.le
  have hn : (Icc (-a) a).Nonempty := ⟨0, neg_nonpos.mpr ha, ha⟩
  have hw : Continuous (fun w : ℝ => score hh rev g p (y + w) y) :=
    hf.comp (continuous_const.add continuous_id)
  obtain ⟨w, _, hm⟩ := isCompact_Icc.exists_isMaxOn hn hw.continuousOn
  refine ⟨y + w, le_antisymm (hc.score_le hy _) ?_⟩
  rw [hc.window hy ha hL]
  let : Nonempty (Icc (-a) a) := hn.to_subtype
  exact ciSup_le fun v => hm v.property

end Control

/-! ### Measurability of the comparison events -/

section Events

variable {h : ℝ} (hh : 0 < h) (rev : Bool) {g : ℝ → ℝ}

private theorem cont_score_eval {X : Type} [TopologicalSpace X] (hg : Continuous g)
    {p : X → LocalSample} {x y : X → ℝ} (hp : Continuous p)
    (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun w => score hh rev g (p w) (x w) (y w)) := by
  have hs : Continuous (fun w => sectionValue hh rev (p w).2 (x w) (y w)) := by
    cases rev <;> simp only [sectionValue, timeSlice, Bool.false_eq_true, ite_false, ite_true]
      <;> exact continuous_const.mul (hp.snd.eval (by fun_prop))
  exact (((hp.fst.eval hx).add (hg.comp hx)).add hs).sub ((hp.fst.eval hy).add (hg.comp hy))

/-- The good event is closed, with no countability restriction on starts or targets. -/
theorem isClosed_control (g : ℝ → ℝ) (z L : ℝ) :
    IsClosed {p : LocalSample | Control hh rev g p z L} := by
  have hs (x y : ℝ) : Continuous (fun p : LocalSample => score hh rev g p x y) := by
    unfold score sectionValue timeSlice
    split <;> fun_prop
  simp only [Control, ofPred_forall, ofPred_and]
  refine isClosed_iInter fun y => isClosed_iInter fun _ =>
    (isClosed_le continuous_const (hs y y)).inter (isClosed_iInter fun x => ?_)
  exact isClosed_le (hs x y) continuous_const

/-- Exhaust the remote pairs by compact sets, with a rational margin for the strict gap. -/
private theorem remote_projection (z a : ℝ) (R : LocalSample → ℝ → ℝ → Prop)
    (hc : IsClosed {w : LocalSample × ℝ × ℝ | R w.1 w.2.1 w.2.2}) :
    MeasurableSet {p | ∃ y ∈ Icc z (z+1), ∃ x : ℝ, a < |x-y| ∧ R p x y} := by
  let D (n : ℕ) (b : ℚ) : Set (ℝ × ℝ) :=
    (Icc (-(n : ℝ)) n ×ˢ Icc z (z+1)) ∩ {v | (b : ℝ) ≤ |v.1-v.2|}
  let E (n : ℕ) (b : ℚ) := {p | ∃ v ∈ D n b, R p v.1 v.2}
  have closed (n : ℕ) (b : ℚ) : IsClosed (E n b) := by
    have hd : IsCompact (D n b) := (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le continuous_const (continuous_fst.sub continuous_snd).abs)
    let _ : CompactSpace ↥(D n b) := isCompact_iff_compactSpace.mp hd
    let F : LocalSample × ↥(D n b) → LocalSample × ℝ × ℝ := fun w => (w.1, w.2.val)
    have hF : Continuous F := by unfold F; fun_prop
    have he : E n b = Prod.fst '' (F ⁻¹' {w | R w.1 w.2.1 w.2.2}) := by
      ext p
      constructor
      · rintro ⟨v, hv, hr⟩
        exact ⟨(p, ⟨v, hv⟩), hr, rfl⟩
      · rintro ⟨⟨p, v, hv⟩, hr, rfl⟩
        exact ⟨v, hv, hr⟩
    rw [he]
    exact isClosedMap_fst_of_compactSpace _ (hc.preimage hF)
  suffices he : {p | ∃ y ∈ Icc z (z+1), ∃ x : ℝ, a < |x-y| ∧ R p x y} =
      ⋃ n : ℕ, ⋃ b : ℚ, ⋃ (_ : a < (b : ℝ)), E n b by
    rw [he]
    exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun b =>
      MeasurableSet.iUnion fun _ => (closed n b).measurableSet
  ext p
  simp only [mem_iUnion, E, mem_ofPred_eq]
  constructor
  · rintro ⟨y, hy, x, hxy, hr⟩
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    obtain ⟨b, hb, hb'⟩ := exists_rat_btwn hxy
    exact ⟨n, b, hb, (x, y), ⟨⟨abs_le.mp hn.le, hy⟩, hb'.le⟩, hr⟩
  · rintro ⟨n, b, hb, ⟨x, y⟩, ⟨⟨_, hy⟩, hxy⟩, hr⟩
    exact ⟨y, hy, x, hb.trans_le hxy, hr⟩

/-- The event that a remote start matches or improves the diagonal is Borel. -/
theorem measurableSet_remote (hg : Continuous g) (z a : ℝ) :
    MeasurableSet {p : LocalSample | ∃ y ∈ Icc z (z+1), ∃ x : ℝ, a < |x-y| ∧
      score hh rev g p y y ≤ score hh rev g p x y} := by
  apply remote_projection z a (fun p x y => score hh rev g p y y ≤ score hh rev g p x y)
  exact isClosed_le (cont_score_eval hh rev hg continuous_fst
    continuous_snd.snd continuous_snd.snd) (cont_score_eval hh rev hg continuous_fst
    continuous_snd.fst continuous_snd.snd)

/-- Existence of a remote maximizer is Borel, even in the presence of ties. -/
theorem measurableSet_far (hg : Continuous g) (z a : ℝ) :
    MeasurableSet {p : LocalSample | ∃ y ∈ Icc z (z+1), ∃ x : ℝ, a < |x-y| ∧
      ∀ r : ℝ, score hh rev g p r y ≤ score hh rev g p x y} := by
  apply remote_projection z a (fun p x y => ∀ r, score hh rev g p r y ≤ score hh rev g p x y)
  simp only [ofPred_forall]
  exact isClosed_iInter fun r => isClosed_le (cont_score_eval hh rev hg continuous_fst
    continuous_const continuous_snd.snd) (cont_score_eval hh rev hg continuous_fst
    continuous_snd.fst continuous_snd.snd)

/-- Rational starts compute the real supremum, also on the unbounded branch. -/
theorem change_eq_iSup_rat (hg : Continuous g) (p : LocalSample) (y : ℝ) :
    change hh rev g p y = ⨆ q : ℚ, score hh rev g p q y := by
  let f := fun x => score hh rev g p x y
  have hf : Continuous f := cont_score_eval hh rev hg continuous_const continuous_id continuous_const
  have hsub : range (fun q : ℚ => f q) ⊆ range f := by
    rintro _ ⟨q, rfl⟩
    exact ⟨(q : ℝ), rfl⟩
  change (⨆ x, f x) = ⨆ q : ℚ, f q
  by_cases hb : BddAbove (range (fun q : ℚ => f q))
  · have hu (x : ℝ) : f x ≤ ⨆ q : ℚ, f q :=
      Rat.denseRange_cast.induction_on (p := fun x : ℝ => f x ≤ ⨆ q : ℚ, f q) x
        (isClosed_le hf continuous_const) (fun q => le_ciSup hb q)
    exact le_antisymm (ciSup_le hu) (ciSup_le (fun q => le_ciSup
      (show BddAbove (range f) from ⟨_, forall_mem_range.mpr hu⟩) (q : ℝ)))
  · rw [Real.iSup_of_not_bddAbove hb,
      Real.iSup_of_not_bddAbove (fun h => hb (h.mono hsub))]

/-- Joint measurability in the sample and target. -/
theorem measurable_change (hg : Continuous g) :
    Measurable (fun w : LocalSample × ℝ => change hh rev g w.1 w.2) := by
  simp only [change_eq_iSup_rat hh rev hg]
  exact Measurable.iSup fun q : ℚ =>
    (cont_score_eval hh rev hg continuous_fst (continuous_const (y := (q : ℝ)))
      continuous_snd).measurable

/-- Unit-interval change exceedance is Borel. A rational upper bound on the scores
distinguishes a genuine supremum from the default real value for unbounded scores. -/
theorem measurableSet_change (hg : Continuous g) (z : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    MeasurableSet {p : LocalSample | ∃ y ∈ Icc z (z+1), a < |change hh rev g p y|} := by
  let I := Icc z (z+1)
  let F (p : LocalSample) (y x : ℝ) := score hh rev g p x y
  let E (q m x : ℚ) : Set (LocalSample × ↥I) :=
    {w | (∀ r, F w.1 w.2 r ≤ q) ∧
      ((q : ℝ) < -a ∨ a < (m : ℝ) ∧ (m : ℝ) ≤ F w.1 w.2 x)}
  have hF (x : ℝ) : Continuous (fun w : LocalSample × ↥I => F w.1 w.2 x) :=
    cont_score_eval hh rev hg continuous_fst continuous_const
      (continuous_subtype_val.comp continuous_snd)
  have hc (q m x : ℚ) : IsClosed (E q m x) := by
    simp only [E, ofPred_and, ofPred_forall, ofPred_or]
    exact (isClosed_iInter fun r => isClosed_le (hF r) continuous_const).inter
      (isClosed_const.union (isClosed_const.inter (isClosed_le continuous_const (hF x))))
  suffices he : {p : LocalSample | ∃ y ∈ Icc z (z+1), a < |change hh rev g p y|} =
      ⋃ q : ℚ, ⋃ m : ℚ, ⋃ x : ℚ, Prod.fst '' E q m x by
    rw [he]
    exact MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun m => MeasurableSet.iUnion
      fun x => (isClosedMap_fst_of_compactSpace _ (hc q m x)).measurableSet
  ext p
  simp only [mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨y, hy, hx⟩
    have hb : BddAbove (range (F p y)) := by
      by_contra hn
      change a < |⨆ x, F p y x| at hx
      rw [Real.iSup_of_not_bddAbove hn, abs_zero] at hx
      exact ha.not_gt hx
    have hu (x : ℝ) : F p y x ≤ change hh rev g p y := le_ciSup hb x
    rcases lt_abs.mp hx with ht | ht
    · obtain ⟨q, hq, _⟩ := exists_rat_btwn (lt_add_one (change hh rev g p y))
      rw [change_eq_iSup_rat hh rev hg] at ht
      obtain ⟨x, hx⟩ := exists_lt_of_lt_ciSup ht
      obtain ⟨m, hm, hm'⟩ := exists_rat_btwn hx
      exact ⟨q, m, x, (p, ⟨y, hy⟩), ⟨fun r => (hu r).trans hq.le, Or.inr ⟨hm, hm'.le⟩⟩, rfl⟩
    · obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (show change hh rev g p y < -a by linarith)
      exact ⟨q, 0, 0, (p, ⟨y, hy⟩), ⟨fun r => (hu r).trans hq.le, Or.inl hq'⟩, rfl⟩
  · rintro ⟨q, m, x, ⟨p, y, hy⟩, ⟨hu, ht⟩, rfl⟩
    refine ⟨y, hy, lt_abs.mpr ?_⟩
    rcases ht with ht | ⟨hm, hm'⟩
    · have hq : change hh rev g p y ≤ (q : ℝ) := ciSup_le hu
      exact Or.inr (by linarith only [hq.trans_lt ht])
    · have hb : BddAbove (range (F p y)) := ⟨(q : ℝ), forall_mem_range.mpr hu⟩
      exact Or.inl ((hm.trans_le hm').trans_le (le_ciSup hb (x : ℝ)))

end Events

/-! ### One summable family of exceptional events -/

private def boxFailure {h : ℝ} (hh : 0 < h) (rev : Bool) (i z a : ℝ) : Set Kernel :=
  {K | ∃ x ∈ Icc i (i+1), ∃ y ∈ Icc z (z+1),
    a < |sectionValue hh rev K x y + (x-y)^2|}

private theorem box_bound {μ : Law} {C c h : ℝ} (hb : Boxes μ C c)
    (hh : 0 < h) (rev : Bool) (i z a : ℝ) (ha : 1 ≤ a) :
    (μ : Measure Kernel) (boxFailure hh rev i z a) ≤ ENNReal.ofReal (C * Real.exp (-c*a)) := by
  cases rev with
  | false => exact hb h hh i z a ha
  | true =>
    refine (measure_mono ?_).trans (hb h hh z i a ha)
    rintro K ⟨x, hx, y, hy, hx'⟩
    refine ⟨y, hy, x, hx, ?_⟩
    rw [sub_sq_comm x y] at hx'
    exact hx'

private def brownFailure (z t : ℝ) (j : ℕ) : Set Profile :=
  {B | ∃ x, |x-z| ≤ (j : ℝ)+1 ∧ t+j < |B x - B z|}

/-- The two start boxes at distance j from z and the Brownian oscillation on
the interval containing both of them and the entire target interval. -/
private def shell {h : ℝ} (hh : 0 < h) (rev : Bool) (z t : ℝ) (j : ℕ) : Set LocalSample :=
  Prod.fst ⁻¹' brownFailure z t j ∪
    (Prod.snd ⁻¹' boxFailure hh rev (z+j) z (t+j) ∪
     Prod.snd ⁻¹' boxFailure hh rev (z-j-1) z (t+j))

private theorem shell_bound {μ : Law} {W : ProfileLaw} {P : Measure LocalSample}
    (hw : TwoSided W) (hf : MeasurePreserving Prod.fst P (W : Measure Profile))
    (hs : MeasurePreserving Prod.snd P (μ : Measure Kernel))
    {C c r : ℝ} (hC : 0 < C) (hr₁ : r ≤ 1/4) (hr₂ : r ≤ c) (hb : Boxes μ C c)
    {h : ℝ} (hh : 0 < h) (rev : Bool) (z t : ℝ) (ht : 1 ≤ t) (j : ℕ) :
    P (shell hh rev z t j) ≤ ENNReal.ofReal ((8+2*C) * Real.exp (-r*(t+j))) := by
  have ha : 1 ≤ t+j := ht.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have htj : 0 ≤ t+j := zero_le_one.trans ha
  have hrad : (0 : ℝ) < j+1 := by positivity
  have he : -((t+j)^2)/(4*((j : ℝ)+1)) ≤ -r*(t+j) := by
    calc
      _ ≤ -(1/4)*(t+j) := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith only [mul_nonneg htj (show 0 ≤ t+j-((j : ℝ)+1) by linarith)]
      _ ≤ _ := by nlinarith only [mul_nonneg htj (sub_nonneg.mpr hr₁)]
  have he' : -c*(t+j) ≤ -r*(t+j) :=
    mul_le_mul_of_nonneg_right (neg_le_neg hr₂) htj
  let E := Real.exp (-r*(t+j))
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hB : (W : Measure Profile) (brownFailure z t j) ≤ ENNReal.ofReal (8*E) := by
    apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).mpr
    exact (hw.sup_tail z hrad htj).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by norm_num))
  have hK (i : ℝ) : (μ : Measure Kernel) (boxFailure hh rev i z (t+j)) ≤
      ENNReal.ofReal (C*E) :=
    (box_bound hb hh rev i z _ ha).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr he') hC.le))
  refine (measure_union_le _ _).trans (add_le_add
    ((hf.measure_preimage_le _).trans hB) ((measure_union_le _ _).trans (add_le_add
      ((hs.measure_preimage_le _).trans (hK _)) ((hs.measure_preimage_le _).trans (hK _))))) |>.trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by dsimp [E]; linarith)

private theorem all_shells {μ : Law} {W : ProfileLaw} {P : Measure LocalSample}
    (hw : TwoSided W) (hf : MeasurePreserving Prod.fst P (W : Measure Profile))
    (hs : MeasurePreserving Prod.snd P (μ : Measure Kernel))
    {C c r : ℝ} (hC : 0 < C) (hr : 0 < r) (hr₁ : r ≤ 1/4) (hr₂ : r ≤ c)
    (hb : Boxes μ C c) {h : ℝ} (hh : 0 < h) (rev : Bool) (z t : ℝ) (ht : 1 ≤ t) :
    P (⋃ j : ℕ, shell hh rev z t j) ≤
      ENNReal.ofReal ((8+2*C) * (1 - Real.exp (-r))⁻¹ * Real.exp (-r*t)) := by
  have hq : Real.exp (-r) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr)
  let A := (8+2*C) * Real.exp (-r*t)
  have hA : 0 < A := by dsimp [A]; positivity
  have hterm (j : ℕ) : P (shell hh rev z t j) ≤ ENNReal.ofReal (A * Real.exp (-r)^j) := by
    refine (shell_bound hw hf hs hC hr₁ hr₂ hb hh rev z t ht j).trans_eq ?_
    dsimp [A]
    rw [mul_add, Real.exp_add, mul_comm (-r) (j : ℝ), Real.exp_nat_mul, mul_assoc]
  refine (measure_iUnion_le _).trans ((tsum_le_tsum hterm).trans_eq ?_)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
    ((summable_geometric_of_lt_one (Real.exp_pos _).le hq).mul_left A),
    tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hq]
  dsimp [A]
  ring_nf

/-! ### A common upper bound for the score, with half the parabola to spare -/

private theorem absorb {K t j d : ℝ} (ht : 1 ≤ t) (hj : j ≤ d+1) :
    3*(t+j) + K*d ≤ (6 + (K+3)^2)*t + d^2/2 := by
  nlinarith only [ht, hj, sq_nonneg (d - (K+3)), sq_nonneg (K+3),
    mul_nonneg (sq_nonneg (K+3)) (sub_nonneg.mpr ht)]

private theorem outside {h z t : ℝ} {hh : 0 < h} {rev : Bool} {p : LocalSample}
    (ht : 1 ≤ t) (hp : p ∉ ⋃ j : ℕ, shell hh rev z t j)
    {K : ℝ≥0} {g : ℝ → ℝ} (hg : LipschitzWith K g) :
    Control hh rev g p z ((6+((K : ℝ)+3)^2)*t) := by
  intro y hy
  have hyz : |y-z| ≤ 1 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have bound (x : ℝ) :
      |score hh rev g p x y + (x-y)^2| ≤ (6+((K : ℝ)+3)^2)*t + (x-y)^2/2 := by
    let j := ⌊|x-z|⌋₊
    have hlo : (j : ℝ) ≤ |x-z| := Nat.floor_le (abs_nonneg _)
    have hhi : |x-z| < (j : ℝ)+1 := Nat.lt_floor_add_one _
    have hj : (j : ℝ) ≤ |x-y|+1 :=
      hlo.trans ((abs_sub_le x y z).trans (add_le_add le_rfl hyz))
    have hj' : p ∉ shell hh rev z t j := fun hj' => hp (mem_iUnion.mpr ⟨j, hj'⟩)
    have hb (v : ℝ) (hv : |v-z| ≤ (j : ℝ)+1) : |p.1 v - p.1 z| ≤ t+j := by
      by_contra! h
      exact hj' (Or.inl ⟨v, hv, h⟩)
    have hx := hb x hhi.le
    have hy' := hb y (hyz.trans (le_add_of_nonneg_left (Nat.cast_nonneg _)))
    have hk : |sectionValue hh rev p.2 x y + (x-y)^2| ≤ t+j := by
      by_contra! h
      apply hj'
      right
      rcases le_total z x with hxz | hxz
      · rw [abs_of_nonneg (sub_nonneg.mpr hxz)] at hlo hhi
        exact Or.inl ⟨x, ⟨by linarith, by linarith⟩, y, hy, h⟩
      · rw [abs_of_nonpos (sub_nonpos.mpr hxz)] at hlo hhi
        exact Or.inr ⟨x, ⟨by linarith, by linarith⟩, y, hy, h⟩
    have hxy : |g x - g y| ≤ (K : ℝ)*|x-y| := by
      simpa only [Real.dist_eq] using hg.dist_le_mul x y
    have hcost := absorb (K := (K : ℝ)) ht hj
    rw [sq_abs] at hcost
    refine le_trans ?_ hcost
    rw [score, abs_le]
    constructor <;> linarith only [(abs_le.mp hx).1, (abs_le.mp hx).2,
      (abs_le.mp hy').1, (abs_le.mp hy').2, (abs_le.mp hk).1, (abs_le.mp hk).2,
      (abs_le.mp hxy).1, (abs_le.mp hxy).2]
  constructor
  · simpa using (abs_le.mp (bound y)).1
  · intro x
    linarith only [(abs_le.mp (bound x)).2]

/-! ### Uniform tail for simultaneous control -/

/-- One exceptional event for all drifts with Lipschitz constant at most K.
At level u we retain a quarter of u so the localization radius is exactly √u. -/
def Bad {h : ℝ} (hh : 0 < h) (rev : Bool) (K : ℝ≥0) (z u : ℝ) : Set LocalSample :=
  {p | ¬ ∀ g : ℝ → ℝ, LipschitzWith K g → Control hh rev g p z (u/4)}

/-- Constants precede the duration, orientation, location and threshold. -/
def Bound (P : Measure LocalSample) (K : ℝ≥0) (A b : ℝ) : Prop :=
  ∀ h : ℝ, ∀ hh : 0 < h, ∀ rev : Bool, ∀ z u : ℝ, 0 ≤ u →
    P (Bad hh rev K z u) ≤ ENNReal.ofReal (A * Real.exp (-b*u))

/-- A coupling with the prescribed marginals suffices. No independence
is used, even between the Brownian input and the kernel. -/
theorem control_tail {μ : Law} {W : ProfileLaw} {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hb : Boxes μ C c) (hw : TwoSided W) (K : ℝ≥0) :
    ∃ A b : ℝ, 0 < A ∧ 0 < b ∧ ∀ P : Measure LocalSample, IsProbabilityMeasure P →
      MeasurePreserving Prod.fst P (W : Measure Profile) →
      MeasurePreserving Prod.snd P (μ : Measure Kernel) → Bound P K A b := by
  let D := 6 + ((K : ℝ)+3)^2
  have hD : 0 < D := by dsimp [D]; positivity
  let r := min (1/4) c
  have hr : 0 < r := lt_min (by norm_num) hc
  let M := (8+2*C) * (1 - Real.exp (-r))⁻¹
  refine ⟨max M (Real.exp r), r/(4*D), (Real.exp_pos _).trans_le (le_max_right _ _),
    by positivity, ?_⟩
  intro P hp hf hs h hh rev z u _
  let t := u/(4*D)
  have he : -(r/(4*D))*u = -r*t := by dsimp [t]; ring
  rw [he]
  by_cases ht : 1 ≤ t
  · have hsub : Bad hh rev K z u ⊆ ⋃ j : ℕ, shell hh rev z t j := by
      intro p hp'
      by_contra hn
      apply hp'
      intro g hg
      have hgood : Control hh rev g p z (D*t) := outside ht hn hg
      rwa [show D*t = u/4 by dsimp [t]; field_simp] at hgood
    exact (measure_mono hsub).trans ((all_shells hw hf hs hC hr (min_le_left _ _)
      (min_le_right _ _) hb hh rev z t ht).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)))
  · refine prob_le_one.trans (ENNReal.one_le_ofReal.mpr ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
    rw [← Real.exp_add, Real.one_le_exp_iff]
    nlinarith only [mul_nonneg hr.le (sub_nonneg.mpr (le_of_not_ge ht))]

/-- The product law used by the comparison experiments. -/
theorem independent {μ : Law} {W : ProfileLaw} {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hb : Boxes μ C c) (hw : TwoSided W) (K : ℝ≥0) :
    ∃ A b : ℝ, 0 < A ∧ 0 < b ∧ Bound (Window.inputLaw W μ) K A b := by
  obtain ⟨A, b, hA, hb', H⟩ := control_tail hC hc hb hw K
  exact ⟨A, b, hA, hb', H _ inferInstance measurePreserving_fst measurePreserving_snd⟩

/-- DOV's normalized box law gives the result directly at every positive real time. -/
theorem reference {S : IN02.SheetLaw} (dov : IN02.Source S)
    {W : ProfileLaw} (hw : TwoSided W) (K : ℝ≥0) :
    ∃ A b : ℝ, 0 < A ∧ 0 < b ∧ Bound (Window.inputLaw W (REF01.DL dov)) K A b := by
  obtain ⟨C, c, hC, hc, hb⟩ := REF02.normalized_boxes dov
  exact independent hC hc hb hw K

/-- A candidate only needs the fixed-cut bound along the approximating sequence. -/
theorem candidate {ν : ℕ → Law} {μ : Law} {φ : ℕ → ℕ} {C c : ℝ}
    (hC : 0 < C) (hc : 0 < c) (hb : FixedCutBoxes ν C c)
    (hφ : StrictMono φ) (hl : Tendsto (ν ∘ φ) atTop (𝓝 μ))
    {W : ProfileLaw} (hw : TwoSided W) (K : ℝ≥0) :
    ∃ A b : ℝ, 0 < A ∧ 0 < b ∧ Bound (Window.inputLaw W μ) K A b := by
  obtain ⟨A, b, hA, hb', ht⟩ := boxes_of_tendsto hC hc hb hφ hl
  exact independent hA hb' ht hw K

/-! ### Change, remote maximizers and agreement with a finite window -/

theorem isOpen_bad {h : ℝ} (hh : 0 < h) (rev : Bool) (K : ℝ≥0) (z u : ℝ) :
    IsOpen (Bad hh rev K z u) := by
  have hc : IsClosed {p : LocalSample |
      ∀ g : ℝ → ℝ, LipschitzWith K g → Control hh rev g p z (u/4)} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun g => isClosed_iInter fun _ => isClosed_control hh rev g z _
  exact hc.isOpen_compl

namespace Bound

variable {P : Measure LocalSample} {K : ℝ≥0} {A b : ℝ} (H : Bound P K A b)
  {h : ℝ} (hh : 0 < h) (rev : Bool) {g : ℝ → ℝ}

include H

/-- Equation (change) on the whole closed unit interval. -/
theorem change_tail (hg : LipschitzWith K g) (z : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    P {p | ∃ y ∈ Icc z (z+1), a < |change hh rev g p y|} ≤
      ENNReal.ofReal (A * Real.exp (-b*a)) := by
  refine (measure_mono ?_).trans (H h hh rev z a ha)
  rintro p ⟨y, hy, hx⟩ hgood
  linarith only [((hgood g hg).change_le y hy), hx, ha]

/-- Every remote start tying or improving on the diagonal is counted, even
if it fails to maximize. -/
theorem remote (hg : LipschitzWith K g) (z : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    P {p | ∃ y ∈ Icc z (z+1), ∃ x : ℝ, a < |x-y| ∧
        score hh rev g p y y ≤ score hh rev g p x y} ≤
      ENNReal.ofReal (A * Real.exp (-b*a^2)) := by
  refine (measure_mono ?_).trans (H h hh rev z (a^2) (sq_nonneg _))
  rintro p ⟨y, hy, x, hx, hd⟩ hgood
  linarith only [(hgood g hg).near y hy x hd, (sq_lt_sq₀ ha (abs_nonneg _)).mpr hx]

/-- Equation (far), allowing all maximizers in the presence of ties. -/
theorem far (hg : LipschitzWith K g) (z : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    P {p | ∃ y ∈ Icc z (z+1), ∃ x : ℝ, a < |x-y| ∧
        ∀ r : ℝ, score hh rev g p r y ≤ score hh rev g p x y} ≤
      ENNReal.ofReal (A * Real.exp (-b*a^2)) := by
  refine (measure_mono ?_).trans (H.remote hh rev hg z ha)
  rintro p ⟨y, hy, x, hx, hm⟩
  exact ⟨y, hy, x, hx, hm y⟩

/-- The two inequalities from §6.2 in the original variational notation,
with the same constants and with the full set of possible maximizers. -/
theorem estimates (hg : LipschitzWith K g) (z : ℝ) {a : ℝ} (ha : 1 ≤ a) :
    P {p | ∃ y ∈ Icc z (z+1),
        a < |profileOut (sectionValue hh rev p.2) (fun x => p.1 x + g x) y - (p.1 y + g y)|} ≤
      ENNReal.ofReal (A * Real.exp (-b*a)) ∧
    P {p | ∃ y ∈ Icc z (z+1), ∃ x : ℝ, a < |x-y| ∧
        ∀ v : ℝ, p.1 v + g v + sectionValue hh rev p.2 v y ≤
          p.1 x + g x + sectionValue hh rev p.2 x y} ≤
      ENNReal.ofReal (A * Real.exp (-b*a^2)) := by
  have ha' := zero_le_one.trans ha
  constructor
  · refine (measure_mono ?_).trans (H h hh rev z a ha')
    rintro p ⟨y, hy, hx⟩ hgood
    rw [← (hgood g hg).change_eq hy] at hx
    linarith only [(hgood g hg).change_le y hy, hx, ha']
  · refine (measure_mono ?_).trans (H.far hh rev hg z ha')
    rintro p ⟨y, hy, x, hx, hm⟩
    exact ⟨y, hy, x, hx, fun v => sub_le_sub (hm v) le_rfl⟩

/-- At the half-window radius used by (T4) the true score can already be
restricted and clipped, simultaneously at every target in the unit interval. -/
theorem half_window (hg : LipschitzWith K g) (z : ℝ) {R : ℝ} (hR : 1 ≤ R) :
    P {p | ∃ y ∈ Icc z (z+1), change hh rev g p y ≠
      min (max (⨆ w : Icc (-(R/2)) (R/2), score hh rev g p (y + (w : ℝ)) y) (-R)) R} ≤
      ENNReal.ofReal (A * Real.exp (-b*(R/4))) := by
  refine (measure_mono ?_).trans (H h hh rev z (R/4) (by linarith))
  rintro p ⟨y, hy, he⟩ hgood
  have hc := hgood g hg
  have hsmall := abs_le.mp (hc.change_le y hy)
  apply he
  rw [← hc.window hy (show 0 ≤ R/2 by linarith) (by nlinarith),
    max_eq_left (by linarith), min_eq_left (by linarith)]

/-- At a given duration the bound is almost surely available on a fixed
interval, simultaneously for every admissible drift. -/
theorem ae_control (hb : 0 < b) (z : ℝ) :
    ∀ᵐ p ∂P, ∃ L : ℝ, ∀ g : ℝ → ℝ, LipschitzWith K g → Control hh rev g p z L := by
  have he : Tendsto (fun u : ℝ => ENNReal.ofReal (A * Real.exp (-b*u))) atTop (𝓝 0) := by
    have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hb)
    simpa [Function.comp_def, neg_mul] using ENNReal.tendsto_ofReal (ht.const_mul A)
  rw [ae_iff]
  apply le_zero_iff.mp
  apply ge_of_tendsto he
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
  refine (measure_mono ?_).trans (H h hh rev z u hu)
  exact fun p hp hgood => hp ⟨u/4, hgood⟩

/-- A single full-measure event covers the entire line of targets and every
drift in the given Lipschitz class. The supremum is attained and is the
actual normalized variational output minus the input. -/
theorem ae_realized (hb : 0 < b) :
    ∀ᵐ p ∂P, ∀ g : ℝ → ℝ, LipschitzWith K g → ∀ y : ℝ,
      change hh rev g p y =
        profileOut (sectionValue hh rev p.2) (fun x => p.1 x + g x) y - (p.1 y + g y) ∧
      ∃ x : ℝ, score hh rev g p x y = change hh rev g p y ∧
        ∀ r : ℝ, score hh rev g p r y ≤ score hh rev g p x y := by
  filter_upwards [ae_all_iff.mpr (fun i : ℤ => H.ae_control hh rev hb i)] with p hp
  intro g hg y
  obtain ⟨L, hL⟩ := hp ⌊y⌋
  have hy : y ∈ Icc (⌊y⌋ : ℝ) (⌊y⌋ + 1) := ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩
  have hgood := hL g hg
  obtain ⟨x, hx⟩ := hgood.attained hg.continuous hy
  exact ⟨hgood.change_eq hy, x, hx, fun r => (hgood.score_le hy r).trans hx.ge⟩

end Bound

/-! ### Uniform constants for the two evolutions -/

/-- The fixed-cut estimate on feasible lattice vertices suffices for the
change, localization and half-window bounds for a subsequential limit. -/
theorem GridBoxes.candidate {r : Model.Rule} {s : Model.Scales} {e : Model.Environment}
    {C c : ℝ} {μ : Law} {φ : ℕ → ℕ} (hg : GridBoxes r s e C c) (hC : 0 < C) (hc : 0 < c)
    (hφ : StrictMono φ) (hl : Tendsto (Model.laws r s e ∘ φ) atTop (𝓝 μ))
    {W : ProfileLaw} (hw : TwoSided W) (K : ℝ≥0) :
    ∃ A b : ℝ, 0 < A ∧ 0 < b ∧ Bound (Window.inputLaw W μ) K A b :=
  CMP07.candidate (by positivity : 0 < 4*C) hc (hg.fixedCut hC) hφ hl hw K

private theorem Bound.weaken {P : Measure LocalSample} {K : ℝ≥0} {A b A' b' : ℝ}
    (H : Bound P K A b) (hA : 0 < A) (ha : A ≤ A') (hb : b' ≤ b) :
    Bound P K A' b' := by
  intro h hh rev z u hu
  refine (H h hh rev z u hu).trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul ha (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hb) hu))
    (Real.exp_pos _).le (hA.le.trans ha)

/-- Both laws satisfy the bounds with the same constants. The DOV source is
used for the reference alone. The candidate need not have scaling symmetry,
stationarity, or a coupling with the reference. -/
theorem comparison {r : Model.Rule} {s : Model.Scales} {e : Model.Environment}
    {C c : ℝ} {μ : Law} {φ : ℕ → ℕ} (hg : GridBoxes r s e C c) (hC : 0 < C) (hc : 0 < c)
    (hφ : StrictMono φ) (hl : Tendsto (Model.laws r s e ∘ φ) atTop (𝓝 μ))
    {S : IN02.SheetLaw} (dov : IN02.Source S) {W : ProfileLaw} (hw : TwoSided W) (K : ℝ≥0) :
    ∃ A b : ℝ, 0 < A ∧ 0 < b ∧ Bound (Window.inputLaw W μ) K A b ∧
      Bound (Window.inputLaw W (REF01.DL dov)) K A b := by
  obtain ⟨A, b, hA, hb, H⟩ := hg.candidate hC hc hφ hl hw K
  obtain ⟨A', b', hA', hb', H'⟩ := reference dov hw K
  exact ⟨max A A', min b b', hA.trans_le (le_max_left _ _), lt_min hb hb',
    H.weaken hA (le_max_left _ _) (min_le_left _ _),
    H'.weaken hA' (le_max_right _ _) (min_le_right _ _)⟩

end KSZ.Work.CMP07

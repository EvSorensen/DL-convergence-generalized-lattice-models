import KSZ.Stationary
import KSZ.Tilts
import KSZ.Evaluate
import KSZ.Curvature

/-!
# The original KSZ input for the finite quadrant

Compare the original Kołodziejek–Sorensen–Zeng manuscript cited in
§§3–4 of ksz.tex with [v6](https://github.com/kolodziejek/lattice-growth-lean/blob/2c1e4ccb9109887d45d4531d14856012c2d60193/manuscript/v6-arxiv1/manuscript.tex).
The correspondence below uses v6 labels, with numbers from the supplied
draft in the first column. The two new remarks after Definition 2.4 in
v6 shift the subsequent §2 numbering.

| Draft | v6 label | Use in the proof |
| --- | --- | --- |
| 2.1–2.4 | def:theta, prop:resampling, rem:closed-gap-support, def:field | gap_iff, Original, original_lower, fieldAt_lower and Solves.unique here. |
| 2.8–2.9 | prop:down-right, prop:stationarity (v6 2.10–2.11) | Boundary.flip_product, Stationary.corner_law and stationary_heights. Translated finite staircases belong to LAT-01. |
| 3.2 | prop:rains-ejs | Source for the project's Boundary class, including finite endpoints of all four moment domains. |
| 5.5–5.6 | prop:microscopic-variational, prop:path-tilt-monotonicity | Boundary.PC.convexOn, with path selection and ordering left to LAT-02. |
| 6.3 | prop:multiplicative-variational | Boundary.PC.minorant, GoodMark.interior, Minor.from_bulk and normalized_step. |
| 7.2 | prop:cumulant-dichotomy | Boundary.PC.C3_pos and D_pos prove the signs needed here. |
| 9.1, 9.2 | thm:tails, lem:tails-exit | Characteristic upper tail and axis exponential moment. LAT-03 must derive the layer landing bound. |
| 10.1 | thm:variance | Characteristic variance bounds. LAT-04 needs both tails and every moment order. |
| 11.1, 11.5 | def:point-source, bf:thm:main | Model.height omits the source and uses edge infima. The fixed-endpoint second moment gives no simultaneous box estimate. |

The [pinned RainsEJS file](https://github.com/kolodziejek/lattice-growth-lean/blob/2c1e4ccb9109887d45d4531d14856012c2d60193/LatticeGrowth/Stationary/RainsEJS.lean)
proves LatticeGrowth.ConditionalUpdate.rains_ejs with product inputs and
rains_ejs_commonUniform with quantile-coupled axes. Both are references
under Lean 4.35, without a dependency change here. Its ConditionalUpdate
uses an everywhere supported kernel on attainable gaps and the exact lower
quantile. For Original, use the kernel sending v to the law of θ(U,v).
The sample identity is disintegration tested jointly with v. The fiber
and inverse-cdf clauses are pointwise. We derive these properties after
a single null modification in the mark, leaving the common sample intact.

The pinned Path/ExponentialComparison.lean theorem
exponential_comparison_factor_at compares finite heights. LAT-02 also
needs zero masses. KPZ/ExactExit.lean exact_exit_cubic_tail_le_of_Icc
uses an integer exit and an enlarged admissible tilt interval. Neither
is assumed here. No auxiliary coupling or fluctuation bound is an input.
-/

open MeasureTheory ProbabilityTheory Set
open KSZ.Model
noncomputable section
namespace KSZ.Work.IN01

/-- Bottom edge, left edge, and strict interior. An index i in the first
array is the step from (i,0) to (i+1,0). The interior array starts at (1,1). -/
abbrev Input (m n : ℕ) :=
  (Fin m → ℝ) × (Fin n → ℝ) × (Fin m × Fin n → ℝ)

variable {m n : ℕ} {B : Boundary} {r : Rule} {a b : ℝ}

def law (B : Boundary) (a b : ℝ) (m n : ℕ) : Measure (Input m n) :=
  (Stationary.iid (Fin m) (expTilt (B.μ : Measure ℝ) a)).prod
    ((Stationary.iid (Fin n) (expTilt (B.ν : Measure ℝ) b)).prod
      (Stationary.iid (Fin m × Fin n) Boundary.uniform))

/-- Exact finite moment domain of Proposition 3.2, including endpoints. -/
structure Admissible (B : Boundary) (a b : ℝ) : Prop where
  bottom : a ∈ integrableExpSet id (B.μ : Measure ℝ)
  left : b ∈ integrableExpSet id (B.ν : Measure ℝ)
  top : -b ∈ integrableExpSet id (B.μ : Measure ℝ)
  right : -a ∈ integrableExpSet id (B.ν : Measure ℝ)

theorem admissible_of_interior (ha : B.TiltDomain a) (hb : B.TiltDomain (-b)) :
    Admissible B a b :=
  ⟨interior_subset ha.1, by simpa using interior_subset hb.2,
    interior_subset hb.1, interior_subset ha.2⟩

theorem Admissible.probability (h : Admissible B a b) (m n : ℕ) :
    IsProbabilityMeasure (law B a b m n) := by
  let := expTilt_probability h.bottom
  let := expTilt_probability h.left
  let : IsProbabilityMeasure Boundary.uniform :=
    ⟨by rw [Boundary.uniform,Measure.restrict_apply_univ,Real.volume_Ioo]; simp⟩
  unfold law Stationary.iid
  infer_instance

/-- Recursion on the finite rectangle. Values outside it are unused. -/
def fieldAt (r : Rule) (ω : Input m n) : ℕ → ℕ → ℝ
  | 0, 0 => 0
  | i+1, 0 => if hi : i < m then fieldAt r ω i 0 + ω.1 ⟨i,hi⟩ else 0
  | 0, j+1 => if hj : j < n then fieldAt r ω 0 j + ω.2.1 ⟨j,hj⟩ else 0
  | i+1, j+1 =>
      if h : i < m ∧ j < n then
        let west := fieldAt r ω i (j+1)
        let south := fieldAt r ω (i+1) j
        west + r.θ (ω.2.2 (⟨i,h.1⟩,⟨j,h.2⟩)) (south - west)
      else 0
termination_by i j => i + j

/-- Equations on precisely the sites read by the finite field. -/
structure Solves (r : Rule) (ω : Input m n) (H : ℕ → ℕ → ℝ) : Prop where
  apex : H 0 0 = 0
  bottom : ∀ i : Fin m, H (i.val+1) 0 = H i.val 0 + ω.1 i
  left : ∀ j : Fin n, H 0 (j.val+1) = H 0 j.val + ω.2.1 j
  cell : ∀ (i : Fin m) (j : Fin n),
    H (i.val+1) (j.val+1) = H i.val (j.val+1) +
      r.θ (ω.2.2 (i,j)) (H (i.val+1) j.val - H i.val (j.val+1))

theorem solves_fieldAt (r : Rule) (ω : Input m n) : Solves r ω (fieldAt r ω) := by
  constructor
  · rw [fieldAt]
  · intro i
    rw [fieldAt,dite_eq_left i.isLt]
  · intro j
    rw [fieldAt,dite_eq_left j.isLt]
  · intro i j
    rw [fieldAt,dite_eq_left (And.intro i.isLt j.isLt)]

theorem Solves.unique {ω : Input m n} {H G : ℕ → ℕ → ℝ}
    (h : Solves r ω H) (g : Solves r ω G) {i j : ℕ} (hi : i ≤ m) (hj : j ≤ n) :
    H i j = G i j := by
  induction i generalizing j with
  | zero =>
    induction j with
    | zero => rw [h.apex,g.apex]
    | succ j ih =>
      let k : Fin n := ⟨j,hj⟩
      exact (h.left k).trans ((congrArg (· + ω.2.1 k) (ih (by omega))).trans (g.left k).symm)
  | succ i ih =>
    let k : Fin m := ⟨i,hi⟩
    induction j with
    | zero =>
      exact (h.bottom k).trans
        ((congrArg (· + ω.1 k) (ih (by omega) (Nat.zero_le _))).trans (g.bottom k).symm)
    | succ j jh =>
      let l : Fin n := ⟨j,hj⟩
      refine (h.cell k l).trans (Eq.trans ?_ (g.cell k l).symm)
      have hw : H k.val (l.val+1) = G k.val (l.val+1) := ih (by omega) hj
      have hs : H (k.val+1) l.val = G (k.val+1) l.val := jh (by omega)
      rw [hw,hs]

theorem fieldAt_meas (r : Rule) (i j : ℕ) :
    Measurable (fun ω : Input m n => fieldAt r ω i j) := by
  induction i generalizing j with
  | zero =>
    induction j with
    | zero => simp only [fieldAt]; exact measurable_const
    | succ j ih =>
      by_cases h : j < n
      · simp only [fieldAt,dite_eq_left h]
        exact ih.add ((measurable_pi_apply _).comp measurable_snd.fst)
      · simp only [fieldAt,dite_eq_right h]
        exact measurable_const
  | succ i ih =>
    induction j with
    | zero =>
      by_cases h : i < m
      · simp only [fieldAt,dite_eq_left h]
        exact (ih 0).add ((measurable_pi_apply _).comp measurable_fst)
      · simp only [fieldAt,dite_eq_right h]
        exact measurable_const
    | succ j jh =>
      by_cases h : i < m ∧ j < n
      · simp only [fieldAt,dite_eq_left h]
        exact (ih (j+1)).add (r.hθ.comp
          (((measurable_pi_apply _).comp measurable_snd.snd).prodMk (jh.sub (ih (j+1)))))
      · simp only [fieldAt,dite_eq_right h]
        exact measurable_const

open Filter Topology
open scoped ENNReal

local instance markProbability : IsProbabilityMeasure Boundary.uniform where
  measure_univ := by rw [Boundary.uniform,Measure.restrict_apply_univ,Real.volume_Ioo]; simp

private theorem inside : ∀ᵐ u ∂Boundary.uniform, u ∈ Ioo (0 : ℝ) 1 :=
  ae_restrict_mem measurableSet_Ioo

theorem supported (h : B.PC r) :
    ∀ᵐ u ∂Boundary.uniform, ∀ v ∈ B.I, Pairs B r u v := by
  filter_upwards [inside,pair_ae h] with u hu hp
  exact pair_all h hu hp

/-- In this setting every point of the closed gap support is attained
by a pair of support points, including finite endpoints. -/
theorem gap_iff (h : B.PC r) (v : ℝ) :
    v ∈ B.I ↔ ∃ x ∈ supp (B.μ : Measure ℝ), ∃ y ∈ supp (B.ν : Measure ℝ), x-y = v := by
  constructor
  · intro hv
    obtain ⟨u,hu⟩ := (supported h).exists
    exact ⟨_,(hu v hv).1,_,(hu v hv).2,by ring⟩
  · rintro ⟨x,hx,y,hy,rfl⟩
    exact support_diff hx hy

private theorem closed_I (B : Boundary) : IsClosed B.I := by
  have he : B.I = supp B.diffLaw := by
    ext x
    constructor
    · intro hx s hs
      obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hs
      exact (hx ε hε).trans_le (measure_mono hsub)
    · exact fun hx ε hε => hx _ (Metric.ball_mem_nhds _ hε)
  rw [he]
  exact supp_closed _

/-- A measurable left version in the mark variable. Off the gap support,
retain the original function. -/
private def level (u : ℝ) (q : ℚ) : ℝ :=
  if 0 < (q : ℝ) ∧ (q : ℝ) < u then q else u/2

private theorem level_mem {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (q : ℚ) :
    level u q ∈ Ioo 0 u := by
  unfold level
  split
  · assumption
  · exact ⟨half_pos hu.1,half_lt_self hu.1⟩

open Classical in
def lower (B : Boundary) (r : Rule) : Rule where
  θ u v := if v ∈ B.I then ⨆ q : ℚ, r.θ (level u q) v else r.θ u v
  a := r.a
  b := r.b
  ha := r.ha
  hb := r.hb
  hθ := by
    have hl (q : ℚ) : Measurable (fun p : ℝ × ℝ => level p.1 q) := by
      apply Measurable.ite
      · exact (MeasurableSet.const (0 < (q : ℝ)) : MeasurableSet { _p : ℝ × ℝ | 0 < (q : ℝ) }).inter
          ((measurableSet_Ioi (a := (q : ℝ))).preimage (measurable_fst : Measurable (@Prod.fst ℝ ℝ)))
      · exact measurable_const
      · exact measurable_fst.div_const _
    exact Measurable.ite ((closed_I B).measurableSet.preimage measurable_snd)
      (Measurable.iSup fun q => r.hθ.comp ((hl q).prodMk measurable_snd)) r.hθ

variable {u v x : ℝ}

theorem lower_le_iff (h : B.PC r) (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ B.I) :
    (lower B r).θ u v ≤ x ↔ ∀ t ∈ Ioo 0 u, r.θ t v ≤ x := by
  have hm := h.ordered v hv
  have hb (q : ℚ) : r.θ (level u q) v ≤ r.θ u v := by
    obtain ⟨h₁,h₂⟩ := level_mem hu q
    exact hm ⟨h₁,h₂.trans hu.2⟩ hu h₂.le
  have hb' : BddAbove (range fun q : ℚ => r.θ (level u q) v) := by
    refine ⟨r.θ u v,?_⟩
    rintro _ ⟨q,rfl⟩
    exact hb q
  simp only [lower,ite_eq_left hv]
  constructor
  · intro hx t ht
    obtain ⟨q,hq,hqu⟩ := exists_rat_btwn ht.2
    have hl : level u q = q := ite_eq_left (And.intro (ht.1.trans hq) hqu)
    have hk := le_ciSup hb' q
    rw [hl] at hk
    exact (hm ⟨ht.1,ht.2.trans hu.2⟩ ⟨ht.1.trans hq,hqu.trans hu.2⟩ hq.le).trans (hk.trans hx)
  · exact fun hx => ciSup_le fun q => hx _ (level_mem hu q)

private theorem lip (h : B.PC r) (hu : u ∈ Ioo (0:ℝ) 1) {w : ℝ}
    (hv : v ∈ B.I) (hw : w ∈ B.I) : |r.θ u v - r.θ u w| ≤ |v-w| := by
  rw [abs_le]
  rcases le_total v w with he | he
  · obtain ⟨h₁,h₂⟩ := h.monoLip _ hu _ hv _ hw he
    constructor <;> linarith [le_abs_self (v-w),neg_le_abs (v-w)]
  · obtain ⟨h₁,h₂⟩ := h.monoLip _ hu _ hw _ hv he
    constructor <;> linarith [le_abs_self (v-w),neg_le_abs (v-w)]

private theorem lower_eq_at (h : B.PC r) (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ B.I)
    (hc : ContinuousWithinAt (fun t => r.θ t v) (Ioo 0 1) u) :
    (lower B r).θ u v = r.θ u v := by
  refine le_antisymm ((lower_le_iff h hu hv).mpr (fun t ht =>
    h.ordered v hv ⟨ht.1,ht.2.trans hu.2⟩ hu ht.2.le)) ?_
  by_contra! he
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp
    (hc.continuousAt (isOpen_Ioo.mem_nhds hu)) _ (sub_pos.mpr he)
  obtain ⟨t,ht,htu⟩ := exists_between (max_lt hu.1 (sub_lt_self u hδ))
  have htu' := (max_lt_iff.mp ht)
  have hd' := hd (show dist t u < δ by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
  rw [Real.dist_eq,abs_lt] at hd'
  have hk := (lower_le_iff h hu hv).mp le_rfl t ⟨htu'.1,htu⟩
  linarith

/-- One exceptional set for the entire gap variable. Consequently the
version change preserves any simultaneous common-uniform construction
on a countable collection of sites. -/
theorem lower_ae (h : B.PC r) :
    ∀ᵐ u ∂Boundary.uniform, ∀ v, (lower B r).θ u v = r.θ u v := by
  obtain ⟨s,hs,hsub,hd⟩ := TopologicalSpace.exists_countable_dense_subset B.I
  have hc : ∀ᵐ u ∂Boundary.uniform, ∀ w ∈ s,
      ContinuousWithinAt (fun t => r.θ t w) (Ioo 0 1) u := by
    apply (ae_ball_iff hs).mpr
    intro w hw
    have hz := (h.ordered w (hsub hw)).countable_not_continuousWithinAt.measure_zero
      (volume : Measure ℝ)
    have hn : ∀ᵐ t ∂volume, ¬ (t ∈ Ioo (0:ℝ) 1 ∧
        ¬ ContinuousWithinAt (fun z => r.θ z w) (Ioo 0 1) t) := by
      rw [ae_iff]; simpa [and_assoc] using hz
    filter_upwards [inside,ae_restrict_of_ae hn] with t ht hg
    exact of_not_not fun hk => hg ⟨ht,hk⟩
  filter_upwards [inside,hc] with u hu hcont
  intro v
  by_cases hv : v ∈ B.I
  · refine le_antisymm ((lower_le_iff h hu hv).mpr (fun t ht =>
      h.ordered v hv ⟨ht.1,ht.2.trans hu.2⟩ hu ht.2.le)) ?_
    by_contra! he
    let ε := (r.θ u v - (lower B r).θ u v)/2
    obtain ⟨w,hw,hdw⟩ := Metric.mem_closure_iff.mp (hd hv) ε (half_pos (sub_pos.mpr he))
    rw [Real.dist_eq] at hdw
    have h₁ := abs_le.mp (lip h hu hv (hsub hw))
    have h₂ : (lower B r).θ u w ≤ (lower B r).θ u v + |v-w| := by
      apply (lower_le_iff h hu (hsub hw)).mpr
      intro t ht
      have hk := (lower_le_iff h hu hv).mp le_rfl t ht
      have hl := abs_le.mp (lip h ⟨ht.1,ht.2.trans hu.2⟩ hv (hsub hw))
      linarith
    rw [lower_eq_at h hu (hsub hw) (hcont w hw)] at h₂
    dsimp [ε] at hdw
    linarith
  · simp [lower,hv]

/-- Exact lower-quantile convention for the conditional distribution
obtained by sampling an independent uniform mark at v. -/
theorem lower_cdf (h : B.PC r) (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ B.I) (x : ℝ) :
    (lower B r).θ u v ≤ x ↔
      ENNReal.ofReal u ≤ Boundary.uniform {t | (lower B r).θ t v ≤ x} := by
  have he : Boundary.uniform {t | (lower B r).θ t v ≤ x} =
      Boundary.uniform {t | r.θ t v ≤ x} := by
    apply measure_congr
    filter_upwards [lower_ae h] with t ht
    simp only [ht]
  have hm : Measurable (fun t => r.θ t v) := r.hθ.comp (measurable_id.prodMk measurable_const)
  rw [he,lower_le_iff h hu hv,Boundary.uniform,
    Measure.restrict_apply (measurableSet_le hm measurable_const)]
  constructor
  · intro hx
    calc
      ENNReal.ofReal u = volume (Ioo 0 u) := by rw [Real.volume_Ioo,sub_zero]
      _ ≤ volume ({z | r.θ z v ≤ x} ∩ Ioo (0:ℝ) 1) := by
        apply measure_mono
        exact fun t ht => ⟨hx t ht,ht.1,ht.2.trans hu.2⟩
  · intro hx t ht
    by_contra! he'
    have hsub : {z | r.θ z v ≤ x} ∩ Ioo (0:ℝ) 1 ⊆ Ioo 0 t := by
      rintro z ⟨hz,hz'⟩
      exact ⟨hz'.1,lt_of_not_ge fun k =>
        he'.not_ge ((h.ordered v hv ⟨ht.1,ht.2.trans hu.2⟩ hz' k).trans hz)⟩
    have hk := hx.trans (measure_mono hsub)
    rw [Real.volume_Ioo,sub_zero,ENNReal.ofReal_le_ofReal_iff ht.1.le] at hk
    exact ht.2.not_ge hk

theorem lower_supported (h : B.PC r) (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ B.I) :
    Pairs B (lower B r) u v := by
  let S := {z : ℝ | z ∈ supp (B.μ : Measure ℝ) ∧ z-v ∈ supp (B.ν : Measure ℝ)}
  have hs : IsClosed S := (supp_closed _).inter
    ((supp_closed _).preimage (continuous_id.sub continuous_const))
  apply hs.closure_subset
  rw [Metric.mem_closure_iff]
  intro ε hε
  let y := (lower B r).θ u v
  have hnot : ¬ ∀ t ∈ Ioo 0 u, r.θ t v ≤ y-ε :=
    fun he => (sub_lt_self y hε).not_ge ((lower_le_iff h hu hv).mpr he)
  push Not at hnot
  obtain ⟨t,ht,he⟩ := hnot
  have hpos : 0 < Boundary.uniform (Ioo t u) := by
    rw [Boundary.uniform,Measure.restrict_apply measurableSet_Ioo,
      inter_eq_self_of_subset_left (Ioo_subset_Ioo ht.1.le hu.2.le),
      Real.volume_Ioo,ENNReal.ofReal_pos]
    exact sub_pos.mpr ht.2
  obtain ⟨w,hw,hgood⟩ := ((frequently_ae_mem_iff.mpr hpos.ne').and_eventually (supported h)).exists
  have hw' : w ∈ Ioo (0:ℝ) 1 := ⟨ht.1.trans hw.1,hw.2.trans hu.2⟩
  have h₁ := h.ordered v hv ⟨ht.1,ht.2.trans hu.2⟩ hw' hw.1.le
  have h₂ := (lower_le_iff h hu hv).mp le_rfl w ⟨hw'.1,hw.2⟩
  refine ⟨r.θ w v,hgood v hv,?_⟩
  rw [Real.dist_eq,abs_lt]
  dsimp [y] at he
  constructor <;> linarith

/-- Conditions in §2, through Definition 2.4, expressed using the law of
r.θ U v given v. Joint measurability is part of Rule. -/
structure Original (B : Boundary) (r : Rule) : Prop where
  sample : (B.diffLaw.prod Boundary.uniform).map (Boundary.draw r) =
    B.incoming.map (fun p => (Boundary.difference p,p.1))
  gaps : ∀ v, v ∈ B.I ↔ ∃ x ∈ supp (B.μ : Measure ℝ),
    ∃ y ∈ supp (B.ν : Measure ℝ), x-y = v
  fiber : ∀ u ∈ Ioo (0:ℝ) 1, ∀ v ∈ B.I, Pairs B r u v
  quantile : ∀ u ∈ Ioo (0:ℝ) 1, ∀ v ∈ B.I, ∀ x,
    r.θ u v ≤ x ↔ ENNReal.ofReal u ≤ Boundary.uniform {t | r.θ t v ≤ x}

theorem original_lower (h : B.PC r) : Original B (lower B r) := by
  refine ⟨?_,gap_iff h,fun _ hu _ hv => lower_supported h hu hv,
    fun _ hu _ hv => lower_cdf h hu hv⟩
  rw [← h.sample]
  apply Measure.map_congr
  have he : ∀ᵐ p ∂(B.diffLaw.prod Boundary.uniform),
      ∀ v, (lower B r).θ p.2 v = r.θ p.2 v := by
    refine ae_of_ae_map (p := fun u : ℝ => ∀ v, (lower B r).θ u v = r.θ u v)
      measurable_snd.aemeasurable ?_
    have hi : IsProbabilityMeasure B.diffLaw := by
      have hin : IsProbabilityMeasure B.incoming := by unfold Boundary.incoming; infer_instance
      exact (Measure.isProbabilityMeasure_map_iff
        (show Measurable Boundary.difference from measurable_fst.sub measurable_snd).aemeasurable).mpr hin
    rw [Measure.map_snd_prod,measure_univ,one_smul]
    exact lower_ae h
  filter_upwards [he] with p hp
  exact Prod.ext rfl (hp p.1)

theorem fieldAt_lower (h : B.PC r) (ha : Admissible B a b) (m n : ℕ) :
    ∀ᵐ ω ∂law B a b m n, ∀ i ≤ m, ∀ j ≤ n,
      fieldAt (lower B r) ω i j = fieldAt r ω i j := by
  let := expTilt_probability ha.bottom
  let := expTilt_probability ha.left
  let : IsProbabilityMeasure (Stationary.iid (Fin m) (expTilt (B.μ : Measure ℝ) a)) := by
    unfold Stationary.iid
    infer_instance
  let : IsProbabilityMeasure (Stationary.iid (Fin n) (expTilt (B.ν : Measure ℝ) b)) := by
    unfold Stationary.iid
    infer_instance
  let : IsProbabilityMeasure (Stationary.iid (Fin m × Fin n) Boundary.uniform) := by
    unfold Stationary.iid
    infer_instance
  let : IsProbabilityMeasure ((Stationary.iid (Fin n) (expTilt (B.ν : Measure ℝ) b)).prod
      (Stationary.iid (Fin m × Fin n) Boundary.uniform)) := by infer_instance
  have hall : ∀ᵐ ω ∂law B a b m n, ∀ k : Fin m × Fin n,
      ∀ v, (lower B r).θ (ω.2.2 k) v = r.θ (ω.2.2 k) v := by
    apply ae_all_iff.mpr
    intro k
    have he : (law B a b m n).map (fun ω => ω.2.2 k) = Boundary.uniform := by
      have hm : Measurable (fun ω : Input m n => ω.2.2) := measurable_snd.snd
      rw [← show (fun u : Fin m × Fin n → ℝ => u k) ∘ (fun ω : Input m n => ω.2.2)
        = (fun ω : Input m n => ω.2.2 k) from rfl,
        ← Measure.map_map (measurable_pi_apply k) hm, law,
        show (fun ω : Input m n => ω.2.2) = Prod.snd ∘ Prod.snd from rfl,
        ← Measure.map_map measurable_snd measurable_snd,
        Measure.map_snd_prod,measure_univ,one_smul,Measure.map_snd_prod,measure_univ,one_smul]
      exact Measure.infinitePi_map_eval (fun _ => Boundary.uniform) k
    refine ae_of_ae_map (p := fun u : ℝ => ∀ v, (lower B r).θ u v = r.θ u v)
      (show Measurable (fun ω : Input m n => ω.2.2 k) from
        (measurable_pi_apply k).comp measurable_snd.snd).aemeasurable ?_
    rw [he]
    exact lower_ae h
  filter_upwards [hall] with ω hω
  have hs := solves_fieldAt (lower B r) ω
  have hg : Solves r ω (fieldAt (lower B r) ω) := by
    refine ⟨hs.apex,hs.bottom,hs.left,?_⟩
    intro i j
    rw [hs.cell,hω]
  exact fun _ hi _ hj => hg.unique (solves_fieldAt r ω) hi hj

/-- Right-hand side of (mixed) in logarithmic units. -/
def exponent (B : Boundary) (a b : ℝ) (m n : ℕ) : ℝ :=
  m * (cgf id (B.μ : Measure ℝ) (-b) - cgf id (B.μ : Measure ℝ) a) +
  n * (cgf id (B.ν : Measure ℝ) (-a) - cgf id (B.ν : Measure ℝ) b)

/-- The only first-paper parameter. Proposition 3.2, in exponential form,
at the exact four integrability conditions. The axes have their own
tilts, and the interior still reads the original lower quantile. -/
def Source : Prop :=
  ∀ (B : Boundary) (r : Rule), Original B r → ∀ a b, Admissible B a b → ∀ m n : ℕ,
    (∫ ω, Real.exp (-(a+b) * fieldAt r ω m n) ∂law B a b m n) =
      Real.exp (exponent B a b m n)

theorem mixed (src : Source) (h : B.PC r) (ha : Admissible B a b) (m n : ℕ) :
    (∫ ω, Real.exp (-(a+b) * fieldAt r ω m n) ∂law B a b m n) =
      Real.exp (exponent B a b m n) := by
  refine Eq.trans (integral_congr_ae ?_) (src B (lower B r) (original_lower h) a b ha m n)
  filter_upwards [fieldAt_lower h ha m n] with ω hω
  rw [hω m le_rfl n le_rfl]

/-- Transport to any finite realization with the specified joint input law.
No independence between the terminal height and the tilting variables
is required. The probability law of the *whole* input is essential. -/
theorem mixed_of_solves (src : Source) (h : B.PC r) (ha : Admissible B a b)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Input m n}
    {H : Ω → ℕ → ℕ → ℝ} (hx : HasLaw X (law B a b m n) P)
    (hh : ∀ᵐ ω ∂P, Solves r (X ω) (H ω)) :
    (∫ ω, Real.exp (-(a+b) * H ω m n) ∂P) = Real.exp (exponent B a b m n) := by
  have hm : Measurable (fun ω : Input m n => Real.exp (-(a+b) * fieldAt r ω m n)) :=
    Real.measurable_exp.comp (measurable_const.mul (fieldAt_meas r m n))
  rw [← mixed src h ha m n,← hx.integral_comp hm.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [hh] with ω hω
  exact congrArg (fun z => Real.exp (-(a+b) * z))
    (hω.unique (solves_fieldAt r (X ω)) le_rfl le_rfl)

theorem mixed_integrable (src : Source) (h : B.PC r) (ha : Admissible B a b)
    (m n : ℕ) :
    Integrable (fun ω => Real.exp (-(a+b) * fieldAt r ω m n)) (law B a b m n) := by
  by_contra he
  exact (Real.exp_pos _).ne' ((mixed src h ha m n).symm.trans (integral_undef he))

theorem log_mixed (src : Source) (h : B.PC r) (ha : Admissible B a b)
    (m n : ℕ) :
    Real.log (∫ ω, Real.exp (-(a+b) * fieldAt r ω m n) ∂law B a b m n) =
      exponent B a b m n := by
  rw [mixed src h ha,Real.log_exp]

/-- Tilt signs for the pair of comparisons in §3.4. -/
theorem exit_parameters {s ε γ : ℝ} (hg : Rate B r γ)
    (hε : 0 < ε) (hle : ε ≤ 2*γ)
    (h₀ : B.TiltDomain s) (h₁ : B.TiltDomain (s+ε)) (h₂ : B.TiltDomain (s+2*ε)) :
    Admissible B (s+ε) (-s) ∧ Admissible B (s+ε) (-s-2*ε) ∧
      -(s+ε + -s) = -ε ∧ -(s+ε + (-s-2*ε)) = ε ∧ 0 < γ ∧ ε/2 ∈ Ioc 0 γ := by
  refine ⟨admissible_of_interior h₁ (by simpa using h₀),
    admissible_of_interior h₁ ?_,by ring,by ring,hg.pos,half_pos hε,by linarith⟩
  rwa [show -(-s-2*ε) = s+2*ε by ring]

/-- The same rate works under all admissible opposite interior tilts. -/
theorem rate_tilt {γ s : ℝ} (hg : Rate B r γ) (hs : B.TiltDomain s) :
    Rate (B.tilt hs) r γ := by
  refine ⟨hg.pos, fun u hu => ?_⟩
  rw [B.tilt_I hs]
  exact hg.convex u hu

/-- Normalize an attaining form by the base output. The coefficient of
the south parent is p. The alternative parents may include zero mass.
No measurable selection of a path is asserted here. -/
theorem normalized_step {γ u c d X Y Z : ℝ}
    (hc : Minor B r γ u c d) (hx : 0 < X) (hy : 0 < Y) (hz : 0 < Z)
    (he : c*X + d*Y = Z) :
    let p := d*Y/Z
    p ∈ Icc (0:ℝ) 1 ∧ ∀ X' Y' Z' : ℝ, Evaluates B r γ u X' Y' Z' →
      (1-p)*(X'/X) + p*(Y'/Y) ≤ Z'/Z := by
  dsimp only
  have hk : 1 - d*Y/Z = c*X/Z := by
    rw [← div_self hz.ne',← sub_div]
    exact congrArg (· / Z) (by linarith)
  refine ⟨⟨div_nonneg (mul_nonneg hc.south hy.le) hz.le,
    (div_le_one hz).mpr (by linarith [mul_nonneg hc.west hx.le])⟩,?_⟩
  intro X' Y' Z' h
  rw [hk]
  calc
    _ = (c * X' + d * Y') / Z := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (h.1 c d hc) hz.le

end KSZ.Work.IN01

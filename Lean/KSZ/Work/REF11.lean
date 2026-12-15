import KSZ.Work.REF10
import KSZ.Work.IN04
import KSZ.Work.REF01
import KSZ.Characterization
import KSZ.Translate

/-!
# Matching DZ transition hypotheses and recovering the continuous field law (REF-11)

This module verifies all five fields of `KSZ.Work.IN04.Hypotheses` for the
state-space operator family `REF10.op` under a candidate kernel law `μ`
satisfying the exact hypotheses of `Characterization DL`, invokes a single
common landscape realization from `IN04.Source DL`, tests singleton seeds of
height zero to recover all rational coordinates on one common probability-1
event, and concludes `μ = DL` by density of rational interior pairs and
continuity of kernels.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
noncomputable section

namespace KSZ.Work.REF11

open KSZ KSZ.Work

/-! ### 1. Marginal verification (`s = t` and `s < t` with time translation to `0`) -/

private theorem translate_duration_sectionAt (q : IN04.Span) (h : q.s < q.t) (L : Kernel) (x y : ℝ) :
    (IN04.duration q h).sectionAt (translate ((q.s : ℝ), (0 : ℝ)) L) x y =
      (REF10.spanToTimes q h).sectionAt L x y := by
  change L _ = L _
  congr 1
  apply Subtype.ext
  apply Prod.ext
  · apply Prod.ext
    · simp [moveBy, IN04.duration, REF10.spanToTimes]
    · simp [moveBy]
  · apply Prod.ext
    · simp only [moveBy, IN04.duration, REF10.spanToTimes, Rat.cast_sub]
      ring
    · simp [moveBy]

private theorem op_duration_translate (q : IN04.Span) (h : q.s < q.t) (L : Kernel) (f : IN04.NW) :
    REF10.op (IN04.positiveSpan (IN04.duration q h)) (translate ((q.s : ℝ), (0 : ℝ)) L) f =
      REF10.op q L f := by
  have h1 : REF10.rationalWedge (IN04.duration q h) f (translate ((q.s : ℝ), (0 : ℝ)) L) =
      REF10.rationalWedge (REF10.spanToTimes q h) f L := by
    funext y
    unfold REF10.rationalWedge REF10.wedgeVal wedgeOut
    refine Finset.sup'_congr f.ne rfl fun i _ => ?_
    rw [translate_duration_sectionAt q h L (i : ℝ) (y : ℝ)]
  rw [REF10.op_positiveSpan_eq, h1]
  have hspan : q = IN04.positiveSpan (REF10.spanToTimes q h) :=
    (REF10.positiveSpan_spanToTimes q h).symm
  conv_rhs => rw [hspan]
  rw [REF10.op_positiveSpan_eq]

/-- Verify `IN04.Marginal` for `REF10.op` using `SameWedges μ DL`, reference
`TranslationInvariant DL`, and reference `UpperLaw DL`. -/
theorem marginal_op {μ DL : Law} (ht : TranslationInvariant DL)
    (hu : UpperLaw DL) (hw : SameWedges μ DL) (q : IN04.Span) (f : IN04.NW) :
    IN04.Marginal DL (μ : Measure Kernel) REF10.op q f := by
  constructor
  · intro heq
    exact ae_of_all _ fun K => REF10.op_eq_state_of_eq heq K f
  · intro hlt
    let d : Times := IN04.duration q hlt
    let p : Times := REF10.spanToTimes q hlt
    let V : Kernel → IN04.State := fun L => REF10.op (IN04.positiveSpan d) L f
    refine ⟨V, ?_, ?_⟩
    · have hid1 : IdentDistrib (fun K => REF10.op q K f) (fun L => REF10.op q L f)
          (μ : Measure Kernel) (DL : Measure Kernel) := by
        have hspan : q = IN04.positiveSpan p := (REF10.positiveSpan_spanToTimes q hlt).symm
        rw [hspan]
        exact REF10.identDistrib_op_of_sameWedges hw p f
      have hmeasV : Measurable V := REF10.measurable_op_eval (IN04.positiveSpan d) f
      have hcomp : (fun L => REF10.op q L f) = V ∘ translate ((q.s : ℝ), (0 : ℝ)) := by
        funext L
        exact (op_duration_translate q hlt L f).symm
      have hmap : (DL : Measure Kernel).map (fun L => REF10.op q L f) =
          (DL : Measure Kernel).map V := by
        rw [hcomp, ← Measure.map_map hmeasV (translate_meas ((q.s : ℝ), (0 : ℝ))),
          ht ((q.s : ℝ), (0 : ℝ))]
      exact ⟨hid1.aemeasurable_fst, hmeasV.aemeasurable, hid1.map_eq.trans hmap⟩
    · filter_upwards [REF10.ae_goodProfile_of_upperLaw hu d f] with L hL x
      exact REF10.op_positiveSpan_val_of_goodProfile hL x

/-! ### 2. Independence of whole operator families (including touching and zero-length spans) -/

/-- Lifting mutual independence from an active subset of coordinates when all remaining
coordinates are deterministic constants. -/
theorem iIndepFun_of_subtype_const {Ω ι : Type*} {β : ι → Type*}
    [MeasurableSpace Ω] [∀ i, MeasurableSpace (β i)]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ∀ i, Ω → β i} {S : Set ι}
    (hS : iIndepFun (fun i : ↥S => X i.val) μ)
    (hconst : ∀ i, i ∉ S → ∃ c : β i, X i = fun _ => c) :
    iIndepFun X μ := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro t sets hsets
  let tPos : Finset ι := t.filter (fun i => i ∈ S)
  let tZero : Finset ι := t.filter (fun i => i ∉ S)
  have ht_disj : Disjoint tPos tZero := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    exact (Finset.mem_filter.mp hi2).2 (Finset.mem_filter.mp hi1).2
  have ht_union : tPos ∪ tZero = t := Finset.filter_union_filter_not_eq (fun i => i ∈ S) t
  by_cases hall : ∀ i ∈ tZero, ∀ c : β i, X i = (fun _ => c) → c ∈ sets i
  · have hzero_univ : ∀ i ∈ tZero, X i ⁻¹' sets i = Set.univ := by
      intro i hi
      obtain ⟨c, hc⟩ := hconst i (Finset.mem_filter.mp hi).2
      have hmem : c ∈ sets i := hall i hi c hc
      ext ω
      simp [hc, hmem]
    have hinter : (⋂ i ∈ t, X i ⁻¹' sets i) = ⋂ i ∈ tPos, X i ⁻¹' sets i := by
      ext ω
      simp only [Set.mem_iInter]
      constructor
      · intro h i hi
        exact h i (Finset.mem_filter.mp hi).1
      · intro h i hi
        by_cases hiS : i ∈ S
        · exact h i (Finset.mem_filter.mpr ⟨hi, hiS⟩)
        · have hiZ : i ∈ tZero := Finset.mem_filter.mpr ⟨hi, hiS⟩
          rw [hzero_univ i hiZ]
          trivial
    have hprod : ∏ i ∈ t, μ (X i ⁻¹' sets i) = ∏ i ∈ tPos, μ (X i ⁻¹' sets i) := by
      rw [← ht_union, Finset.prod_union ht_disj]
      have h1 : ∏ i ∈ tZero, μ (X i ⁻¹' sets i) = 1 := by
        refine Finset.prod_eq_one fun i hi => ?_
        rw [hzero_univ i hi, measure_univ]
      rw [h1, mul_one]
    rw [hinter, hprod]
    let emb : ↥tPos ↪ ↥S :=
      ⟨fun i => ⟨i.val, (Finset.mem_filter.mp i.property).2⟩, fun a b hab =>
        Subtype.ext (congrArg (Subtype.val : ↥S → ι) hab)⟩
    let tSub : Finset ↥S := tPos.attach.map emb
    have hSub_inter : (⋂ i ∈ tPos, X i ⁻¹' sets i) =
        ⋂ j ∈ tSub, X j.val ⁻¹' sets j.val := by
      ext ω
      simp only [Set.mem_iInter, tSub, Finset.mem_map, Finset.mem_attach, true_and, emb]
      constructor
      · rintro h j ⟨i, rfl⟩
        exact h i.val i.property
      · intro h i hi
        exact h ⟨i, (Finset.mem_filter.mp hi).2⟩ ⟨⟨i, hi⟩, rfl⟩
    have hSub_prod : (∏ i ∈ tPos, μ (X i ⁻¹' sets i)) =
        ∏ j ∈ tSub, μ (X j.val ⁻¹' sets j.val) := by
      rw [Finset.prod_map]
      exact (Finset.prod_attach tPos (fun i => μ (X i ⁻¹' sets i))).symm
    rw [hSub_inter, hSub_prod]
    have hS' := (iIndepFun_iff_measure_inter_preimage_eq_mul (μ := μ)
      (f := fun i : ↥S => X i.val)).mp hS
    exact hS' tSub (sets := fun j : ↥S => sets j.val) fun j hj => by
      simp only [tSub, Finset.mem_map, Finset.mem_attach, true_and, emb] at hj
      rcases hj with ⟨i, rfl⟩
      exact hsets i.val (Finset.mem_filter.mp i.property).1
  · push Not at hall
    obtain ⟨i₀, hi₀Z, c₀, hc₀, hnotmem⟩ := hall
    have hi₀t : i₀ ∈ t := (Finset.mem_filter.mp hi₀Z).1
    have hempty : X i₀ ⁻¹' sets i₀ = ∅ := by
      ext ω
      simp [hc₀, hnotmem]
    have hlhs : (⋂ i ∈ t, X i ⁻¹' sets i) = ∅ := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
      refine ⟨i₀, hi₀t, ?_⟩
      rw [hempty]
      exact Set.notMem_empty ω
    have hrhs : ∏ i ∈ t, μ (X i ⁻¹' sets i) = 0 := by
      refine Finset.prod_eq_zero hi₀t ?_
      rw [hempty, measure_empty]
    rw [hlhs, measure_empty, hrhs]

/-- Verify `IN04.Independent` for `REF10.op` from `SlabIndependent μ`. -/
theorem independent_op {μ : Law} (hi : SlabIndependent μ) :
    IN04.Independent (μ : Measure Kernel) REF10.op := by
  intro n q hsep
  let S : Set (Fin n) := {i | (q i).s < (q i).t}
  refine iIndepFun_of_subtype_const (S := S) ?_ ?_
  · classical
    let e : Fin (Fintype.card ↥S) ≃ ↥S := (Fintype.equivFin ↥S).symm
    let p : Fin (Fintype.card ↥S) → Times := fun k =>
      REF10.spanToTimes (q (e k).val) (e k).property
    have hp_sep : ∀ k l : Fin (Fintype.card ↥S), k ≠ l →
        (p k).t ≤ (p l).s ∨ (p l).t ≤ (p k).s := by
      intro k l hkl
      have hne : (e k).val ≠ (e l).val := fun he => hkl (e.injective (Subtype.ext he))
      exact hsep (e k).val (e l).val hne
    have hslab : iIndepFun (fun k => REF10.slabArray (p k)) (μ : Measure Kernel) :=
      hi (Fintype.card ↥S) p hp_sep
    have hcomp : iIndepFun (fun k => REF10.slabOp ∘ REF10.slabArray (p k)) (μ : Measure Kernel) :=
      hslab.comp (fun _ => REF10.slabOp) (fun _ => REF10.measurable_slabOp)
    have hreidx : iIndepFun (fun i : ↥S => REF10.slabOp ∘ REF10.slabArray (p (e.symm i)))
        (μ : Measure Kernel) :=
      hcomp.precomp e.symm.injective
    have heq : (fun i : ↥S => REF10.slabOp ∘ REF10.slabArray (p (e.symm i))) =
        (fun i : ↥S => REF10.op (q i.val)) := by
      funext i K
      simp only [Function.comp_apply, p, Equiv.apply_symm_apply]
      exact (REF10.op_eq_slabOp i.property K).symm
    rwa [heq] at hreidx
  · intro i hiS
    refine ⟨fun f => f.state, ?_⟩
    funext K f
    have hnot : ¬ (q i).s < (q i).t := hiS
    have heq : (q i).s = (q i).t := le_antisymm (q i).le (le_of_not_gt hnot)
    exact REF10.op_eq_state_of_eq heq K f

/-! ### 3. Order preservation (including equal first times `s = r < t`) -/

/-- Pointwise order for `REF10.op` on any kernel satisfying both `PreservesOrder` and
`REF10.SimultaneousGood`. -/
theorem ordered_of_preservesOrder {K : Kernel} (hord : PreservesOrder K)
    (hgood : REF10.SimultaneousGood K) :
    IN04.Ordered REF10.op K := by
  intro s r t hsr hrt f g hfg x
  let q_rt : Times := ⟨r, t, Rat.cast_lt.mpr hrt⟩
  let q_st : Times := ⟨s, t, Rat.cast_lt.mpr (lt_of_le_of_lt hsr hrt)⟩
  have h1 : (REF10.op ⟨r, t, hrt.le⟩ K g).val x = ((REF10.wedgeVal K q_rt g x : ℝ) : EReal) := by
    have hs1 : (⟨r, t, hrt.le⟩ : IN04.Span) = IN04.positiveSpan q_rt := rfl
    rw [hs1, (hgood q_rt g).2.2 x, REF10.wedgeVal_coe_eq_variational]
  have h2 : (REF10.op ⟨s, t, hsr.trans hrt.le⟩ K f).val x =
      ((REF10.wedgeVal K q_st f x : ℝ) : EReal) := by
    have hs2 : (⟨s, t, hsr.trans hrt.le⟩ : IN04.Span) = IN04.positiveSpan q_st := rfl
    rw [hs2, (hgood q_st f).2.2 x, REF10.wedgeVal_coe_eq_variational]
  rw [h1, h2]
  refine EReal.coe_le_coe_iff.mpr ?_
  have hrat : ∀ y : ℚ, REF10.wedgeVal K q_rt g (y : ℝ) ≤ REF10.wedgeVal K q_st f (y : ℝ) := by
    intro y
    rcases hsr.eq_or_lt with rfl | hlt
    · have hdom : ∀ z ∈ (REF10.toSeed g).sites,
          z ∈ (REF10.toSeed f).sites ∧ (REF10.toSeed g).height z ≤ (REF10.toSeed f).height z := by
        intro z hz
        have hle := hfg (z : ℝ)
        rw [REF10.op_eq_state_of_eq rfl K f, IN04.NW.eval_site g ⟨z, hz⟩] at hle
        change (((g.height ⟨z, hz⟩ : ℚ) : ℝ) : EReal) ≤ f.eval (z : ℝ) at hle
        have hne : f.eval (z : ℝ) ≠ ⊥ := by
          intro hbot
          rw [hbot] at hle
          exact EReal.coe_ne_bot _ (le_bot_iff.mp hle)
        have hzf : z ∈ f.sites := (IN04.NW.mem_iff f z).mpr hne
        rw [IN04.NW.eval_site f ⟨z, hzf⟩] at hle
        have hq : g.height ⟨z, hz⟩ ≤ f.height ⟨z, hzf⟩ :=
          Rat.cast_le.mp (EReal.coe_le_coe_iff.mp hle)
        exact ⟨hzf, by simpa [REF10.toSeed_height_mem g hz, REF10.toSeed_height_mem f hzf] using hq⟩
      exact order_same_start K q_st (REF10.toSeed f) (REF10.toSeed g) hdom y
    · let q_sr : Times := ⟨s, r, Rat.cast_lt.mpr hlt⟩
      have hdom : ∀ z ∈ (REF10.toSeed g).sites,
          ((REF10.toSeed g).height z : ℝ) ≤ response K q_sr (REF10.toSeed f) z := by
        intro z hz
        have hle := hfg (z : ℝ)
        have hs0 : (⟨s, r, hsr⟩ : IN04.Span) = IN04.positiveSpan q_sr := rfl
        rw [hs0, (hgood q_sr f).2.2 (z : ℝ), ← REF10.wedgeVal_coe_eq_variational,
          IN04.NW.eval_site g ⟨z, hz⟩] at hle
        have hreal := EReal.coe_le_coe_iff.mp hle
        simpa [REF10.toSeed_height_mem g hz, REF10.wedgeVal_rat] using hreal
      exact hord q_sr q_rt q_st rfl rfl rfl (REF10.toSeed f) (REF10.toSeed g) hdom y
  exact Rat.denseRange_cast.induction_on (p := fun z =>
    REF10.wedgeVal K q_rt g z ≤ REF10.wedgeVal K q_st f z) x
    (isClosed_le (REF10.continuous_wedgeVal K q_rt g) (REF10.continuous_wedgeVal K q_st f)) hrat

/-- Verify `∀ᵐ K ∂μ, IN04.Ordered REF10.op K`. -/
theorem ordered_op {μ DL : Law} (hu : UpperLaw DL) (hw : SameWedges μ DL)
    (hord : ∀ᵐ K ∂(μ : Measure Kernel), PreservesOrder K) :
    ∀ᵐ K ∂(μ : Measure Kernel), IN04.Ordered REF10.op K := by
  filter_upwards [hord, REF10.ae_simultaneousGood_of_sameWedges hu hw] with K hK hgood
  exact ordered_of_preservesOrder hK hgood

/-! ### 4. Vertical shifts (extended from rational targets to all real targets by continuity) -/

/-- Pointwise vertical shift compatibility on any `REF10.SimultaneousGood` kernel. -/
theorem shifts_of_simultaneousGood {K : Kernel}
    (hshift : ∀ (q : Times) (f : Seed) (c y : ℚ),
      response K q (f.raise c) y = response K q f y + (c : ℝ))
    (hgood : REF10.SimultaneousGood K) :
    IN04.Shifts REF10.op K := by
  intro q f c x
  rw [(hgood q (f.raise c)).2.2 x, (hgood q f).2.2 x,
    ← REF10.wedgeVal_coe_eq_variational, ← REF10.wedgeVal_coe_eq_variational, ← EReal.coe_add]
  refine congrArg ((↑) : ℝ → EReal) ?_
  have hrat : ∀ y : ℚ,
      REF10.wedgeVal K q (f.raise c) (y : ℝ) = REF10.wedgeVal K q f (y : ℝ) + (c : ℝ) := by
    intro y
    have h1 : response K q (REF10.toSeed (f.raise c)) y =
        response K q ((REF10.toSeed f).raise c) y := by
      unfold response
      refine Finset.sup'_congr f.ne rfl fun i hi => ?_
      rw [REF10.toSeed_raise_height_mem f c hi]
    simpa [REF10.wedgeVal_rat, h1] using hshift q (REF10.toSeed f) c y
  exact Rat.denseRange_cast.induction_on (p := fun z =>
    REF10.wedgeVal K q (f.raise c) z = REF10.wedgeVal K q f z + (c : ℝ)) x
    (isClosed_eq (REF10.continuous_wedgeVal K q (f.raise c))
      ((REF10.continuous_wedgeVal K q f).add continuous_const)) hrat

/-- Verify `∀ᵐ K ∂μ, IN04.Shifts REF10.op K`. -/
theorem shifts_op {μ DL : Law} (hu : UpperLaw DL) (hw : SameWedges μ DL)
    (hshift : ∀ (K : Kernel) (q : Times) (f : Seed) (c y : ℚ),
      response K q (f.raise c) y = response K q f y + (c : ℝ)) :
    ∀ᵐ K ∂(μ : Measure Kernel), IN04.Shifts REF10.op K := by
  filter_upwards [REF10.ae_simultaneousGood_of_sameWedges hu hw] with K hgood
  exact shifts_of_simultaneousGood (hshift K) hgood

/-! ### 5. Assembling `IN04.Hypotheses` -/

/-- Assemble all five fields of `IN04.Hypotheses DL μ REF10.op`. -/
theorem hypotheses_op {μ DL : Law}
    (ht : TranslationInvariant DL) (hu : UpperLaw DL)
    (hi : SlabIndependent μ)
    (hord : ∀ᵐ K ∂(μ : Measure Kernel), PreservesOrder K)
    (hshift : ∀ (K : Kernel) (q : Times) (f : Seed) (c y : ℚ),
      response K q (f.raise c) y = response K q f y + (c : ℝ))
    (hw : SameWedges μ DL) :
    IN04.Hypotheses DL (μ : Measure Kernel) REF10.op where
  random := REF10.measurable_op
  marginal := marginal_op ht hu hw
  independent := independent_op hi
  order := ordered_op hu hw hord
  shifts := shifts_op hu hw hshift

/-! ### 6. One-point seed recovery, density of rational interior pairs, and `μ = DL` -/

/-- A singleton narrow-wedge seed at rational site `x₀` with height `0`. -/
def singleSeed (x₀ : ℚ) : IN04.NW where
  sites := {x₀}
  ne := Finset.singleton_nonempty x₀
  height := fun _ => 0

theorem variational_singleSeed (K : Kernel) (q : Times) (x₀ : ℚ) (x : ℝ) :
    IN04.variational K q (singleSeed x₀) x = ((q.sectionAt K (x₀ : ℝ) x : ℝ) : EReal) := by
  rw [← REF10.wedgeVal_coe_eq_variational]
  refine congrArg ((↑) : ℝ → EReal) ?_
  unfold REF10.wedgeVal wedgeOut singleSeed REF10.toSeed
  simp

/-- The set of rational interior pairs is dense in `Domain = {((s, x), (t, y)) | s < t}`. -/
theorem dense_rational_domain :
    Dense {p : Domain | ∃ (q : Times) (x y : ℚ),
      p = ⟨(((q.s : ℝ), (x : ℝ)), ((q.t : ℝ), (y : ℝ))), q.lt⟩} := by
  rw [Metric.dense_iff]
  intro p r hr
  rcases p with ⟨⟨⟨s, x⟩, ⟨t, y⟩⟩, hst⟩
  change s < t at hst
  let δ : ℝ := min r ((t - s) / 2)
  have hδ : 0 < δ := lt_min hr (by linarith)
  obtain ⟨sq, hsq1, hsq2⟩ := exists_rat_btwn (show s - δ < s + δ by linarith)
  obtain ⟨xq, hxq1, hxq2⟩ := exists_rat_btwn (show x - δ < x + δ by linarith)
  obtain ⟨tq, htq1, htq2⟩ := exists_rat_btwn (show t - δ < t + δ by linarith)
  obtain ⟨yq, hyq1, hyq2⟩ := exists_rat_btwn (show y - δ < y + δ by linarith)
  have hδ2 : δ ≤ (t - s) / 2 := min_le_right _ _
  have hqlt : (sq : ℝ) < (tq : ℝ) := by linarith
  let q : Times := ⟨sq, tq, hqlt⟩
  let pq : Domain := ⟨(((q.s : ℝ), (xq : ℝ)), ((q.t : ℝ), (yq : ℝ))), q.lt⟩
  refine ⟨pq, ?_, ⟨q, xq, yq, rfl⟩⟩
  rw [Metric.mem_ball, Subtype.dist_eq]
  have hδr : δ ≤ r := min_le_left _ _
  have hds : dist (sq : ℝ) s < r := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hdx : dist (xq : ℝ) x < r := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hdt : dist (tq : ℝ) t < r := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hdy : dist (yq : ℝ) y < r := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  simp only [pq, q, Prod.dist_eq, max_lt_iff]
  exact ⟨⟨hds, hdx⟩, ⟨hdt, hdy⟩⟩

/-- Two continuous kernels agreeing on all rational interior pairs are equal. -/
theorem kernel_eq_of_eq_on_rationals {K₁ K₂ : Kernel}
    (h : ∀ (q : Times) (x y : ℚ), q.sectionAt K₁ (x : ℝ) (y : ℝ) = q.sectionAt K₂ (x : ℝ) (y : ℝ)) :
    K₁ = K₂ := by
  have hsub : {p : Domain | ∃ (q : Times) (x y : ℚ),
      p = ⟨(((q.s : ℝ), (x : ℝ)), ((q.t : ℝ), (y : ℝ))), q.lt⟩} ⊆ {p | K₁ p = K₂ p} := by
    rintro _ ⟨q, x, y, rfl⟩
    exact h q x y
  have hcl : IsClosed {p : Domain | K₁ p = K₂ p} := isClosed_eq K₁.continuous K₂.continuous
  have huniv : (Set.univ : Set Domain) ⊆ {p | K₁ p = K₂ p} := by
    rw [← dense_rational_domain.closure_eq]
    exact closure_minimal hsub hcl
  exact ContinuousMap.ext fun p => huniv (Set.mem_univ p)

/-- From a single common `IN04.Realization` and `SimultaneousGood`, recover `K = L K` almost
surely and deduce equality of the joint kernel laws `μ = DL`. -/
theorem law_eq_of_realization {μ DL : Law}
    (hgood : ∀ᵐ K ∂(μ : Measure Kernel), REF10.SimultaneousGood K)
    (hreal : IN04.Realization DL (μ : Measure Kernel) REF10.op) :
    μ = DL := by
  obtain ⟨L, _, hLmap, hLae⟩ := hreal
  have hae_eq : (id : Kernel → Kernel) =ᵐ[(μ : Measure Kernel)] L := by
    filter_upwards [hgood, hLae] with K hKg hKL
    refine kernel_eq_of_eq_on_rationals fun q x y => ?_
    have h1 := (hKg q (singleSeed x)).2.2 (y : ℝ)
    have h2 := hKL q (singleSeed x) (y : ℝ)
    have h3 : IN04.variational K q (singleSeed x) (y : ℝ) =
        IN04.variational (L K) q (singleSeed x) (y : ℝ) := h1.symm.trans h2
    rw [variational_singleSeed, variational_singleSeed] at h3
    exact EReal.coe_injective h3
  have hmeas : (μ : Measure Kernel) = (DL : Measure Kernel) := by
    calc (μ : Measure Kernel)
        = (μ : Measure Kernel).map id := Measure.map_id.symm
      _ = (μ : Measure Kernel).map L := Measure.map_congr hae_eq
      _ = (DL : Measure Kernel) := hLmap
  exact Subtype.ext hmeas

/-! ### 7. General characterization theorems -/

/-- General DZ characterization for any translation-invariant reference law with `UpperLaw DL`. -/
theorem characterization_of_upperLaw {DL : Law}
    (ht : TranslationInvariant DL) (hu : UpperLaw DL) (dz : IN04.Source DL) :
    Characterization DL := by
  intro μ hi hord hshift hw
  have hyp := hypotheses_op ht hu hi hord hshift hw
  have hreal := dz (μ : Measure Kernel) REF10.op hyp
  exact law_eq_of_realization (REF10.ae_simultaneousGood_of_sameWedges hu hw) hreal

/-- General DZ characterization from `ReferenceBoxes DL`. -/
theorem characterization_of_boxes {DL : Law}
    (ht : TranslationInvariant DL) (hb : ReferenceBoxes DL) (dz : IN04.Source DL) :
    Characterization DL :=
  characterization_of_upperLaw ht hb.dyadic.upperLaw dz

/-- General DZ characterization from `UniformReferenceBoxes DL`. -/
theorem characterization_of_uniformBoxes {DL : Law}
    (ht : TranslationInvariant DL) (hb : UniformReferenceBoxes DL) (dz : IN04.Source DL) :
    Characterization DL :=
  characterization_of_boxes ht hb.boxes dz

/-- Specialization of `IN04.Hypotheses` to the DOV reference law `REF01.DL dov` using
`REF01.reference dov` and `REF02.upper dov`. -/
theorem hypotheses_op_DL {A : IN02.SheetLaw} (dov : IN02.Source A) {μ : Law}
    (hi : SlabIndependent μ)
    (hord : ∀ᵐ K ∂(μ : Measure Kernel), PreservesOrder K)
    (hshift : ∀ (K : Kernel) (q : Times) (f : Seed) (c y : ℚ),
      response K q (f.raise c) y = response K q f y + (c : ℝ))
    (hw : SameWedges μ (REF01.DL dov)) :
    IN04.Hypotheses (REF01.DL dov) (μ : Measure Kernel) REF10.op :=
  hypotheses_op (REF01.reference dov).1 (REF02.upper dov) hi hord hshift hw

/-- Specialization hook from an explicit `UniformReferenceBoxes` premise. -/
theorem characterization_reference_of_boxes {A : IN02.SheetLaw} (dov : IN02.Source A)
    (hboxes : UniformReferenceBoxes (REF01.DL dov))
    (dz : IN04.Source (REF01.DL dov)) :
    Characterization (REF01.DL dov) :=
  characterization_of_uniformBoxes (REF01.reference dov).1 hboxes dz

/-- Full DZ characterization specialized to the DOV reference law `REF01.DL dov` using
`REF01.reference dov` and `REF02.uniform dov`. -/
theorem characterization_reference {A : IN02.SheetLaw} (dov : IN02.Source A)
    (dz : IN04.Source (REF01.DL dov)) :
    Characterization (REF01.DL dov) :=
  characterization_reference_of_boxes dov (REF02.uniform dov) dz

end KSZ.Work.REF11

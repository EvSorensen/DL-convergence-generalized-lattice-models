import KSZ.Work.CMP08
import KSZ.ConnectorIndep

/-!
# Comparing clipped readings at two radii (§6.2, two slopes)

Use one Brownian input and the original kernel at both radii. By the one-site
identification in CMP-08 these are exactly the required slope laws. No choice
of conditional laws of the section copies enters this coupling.

* `coupling_spec` gives both marginals, the law and independence of the
  additional increments, and the exact disagreement event for all 1 ≤ R ≤ T.
* `doubling` supplies the `Doubling` field of `RadiusData` for CMP-13 with
  the same constants as the finite-family estimates from CMP-08.
* `doubling_of_bound` and `comparison` isolate the weaker assumptions
  sufficient for the single-site sequence alone.
* `extend_tilt` and `decay` cover the manuscript's comparison for radii
  with ratio at most two, including the final step between dyadic radii.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal
noncomputable section
namespace KSZ.Work.CMP09
open KSZ.SectionCopies KSZ.Work.CMP08 KSZ.Endpoints

/-! ### The interior path and the two exterior increments -/

section Increments

variable {W : ProfileLaw} {R T : ℝ}

/-- The two new increments have the signs of the adjacent increments.
In particular, the left one runs from y − T to y − R. -/
theorem extra_eq (h : Duration) (hR : 1 ≤ R) (hT : 1 ≤ T) (y : ℝ) (p : LocalSample) :
    extra (readingAt h hR y p, readingAt h hT y p) =
      outside (y-T) (y-R) (y+R) (y+T) p.1 := by
  ext <;> simp only [extra, adjacent, readingAt, reading, outside, Prod.fst_sub, Prod.snd_sub] <;>
    ring

/-- Only increments of the path inside the small interval and the section are needed.
The path here is measured relative to its left endpoint. -/
private def fromInside (hR : 1 ≤ R) (y : ℝ)
    (p : (ℝ → ℝ) × SectionCopies.Path R) : SlopeSample :=
  (p.1 y - p.1 (y-R), p.1 (y+R) - p.1 y,
    observe hR (fun w => p.1 (y+w) - p.1 y) p.2)

private theorem fromInside_meas (hR : 1 ≤ R) (y : ℝ) :
    Measurable (fromInside hR y) := by
  have he (x : ℝ) : Measurable (fun p : (ℝ → ℝ) × SectionCopies.Path R => p.1 x) :=
    (measurable_pi_apply x).comp measurable_fst
  exact ((he y).sub (he (y-R))).prodMk (((he (y+R)).sub (he y)).prodMk
    ((observe_meas hR).comp ((Measurable.of_eval (fun w : ℝ =>
      (he (y+w)).sub (he y))).prodMk measurable_snd)))

private theorem fromInside_eq (h : Duration) (hR : 1 ≤ R) (y : ℝ) (p : LocalSample) :
    fromInside hR y (inside (y-R) (y+R) p.1, sectionPath R y (h,p.2)) = readingAt h hR y p := by
  have he (x z : ℝ) (hx : x ∈ Icc (y-R) (y+R)) (hz : z ∈ Icc (y-R) (y+R)) :
      inside (y-R) (y+R) p.1 x - inside (y-R) (y+R) p.1 z = p.1 x - p.1 z := by
    rw [inside, ite_eq_left hx, inside, ite_eq_left hz, sub_sub_sub_cancel_right]
  have hy : y ∈ Icc (y-R) (y+R) := by constructor <;> linarith
  have hle : y-R ≤ y+R := hy.1.trans hy.2
  have hw (w : Segment R) : y + w ∈ Icc (y-R) (y+R) := by
    constructor <;> linarith [w.property.1, w.property.2]
  simp only [fromInside, readingAt, reading, observe, he _ _ hy (left_mem_Icc.mpr hle),
    he _ _ (right_mem_Icc.mpr hle) hy, he _ _ (hw _) hy]

/-- At every center the extra increments are independent of the complete
smaller reading, including its response. No invariance of the kernel is required. -/
theorem extra_indep (hw : TwoSided W) (μ : Law) (h : Duration) (hR : 1 ≤ R) (hT : 1 ≤ T)
    (hle : R ≤ T) (y : ℝ) :
    IndepFun (readingAt h hR y)
      (fun p => extra (readingAt h hR y p, readingAt h hT y p)) (Window.inputLaw W μ) := by
  have ho := outside_indep hw (l := y-T) (a := y-R) (b := y+R) (r := y+T)
    (by linarith) (by linarith) (by linarith)
  have hm : Measurable (fun K => sectionPath R y (h,K)) :=
    (sectionPath R y).continuous.measurable.comp (measurable_const.prodMk measurable_id)
  have hk : IndepFun (fun _ : Kernel => ()) (fun K => sectionPath R y (h,K)) (μ : Measure Kernel) :=
    indepFun_const_left () _
  have hi := (indep_join ho hk (measurable_outside _ _ _ _) (measurable_inside _ _)
    measurable_const hm).comp measurable_fst (fromInside_meas hR y)
  simp only [extra_eq]
  simp only [Function.comp_def, fromInside_eq] at hi
  exact hi.symm

/-- Each new increment has variance twice the added length. -/
theorem extra_law (hw : TwoSided W) (μ : Law) (h : Duration) (hR : 1 ≤ R) (hT : 1 ≤ T)
    (hle : R ≤ T) (y : ℝ) :
    MeasurePreserving (fun p => extra (readingAt h hR y p, readingAt h hT y p))
      (Window.inputLaw W μ) (incrementPair (T-R)) := by
  simp only [extra_eq]
  have ho : MeasurePreserving (outside (y-T) (y-R) (y+R) (y+T))
      (W : Measure Profile) (incrementPair (T-R)) := by
    refine ⟨measurable_outside _ _ _ _, ?_⟩
    rcases hle.eq_or_lt with rfl | hlt
    · have he : outside (y-R) (y-R) (y+R) (y+R) = fun _ => (0,0) := by
        funext B
        simp [outside]
      rw [he, Measure.map_const, measure_univ, one_smul]
      simp [incrementPair, Measure.dirac_prod_dirac]
    · exact outside_law hw (by ring) (by linarith) (by ring) (by linarith)
  exact ho.comp measurePreserving_fst

end Increments

/-! ### The joint law and its dyadic specialization -/

/-- Joint law of two slope samples measured on a common probability space. -/
def jointLaw {Ω : Type} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (X Y : Ω → SlopeSample) : ProbabilityMeasure CoupledSample :=
  P.map (fun ω => (X ω, Y ω))

/-- The joint law preserves both marginals, the law and independence of the
outer increments and the exact disagreement probability of the two responses. -/
theorem jointLaw_spec {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    {X Y : Ω → SlopeSample} {A B : SlopeLaw} {L : ℝ}
    (hx : MeasurePreserving X (P : Measure Ω) (A : Measure SlopeSample))
    (hy : MeasurePreserving Y (P : Measure Ω) (B : Measure SlopeSample))
    (hz : MeasurePreserving (fun ω => extra (X ω, Y ω)) (P : Measure Ω) (incrementPair L))
    (hi : IndepFun X (fun ω => extra (X ω, Y ω)) (P : Measure Ω)) :
    let π := (jointLaw P X Y : Measure CoupledSample)
    MeasurePreserving Prod.fst π (A : Measure SlopeSample) ∧
    MeasurePreserving Prod.snd π (B : Measure SlopeSample) ∧
    MeasurePreserving extra π (incrementPair L) ∧
    IndepFun Prod.fst extra π ∧
    π {w | w.1.2.2 ≠ w.2.2.2} = (P : Measure Ω) {ω | (X ω).2.2 ≠ (Y ω).2.2} := by
  have hm := hx.measurable.prodMk hy.measurable
  refine ⟨⟨measurable_fst, ?_⟩, ⟨measurable_snd, ?_⟩, ⟨extra_meas, ?_⟩, ?_, ?_⟩
  · rw [jointLaw, ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_fst hm]
    exact hx.map_eq
  · rw [jointLaw, ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_snd hm]
    exact hy.map_eq
  · rw [jointLaw, ProbabilityMeasure.toMeasure_map, Measure.map_map extra_meas hm]
    exact hz.map_eq
  · rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      extra_meas.aemeasurable, jointLaw, ProbabilityMeasure.toMeasure_map,
      Measure.map_map (measurable_fst.prodMk extra_meas) hm,
      Measure.map_map measurable_fst hm, Measure.map_map extra_meas hm]
    exact hi.map_prod_eq_prod_map_map hx.measurable.aemeasurable hz.measurable.aemeasurable
  · rw [jointLaw, ProbabilityMeasure.toMeasure_map, Measure.map_apply hm]
    · rfl
    · exact (measurableSet_eq_fun measurable_fst.snd.snd measurable_snd.snd.snd).compl

section Coupling
variable {W : ProfileLaw} {μ : Law} {R T r C : ℝ} {K : ℝ≥0}

/-- Read both radii on the same Brownian input and the same original kernel. -/
def coupling (W : ProfileLaw) (μ : Law) (h : Duration) (hR : 1 ≤ R) (hT : 1 ≤ T) :
    ProbabilityMeasure CoupledSample :=
  jointLaw (Window.inputs W μ) (readingAt h hR 0) (readingAt h hT 0)

/-- At the origin both marginals are canonical by definition. For any two
ordered radii the added increments are independent of the smaller sample.
The disagreement event has exactly its probability on the original input. -/
theorem coupling_spec (hw : TwoSided W) (μ : Law) (h : Duration)
    (hR : 1 ≤ R) (hT : 1 ≤ T) (hle : R ≤ T) :
    let π := (coupling W μ h hR hT : Measure CoupledSample)
    MeasurePreserving Prod.fst π (siteLaw W μ h hR : Measure SlopeSample) ∧
    MeasurePreserving Prod.snd π (siteLaw W μ h hT : Measure SlopeSample) ∧
    MeasurePreserving extra π (incrementPair (T-R)) ∧
    IndepFun Prod.fst extra π ∧
    π {w | w.1.2.2 ≠ w.2.2.2} =
      Window.inputLaw W μ {p | (readingAt h hR 0 p).2.2 ≠ (readingAt h hT 0 p).2.2} := by
  have hm {U : ℝ} (hu : 1 ≤ U) :
      MeasurePreserving (readingAt h hu 0) (Window.inputLaw W μ)
        (siteLaw W μ h hu : Measure SlopeSample) := ⟨readingAt_meas h hu 0, rfl⟩
  exact jointLaw_spec (P := Window.inputs W μ) (hm hR) (hm hT)
    (extra_law hw μ h hR hT hle 0) (extra_indep hw μ h hR hT hle 0)

/-- A bound on the discrepancy of the two original readings is all that
remains for the doubled-radius interface. -/
theorem nested_of_error (hw : TwoSided W) (h : Duration) (hR : 1 ≤ R) (hT : 1 ≤ T)
    (ht : T = 2*R)
    (he : Window.inputLaw W μ {p | (readingAt h hR 0 p).2.2 ≠ (readingAt h hT 0 p).2.2} ≤
      ENNReal.ofReal (slopeError R r C)) :
    NestedRadii R (siteLaw W μ h hR) (siteLaw W μ h hT) (slopeError R r C) := by
  obtain ⟨hx, hy, hz, hi, hm⟩ := coupling_spec hw μ h hR hT (by linarith)
  rw [show T-R = R by linarith] at hz
  refine ⟨coupling W μ h hR hT, hx, hy, hz, hi, ?_⟩
  exact ENNReal.toReal_le_of_le_ofReal (by unfold slopeError; positivity) (hm.le.trans he)

/-- Consecutive radii of the sequence used by the first-radius switching law. -/
theorem nested (hw : TwoSided W) (H : Estimates W μ K r C)
    (h : Duration) (hR : 1 ≤ slopeRadius h) (n : ℕ) :
    NestedRadii (growRadius h n) (dyadic W μ h hR n) (dyadic W μ h hR (n+1))
      (slopeError (growRadius h n) r C) := by
  have hn := grow_one hR n
  have ht := grow_succ h n
  exact nested_of_error hw h hn (grow_one hR (n+1)) ht
    (H.pair_error h 0 _ _ hn (grow_one hR (n+1)) (by linarith))

/-- The doubling component of `RadiusData`, with exactly the constants
and site laws in the CMP-08 finite-family estimates. -/
theorem doubling (hw : TwoSided W) (H : Estimates W μ K r C)
    (h : Duration) (hR : 1 ≤ slopeRadius h) :
    Doubling h r C (dyadic W μ h hR) :=
  ⟨zero_lt_one.trans_le hR, H.dyadic_response h hR, nested hw H h hR⟩

end Coupling

/-! ### Doubling directly from the control estimate -/

/-- Uniform in the duration and in all laws satisfying the same control bound.
This single-site statement needs neither translation invariance nor (T4).
Use `doubling` when the constants must match a finite-family construction. -/
theorem doubling_of_bound {A b : ℝ} (hA : 0 < A) (hb : 0 < b) :
    ∃ r C : ℝ, 0 < r ∧ 1 ≤ C ∧
      ∀ {W : ProfileLaw} {μ : Law} {K : ℝ≥0}, TwoSided W →
        CMP07.Bound (Window.inputLaw W μ) K A b →
        ∀ (h : Duration) (hR : 1 ≤ slopeRadius h), Doubling h r C (dyadic W μ h hR) := by
  -- The second summand bounds each original half-window failure.
  -- We can discard the first since both readings use the original kernel.
  obtain ⟨r, C, hr, hC, loss, hm⟩ := CMP08.constants hA hb hA hb
  refine ⟨r, C, hr, hC, ?_⟩
  intro W μ K hw H h hR
  refine ⟨zero_lt_one.trans_le hR, fun n => responseWindow hw H hm h (grow_one hR n), ?_⟩
  intro n
  have hn := grow_one hR n
  have ht := grow_succ h n
  refine nested_of_error hw h hn (grow_one hR (n+1)) ht ?_
  exact (reading_disagreement H hA hb h 0 hn (grow_one hR (n+1)) (by linarith)).trans
    ((mul_le_mul_right le_add_self _).trans (loss _ hn))

/-- The candidate and reference can use a common bidisc already from the
fixed-cut lattice estimate and DOV input, before constructing any strip copies. -/
theorem comparison {q : Model.Rule} {s : Model.Scales} {e : Model.Environment}
    {D b : ℝ} {μ : Law} {φ : ℕ → ℕ} (hg : CMP07.GridBoxes q s e D b) (hD : 0 < D)
    (hb : 0 < b) (hφ : StrictMono φ) (hl : Tendsto (Model.laws q s e ∘ φ) atTop (𝓝 μ))
    {S : IN02.SheetLaw} (dov : IN02.Source S) {W : ProfileLaw} (hw : TwoSided W) :
    ∃ r C : ℝ, 0 < r ∧ 1 ≤ C ∧ ∀ (h : Duration) (hR : 1 ≤ slopeRadius h),
      Doubling h r C (dyadic W μ h hR) ∧ Doubling h r C (dyadic W (REF01.DL dov) h hR) := by
  obtain ⟨A, c, hA, hc, H, H'⟩ := CMP07.comparison hg hD hb hφ hl dov hw 0
  obtain ⟨r, C, hr, hC, hd⟩ := doubling_of_bound hA hc
  exact ⟨r, C, hr, hC, fun h hR => ⟨hd hw H h hR, hd hw H' h hR⟩⟩

/-! ### Changing the radius of the Brownian tilt -/

section Tilt

private theorem outer_factor (R T : ℝ) (p q : ℂ) (w : CoupledSample) :
    brownTilt T p q (adjacent w.2) * responseTilt p q w.1 =
      tiltWeight R p q w.1 * brownTilt (T-R) p q (extra w) := by
  unfold brownTilt responseTilt tiltWeight
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [extra, adjacent, Prod.fst_sub, Prod.snd_sub]
  push_cast
  ring

private theorem integral_of_law {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {μ : Measure Ω} {ν : Measure X} {x : Ω → X} {f : X → ℂ}
    (hx : MeasurePreserving x μ ν) (hf : Measurable f) :
    (∫ w, f (x w) ∂μ) = ∫ y, f y ∂ν := by
  rw [← hx.map_eq]
  exact (integral_map hx.measurable.aemeasurable hf.aestronglyMeasurable).symm

variable {W : ProfileLaw} (hw : TwoSided W) (μ : Law) (h : Duration) {R T : ℝ}
  (hR : 1 ≤ R) (hT : 1 ≤ T) (hle : R ≤ T) (p q : ℂ)
include hw hle

/-- Extending the Brownian tilt leaves the smaller transform unchanged. -/
theorem extend_tilt :
    (∫ w, brownTilt T p q (adjacent w.2) * responseTilt p q w.1
      ∂(coupling W μ h hR hT : Measure CoupledSample)) =
      localTransform R (siteLaw W μ h hR) p q := by
  obtain ⟨hx, _, hz, hi, _⟩ := coupling_spec hw μ h hR hT hle
  have hn : (∫ z, brownTilt (T-R) p q z ∂incrementPair (T-R)) = 1 := by
    rcases (sub_nonneg.mpr hle).eq_or_lt with he | hp
    · rw [← he]
      simp [incrementPair, gaussianReal_zero_var, Measure.dirac_prod_dirac, brownTilt]
    · exact brownTilt_integral hp p q
  simp_rw [outer_factor R]
  have he : IndepFun (fun w => tiltWeight R p q w.1) (fun w => brownTilt (T-R) p q (extra w))
      (coupling W μ h hR hT : Measure CoupledSample) :=
    hi.comp (tiltWeight_meas R p q) (brownTilt_meas (T-R) p q)
  rw [he.integral_fun_mul_eq_mul_integral
      ((tiltWeight_meas _ _ _).comp measurable_fst).aestronglyMeasurable
      ((brownTilt_meas _ _ _).comp extra_meas).aestronglyMeasurable,
    integral_of_law hx (tiltWeight_meas _ _ _), integral_of_law hz (brownTilt_meas _ _ _),
    hn, mul_one, localTransform]

/-- With the larger response, the same tilt gives the larger transform. -/
theorem larger_tilt :
    (∫ w, brownTilt T p q (adjacent w.2) * responseTilt p q w.2
      ∂(coupling W μ h hR hT : Measure CoupledSample)) =
      localTransform T (siteLaw W μ h hT) p q := by
  simp_rw [← tiltWeight_eq]
  exact integral_of_law (coupling_spec hw μ h hR hT hle).2.1 (tiltWeight_meas _ _ _)

end Tilt

/-- The comparison step of the two-slopes lemma at every ratio between
one and two. The larger tilt has a fourth-moment cost at scale T/2 ≤ R. -/
theorem decay {W : ProfileLaw} {μ : Law} {K : ℝ≥0} {r C : ℝ}
    (hw : TwoSided W) (H : Estimates W μ K r C) (h : Duration) {R T : ℝ}
    (hR : 1 ≤ R) (hT : 1 ≤ T) (hle : R ≤ T) (hup : T ≤ 2*R)
    {p q : ℂ} (hp : ‖p‖ < r) (hq : ‖q‖ < r) :
    ‖localTransform R (siteLaw W μ h hR) p q - localTransform T (siteLaw W μ h hT) p q‖ ≤
      2*C^2 * Real.exp (-(3*r^2)*R) := by
  obtain ⟨hx, hy, _, _, hm⟩ := coupling_spec hw μ h hR hT hle
  have hC := zero_le_one.trans H.size
  have hl := H.response h R hR
  have hu := H.response h T hT
  have hz := brown_fourth (show 0 < T/2 by linarith) hp hq (le_refl (3*r^2))
  rw [show 2*(T/2) = T by ring] at hz
  have hf := (hl.fourth hp hq hC).transport hx
  have hg := (hu.fourth hp hq hC).transport hy
  have he : (coupling W μ h hR hT : Measure CoupledSample).real
      {w | w.1.2.2 ≠ w.2.2.2} ≤ slopeError R r C :=
    ENNReal.toReal_le_of_le_ofReal (by unfold slopeError; positivity)
      (hm.le.trans (H.pair_error h 0 R T hR hT hle))
  rw [← extend_tilt hw μ h hR hT hle p q, ← larger_tilt hw μ h hR hT hle p q]
  refine (radius_comparison (hz.transport (hu.normal.comp hy)) hf hg he ?_).trans ?_
  · intro w hw'
    have hw'' : w.1.2.2 = w.2.2.2 := not_not.mp hw'
    simp only [Function.comp_apply, responseTilt, hw'']
  · have hs : slopeError R r C = (C * Real.exp (-2*(3*r^2)*R))^2 := by
      rw [slopeError, mul_pow, sq (Real.exp _), ← Real.exp_add]
      ring_nf
    rw [hs, Real.sqrt_sq (by positivity)]
    calc
      _ ≤ Real.exp (3*r^2*R) * (C+C) * (C * Real.exp (-2*(3*r^2)*R)) := by
        gcongr
        linarith
      _ = _ := by
        rw [show -(3*r^2)*R = 3*r^2*R + (-2*(3*r^2)*R) by ring, Real.exp_add]
        ring

end KSZ.Work.CMP09

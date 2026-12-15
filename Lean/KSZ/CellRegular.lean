import KSZ.Counting

/-!
# Regularity of contact cells

With a continuous short-step output, the compact witness set lets us
express the original pin event as a measurable set. The uniform pin
length bound then gives integrability both jointly and on each section.
The two necessary contact probabilities only use the law of the input's
first coordinate.
-/

open MeasureTheory Set Filter
noncomputable section
namespace KSZ.CellData


variable (d : CellData)

/-- The contact constraints are intersections of closed conditions before
substituting the measurable cell selector. No measurability assumption on
the spatial test sets A and J is needed. -/
theorem lowerEvent_meas : MeasurableSet {p : PairSample |
    ∀ z ∈ d.A, p.1 z - p.1 d.x - (p.2 z - p.2 d.x) ≤ 13*d.η} := by
  apply IsClosed.measurableSet
  simp only [ofPred_forall]
  exact isClosed_iInter fun z => isClosed_iInter fun _ => isClosed_le
    (((continuous_fst.eval continuous_const).sub (continuous_fst.eval continuous_const)).sub
      ((continuous_snd.eval continuous_const).sub (continuous_snd.eval continuous_const)))
      continuous_const

theorem upperEvent_meas (hy : Measurable (fun U : Profile => (d.y U).val)) :
    MeasurableSet d.upperEvent := by
  let S := {p : PairSample × ℝ |
    ∀ z ∈ d.J, p.1.1 p.2 + (p.1.2 z - p.1.2 d.x) ≤ p.1.1 z + 12*d.η}
  have hc : IsClosed S := by
    simp only [S, ofPred_forall]
    exact isClosed_iInter fun z => isClosed_iInter fun _ => isClosed_le
      ((continuous_fst.fst.eval continuous_snd).add
        ((continuous_fst.snd.eval continuous_const).sub (continuous_fst.snd.eval continuous_const)))
      ((continuous_fst.fst.eval continuous_const).add continuous_const)
  exact hc.measurableSet.preimage
    (show Measurable (fun p : PairSample => (p, (d.y p.1).val)) from
      measurable_id.prodMk (hy.comp measurable_fst))

private theorem sections (V W : ProfileLaw)
    (hm : (d.input : Measure LocalSample).map Prod.fst = (W : Measure Profile))
    (A : Set PairSample) (hA : MeasurableSet A) :
    let g (v : Profile) := (d.input : Measure LocalSample).real {ω | (v, ω.1) ∈ A}
    Integrable g (V : Measure Profile) ∧
      (∫ v, g v ∂(V : Measure Profile)) =
        ((V : Measure Profile).prod (W : Measure Profile)).real A := by
  let f : PairSample → ℝ := A.indicator 1
  have hi : Integrable f ((V : Measure Profile).prod (W : Measure Profile)) :=
    (integrable_const _).indicator hA
  have he : (fun v : Profile => (d.input : Measure LocalSample).real {ω | (v, ω.1) ∈ A}) =
      fun v => ∫ w, f (v,w) ∂(W : Measure Profile) := by
    funext v
    have hp : MeasurableSet (Prod.mk v ⁻¹' A) :=
      hA.preimage (measurable_const.prodMk measurable_id)
    have hI := integral_indicator_one (μ := (W : Measure Profile)) hp
    have hx : (fun w => f (v,w)) = (Prod.mk v ⁻¹' A).indicator (1 : Profile → ℝ) := by
      funext w
      by_cases h : (v,w) ∈ A <;> simp [f,h]
    rw [hx, hI]
    unfold Measure.real
    rw [← hm, Measure.map_apply measurable_fst hp]
    rfl
  dsimp only
  rw [he]
  refine ⟨hi.integral_prod_left, ?_⟩
  rw [← integral_prod f hi]
  exact integral_indicator_one hA

theorem upper_eq {W : ProfileLaw}
    (hm : (d.input : Measure LocalSample).map Prod.fst = (W : Measure Profile))
    (hy : Measurable (fun U : Profile => (d.y U).val)) :
    d.upper = ((d.right : Measure Profile).prod (W : Measure Profile)).real d.upperEvent :=
  (d.sections d.right W hm _ (d.upperEvent_meas hy)).2

theorem lower_eq {W : ProfileLaw}
    (hm : (d.input : Measure LocalSample).map Prod.fst = (W : Measure Profile)) :
    d.lower = ((d.left : Measure Profile).prod (W : Measure Profile)).real
      {p | ∀ z ∈ d.A, p.1 z - p.1 d.x - (p.2 z - p.2 d.x) ≤ 13*d.η} :=
  (d.sections d.left W hm _ d.lowerEvent_meas).2

/-- Project over a compact witness. Exhausting the one strict condition by
closed inequalities gives a countable union of closed projections. -/
private theorem compact_witness {X T : Type*} [TopologicalSpace X] [TopologicalSpace T]
    [MeasurableSpace X] [OpensMeasurableSpace X] [CompactSpace T]
    (P : X → T → Prop) (f : X × T → ℝ) (c : ℝ)
    (hp : IsClosed {p : X × T | P p.1 p.2}) (hf : Continuous f) :
    MeasurableSet {x | ∃ t, P x t ∧ f (x,t) < c} := by
  let S (n : ℕ) := {p : X × T | P p.1 p.2 ∧ f p ≤ c - 1 / ((n : ℝ)+1)}
  have he : {x | ∃ t, P x t ∧ f (x,t) < c} = ⋃ n, Prod.fst '' S n := by
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨t, ht, h⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
      exact ⟨n, (x,t), ⟨ht, by linarith⟩, rfl⟩
    · rintro ⟨n, ⟨x,t⟩, ⟨ht, h⟩, rfl⟩
      exact ⟨t, ht, h.trans_lt (sub_lt_self _ (by positivity))⟩
  rw [he]
  apply MeasurableSet.iUnion
  intro n
  have hc : IsClosed (S n) := hp.inter (isClosed_le hf continuous_const)
  exact (isClosedMap_fst_of_compactSpace _ hc).measurableSet

/-- Four paths (L,U,B,Y), the cell selector, the shift and the pin. -/
private abbrev PinParams := ((Profile × Profile) × (Profile × Profile)) × (ℝ × ℝ × ℝ)

private def pinEvent (d : CellData) : Set PinParams :=
  {p | (∀ a : d.D, p.1.1.1 a + p.2.2.1 ≤ p.1.2.1 a + p.2.2.2 ∧
          p.1.2.2 a + p.2.2.2 ≤ p.1.1.2 a) ∧
       (∀ a : d.D, p.1.2.1 a - p.1.2.2 a ≤ d.η) ∧
       p.1.1.1 d.x - p.1.1.1 p.2.1 ≤ d.η ∧
       p.1.2.1 d.x - p.1.2.1 p.2.1 ≤ d.η ∧
       ∃ z : d.D, p.1.1.2 p.2.1 ≤ p.1.1.2 z ∧ p.1.1.1 z - p.1.1.1 d.x ≤ d.η ∧
         p.1.1.2 z - (p.1.1.1 z + p.2.2.1) < 10*d.η}

private theorem pinEvent_meas (hD : IsCompact d.D) : MeasurableSet d.pinEvent := by
  let : CompactSpace d.D := isCompact_iff_compactSpace.mp hD
  have hL : Continuous (fun p : PinParams => p.1.1.1) := continuous_fst.fst.fst
  have hU : Continuous (fun p : PinParams => p.1.1.2) := continuous_fst.fst.snd
  have hB : Continuous (fun p : PinParams => p.1.2.1) := continuous_fst.snd.fst
  have hY : Continuous (fun p : PinParams => p.1.2.2) := continuous_fst.snd.snd
  have hy : Continuous (fun p : PinParams => p.2.1) := continuous_snd.fst
  have hs : Continuous (fun p : PinParams => p.2.2.1) := continuous_snd.snd.fst
  have hc : Continuous (fun p : PinParams => p.2.2.2) := continuous_snd.snd.snd
  unfold pinEvent
  rw [ofPred_and]
  refine MeasurableSet.inter (IsClosed.measurableSet ?_) ?_
  · rw [ofPred_forall]
    refine isClosed_iInter fun a => ?_
    rw [ofPred_and]
    exact (isClosed_le ((hL.eval continuous_const).add hs) ((hB.eval continuous_const).add hc)).inter
      (isClosed_le ((hY.eval continuous_const).add hc) (hU.eval continuous_const))
  rw [ofPred_and, ofPred_forall]
  refine MeasurableSet.inter (IsClosed.measurableSet (isClosed_iInter fun _ =>
    isClosed_le ((hB.eval continuous_const).sub (hY.eval continuous_const)) continuous_const)) ?_
  rw [ofPred_and]
  refine MeasurableSet.inter
    (isClosed_le ((hL.eval continuous_const).sub (hL.eval hy)) continuous_const).measurableSet ?_
  rw [ofPred_and]
  refine MeasurableSet.inter
    (isClosed_le ((hB.eval continuous_const).sub (hB.eval hy)) continuous_const).measurableSet ?_
  let P (p : PinParams) (z : d.D) :=
    p.1.1.2 p.2.1 ≤ p.1.1.2 z ∧ p.1.1.1 z - p.1.1.1 d.x ≤ d.η
  let f (q : PinParams × d.D) := q.1.1.1.2 q.2 - (q.1.1.1.1 q.2 + q.1.2.2.1)
  have hz : Continuous (fun q : PinParams × d.D => q.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have hu' := (hU.comp (continuous_fst (Y := ↥d.D))).eval hz
  have hL' := (hL.comp (continuous_fst (Y := ↥d.D))).eval hz
  have hp : IsClosed {q : PinParams × d.D | P q.1 q.2} :=
    (isClosed_le ((hU.eval hy).comp continuous_fst) hu').inter
      (isClosed_le (hL'.sub ((hL.eval continuous_const).comp continuous_fst)) continuous_const)
  have hf : Continuous f := hu'.sub (hL'.add (hs.comp continuous_fst))
  simp only [← and_assoc]
  exact compact_witness P f (10*d.η) hp hf

/-- Joint measurability of the pin length with both barriers, the
short-step random input and output, and the vertical shift. -/
theorem mass_meas (hD : IsCompact d.D)
    (hy : Measurable (fun U : Profile => (d.y U).val))
    (Y : LocalSample → Profile) (hY : Measurable Y) (he : ∀ ω x, d.Y ω x = Y ω x) :
    Measurable (fun p : PairSample × (LocalSample × ℝ) => d.mass p.1.1 p.1.2 p.2.1 p.2.2) := by
  let G (q : (PairSample × (LocalSample × ℝ)) × ℝ) : PinParams :=
    ((q.1.1, (q.1.2.1.1, Y q.1.2.1)), ((d.y q.1.1.2).val, q.1.2.2, q.2))
  have hG : Measurable G :=
    (measurable_fst.fst.prodMk
      (measurable_fst.snd.fst.fst.prodMk (hY.comp measurable_fst.snd.fst))).prodMk
      ((hy.comp measurable_fst.fst.snd).prodMk (measurable_fst.snd.snd.prodMk measurable_snd))
  have hm := (measurable_measure_prodMk_left (ν := (volume : Measure ℝ))
    ((d.pinEvent_meas hD).preimage hG)).ennreal_toReal
  convert hm using 1
  funext p
  symm
  change volume.real (Prod.mk p ⁻¹' (G ⁻¹' d.pinEvent)) = _
  unfold mass Continuum.windowMass Cell.mass
  apply congrArg (volume : Measure ℝ).real
  ext c
  simp only [Cell.pins, he]
  rfl

private theorem mass_bound (L U : Profile) (ω : LocalSample) (s : ℝ) :
    ‖d.mass L U ω s‖ ≤ 13 * d.η := by
  have hn : 0 ≤ d.mass L U ω s := measureReal_nonneg
  rw [Real.norm_eq_abs, abs_of_nonneg hn]
  exact (Cell.pinBound (fun z : d.D => L z) (fun z : d.D => U z)
    (fun z : d.D => ω.1 z) (fun z : d.D => d.Y ω z) d.x (d.y U) d.hη s).trans
      (indicator_le_self' (fun _ _ => mul_nonneg (by norm_num) d.hη) s)

private theorem integrable_mass_comp
    (hf : Measurable (fun p : PairSample × (LocalSample × ℝ) => d.mass p.1.1 p.1.2 p.2.1 p.2.2))
    {X : Type*} [MeasurableSpace X] {P : Measure X} [IsFiniteMeasure P]
    (g : X → PairSample × (LocalSample × ℝ)) (hg : Measurable g) :
    Integrable (fun x => d.mass (g x).1.1 (g x).1.2 (g x).2.1 (g x).2.2) P :=
  (integrable_const _).mono' (hf.comp hg).aestronglyMeasurable
    (ae_of_all _ fun _ => d.mass_bound _ _ _ _)

theorem mass_integrable (hD : IsCompact d.D)
    (hy : Measurable (fun U : Profile => (d.y U).val))
    (Y : LocalSample → Profile) (hY : Measurable Y) (he : ∀ ω x, d.Y ω x = Y ω x) :
    Integrable (fun p : PairSample × (LocalSample × ℝ) => d.mass p.1.1 p.1.2 p.2.1 p.2.2)
      (((d.left : Measure Profile).prod (d.right : Measure Profile)).prod
        ((d.input : Measure LocalSample).prod (d.shift : Measure ℝ))) :=
  d.integrable_mass_comp (d.mass_meas hD hy Y hY he) id measurable_id

private theorem inner_mass
    (hf : Measurable (fun p : PairSample × (LocalSample × ℝ) => d.mass p.1.1 p.1.2 p.2.1 p.2.2))
    (L U : Profile) :
    Integrable (fun p : LocalSample × ℝ => d.mass L U p.1 p.2)
      ((d.input : Measure LocalSample).prod (d.shift : Measure ℝ)) :=
  d.integrable_mass_comp hf (Prod.mk (L,U)) (measurable_const.prodMk measurable_id)

private theorem pay_eq
    (hf : Measurable (fun p : PairSample × (LocalSample × ℝ) => d.mass p.1.1 p.1.2 p.2.1 p.2.2)) :
    (fun p : PairSample => d.pay p.1 p.2) = fun p =>
      ∫ v : LocalSample × ℝ, d.mass p.1 p.2 v.1 v.2
        ∂((d.input : Measure LocalSample).prod (d.shift : Measure ℝ)) :=
  funext fun p => (integral_prod _ (d.inner_mass hf p.1 p.2)).symm

private theorem pay_integrable (hD : IsCompact d.D)
    (hy : Measurable (fun U : Profile => (d.y U).val))
    (Y : LocalSample → Profile) (hY : Measurable Y) (he : ∀ ω x, d.Y ω x = Y ω x) :
    Integrable (fun p : PairSample => d.pay p.1 p.2)
      ((d.left : Measure Profile).prod (d.right : Measure Profile)) := by
  rw [d.pay_eq (d.mass_meas hD hy Y hY he)]
  exact (d.mass_integrable hD hy Y hY he).integral_prod_left

/-- The cell cost is an integral over the joint product law. -/
theorem cost_eq (hD : IsCompact d.D)
    (hy : Measurable (fun U : Profile => (d.y U).val))
    (Y : LocalSample → Profile) (hY : Measurable Y) (he : ∀ ω x, d.Y ω x = Y ω x) :
    d.cost = ∫ p : PairSample × (LocalSample × ℝ), d.mass p.1.1 p.1.2 p.2.1 p.2.2
      ∂(((d.left : Measure Profile).prod (d.right : Measure Profile)).prod
        ((d.input : Measure LocalSample).prod (d.shift : Measure ℝ))) := by
  rw [integral_prod _ (d.mass_integrable hD hy Y hY he), ← d.pay_eq (d.mass_meas hD hy Y hY he)]
  exact (integral_prod _ (d.pay_integrable hD hy Y hY he)).symm

theorem regular_of_profiles (hD : IsCompact d.D)
    (hy : Measurable (fun U : Profile => (d.y U).val))
    (Y : LocalSample → Profile) (hY : Measurable Y) (he : ∀ ω x, d.Y ω x = Y ω x) :
    d.Regular := by
  obtain ⟨W, _, hm⟩ := d.motion
  have hf := d.mass_meas hD hy Y hY he
  have hi := d.pay_integrable hD hy Y hY he
  refine ⟨?_, hi.prod_right_ae, hi.integral_prod_left,
    (d.sections d.left W hm _ d.lowerEvent_meas).1,
    (d.sections d.right W hm _ (d.upperEvent_meas hy)).1⟩
  refine ae_of_all _ fun L => ae_of_all _ fun U => ⟨?_, (d.inner_mass hf L U).integral_prod_left⟩
  intro ω
  exact d.integrable_mass_comp hf (fun s => ((L,U),ω,s))
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))

end KSZ.CellData

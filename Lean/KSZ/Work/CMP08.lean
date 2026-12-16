import KSZ.Work.CMP07
import KSZ.Work.REF06
import KSZ.Work.REF08
import KSZ.StripIndep
import KSZ.FiniteData

/-!
# Clipped observations and one-site laws (§§6.2–6.3)

* `Strips` pulls the (T4) copies back to any finite family of sites. An independent
  Brownian input supplies the increments. The response reads only the inner
  half-window, while independence uses the full buffers.
* `siteLaw` is the canonical law read at the origin on the original kernel.
  Translation and the exact section marginal identify every resampled reading
  with this law. Two radii may therefore use the same original kernel.
* `Estimates.family` gives (local) for every deterministic Lipschitz drift.
  `Estimates.first` gives the joint experiment in switching coordinates,
  and `Estimates.finiteData` identifies its place in the dyadic sequence.
* `comparison` supplies common constants. Candidate translation invariance,
  the fixed-cut grid bound and candidate (T4) remain explicit inputs.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal
noncomputable section
namespace KSZ.Work.CMP08
open KSZ.SectionCopies KSZ.Window

/-! ### Simultaneous copies indexed by sites -/

/-- Restrict a continuous extension of a local section to its actual half-window. -/
def restrictPath (R : ℝ) (s : Profile) : SectionCopies.Path R :=
  ⟨fun w => s w, s.continuous.comp continuous_subtype_val⟩

theorem restrictPath_meas (R : ℝ) : Measurable (restrictPath R) :=
  ContinuousMap.measurable_iff_eval.mpr fun w => ContinuousMap.measurable_eval (w : ℝ)

/-- The (T4) data indexed by the requested sites, with sections extended to profiles
for the switching interface. Only the restriction of each extension is used. -/
structure Strips {Ω : Type} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (μ : Law) (h : Duration) (R : ℝ) (F : Finset ℝ) (c : ℝ → ℝ) (ε : ℝ≥0∞) where
  kernel : Ω → Kernel
  piece : ℝ → Ω → Profile
  original : MeasurePreserving kernel (P : Measure Ω) (μ : Measure Kernel)
  meas : ∀ x, Measurable (piece x)
  marginal : ∀ x ∈ F, MeasurePreserving (fun ω => restrictPath R (piece x ω))
    (P : Measure Ω) ((μ : Measure Kernel).map (fun K => sectionPath R (c x) (h, K)))
  failure : ∀ x ∈ F, (P : Measure Ω) {ω |
    sectionPath R (c x) (h, kernel ω) ≠ restrictPath R (piece x ω)} ≤ ε
  groups : ∀ A B : Finset ℝ, A ⊆ F → B ⊆ F →
    (∀ x ∈ A, ∀ y ∈ B, 2 * R < |c x - c y|) →
    IndepFun (groupCopies piece A) (groupCopies piece B) (P : Measure Ω)

private theorem endpoints_le {R : ℝ} (hR : 1 ≤ R) : -(R / 2) ≤ R / 2 := by linarith

/-- Extend a local section by its endpoint values. -/
private def extendSection {R : ℝ} (hR : 1 ≤ R) (f : SectionCopies.Path R) : Profile :=
  ⟨fun x => f (Set.projIcc (-(R / 2)) (R / 2) (endpoints_le hR) x),
    f.continuous.comp (continuous_projIcc (h := endpoints_le hR))⟩

private theorem extendSection_meas {R : ℝ} (hR : 1 ≤ R) : Measurable (extendSection hR) :=
  ContinuousMap.measurable_iff_eval.mpr fun x =>
    ContinuousMap.measurable_eval (Set.projIcc (-(R / 2)) (R / 2) (endpoints_le hR) x)

private theorem restrict_extendSection {R : ℝ} (hR : 1 ≤ R) (f : SectionCopies.Path R) :
    restrictPath R (extendSection hR f) = f := by
  ext w
  exact congrArg f (Set.projIcc_val (endpoints_le hR) w)

/-- Read two separated blocks from the mutual independence in (T4). -/
private theorem twoBlocks {ι X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {π : ProbabilityMeasure (Joint X ι Y)} {sep : ι → ι → Prop}
    (hg : Groups sep π) (hs : ∀ i j, sep i j → sep j i) {A B : Set ι}
    (hab : ∀ i ∈ A, ∀ j ∈ B, sep i j) :
    IndepFun (block A) (block B) (π : Measure (Joint X ι Y)) := by
  let G : Fin 2 → Set ι := ![A, B]
  have hG : Separated sep G := by
    intro a b hab'
    fin_cases a <;> fin_cases b
    · exact (hab' rfl).elim
    · exact hab
    · exact fun i hi j hj => hs _ _ (hab j hj i hi)
    · exact (hab' rfl).elim
  exact (hg 2 G hG).indepFun (show (0 : Fin 2) ≠ 1 by decide)

/-- Pull (T4) back along the center map. Repeated centers use the same local copy. -/
theorem strips {μ : Law} {h : Duration} {R : ℝ} (hR : 1 ≤ R) {F : Finset ℝ}
    {c : ℝ → ℝ} {ε : ℝ≥0∞}
    (hl : Localized μ h R (fun i : F.image c => (i : ℝ)) ε) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : ProbabilityMeasure Ω),
      Nonempty (Strips P μ h R F c ε) := by
  obtain ⟨π, hπ⟩ := hl
  let I := F.image c
  let Ω := Joint Kernel ↥I (SectionCopies.Path R)
  let idx (x : ℝ) (hx : x ∈ F) : ↥I := ⟨c x, Finset.mem_image_of_mem c hx⟩
  let piece (x : ℝ) (p : Ω) : Profile :=
    if hx : x ∈ F then extendSection hR (p.2 (idx x hx)) else 0
  have res (x : ℝ) (hx : x ∈ F) :
      (fun p => restrictPath R (piece x p)) = copy (X := Kernel) (idx x hx) := by
    funext p
    simp only [piece, dite_eq_left hx, restrict_extendSection, copy]
  refine ⟨Ω, inferInstance, π, ⟨⟨Prod.fst, piece, ?_, ?_, ?_, ?_, ?_⟩⟩⟩
  · exact ⟨measurable_fst, congrArg ProbabilityMeasure.toMeasure hπ.original⟩
  · intro x
    by_cases hx : x ∈ F
    · simp only [piece, dite_eq_left hx]
      exact (extendSection_meas hR).comp ((measurable_pi_apply _).comp measurable_snd)
    · simp only [piece, dite_eq_right hx]
      exact measurable_const
  · intro x hx
    rw [res x hx]
    exact ⟨(measurable_pi_apply _).comp measurable_snd,
      congrArg ProbabilityMeasure.toMeasure (hπ.marginal (idx x hx))⟩
  · intro x hx
    simp only [piece, dite_eq_left hx, restrict_extendSection]
    exact hπ.failure (idx x hx)
  · intro A B hA hB hsep
    let U (D : Finset ℝ) : Set ↥I := {i | ∃ x ∈ D, c x = (i : ℝ)}
    have factor (D : Finset ℝ) (hD : D ⊆ F) :
        ∃ f : (↥(U D) → SectionCopies.Path R) → ℝ → Profile,
          Measurable f ∧ groupCopies piece D = f ∘ block (U D) := by
      let f (z : ↥(U D) → SectionCopies.Path R) (x : ℝ) : Profile :=
        if hx : x ∈ D then extendSection hR (z ⟨idx x (hD hx), x, hx, rfl⟩) else 0
      refine ⟨f, Measurable.of_eval ?_, ?_⟩
      · intro x
        by_cases hx : x ∈ D
        · simp only [f, dite_eq_left hx]
          exact (extendSection_meas hR).comp (measurable_pi_apply _)
        · simp only [f, dite_eq_right hx]
          exact measurable_const
      · funext p x
        by_cases hx : x ∈ D
        · simp only [groupCopies, ite_eq_left hx, piece, dite_eq_left (hD hx),
            Function.comp_apply, f, dite_eq_left hx, block]
        · simp only [groupCopies, ite_eq_right hx, Function.comp_apply, f, dite_eq_right hx]
    obtain ⟨f, hf, ef⟩ := factor A hA
    obtain ⟨g, hg, eg⟩ := factor B hB
    rw [ef, eg]
    refine (twoBlocks hπ.groups ?_ ?_).comp hf hg
    · intro i j
      simp only [apart, abs_sub_comm (j : ℝ) (i : ℝ), imp_self]
    · rintro i ⟨x, hx, ex⟩ j ⟨y, hy, ey⟩
      simpa only [apart, ex, ey] using hsep x hx y hy

/-! ### Measurable observations and the restricted supremum -/

/-- A countable dense set keeps the observation measurable even on the switching
interface's space of arbitrary real-valued functions. -/
def mesh {R : ℝ} (hR : 1 ≤ R) : ℕ → Segment R :=
  letI : Nonempty (Segment R) := ⟨⟨0, by constructor <;> linarith⟩⟩
  TopologicalSpace.denseSeq (Segment R)

/-- Clipped maximum from the increments about the center and the copied section. -/
def observe {R : ℝ} (hR : 1 ≤ R) (f : ℝ → ℝ) (s : SectionCopies.Path R) : ℝ :=
  min (max (⨆ n : ℕ, f (mesh hR n) + s (mesh hR n)) (-R)) R

/-- Two increments over length R and a response reading only the inner half. -/
def reading {R : ℝ} (hR : 1 ≤ R) (y : ℝ) (B : Profile) (s : SectionCopies.Path R) :
    SlopeSample :=
  (B y - B (y-R), B (y+R) - B y, observe hR (fun w => B (y+w) - B y) s)

/-- Canonical one-site law in normalized units. -/
def readingAt (h : Duration) {R : ℝ} (hR : 1 ≤ R) (y : ℝ) (p : LocalSample) : SlopeSample :=
  reading hR y p.1 (sectionPath R y (h, p.2))

theorem observe_meas {R : ℝ} (hR : 1 ≤ R) :
    Measurable (fun p : (ℝ → ℝ) × SectionCopies.Path R => observe hR p.1 p.2) := by
  apply Measurable.min _ measurable_const
  apply Measurable.max _ measurable_const
  exact Measurable.iSup fun n => ((measurable_pi_apply _).comp measurable_fst).add
    ((ContinuousMap.measurable_eval _).comp measurable_snd)

theorem reading_meas {R : ℝ} (hR : 1 ≤ R) (y : ℝ) :
    Measurable (fun p : Profile × SectionCopies.Path R => reading hR y p.1 p.2) := by
  have he (x : ℝ) : Measurable (fun p : Profile × SectionCopies.Path R => p.1 x) :=
    (ContinuousMap.measurable_eval _).comp measurable_fst
  exact ((he y).sub (he _)).prodMk (((he _).sub (he y)).prodMk
    ((observe_meas hR).comp ((Measurable.of_eval (fun w : ℝ =>
      (he (y+w)).sub (he y))).prodMk measurable_snd)))

theorem readingAt_meas (h : Duration) {R : ℝ} (hR : 1 ≤ R) (y : ℝ) :
    Measurable (readingAt h hR y) :=
  (reading_meas hR y).comp (measurable_fst.prodMk
    ((sectionPath R y).continuous.measurable.comp (measurable_const.prodMk measurable_snd)))

/-- Choose the origin once for all families of centers. -/
def siteLaw (W : ProfileLaw) (μ : Law) (h : Duration) {R : ℝ} (hR : 1 ≤ R) : SlopeLaw :=
  (Window.inputs W μ).map (readingAt h hR 0)

section Observation
variable {R : ℝ} (hR : 1 ≤ R)

/-- For continuous inputs the countable readout is the genuine clipped supremum. -/
theorem observe_eq {f : ℝ → ℝ} (hf : Continuous f) (s : SectionCopies.Path R) :
    observe hR f s = min (max (⨆ w : Segment R, f w + s w) (-R)) R := by
  let : Nonempty (Segment R) := ⟨⟨0, by constructor <;> linarith⟩⟩
  let v : Segment R → ℝ := fun w => f w + s w
  have hv : Continuous v := (hf.comp continuous_subtype_val).add s.continuous
  have hd : DenseRange (mesh hR) := TopologicalSpace.denseRange_denseSeq _
  have hb : BddAbove (range v) := (isCompact_range hv).bddAbove
  have hm : BddAbove (range (v ∘ mesh hR)) := hb.mono (range_comp_subset_range _ _)
  have he : (⨆ n, v (mesh hR n)) = ⨆ w, v w := by
    refine le_antisymm (ciSup_le fun n => le_ciSup hb _) (ciSup_le fun w => ?_)
    exact hd.induction_on (p := fun w => v w ≤ ⨆ n, v (mesh hR n)) w
      (isClosed_le hv continuous_const) (fun n => le_ciSup hm n)
  exact congrArg (fun t => min (max t (-R)) R) he

theorem observe_clip (f : ℝ → ℝ) (s : SectionCopies.Path R) :
    |observe hR f s| ≤ R := by
  exact abs_le.mpr ⟨le_min (le_max_right _ _) (by linarith), min_le_right _ _⟩

/-- Read a local section against Brownian increments plus the drift increments. -/
def driftRead (g : ℝ → ℝ) (y : ℝ)
    (p : Profile × SectionCopies.Path R) : ℝ :=
  observe hR (fun w => p.1 (y+w) + g (y+w) - (p.1 y + g y)) p.2

theorem driftRead_meas (g : ℝ → ℝ) (y : ℝ) :
    Measurable (driftRead hR g y) := by
  have he (x : ℝ) : Measurable (fun p : Profile × SectionCopies.Path R => p.1 x + g x) :=
    ((ContinuousMap.measurable_eval _).comp measurable_fst).add measurable_const
  exact (observe_meas hR).comp ((Measurable.of_eval (fun w : ℝ =>
    (he (y+w)).sub (he y))).prodMk measurable_snd)

/-- The normalized response with a deterministic drift, before resampling. -/
def restricted (h : Duration) (g : ℝ → ℝ) (y : ℝ) (p : LocalSample) : ℝ :=
  driftRead hR g y (p.1, sectionPath R y (h,p.2))

theorem restricted_eq (h : Duration) {g : ℝ → ℝ} (hg : Continuous g) (y : ℝ)
    (p : LocalSample) :
    restricted hR h g y p =
      min (max (⨆ w : Segment R, CMP07.score h.property false g p (y + w) y) (-R)) R := by
  unfold restricted driftRead
  rw [observe_eq hR (by fun_prop)]
  congr 2
  apply iSup_congr
  intro w
  change _ + CMP07.sectionValue h.property false p.2 (y + w) y = _
  unfold CMP07.score
  ring

/-- A diagonal lower bound and the uniform upper envelope already control
the restricted response. No exceptional-event moment estimate is needed. -/
theorem restricted_tail {P : Measure LocalSample} {K : ℝ≥0} {A b : ℝ}
    (H : CMP07.Bound P K A b) (h : Duration) {g : ℝ → ℝ} (hg : LipschitzWith K g)
    (y a : ℝ) (ha : 0 ≤ a) :
    P {p | a < |restricted hR h g y p|} ≤ ENNReal.ofReal (A * Real.exp (-b*a)) := by
  refine (measure_mono ?_).trans (H h h.property false y a ha)
  rintro p ht hgood
  obtain ⟨hl,hu⟩ := hgood g hg y ⟨le_rfl, by linarith⟩
  let zero : Segment R := ⟨0, by constructor <;> linarith⟩
  let : Nonempty (Segment R) := ⟨zero⟩
  let v := fun w : Segment R => CMP07.score h.property false g p (y + w) y
  have hv (w : Segment R) : v w ≤ a/4 :=
    (hu _).trans (sub_le_self _ (by positivity))
  have hl' : - (a/4) ≤ ⨆ w, v w := by
    refine le_trans ?_ (le_ciSup (show BddAbove (range v) from
      ⟨_, forall_mem_range.mpr hv⟩) zero)
    simpa [v, zero] using hl
  change a < |restricted hR h g y p| at ht
  refine (not_lt_of_ge ?_) ht
  rw [restricted_eq hR h hg.continuous]
  exact abs_le.mpr ⟨le_min (le_max_of_le_left ((by linarith : -a ≤ -(a/4)).trans hl'))
    (by linarith), min_le_of_left_le (max_le ((ciSup_le hv).trans (by linarith))
      (by linarith))⟩

end Observation

/-! ### The one-site marginal and agreement with the true change -/

section Coupling
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : ProfileLaw} {μ : Law} {h : Duration} {R : ℝ} {F : Finset ℝ} {c : ℝ → ℝ}
  {ε : ℝ≥0∞} {K : ℝ≥0} {A b : ℝ} {g : ℝ → ℝ}

theorem restricted_meas (hR : 1 ≤ R) (h : Duration) (g : ℝ → ℝ) (y : ℝ) :
    Measurable (restricted hR h g y) := by
  have hm : Measurable (fun p : LocalSample => sectionPath R y (h, p.2)) :=
    (sectionPath R y).continuous.measurable.comp (measurable_const.prodMk measurable_snd)
  exact (driftRead_meas hR g y).comp (measurable_fst.prodMk hm)

variable (S : Strips P μ h R F c ε) (hR : 1 ≤ R)

/-- The random variable D_R f at a requested site, with f = B + g. -/
def Strips.copied (g : ℝ → ℝ) (x : ℝ) (p : Profile × Ω) : ℝ :=
  driftRead hR g (c x) (p.1, restrictPath R (S.piece x p.2))

theorem Strips.copied_meas (g : ℝ → ℝ) (x : ℝ) : Measurable (S.copied hR g x) :=
  (driftRead_meas hR g (c x)).comp (measurable_fst.prodMk
    (((restrictPath_meas _).comp (S.meas x)).comp measurable_snd))

/-- The marginal is exactly the original restricted experiment, regardless of
which other sites were requested or how the copies were coupled. -/
theorem Strips.copied_law (W : ProfileLaw) (g : ℝ → ℝ) {x : ℝ} (hx : x ∈ F) :
    MeasurePreserving (S.copied hR g x) ((W : Measure Profile).prod (P : Measure Ω))
      ((Window.inputLaw W μ).map (restricted hR h g (c x))) := by
  have hm : Measurable (fun L => sectionPath R (c x) (h, L)) :=
    (sectionPath R (c x)).continuous.measurable.comp (measurable_const.prodMk measurable_id)
  have hp := (MeasurePreserving.id (W : Measure Profile)).prod
    (hm.measurePreserving (μ : Measure Kernel))
  have hs := (MeasurePreserving.id (W : Measure Profile)).prod (S.marginal x hx)
  have hd := driftRead_meas hR g (c x)
  refine ⟨S.copied_meas hR g x, ?_⟩
  exact ((hd.measurePreserving _).comp hs).map_eq.trans
    ((hd.measurePreserving _).comp hp).map_eq.symm

theorem Strips.copied_tail (H : CMP07.Bound (Window.inputLaw W μ) K A b)
    (hg : LipschitzWith K g) {x : ℝ} (hx : x ∈ F) (a : ℝ) (ha : 0 ≤ a) :
    ((W : Measure Profile).prod (P : Measure Ω)) {p | a < |S.copied hR g x p|} ≤
      ENNReal.ofReal (A * Real.exp (-b*a)) := by
  have hm := restricted_meas hR h g (c x)
  refine ((S.copied_law hR W g hx).measure_preimage_le {z : ℝ | a < |z|}).trans ?_
  rw [Measure.map_apply hm (measurableSet_lt measurable_const continuous_abs.measurable)]
  exact restricted_tail hR H h hg (c x) a ha

/-- Only the copy failure and the original half-window failure are charged.
The exceptional probability is per site and has no factor depending on F. -/
theorem Strips.agreement (H : CMP07.Bound (Window.inputLaw W μ) K A b)
    (hg : LipschitzWith K g) {x : ℝ} (hx : x ∈ F) :
    ((W : Measure Profile).prod (P : Measure Ω)) {p |
      S.copied hR g x p ≠ CMP07.change h.property false g (p.1, S.kernel p.2) (c x)} ≤
      ε + ENNReal.ofReal (A * Real.exp (-b*(R/4))) := by
  let E := {ω | sectionPath R (c x) (h, S.kernel ω) ≠ restrictPath R (S.piece x ω)}
  let D := {p : LocalSample | ∃ y ∈ Icc (c x) (c x+1), CMP07.change h.property false g p y ≠
    min (max (⨆ w : Segment R, CMP07.score h.property false g p (y + w) y) (-R)) R}
  have he := (measurePreserving_snd (μ := (W : Measure Profile))
    (ν := (P : Measure Ω))).measure_preimage_le E
  have hd := ((MeasurePreserving.id (W : Measure Profile)).prod S.original).measure_preimage_le D
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans
    (add_le_add (he.trans (S.failure x hx)) (hd.trans (H.half_window h.property false hg (c x) hR))))
  intro p hp
  by_cases hs : sectionPath R (c x) (h, S.kernel p.2) = restrictPath R (S.piece x p.2)
  · refine Or.inr ⟨c x, ⟨le_rfl, by linarith⟩, ?_⟩
    rw [← restricted_eq hR h hg.continuous]
    intro heq
    apply hp
    change driftRead hR g (c x) (p.1, restrictPath R (S.piece x p.2)) = _
    rw [← hs]
    exact heq.symm
  · exact Or.inl hs

/-- The same per-site estimate holds for the actual variational output
minus the input, since realization holds almost surely under the original law. -/
theorem Strips.agreement_output (H : CMP07.Bound (Window.inputLaw W μ) K A b)
    (hb : 0 < b) (hg : LipschitzWith K g) {x : ℝ} (hx : x ∈ F) :
    ((W : Measure Profile).prod (P : Measure Ω)) {p |
      S.copied hR g x p ≠ profileOut (CMP07.sectionValue h.property false (S.kernel p.2))
        (fun v => p.1 v + g v) (c x) - (p.1 (c x) + g (c x))} ≤
      ε + ENNReal.ofReal (A * Real.exp (-b*(R/4))) := by
  refine (measure_mono_ae ?_).trans (S.agreement hR H hg hx)
  have hp := (MeasurePreserving.id (W : Measure Profile)).prod S.original
  filter_upwards [hp.quasiMeasurePreserving.ae (H.ae_realized h.property false hb)]
    with p hreal hne heq
  exact hne (heq.trans (hreal g hg (c x)).1)

end Coupling

/-! ### The canonical three-coordinate law -/

/-- Recenter the Brownian input and translate the normalized landscape section
together. This makes the clipped reading independent in law of its center. -/
theorem reading_preserving {W : ProfileLaw} {μ : Law} (hw : TwoSided W)
    (ht : TranslationInvariant μ) (h : Duration) {R : ℝ} (hR : 1 ≤ R) (y : ℝ) :
    MeasurePreserving (readingAt h hR y) (Window.inputLaw W μ)
      (siteLaw W μ h hR : Measure SlopeSample) := by
  let d : ℝ × ℝ := (0, (h : ℝ) ^ (2/3 : ℝ) * y)
  have hk : MeasurePreserving (translate d) (μ : Measure Kernel) (μ : Measure Kernel) :=
    ⟨translate_meas d, ht d⟩
  have hp := (REF06.shiftB_preserving hw y).prod hk
  unfold siteLaw
  rw [ProbabilityMeasure.toMeasure_map]
  refine (((readingAt_meas h hR 0).measurePreserving _).comp hp).congr
    (readingAt_meas h hR y) (ae_of_all _ ?_)
  intro p
  have hs : sectionPath R 0 (h, translate d p.2) = sectionPath R y (h, p.2) := by
    ext w
    rw [sectionPath_apply, sectionPath_apply]
    have he : moveBy d (endpoints h 0 w) = endpoints h y w := by
      apply Subtype.ext
      simp [moveBy, endpoints, d, mul_add, add_comm]
    simp only [translate, ContinuousMap.coe_mk, he]
  simp [readingAt, hs, reading, REF06.shiftB, sub_eq_add_neg, add_comm]

/-- The Brownian product with a separately sampled section yields the same law. -/
theorem reading_pair_preserving {W : ProfileLaw} {μ : Law} (hw : TwoSided W)
    (ht : TranslationInvariant μ) (h : Duration) {R : ℝ} (hR : 1 ≤ R) (y : ℝ) :
    MeasurePreserving (fun p : Profile × SectionCopies.Path R => reading hR y p.1 p.2)
      ((W : Measure Profile).prod ((μ : Measure Kernel).map (fun K => sectionPath R y (h, K))))
      (siteLaw W μ h hR : Measure SlopeSample) := by
  have hm : Measurable (fun K => sectionPath R y (h, K)) :=
    (sectionPath R y).continuous.measurable.comp (measurable_const.prodMk measurable_id)
  have hp := (MeasurePreserving.id (W : Measure Profile)).prod
    (hm.measurePreserving (μ : Measure Kernel))
  refine ⟨reading_meas hR y, ?_⟩
  rw [← hp.map_eq, Measure.map_map (reading_meas hR y) hp.measurable]
  exact (reading_preserving hw ht h hR y).map_eq

/-- At the origin, the two full-radius increments are independent centered
Gaussians of variance `2 * R`. The response need not be independent of them. -/
theorem adjacentNormal {W : ProfileLaw} (hw : TwoSided W) (μ : Law) (h : Duration)
    {R : ℝ} (hR : 1 ≤ R) : AdjacentNormal R (siteLaw W μ h hR) := by
  let a : Bool → ℝ := fun i => if i then 0 else 0-R
  let b : Bool → ℝ := fun i => if i then 0+R else 0
  have hi := hw.increments a b (by intro i; cases i <;> simp [a, b] <;> linarith)
    (by intro i j hij; cases i <;> cases j <;> simp_all [a, b])
  have hp := (hi.indepFun (show false ≠ true by decide)).hasLaw_prod
    (hw.increment_law (a false) (b false)) (hw.increment_law (a true) (b true))
  have hl : MeasurePreserving (fun B : Profile => (B 0 - B (0-R), B (0+R) - B 0))
      (W : Measure Profile) (incrementPair R) := by
    have hr : 0 ≤ R := by linarith
    apply HasLaw.measurePreserving
    · simpa [incrementPair, a, b, abs_of_nonneg hr] using hp
    · fun_prop
  refine ⟨measurable_adjacent, ?_⟩
  unfold siteLaw
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_adjacent (readingAt_meas h hR 0)]
  exact (hl.comp (measurePreserving_fst (ν := (μ : Measure Kernel)))).map_eq

/-! ### Exponential moments and a common error bound -/

private theorem zero_lipschitz (K : ℝ≥0) : LipschitzWith K (fun _ : ℝ => (0 : ℝ)) :=
  LipschitzWith.of_dist_le_mul fun x y => by simp; positivity

/-- A single moment estimate valid on every experiment with the given tail. -/
def MomentEstimate (A b r C : ℝ) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ),
    Measurable X → (∀ a : ℝ, 0 ≤ a →
      P {ω | a < |X ω|} ≤ ENNReal.ofReal (A * Real.exp (-b*a))) →
    Integrable (fun ω => Real.exp (4*r*|X ω|)) P ∧
      (∫ ω, Real.exp (4*r*|X ω|) ∂P) ≤ C^4

private theorem moment_mono {r C r' C' : ℝ} (hr : r' ≤ r) (hC₀ : 0 ≤ C) (hC : C ≤ C')
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hm : Measurable X) (hi : Integrable (fun ω => Real.exp (4*r*|X ω|)) P)
    (hI : (∫ ω, Real.exp (4*r*|X ω|) ∂P) ≤ C^4) :
    Integrable (fun ω => Real.exp (4*r'*|X ω|)) P ∧
    (∫ ω, Real.exp (4*r'*|X ω|) ∂P) ≤ C'^4 := by
  have hle (ω : Ω) : Real.exp (4*r'*|X ω|) ≤ Real.exp (4*r*|X ω|) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hr (by norm_num)) (abs_nonneg _))
  have hj : Integrable (fun ω => Real.exp (4*r'*|X ω|)) P := by
    refine hi.mono' (by fun_prop) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hle ω
  exact ⟨hj, (integral_mono hj hi hle).trans (hI.trans (pow_le_pow_left₀ hC₀ hC _))⟩

/-- Uniform two-sided exponential tails give a uniform fourth moment for
the exponential at a smaller rate. -/
theorem exp_of_tail {A b : ℝ} (hA : 0 < A) (hb : 0 < b) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      MomentEstimate A b r C := by
  let q (n : ℕ) := A * Real.exp b * Real.exp (-b / 2) ^ n
  have hn (n : ℕ) : 0 ≤ q n := by unfold q; positivity
  have hs : Summable q :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (show -b / 2 < 0 by linarith))).mul_left _
  let C := Real.exp (b / 2) + ∑' n, q n
  have hC : 1 ≤ C := le_add_of_le_of_nonneg
    (Real.one_le_exp_iff.mpr (by positivity)) (tsum_nonneg hn)
  refine ⟨b / 8, C, by positivity, zero_lt_one.trans_le hC, ?_⟩
  intro Ω _ P _ X hX htail
  rw [show 4 * (b / 8) = b / 2 by ring]
  let f (ω : Ω) := Real.exp (b / 2 * |X ω|)
  let S (n : ℕ) := {ω | (n : ℝ) < |X ω|}
  let g (n : ℕ) := (S n).indicator (fun _ => ENNReal.ofReal (Real.exp (b / 2 * (n + 2))))
  have hm : Measurable (fun ω => |X ω|) := continuous_abs.measurable.comp hX
  have hS (n : ℕ) : MeasurableSet (S n) := measurableSet_lt measurable_const hm
  have hg (n : ℕ) : AEMeasurable (g n) P :=
    (measurable_const.indicator (hS n)).aemeasurable
  -- For |X| > 1 a single summand covers the value, including at integer endpoints.
  have hbound (ω : Ω) : ENNReal.ofReal (f ω) ≤
      ENNReal.ofReal (Real.exp (b / 2)) + ∑' n, g n ω := by
    rcases le_or_gt |X ω| 1 with h | h
    · exact le_add_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (mul_le_of_le_one_right (by positivity) h)))
    let n := ⌊|X ω| - 1⌋₊
    have mem : ω ∈ S n := by
      change (⌊|X ω| - 1⌋₊ : ℝ) < |X ω|
      exact (Nat.floor_le (sub_nonneg.mpr h.le)).trans_lt (by linarith)
    refine le_add_left (le_trans ?_ (le_tsum _ n))
    change ENNReal.ofReal (f ω) ≤ g n ω
    rw [show g n ω = _ from Set.indicator_of_mem mem _]
    apply ENNReal.ofReal_le_ofReal
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (by dsimp [n]; linarith [Nat.lt_floor_add_one (|X ω| - 1)]) (by positivity))
  have hterm (n : ℕ) : (∫⁻ ω, g n ω ∂P) ≤ ENNReal.ofReal (q n) := by
    unfold g
    rw [lintegral_indicator_const (hS n)]
    refine (mul_le_mul_right (htail n (by positivity)) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    unfold q
    rw [← Real.exp_nat_mul, mul_left_comm, ← Real.exp_add, mul_assoc, ← Real.exp_add]
    exact le_of_eq (by ring_nf)
  have hI : (∫⁻ ω, ENNReal.ofReal (f ω) ∂P) ≤ ENNReal.ofReal C := by
    refine (lintegral_mono hbound).trans ?_
    unfold C
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_tsum hg, ENNReal.ofReal_add (by positivity) (tsum_nonneg hn),
      ENNReal.ofReal_tsum_of_nonneg hn hs]
    exact add_le_add le_rfl (tsum_le_tsum hterm)
  have hpos : 0 ≤ᵐ[P] f := Eventually.of_forall fun _ => (Real.exp_pos _).le
  have hi : Integrable f P := ⟨(measurable_const.mul hm).exp.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hpos).mpr (hI.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi, le_trans ?_ (le_self_pow₀ hC (by decide : 4 ≠ 0))⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hpos] at hI
  exact (ENNReal.ofReal_le_ofReal_iff (zero_le_one.trans hC)).mp hI

/-- Choose one radius and constant for both the moment and the failure
bounds. The factor two allows two copies of the error at radius R. -/
theorem constants {A b D e : ℝ} (hA : 0 < A) (hb : 0 < b) (hD : 0 < D) (he : 0 < e) :
    ∃ r C : ℝ, 0 < r ∧ 1 ≤ C ∧
      (∀ R : ℝ, 1 ≤ R →
        2 * (SectionCopies.budget D e R + ENNReal.ofReal (A * Real.exp (-b * (R / 4)))) ≤
          ENNReal.ofReal (slopeError R r C)) ∧
      MomentEstimate A b r C := by
  obtain ⟨r₀, C₀, hr₀, hC₀, hm⟩ := exp_of_tail hA hb
  let r := min r₀ (Real.sqrt (min e (b / 4) / 12))
  let C := 1 + C₀ + 2 * (D + A)
  have hr : 0 < r := by unfold r; positivity
  have hC : 1 ≤ C := by unfold C; linarith
  refine ⟨r, C, hr, hC, ?_, ?_⟩
  · intro R hR
    have hR₀ : 0 ≤ R := zero_le_one.trans hR
    have hrate : 12 * r ^ 2 ≤ min e (b / 4) := by
      have h : r ≤ Real.sqrt (min e (b / 4) / 12) := min_le_right _ _
      have hsq := pow_le_pow_left₀ hr.le h 2
      rw [Real.sq_sqrt (by positivity)] at hsq
      linarith
    have h₁ : -e * R ≤ -4 * (3 * r ^ 2) * R :=
      mul_le_mul_of_nonneg_right (by linarith [(le_min_iff.mp hrate).1]) hR₀
    have h₂ : -b * (R / 4) ≤ -4 * (3 * r ^ 2) * R := by
      rw [show -b * (R / 4) = -(b / 4) * R by ring]
      exact mul_le_mul_of_nonneg_right (by linarith [(le_min_iff.mp hrate).2]) hR₀
    have hcoef : 2 * (D + A) ≤ C ^ 2 :=
      le_trans (by unfold C; linarith) (le_self_pow₀ hC (by decide : 2 ≠ 0))
    rw [SectionCopies.budget, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    unfold slopeError
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le)
    rw [mul_assoc, add_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h₁) hD.le)
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h₂) hA.le)) (by positivity)
  · intro Ω _ P _ X hX htail
    obtain ⟨hi, hI⟩ := hm Ω P X hX htail
    exact moment_mono (min_le_left _ _) hC₀.le (by unfold C; linarith) hX hi hI

/-- The third coordinate is the restricted response with zero drift. -/
theorem readingAt_zero (h : Duration) {R : ℝ} (hR : 1 ≤ R) (y : ℝ) (p : LocalSample) :
    (readingAt h hR y p).2.2 = restricted hR h (fun _ => 0) y p := by
  simp only [readingAt, reading, restricted, driftRead, add_zero]

/-- At the origin, the restricted tail estimate supplies the uniform moment
of the clipped response. -/
theorem responseWindow {W : ProfileLaw} {μ : Law} {K : ℝ≥0} {A b r C : ℝ}
    (hw : TwoSided W) (H : CMP07.Bound (Window.inputLaw W μ) K A b)
    (hm : MomentEstimate A b r C)
    (h : Duration) {R : ℝ} (hR : 1 ≤ R) : ResponseWindow R r C (siteLaw W μ h hR) := by
  refine ⟨adjacentNormal hw μ h hR, ?_, ?_⟩
  · rw [siteLaw, ProbabilityMeasure.toMeasure_map]
    refine (ae_map_iff (readingAt_meas h hR 0).aemeasurable ?_).mpr ?_
    · exact measurableSet_le (continuous_abs.measurable.comp measurable_snd.snd) measurable_const
    · exact ae_of_all _ fun p => observe_clip hR (fun w => p.1 (0 + w) - p.1 0)
        (sectionPath R 0 (h, p.2))
  · have hg := zero_lipschitz K
    have he : Measurable (expResponse r) := by unfold expResponse; fun_prop
    rw [siteLaw, ProbabilityMeasure.toMeasure_map,
      integral_map (readingAt_meas h hR 0).aemeasurable he.aestronglyMeasurable]
    simp only [expResponse, readingAt_zero]
    exact (hm LocalSample (Window.inputLaw W μ) _ (restricted_meas hR h (fun _ => 0) 0)
      (restricted_tail hR H h hg 0)).2

/-! ### Returning to physical coordinates -/

/-- Height scale for a kernel at duration `h`. -/
def unitScale (h : Duration) := (h : ℝ) ^ (1 / 3 : ℝ)

/-- Express the input in the space and height units of the normalized kernel. -/
def scaleInput (h : Duration) := REF06.scaleB (unitScale h)⁻¹

theorem unitScale_pos (h : Duration) : 0 < unitScale h :=
  Real.rpow_pos_of_pos h.property _

theorem scaleInput_preserving {W : ProfileLaw} (hw : TwoSided W) (h : Duration) :
    MeasurePreserving (scaleInput h) (W : Measure Profile) (W : Measure Profile) :=
  REF06.scaleB_preserving hw (inv_pos.mpr (unitScale_pos h))

theorem scaleInput_eval (h : Duration) (B : Profile) (x : ℝ) :
    scaleInput h B x = B ((unitScale h) ^ 2 * x) / unitScale h := by
  simp only [scaleInput, REF06.scaleB, ContinuousMap.coe_mk, inv_pow, inv_inv,
    div_eq_mul_inv, mul_comm]

private theorem scaleInput_back (h : Duration) (B : Profile) (x : ℝ) :
    unitScale h * scaleInput h B (x / (unitScale h) ^ 2) = B x := by
  have ha := unitScale_pos h
  rw [scaleInput_eval, mul_div_cancel₀ _ ha.ne', mul_div_cancel₀ _ (by positivity)]

/-- Undo the space and height changes in the variational problem itself. -/
private theorem flow_scaled (h : Duration) (p : LocalSample) (y : ℝ) :
    flowAt p.2 h p.1 y = unitScale h *
      profileOut (CMP07.sectionValue h.property false p.2) (scaleInput h p.1)
        (y / (unitScale h) ^ 2) := by
  have ha := unitScale_pos h
  have hs : (h : ℝ) ^ (2/3 : ℝ) = (unitScale h) ^ 2 := by
    rw [unitScale, ← Real.rpow_mul_natCast h.property.le]
    norm_num
  have ht : (h : ℝ) ^ (-1/3 : ℝ) = (unitScale h)⁻¹ := by
    rw [neg_div, Real.rpow_neg h.property.le]
    rfl
  rw [flowAt, dite_eq_left (show 0 < (h : ℝ) from h.property), profileOut,
    Real.mul_iSup_of_nonneg ha.le]
  refine Function.Surjective.iSup_congr (fun x : ℝ => x / (unitScale h) ^ 2) ?_ ?_
  · exact fun z => ⟨z * (unitScale h) ^ 2, mul_div_cancel_right₀ _ (by positivity)⟩
  · intro x
    rw [mul_add, scaleInput_back]
    simp [CMP07.sectionValue, hs, ht, mul_div_cancel₀ _ (pow_ne_zero 2 ha.ne'),
      mul_inv_cancel_left₀ ha.ne', timeSlice]

/-- On one full-measure event, recover the original flow at every target from
the normalized change. The kernel law needs no scaling symmetry. -/
theorem flow_eq {W : ProfileLaw} {μ : Law} {K : ℝ≥0} {A b : ℝ}
    (hw : TwoSided W) (H : CMP07.Bound (Window.inputLaw W μ) K A b) (hb : 0 < b)
    (h : Duration) :
    ∀ᵐ p ∂(Window.inputLaw W μ), ∀ y : ℝ,
      flowAt p.2 h p.1 y = p.1 y + unitScale h *
        CMP07.change h.property false (fun _ => 0) (scaleInput h p.1, p.2)
          (y / (unitScale h) ^ 2) := by
  have hm : MeasurePreserving (Prod.map (scaleInput h) id) (Window.inputLaw W μ)
      (Window.inputLaw W μ) :=
    (scaleInput_preserving hw h).prod (MeasurePreserving.id (μ : Measure Kernel))
  filter_upwards [hm.quasiMeasurePreserving.ae (H.ae_realized h.property false hb)] with p hp y
  have hg := zero_lipschitz K
  obtain ⟨B, L⟩ := p
  have he := (hp _ hg (y / (unitScale h) ^ 2)).1
  simp only [Prod.map_apply, id_eq, add_zero] at he
  rw [he, mul_sub, scaleInput_back, flow_scaled h (B, L)]
  exact (add_sub_cancel _ _).symm

section Geometry
variable {W : ProfileLaw} {σ : ProbabilityMeasure ℝ} {d : Window W σ}
  {h : Duration} {C : ℝ}

/-- Location in the unit-time spatial coordinates used by the section copies. -/
def center (d : Window W σ) (h : Duration) (x : ℝ) :=
  d.physical x / (unitScale h)^2

private theorem stretch_eq (hd : d.Paper h C) : d.stretchScale = unitScale h := by
  apply mul_right_cancel₀ (mul_pos (by norm_num : (0 : ℝ) < 4) d.pos).ne'
  rw [d.scale_mul, hd.step, hd.eta, unitScale]
  ring

private theorem half_eta (hd : d.Paper h C) : d.η/2 = unitScale h * slopeRadius h := by
  rw [hd.eta, unitScale, slopeRadius]
  ring

/-- The gap in switching coordinates gives disjoint closed independence buffers. -/
theorem separated (hd : d.Paper h C) {x y : ℝ} (hxy : d.η < |x-y|) :
    2 * slopeRadius h < |center d h x - center d h y| := by
  have hp := unitScale_pos h
  have he : center d h x - center d h y = (x-y) / unitScale h := by
    rw [center, center, ← sub_div, physical, physical, add_sub_add_left_eq_sub,
      stretch_eq hd, ← mul_sub]
    field_simp
  rw [he, abs_div, abs_of_pos hp, lt_div_iff₀ hp]
  linarith [half_eta hd]

private theorem scale_center (hd : d.Paper h C) (B : Profile) (x w : ℝ) :
    scaleInput h B (center d h x + w) = B (d.physical (x + unitScale h * w)) / unitScale h := by
  rw [scaleInput_eval, mul_add, center, mul_div_cancel₀ _ (pow_ne_zero 2 (unitScale_pos h).ne'),
    physical, physical, stretch_eq hd]
  ring_nf

/-- Physical height change as a function of the two inputs to the switching rule. -/
def response (h : Duration) (hR : 1 ≤ slopeRadius h) (x : ℝ) (p : (ℝ → ℝ) × Profile) :=
  unitScale h * observe hR (fun w => p.1 (x + unitScale h * w) / unitScale h)
    (restrictPath (slopeRadius h) p.2)

theorem response_meas (h : Duration) (hR : 1 ≤ slopeRadius h) (x : ℝ) :
    Measurable (response h hR x) := by
  have hf : Measurable (fun p : (ℝ → ℝ) × Profile => fun w : ℝ =>
      p.1 (x + unitScale h * w) / unitScale h) :=
    Measurable.of_eval fun _ => ((measurable_pi_apply _).comp measurable_fst).div_const _
  exact measurable_const.mul ((observe_meas hR).comp
    (hf.prodMk ((restrictPath_meas _).comp measurable_snd)))

theorem response_eq (hd : d.Paper h C) (hR : 1 ≤ slopeRadius h) (x : ℝ) (B s : Profile) :
    response h hR x (d.nearby x B, s) =
      unitScale h * (reading hR (center d h x) (scaleInput h B)
        (restrictPath (slopeRadius h) s)).2.2 := by
  have hz : scaleInput h B (center d h x) = B (d.physical x) / unitScale h := by
    simpa using scale_center hd B x 0
  have he (w : Segment (slopeRadius h)) :
      d.nearby x B (x + unitScale h * w) / unitScale h =
        scaleInput h B (center d h x + w) - scaleInput h B (center d h x) := by
    have hm : x + unitScale h * w ∈ Icc (x - d.η/2) (x + d.η/2) := by
      rw [half_eta hd]
      have hp := (unitScale_pos h).le
      constructor
      · rw [sub_eq_add_neg, ← mul_neg]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith [w.property.1]) hp)
      · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith [w.property.2]) hp)
    rw [nearby, ite_eq_left hm, sub_div, scale_center hd, hz]
  simp only [response, reading, observe, he]

/-- At the two connector endpoints the normalized offsets are exactly ±R.
The clipped response itself only uses the section on the inner half-window. -/
theorem slope_eq (hd : d.Paper h C) (hR : 1 ≤ slopeRadius h) (x : ℝ)
    (p : LocalizedSample) (s : Profile)
    (he : p.2 (d.physical x) = p.1.1 (d.physical x) +
      response h hR x (d.nearby x p.1.1, s)) :
    d.slopeSample h x p =
      reading hR (center d h x) (scaleInput h p.1.1) (restrictPath (slopeRadius h) s) := by
  have hz : scaleInput h p.1.1 (center d h x) = p.1.1 (d.physical x) / unitScale h := by
    simpa using scale_center hd p.1.1 x 0
  rw [response_eq hd] at he
  simp only [slopeSample, show (h : ℝ) ^ (1/3 : ℝ) = unitScale h from rfl]
  rw [he, add_sub_cancel_left, mul_div_cancel_left₀ _ (unitScale_pos h).ne']
  simp only [reading, sub_eq_add_neg (center d h x), scale_center hd, hz, mul_neg,
    ← sub_eq_add_neg x, half_eta hd, sub_div]

end Geometry

/-! ### A joint experiment for the switching procedure -/

section Switching
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : ProfileLaw} {μ : Law} {σ : ProbabilityMeasure ℝ} {d : Window W σ}
  {h : Duration} {F : Finset ℝ} {ε : ℝ≥0∞} {C : ℝ}
  (S : Strips P μ h (slopeRadius h) F (center d h) ε) (hR : 1 ≤ slopeRadius h)

/-- Extend the finite readout to the coordinate space required by the switching law. -/
def Strips.output (p : Profile × Ω) (u : ℝ) : ℝ :=
  p.1 u + response h hR (d.normalized u)
    (d.nearby (d.normalized u) p.1, S.piece (d.normalized u) p.2)

private theorem Strips.output_meas : Measurable (S.output hR) := by
  apply Measurable.of_eval
  intro u
  have hm : Measurable (fun p : Profile × Ω => d.nearby (d.normalized u) p.1) :=
    (d.measurable_nearby _).comp (Measurable.of_eval fun z =>
      (ContinuousMap.measurable_eval z).comp measurable_fst)
  exact ((ContinuousMap.measurable_eval _).comp measurable_fst).add
    ((response_meas h hR _).comp (hm.prodMk ((S.meas _).comp measurable_snd)))

theorem Strips.output_eq (p : Profile × Ω) (x : ℝ) :
    S.output hR p (d.physical x) = p.1 (d.physical x) +
      response h hR x (d.nearby x p.1, S.piece x p.2) := by
  have he : d.normalized (d.physical x) = x := by
    rw [normalized, physical, add_sub_cancel_left, mul_div_cancel_left₀ _ d.scale_pos.ne']
  rw [Strips.output, he]

private def Strips.sample (p : Profile × Ω) : LocalizedSample :=
  ((p.1, S.kernel p.2), S.output hR p)

private theorem Strips.sample_meas : Measurable (S.sample hR) :=
  (measurable_fst.prodMk (S.original.measurable.comp measurable_snd)).prodMk (S.output_meas hR)

/-- The same joint draw supplies the true trial input and the entire family
of localized observations. -/
def Strips.copies : Copies W μ where
  law := (W.prod P).map (S.sample hR)
  base := by
    refine ⟨measurable_fst, ?_⟩
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_fst (S.sample_meas hR)]
    exact ((MeasurePreserving.id (W : Measure Profile)).prod S.original).map_eq

private theorem Strips.sample_preserving :
    MeasurePreserving (S.sample hR) ((W : Measure Profile).prod (P : Measure Ω))
      ((S.copies hR).law : Measure LocalizedSample) :=
  ⟨S.sample_meas hR, rfl⟩

theorem Strips.localCopies (hd : d.Paper h C) : d.LocalCopies (S.copies hR) F := by
  refine ⟨Ω, inferInstance, P, ⟨⟨S.kernel, S.piece, S.output hR, response h hR,
    fun x _ => S.meas x, fun x _ => response_meas h hR x, ?_, S.sample_preserving hR,
    ae_of_all _ (fun p x _ => S.output_eq hR p x)⟩⟩⟩
  exact fun A B ha hb hs => S.groups A B ha hb fun x hx y hy => separated hd (hs x hx y hy)

theorem Strips.sampleLaw (hd : d.Paper h C) (ht : TranslationInvariant μ)
    {x : ℝ} (hx : x ∈ F) :
    d.sampleLaw (S.copies hR) h x = siteLaw W μ h hR := by
  have hp := (scaleInput_preserving d.brownian h).prod (S.marginal x hx)
  have hl := (reading_pair_preserving d.brownian ht h hR (center d h x)).comp hp
  apply ProbabilityMeasure.toMeasure_injective
  rw [Window.sampleLaw, ProbabilityMeasure.toMeasure_map, ← (S.sample_preserving hR).map_eq,
    Measure.map_map (d.slopeSample_meas _ _) (S.sample_meas hR)]
  exact (hl.congr ((d.slopeSample_meas _ _).comp (S.sample_meas hR))
    (ae_of_all _ fun p => (slope_eq hd hR x (S.sample hR p) (S.piece x p.2)
      (S.output_eq hR p x)).symm)).map_eq

/-- Transfer the error estimate through the actual trial and the same map that
gave both `LocalCopies` and the one-site law. -/
theorem Strips.trial_error {K : ℝ≥0} {A b : ℝ} (hd : d.Paper h C)
    (H : CMP07.Bound (Window.inputLaw W μ) K A b) (hb : 0 < b)
    (t : Trial W μ h) {x : ℝ} (hx : x ∈ F) :
    ((S.copies hR).law : Measure LocalizedSample)
      {w | w.2 (d.physical x) ≠ t.Y w.1 (d.physical x)} ≤
        ε + ENNReal.ofReal (A * Real.exp (-b*(slopeRadius h/4))) := by
  have hm : MeasurableSet {w : LocalizedSample | w.2 (d.physical x) ≠
      t.Y w.1 (d.physical x)} :=
    (measurableSet_eq_fun ((measurable_pi_apply _).comp measurable_snd)
      ((ContinuousMap.measurable_eval _).comp (t.meas.comp measurable_fst))).compl
  rw [← (S.sample_preserving hR).map_eq, Measure.map_apply (S.sample_meas hR) hm]
  have hg := zero_lipschitz K
  have hs := (scaleInput_preserving d.brownian h).prod (MeasurePreserving.id (P : Measure Ω))
  have hp := ((MeasurePreserving.id (W : Measure Profile)).prod S.original).quasiMeasurePreserving
  refine (measure_mono_ae ?_).trans ((hs.measure_preimage_le _).trans (S.agreement hR H hg hx))
  filter_upwards [hp.ae t.eq, hp.ae (flow_eq d.brownian H hb h)] with p ht hf hne he
  apply hne
  change S.output hR p (d.physical x) = t.Y (Prod.map id S.kernel p) (d.physical x)
  rw [S.output_eq, response_eq hd, ht, hf]
  change S.copied hR (fun _ => 0) x (scaleInput h p.1,p.2) =
    CMP07.change h.property false (fun _ => 0) (scaleInput h p.1,S.kernel p.2)
      (center d h x) at he
  simp only [Strips.copied, driftRead, add_zero] at he
  exact congrArg (fun z => p.1 (d.physical x) + unitScale h * z) he

end Switching

/-! ### Uniform estimates for one law and for the comparison -/

/-- Consecutive radii can read the original kernel together. The canonical
one-site law requires no auxiliary copies, so both responses can be compared
directly to the same true change. -/
theorem reading_disagreement {P : Measure LocalSample} {K : ℝ≥0} {A b : ℝ}
    (H : CMP07.Bound P K A b) (hA : 0 < A) (hb : 0 < b) (h : Duration) (y : ℝ)
    {R T : ℝ} (hR : 1 ≤ R) (hT : 1 ≤ T) (hle : R ≤ T) :
    P {p | (readingAt h hR y p).2.2 ≠ (readingAt h hT y p).2.2} ≤
      2 * ENNReal.ofReal (A * Real.exp (-b*(R/4))) := by
  let E (U : ℝ) (hu : 1 ≤ U) := {p : LocalSample |
    (readingAt h hu y p).2.2 ≠ CMP07.change h.property false (fun _ => 0) p y}
  have loss (U : ℝ) (hu : 1 ≤ U) :
      P (E U hu) ≤ ENNReal.ofReal (A * Real.exp (-b*(U/4))) := by
    refine (measure_mono ?_).trans (H.half_window h.property false (zero_lipschitz K) y hu)
    intro p hp
    refine ⟨y, ⟨le_rfl, by linarith⟩, ?_⟩
    rw [← restricted_eq hu h continuous_const]
    apply Ne.symm
    rw [← readingAt_zero]
    exact hp
  have hexp : ENNReal.ofReal (A * Real.exp (-b*(T/4))) ≤
      ENNReal.ofReal (A * Real.exp (-b*(R/4))) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (by linarith) (by linarith))) hA.le)
  rw [two_mul]
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans
    (add_le_add (loss R hR) ((loss T hT).trans hexp)))
  intro p hp
  by_cases he : (readingAt h hR y p).2.2 = CMP07.change h.property false (fun _ => 0) p y
  · exact Or.inr fun ht => hp (he.trans ht.symm)
  · exact Or.inl he

/-- The uniform conclusions of §6.2. The constants precede the duration, radius,
sites and drift. The last clause is the first-radius part of `Window.FiniteData`. -/
structure Estimates (W : ProfileLaw) (μ : Law) (K : ℝ≥0) (r C : ℝ) : Prop where
  rate : 0 < r
  size : 1 ≤ C
  response : ∀ (h : Duration) (R : ℝ) (hR : 1 ≤ R),
    ResponseWindow R r C (siteLaw W μ h hR)
  pair_error : ∀ (h : Duration) (y R T : ℝ) (hR : 1 ≤ R) (hT : 1 ≤ T), R ≤ T →
    Window.inputLaw W μ {p | (readingAt h hR y p).2.2 ≠ (readingAt h hT y p).2.2} ≤
      ENNReal.ofReal (slopeError R r C)
  family : ∀ (h : Duration) (R : ℝ) (hR : 1 ≤ R) (F : Finset ℝ) (c : ℝ → ℝ),
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : ProbabilityMeasure Ω) (ε : ℝ≥0∞)
      (S : Strips P μ h R F c ε), ε ≤ ENNReal.ofReal (slopeError R r C) ∧
      ∀ x ∈ F, ∀ g : ℝ → ℝ, LipschitzWith K g →
      let Q := (W : Measure Profile).prod (P : Measure Ω)
      Q {p | S.copied hR g x p ≠ CMP07.change h.property false g (p.1, S.kernel p.2) (c x)} ≤
          ENNReal.ofReal (slopeError R r C) ∧
      Q {p | S.copied hR g x p ≠ profileOut (CMP07.sectionValue h.property false (S.kernel p.2))
        (fun v => p.1 v + g v) (c x) - (p.1 (c x) + g (c x))} ≤
          ENNReal.ofReal (slopeError R r C) ∧
      Integrable (fun p => Real.exp (4*r*|S.copied hR g x p|)) Q ∧
      (∫ p, Real.exp (4*r*|S.copied hR g x p|) ∂Q) ≤ C^4
  first : ∀ (h : Duration) (hR : 1 ≤ slopeRadius h) {σ : ProbabilityMeasure ℝ}
    (d : Window W σ) {C₀ : ℝ}, d.Paper h C₀ → ∀ (t : Trial W μ h) (G : Finset ℝ),
      ∃ u : Copies W μ, d.LocalCopies u G ∧
        (∀ x ∈ G, d.sampleLaw u h x = siteLaw W μ h hR) ∧
        ∀ x ∈ G, (u.law : Measure LocalizedSample).real
          {w | w.2 (d.physical x) ≠ t.Y w.1 (d.physical x)} ≤ slopeError (slopeRadius h) r C

/-- Assemble the experiments using only normalized control, translations and (T4). -/
theorem estimates {W : ProfileLaw} {μ : Law} {K : ℝ≥0} {A b : ℝ}
    (hw : TwoSided W) (ht : TranslationInvariant μ) (hc : SectionCopies.T4 μ)
    (hA : 0 < A) (hb : 0 < b) (H : CMP07.Bound (Window.inputLaw W μ) K A b) :
    ∃ r C : ℝ, Estimates W μ K r C := by
  obtain ⟨D, e, hD, he, hl⟩ := hc
  obtain ⟨r, C, hr, hC, hbudget, hm⟩ := constants hA hb hD he
  have loss (R : ℝ) (hR : 1 ≤ R) : SectionCopies.budget D e R +
      ENNReal.ofReal (A * Real.exp (-b*(R/4))) ≤ ENNReal.ofReal (slopeError R r C) := by
    have hu := hbudget R hR
    rw [two_mul] at hu
    exact le_trans le_self_add hu
  refine ⟨r, C, hr, hC, fun h _ hR => responseWindow hw H hm h hR, ?_, ?_, ?_⟩
  · intro h y R T hR hT hle
    exact (reading_disagreement H hA hb h y hR hT hle).trans
      ((mul_le_mul_right le_add_self _).trans (hbudget R hR))
  · intro h R hR F c
    obtain ⟨Ω, m, P, ⟨S⟩⟩ := strips (F := F) (c := c) hR (hl h R hR (F.image c))
    refine ⟨Ω, m, P, _, S, le_self_add.trans (loss R hR), ?_⟩
    intro x hx g hg
    exact ⟨(S.agreement hR H hg hx).trans (loss R hR),
      (S.agreement_output hR H hb hg hx).trans (loss R hR),
      hm _ _ _ (S.copied_meas hR g x) (S.copied_tail hR H hg hx)⟩
  · intro h hR σ d C₀ hd t G
    obtain ⟨Ω, m, P, ⟨S⟩⟩ := strips (F := G) (c := center d h) hR
      (hl h _ hR (G.image (center d h)))
    refine ⟨S.copies hR, S.localCopies hR hd, fun _ hx => S.sampleLaw hR hd ht hx, ?_⟩
    intro x hx
    exact ENNReal.toReal_le_of_le_ofReal (by unfold slopeError; positivity)
      ((S.trial_error hR hd H hb t hx).trans (loss _ hR))

/-- The DOV and DV inputs suffice for the reference model on Brownian data. -/
theorem reference {S : IN02.SheetLaw} (dov : IN02.Source S) (dv : IN03.Source (REF01.DL dov))
    {W : ProfileLaw} (hw : TwoSided W) (K : ℝ≥0) :
    ∃ r C : ℝ, Estimates W (REF01.DL dov) K r C := by
  obtain ⟨A, b, hA, hb, H⟩ := CMP07.reference dov hw K
  exact estimates hw (REF01.reference dov).1 (REF08.reference dov dv) hA hb H

/-- Candidate handoff. The approximating sequence supplies the fixed-cut tail,
while translation invariance and (T4) are properties of the limit itself. -/
theorem candidate {ν : ℕ → Law} {μ : Law} {φ : ℕ → ℕ} {D e : ℝ}
    (hD : 0 < D) (he : 0 < e) (hf : CMP07.FixedCutBoxes ν D e)
    (hφ : StrictMono φ) (hl : Tendsto (ν ∘ φ) atTop (𝓝 μ))
    (ht : TranslationInvariant μ) (hc : SectionCopies.T4 μ)
    {W : ProfileLaw} (hw : TwoSided W) (K : ℝ≥0) :
    ∃ r C : ℝ, Estimates W μ K r C := by
  obtain ⟨A, b, hA, hb, H⟩ := CMP07.candidate hD he hf hφ hl hw K
  exact estimates hw ht hc hA hb H

/-- A common rate and constant can serve two evolutions by taking the
smaller rate and the larger constant. All coupling witnesses are unchanged. -/
theorem Estimates.weaken {W : ProfileLaw} {μ : Law} {K : ℝ≥0} {r C r' C' : ℝ}
    (H : Estimates W μ K r C) (hr' : 0 < r') (hr : r' ≤ r) (hC : C ≤ C') :
    Estimates W μ K r' C' := by
  have hC₀ : 0 ≤ C := zero_le_one.trans H.size
  have loss (R : ℝ) (hR : 1 ≤ R) : slopeError R r C ≤ slopeError R r' C' := by
    unfold slopeError
    refine mul_le_mul (pow_le_pow_left₀ hC₀ hC _) (Real.exp_le_exp.mpr ?_)
      (Real.exp_pos _).le (sq_nonneg _)
    exact mul_le_mul_of_nonneg_right (by linarith [pow_le_pow_left₀ hr'.le hr 2])
      (zero_le_one.trans hR)
  refine ⟨hr', H.size.trans hC, ?_, ?_, ?_, ?_⟩
  · intro h R hR
    have hw := H.response h R hR
    have hr₀ := H.rate
    have hi : Integrable (expResponse r) (siteLaw W μ h hR : Measure SlopeSample) := by
      refine (integrable_const (Real.exp (4*r*R))).mono' (by unfold expResponse; fun_prop) ?_
      filter_upwards [hw.clip] with s hs
      rw [expResponse, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_left hs (by positivity)
    exact ⟨hw.normal, hw.clip, (moment_mono hr hC₀ hC (X := fun s : SlopeSample => s.2.2)
      (by fun_prop) hi hw.moment).2⟩
  · intro h y R T hR hT hle
    exact (H.pair_error h y R T hR hT hle).trans (ENNReal.ofReal_le_ofReal (loss R hR))
  · intro h R hR F c
    obtain ⟨Ω, m, P, ε, S, hε, hs⟩ := H.family h R hR F c
    refine ⟨Ω, m, P, ε, S, hε.trans (ENNReal.ofReal_le_ofReal (loss R hR)), ?_⟩
    intro x hx g hg
    obtain ⟨he, he', hi, hI⟩ := hs x hx g hg
    exact ⟨he.trans (ENNReal.ofReal_le_ofReal (loss R hR)),
      he'.trans (ENNReal.ofReal_le_ofReal (loss R hR)),
      moment_mono hr hC₀ hC (S.copied_meas hR g x) hi hI⟩
  · intro h hR σ d C₀ hd t G
    obtain ⟨u, hu, hl, he⟩ := H.first h hR d hd t G
    exact ⟨u, hu, hl, fun x hx => (he x hx).trans (loss _ hR)⟩

/-- Use one bidisc and one bound for both evolutions. The finite couplings
and their one-site laws remain specific to each evolution. -/
theorem comparison {q : Model.Rule} {s : Model.Scales} {e : Model.Environment}
    {D b : ℝ} {μ : Law} {φ : ℕ → ℕ} (hg : CMP07.GridBoxes q s e D b) (hD : 0 < D)
    (hb : 0 < b) (hφ : StrictMono φ) (hl : Tendsto (Model.laws q s e ∘ φ) atTop (𝓝 μ))
    (ht : TranslationInvariant μ) (hc : SectionCopies.T4 μ)
    {S : IN02.SheetLaw} (dov : IN02.Source S) (dv : IN03.Source (REF01.DL dov))
    {W : ProfileLaw} (hw : TwoSided W) (K : ℝ≥0) :
    ∃ r C : ℝ, Estimates W μ K r C ∧ Estimates W (REF01.DL dov) K r C := by
  obtain ⟨r, C, H⟩ := candidate (by positivity : 0 < 4*D) hb (hg.fixedCut hD) hφ hl ht hc hw K
  obtain ⟨r', C', H'⟩ := reference dov dv hw K
  have hr := lt_min H.rate H'.rate
  exact ⟨min r r', max C C', H.weaken hr (min_le_left _ _) (le_max_left _ _),
    H'.weaken hr (min_le_right _ _) (le_max_right _ _)⟩

/-! ### The dyadic sequence for the switching argument -/

theorem grow_one {h : Duration} (hR : 1 ≤ slopeRadius h) (n : ℕ) :
    1 ≤ growRadius h n :=
  one_le_mul_of_one_le_of_one_le hR (one_le_pow₀ (by norm_num))

/-- The centers and finite coupling never enter the choice of the slope laws. -/
def dyadic (W : ProfileLaw) (μ : Law) (h : Duration) (hR : 1 ≤ slopeRadius h)
    (n : ℕ) : SlopeLaw :=
  siteLaw W μ h (grow_one hR n)

theorem dyadic_zero (W : ProfileLaw) (μ : Law) (h : Duration) (hR : 1 ≤ slopeRadius h) :
    dyadic W μ h hR 0 = siteLaw W μ h hR := by
  have he (R : ℝ) (hr : 1 ≤ R) (hR' : R = slopeRadius h) :
      siteLaw W μ h hr = siteLaw W μ h hR := by subst R; rfl
  exact he _ _ (grow_zero _)

theorem Estimates.dyadic_response {W : ProfileLaw} {μ : Law} {K : ℝ≥0} {r C : ℝ}
    (H : Estimates W μ K r C) (h : Duration) (hR : 1 ≤ slopeRadius h) (n : ℕ) :
    ResponseWindow (growRadius h n) r C (dyadic W μ h hR n) :=
  H.response h _ (grow_one hR n)

/-- The first-radius clause uses exactly the law of the dyadic sequence.
Only the remaining radius experiments are needed to invoke `FiniteData`. -/
theorem Estimates.finiteData {W : ProfileLaw} {μ : Law} {K : ℝ≥0} {r C : ℝ}
    (H : Estimates W μ K r C) (h : Duration) (hR : 1 ≤ slopeRadius h)
    {σ : ProbabilityMeasure ℝ} {d : Window W σ} {C₀ : ℝ}
    (hd : d.Paper h C₀) (t : Trial W μ h) (ha : RadiusData h r C (dyadic W μ h hR)) :
    d.FiniteData t r C := by
  refine ⟨dyadic W μ h hR, ha, ?_⟩
  rw [dyadic_zero]
  exact H.first h hR d hd t

end KSZ.Work.CMP08

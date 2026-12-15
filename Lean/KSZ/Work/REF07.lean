import KSZ.Work.REF06
import KSZ.ReferenceFlip
import KSZ.Work.CMP80

/-!
# Reversal of exponential limits and equilibrium of the transpose (§6.1)

* `flip_of_convergence` passes the lattice rotation through any weakly
  convergent subsequence. Round a finite list of pairs once and reverse
  the resulting sites. REF-04 controls the change of endpoint convention.
  The moving evaluation lemma from CMP-80 and uniqueness of finite-dimensional
  laws identify the whole reversed field. No continuum reversal is assumed.
* `reversal` applies this result to the DV graph limit via REF-05.
* `reference` transfers REF-06 to the spatial transpose. A time shift and
  reflection at both spatial endpoints turn the transpose into a forward
  evolution with opposite drift. This also preserves the unpinned mean.
* `transpose` exports the zero-drift comparison interface.

See `docs/proof-routes/REF-07.md` for the argument and its scope.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace KSZ.Work.REF07
open KSZ.Model KSZ.Model.Exponential

private abbrev scales := boundary.pcScales pc
private abbrev noiseLaw : Measure Noise := Environment.iidUniform.law
private abbrev sample := field rule scales

/-! ### Reversing finite lists of mesh observations -/

/-- Snap both endpoints to the moving mesh once their rounded times are strictly ordered. -/
private def rounded (n : ℕ) (d : Domain) : Domain :=
  if h : (loc scales n d.val.1.1 d.val.1.2).1 < (loc scales n d.val.2.1 d.val.2.2).1 then
    ⟨(loc scales n d.val.1.1 d.val.1.2, loc scales n d.val.2.1 d.val.2.2), h⟩
  else d

private theorem ordered (d : Domain) : ∀ᶠ n in atTop,
    (loc scales n d.val.1.1 d.val.1.2).1 < (loc scales n d.val.2.1 d.val.2.2).1 :=
  ((continuous_fst.tendsto _).comp (loc_lim scales d.val.1.1 d.val.1.2)).eventually_lt
    ((continuous_fst.tendsto _).comp (loc_lim scales d.val.2.1 d.val.2.2)) d.property

private theorem rounded_tendsto (d : Domain) : Tendsto (fun n => rounded n d) atTop (𝓝 d) := by
  apply tendsto_subtype_rng.mpr
  apply ((loc_lim scales d.val.1.1 d.val.1.2).prodMk_nhds (loc_lim scales d.val.2.1 d.val.2.2)).congr'
  filter_upwards [ordered d] with n hn
  simp [rounded, hn]

private theorem mesh_difference (n : ℕ) (d : Domain) (ω : Noise)
    (h : (loc scales n d.val.1.1 d.val.1.2).1 < (loc scales n d.val.2.1 d.val.2.2).1) :
    let k := rk n d.val.1.1
    let l := rk n d.val.2.1
    let i := ri scales n d.val.1.1 d.val.1.2
    let j := ri scales n d.val.2.1 d.val.2.2
    sample n (REF04.revNoise ω) (flipDomain (rounded n d)) - sample n ω (rounded n d) =
      grid rule scales n (REF04.revNoise ω) (-l) (-j) (-k) (-i) - grid rule scales n ω k i l j := by
  simp only [rounded, dite_eq_left h]
  refine congrArg₂ (· - ·) ?_ (at_grid rule scales n ω _ _ _ _)
  let k := rk n d.val.1.1
  let l := rk n d.val.2.1
  let i := ri scales n d.val.1.1 d.val.1.2
  let j := ri scales n d.val.2.1 d.val.2.2
  change interp rule scales n _ (-((l : ℝ) / N n)) (-(((j : ℝ) - scales.v * l) / space scales n))
    (-((k : ℝ) / N n)) (-(((i : ℝ) - scales.v * k) / space scales n)) = grid _ _ _ _ (-l) (-j) (-k) (-i)
  rw [← at_grid]
  simp only [Int.cast_neg, mul_neg, sub_neg_eq_add, neg_div]
  congr 1 <;> ring

/-- The probability that any coordinate in a fixed finite list incurs a
macroscopic endpoint error tends to zero. -/
private theorem rounding_error {ι : Type} [Fintype ι] (p : ι → Domain)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    TendstoInMeasure noiseLaw
      ((fun n ω i => sample (φ n) (REF04.revNoise ω) (flipDomain (rounded (φ n) (p i)))) -
        (fun n ω i => sample (φ n) ω (rounded (φ n) (p i)))) atTop 0 := by
  classical
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have ht := REF04.compact_grid_rev_discrepancy_tendsto_zero
    (K := range p) (Set.finite_range p).isCompact (half_pos hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (ht.comp hφ)
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hφ.eventually (eventually_all.mpr fun i => ordered (p i))] with k hn
  let n := φ k
  apply measure_mono
  intro ω hω
  let f : ι → ℝ := (fun i => sample n (REF04.revNoise ω) (flipDomain (rounded n (p i)))) -
    (fun i => sample n ω (rounded n (p i)))
  change ε ≤ ‖f - 0‖ at hω
  rw [sub_zero] at hω
  have he := mt (pi_norm_lt_iff (x := f) hε).mpr (not_lt_of_ge hω)
  obtain ⟨a, ha⟩ := not_forall.mp he
  change ¬ |sample n (REF04.revNoise ω) (flipDomain (rounded n (p a))) -
    sample n ω (rounded n (p a))| < ε at ha
  rw [mesh_difference n (p a) ω (hn a)] at ha
  have h₁ := REF04.interpSite_close n (p a).val.1.1 (p a).val.1.2 false false
  have h₂ := REF04.interpSite_close n (p a).val.2.1 (p a).val.2.2 false false
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at h₁ h₂
  exact ⟨p a, ⟨a, rfl⟩, _, _, _, _, h₁.1, h₂.1, h₁.2, h₂.2,
    (half_lt_self hε).trans_le (le_of_not_gt ha)⟩

/-! ### Reversal of the full kernel law -/

/-- Rotating all sites preserves the product law of the innovations. -/
theorem revNoise_preserving (e : Environment) :
    MeasurePreserving REF04.revNoise (e.law : Measure Noise) (e.law : Measure Noise) := by
  have hi : Function.Injective REF04.revSite := by
    intro x y he
    simpa [REF04.revSite] using congrArg REF04.revSite he
  have h₁ := (e.independent.precomp hi).map_fun_eq_infinitePi_map
    (fun p => measurable_pi_apply (REF04.revSite p))
  have h₂ := e.independent.map_fun_eq_infinitePi_map (fun p => measurable_pi_apply p)
  rw [show (fun (ω : Noise) (p : Site) => ω p) = id from rfl, Measure.map_id] at h₂
  simp_rw [e.uniform] at h₁ h₂
  exact ⟨Measurable.of_eval (fun p => measurable_pi_apply (REF04.revSite p)),
    h₁.trans h₂.symm⟩

/-- Finite evaluations of the exponential field at deterministic moving points.
The noise can be reindexed by any map that preserves its law. -/
private theorem moving_readings {ι : Type} [Fintype ι] {DL : Law} {φ : ℕ → ℕ}
    (hw : Tendsto (laws rule scales Environment.iidUniform ∘ φ) atTop (𝓝 DL))
    {d : ℕ → ι → Domain} {p : ι → Domain} (hd : Tendsto d atTop (𝓝 p))
    {σ : Noise → Noise} (hσ : MeasurePreserving σ noiseLaw noiseLaw) :
    TendstoInDistribution (fun n ω i => sample (φ n) (σ ω) (d n i)) atTop
      (fun K : Kernel => fun i => K (p i)) (fun _ => noiseLaw) (DL : Measure Kernel) := by
  let read (q : ι → Domain) (K : Kernel) := fun i => K (q i)
  have hr (q : ι → Domain) : Measurable (read q) :=
    Measurable.of_eval fun i => ContinuousMap.measurable_eval (q i)
  refine ⟨fun n => ((hr _).comp ((field_meas _ _ (φ n)).comp hσ.measurable)).aemeasurable,
    (hr p).aemeasurable, ?_⟩
  have hc : Continuous (fun z : (ι → Domain) × Kernel => read z.1 z.2) :=
    continuous_pi fun i => continuous_snd.eval ((continuous_apply i).comp continuous_fst)
  refine (SectionCopies.moving_map hw hd hc).congr' (Eventually.of_forall fun n => ?_)
  have hf : MeasurePreserving (sample (φ n)) noiseLaw
      (laws rule scales Environment.iidUniform (φ n) : Measure Kernel) := ⟨field_meas _ _ _, rfl⟩
  apply Subtype.ext
  exact (congrArg (Measure.map (read (d n))) (hf.comp hσ).map_eq.symm).trans
    (Measure.map_map (hr _) (hf.comp hσ).measurable)

/-- On the continuous kernel space, finite evaluation laws determine the
full law. This is the kernel version of the argument in `KSZ.profile_ext`. -/
private theorem kernel_ext {μ ν : Measure Kernel} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ I : Finset Domain, μ.map (fun K => fun i : I => K i) =
      ν.map (fun K => fun i : I => K i)) : μ = ν := by
  let read : Kernel → Domain → ℝ := fun K x => K x
  have hr : Measurable read := Measurable.of_eval fun i => ContinuousMap.measurable_eval i
  have hfull : μ.map read = ν.map read := by
    let family (I : Finset Domain) := (ν.map read).map (I.restrict (π := fun _ => ℝ))
    apply IsProjectiveLimit.unique (P := family) _ (fun _ => rfl)
    intro I
    unfold family
    rw [Measure.map_map I.measurable_restrict hr, Measure.map_map I.measurable_restrict hr]
    exact h I
  ext S hS
  have hS' : @MeasurableSet Kernel
      (MeasurableSpace.comap read (inferInstance : MeasurableSpace (Domain → ℝ))) S := by
    let m := MeasurableSpace.comap read (inferInstance : MeasurableSpace (Domain → ℝ))
    have hm : Measurable[m] read := Measurable.of_comap_le le_rfl
    have hid : @Measurable Kernel Kernel m ContinuousMap.measurableSpace id :=
      ContinuousMap.measurable_iff_eval.mpr fun x => (measurable_pi_apply x).comp hm
    exact hid hS
  obtain ⟨T, ht, rfl⟩ := hS'
  rw [← Measure.map_apply hr ht, ← Measure.map_apply hr ht, hfull]

/-- Round once, then exchange and negate the rounded endpoints. The two
vectors of lattice readings differ only by a vanishing endpoint error. -/
private theorem reversed_readings {ι : Type} [Fintype ι] {DL : Law}
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hw : Tendsto (laws rule scales Environment.iidUniform ∘ φ) atTop (𝓝 DL))
    (p : ι → Domain) :
    (DL : Measure Kernel).map (fun K i => K (flipDomain (p i))) =
      (DL : Measure Kernel).map (fun K i => K (p i)) := by
  let d (n : ℕ) (i : ι) := rounded (φ n) (p i)
  have hd : Tendsto d atTop (𝓝 p) :=
    tendsto_pi_nhds.mpr fun i => (rounded_tendsto (p i)).comp hφ
  have hflip : Continuous flipDomain := by unfold flipDomain; fun_prop
  have hd' : Tendsto (fun n i => flipDomain (d n i)) atTop (𝓝 (fun i => flipDomain (p i))) :=
    tendsto_pi_nhds.mpr fun i => (hflip.tendsto _).comp (tendsto_pi_nhds.mp hd i)
  have hX := moving_readings hw hd (MeasurePreserving.id noiseLaw)
  have hY := moving_readings hw hd' (revNoise_preserving Environment.iidUniform)
  have hZ := tendstoInDistribution_of_tendstoInMeasure_sub _ _ hX (rounding_error p hφ)
    hY.forall_aemeasurable
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hY.tendsto hZ.tendsto)

/-- Every subsequential weak limit of exponential kernels is invariant
under exchange of the endpoints and negation of both coordinates. -/
theorem flip_of_convergence {DL : Law} {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hw : Tendsto (laws rule (boundary.pcScales pc) Environment.iidUniform ∘ φ) atTop (𝓝 DL)) :
    FlipInvariant DL := by
  have hf : Measurable flipKernel :=
    ContinuousMap.measurable_iff_eval.mpr fun x => ContinuousMap.measurable_eval (flipDomain x)
  refine ⟨hf, kernel_ext fun I => ?_⟩
  have hI : Measurable (fun K : Kernel => fun i : I => K i) :=
    Measurable.of_eval fun i => ContinuousMap.measurable_eval i.val
  rw [Measure.map_map hI hf]
  exact reversed_readings hφ hw (fun i : I => i.val)

/-- The entire time-ordered field has the reversal symmetry of §6.1.
Only the DV graph source is needed for this conclusion. -/
theorem reversal {DL : Law} (dv : IN03.Source DL) : FlipInvariant DL :=
  flip_of_convergence (φ := id) tendsto_id (REF05.convergence dv)

/-- The flip reverses time, negates space and exchanges the two endpoints. -/
theorem flip_apply (K : Kernel) {s t : ℝ} (hst : s < t) (x y : ℝ) :
    flipKernel K ⟨((s, x), (t, y)), hst⟩ =
      K ⟨((-t, -y), (-s, -x)), neg_lt_neg hst⟩ := rfl

/-! ### The spatial transpose at a fixed duration -/

open Window KSZ.Model.Stationary.MovingTilt

/-- Transpose the two spatial arguments while keeping the time interval fixed. -/
def spatialTranspose {h : ℝ} (hh : 0 < h) (K : Kernel) (x y : ℝ) : ℝ :=
  timeSlice hh K y x

/-- Reflection before and after the translated time reversal gives the spatial transpose. -/
theorem reflected_section {h : ℝ} (hh : 0 < h) (K : Kernel) (x y : ℝ) :
    timeSlice hh (flipKernel (translate (h, 0) K)) (-x) (-y) = spatialTranspose hh K x y := by
  simp [spatialTranspose, timeSlice, flipKernel, translate, moveBy, flipDomain]

/-- At every positive real duration the transposed evolution of a Brownian profile
with slope m has a continuous version, the same pinned law, and mean unpinned
height h m²/4. The variational scores are bounded above at every spatial target. -/
def TransposeBrownianEvolution (W : ProfileLaw) (μ : Law) : Prop :=
  ∀ (h : ℝ) (hh : 0 < h) (m : ℝ), ∃ Y : LocalSample → Profile,
    Measurable Y ∧
    (∀ᵐ p ∂inputLaw W μ, ∀ y : ℝ,
      BddAbove (range fun x => addSlope m p.1 x + spatialTranspose hh p.2 x y) ∧
      Y p y = transposeAt p.2 h (addSlope m p.1) y) ∧
    MeasurePreserving (REF06.repin ∘ Y) (inputLaw W μ) ((W : Measure Profile).map (addSlope m)) ∧
    Integrable (fun p => Y p 0) (inputLaw W μ) ∧
    (∫ p, Y p 0 ∂inputLaw W μ) = h * m ^ 2 / 4

private theorem mirror_slope (m : ℝ) :
    mirror ∘ addSlope (-m) = addSlope m ∘ mirror := by
  funext B
  ext x
  simp [mirror, addSlope]

private theorem mirror_slope_preserving {W : ProfileLaw} (hw : TwoSided W) (m : ℝ) :
    MeasurePreserving mirror ((W : Measure Profile).map (addSlope (-m)))
      ((W : Measure Profile).map (addSlope m)) := by
  have hm (r : ℝ) : Measurable (addSlope r) :=
    (continuous_addSlope.comp (continuous_const.prodMk continuous_id)).measurable
  refine ⟨mirror_meas, ?_⟩
  rw [Measure.map_map mirror_meas (hm _), mirror_slope, ← Measure.map_map (hm _) mirror_meas,
    hw.mirror.map_eq]

/-- Transfer forward equilibrium through reflection of the independent input profile
and reflected time reversal of the reference field. -/
theorem transpose_of_forward {W : ProfileLaw} {μ : Law} (hw : TwoSided W)
    (ht : TranslationInvariant μ) (hf : FlipInvariant μ) (he : REF06.BrownianEvolution W μ) :
    TransposeBrownianEvolution W μ := by
  intro h hh m
  obtain ⟨Y, hY, heq, hlaw, hint, hmean⟩ := he h hh (-m)
  let S : LocalSample → LocalSample := Prod.map mirror (flipKernel ∘ translate (h, 0))
  have hS : MeasurePreserving S (inputLaw W μ) (inputLaw W μ) :=
    hw.mirror.prod (hf.comp ⟨translate_meas _, ht _⟩)
  let Z := mirror ∘ Y ∘ S
  have hz : (fun p => Z p 0) = fun p => Y (S p) 0 := by
    funext p
    simp [Z, mirror]
  refine ⟨Z, mirror_meas.comp (hY.comp hS.measurable), ?_, ?_, ?_, ?_⟩
  · filter_upwards [hS.quasiMeasurePreserving.ae heq] with p hp y
    obtain ⟨hb, hy⟩ := hp (-y)
    have hscore (x : ℝ) : addSlope (-m) (S p).1 (-x) + timeSlice hh (S p).2 (-x) (-y) =
        addSlope m p.1 x + spatialTranspose hh p.2 x y := by
      change addSlope (-m) (mirror p.1) (-x) +
        timeSlice hh (flipKernel (translate (h, 0) p.2)) (-x) (-y) = _
      rw [reflected_section]
      simp [addSlope, mirror]
    have hr : range (fun x => addSlope (-m) (S p).1 x + timeSlice hh (S p).2 x (-y)) =
        range (fun x => addSlope m p.1 x + spatialTranspose hh p.2 x y) := by
      ext z
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨-x, by simpa only [neg_neg] using (hscore (-x)).symm⟩
      · rintro ⟨x, rfl⟩
        exact ⟨-x, hscore x⟩
    refine ⟨hr ▸ hb, ?_⟩
    change Y (S p) (-y) = _
    rw [hy]
    simp only [flowAt, transposeAt, dite_eq_left hh]
    exact congrArg sSup hr
  · have hrepin : REF06.repin ∘ Z = mirror ∘ (REF06.repin ∘ Y) ∘ S := by
      funext p
      ext x
      simp [REF06.repin, Z, mirror]
    rw [hrepin]
    exact (mirror_slope_preserving hw m).comp (hlaw.comp hS)
  · rw [hz]
    exact hS.integrable_comp_of_integrable hint
  · change (∫ p, (fun p => Z p 0) p ∂_) = _
    rw [hz]
    have hp : Measurable (fun p => Y p 0) := (ContinuousMap.measurable_eval (0 : ℝ)).comp hY
    rw [Bridge.transport hS hp, hmean, neg_sq]

/-- Zero-drift transposed increments have Brownian law for each real duration, including zero. -/
theorem TransposeBrownianEvolution.increments {W : ProfileLaw} {μ : Law}
    (he : TransposeBrownianEvolution W μ) {h : ℝ} (hh : 0 ≤ h) :
    ∃ R : LocalSample → Profile, MeasurePreserving R (inputLaw W μ) (W : Measure Profile) ∧
      ∀ᵐ p ∂inputLaw W μ, ∀ x y,
        R p x - R p y = transposeAt p.2 h p.1 x - transposeAt p.2 h p.1 y := by
  rcases hh.eq_or_lt with hz | hp
  · subst h
    exact ⟨Prod.fst, measurePreserving_fst, ae_of_all _ fun p x y => by simp [transposeAt]⟩
  obtain ⟨Y, _, hY, hlaw, _, _⟩ := he h hp 0
  have hzero : addSlope 0 = id := by
    funext B
    ext x
    simp [addSlope]
  rw [hzero, Measure.map_id] at hlaw
  refine ⟨REF06.repin ∘ Y, hlaw, ?_⟩
  filter_upwards [hY] with p he x y
  change (Y p x - Y p 0) - (Y p y - Y p 0) = _
  rw [sub_sub_sub_cancel_right, (he x).2, (he y).2, hzero]
  rfl

/-- Specialize to the interface used by the rational-time comparison. -/
theorem TransposeBrownianEvolution.equilibrium {W : ProfileLaw} {μ : Law}
    (he : TransposeBrownianEvolution W μ) : TransposeEquilibrium W μ :=
  fun _ hh _ => he.increments hh

/-- The actual transposed variational height at zero is integrable with
the same mean as the forward height. -/
theorem TransposeBrownianEvolution.height {W : ProfileLaw} {μ : Law}
    (he : TransposeBrownianEvolution W μ) {h : ℝ} (hh : 0 < h) (m : ℝ) :
    Integrable (fun p : LocalSample => transposeAt p.2 h (addSlope m p.1) 0) (inputLaw W μ) ∧
      (∫ p, transposeAt p.2 h (addSlope m p.1) 0 ∂inputLaw W μ) = h * m ^ 2 / 4 := by
  obtain ⟨Y, -, hY, -, hi, hm⟩ := he h hh m
  have ha : (fun p => Y p 0) =ᵐ[inputLaw W μ]
      (fun p => transposeAt p.2 h (addSlope m p.1) 0) :=
    hY.mono fun _ he' => (he' 0).2
  exact ⟨hi.congr ha, (integral_congr_ae ha.symm).trans hm⟩

/-- All positive real durations and all drift parameters, for the same
reference law as the forward theorem. -/
theorem reference {A : IN02.SheetLaw} {W : ProfileLaw} (hw : TwoSided W)
    (dov : IN02.Source A) (dv : IN03.Source (REF01.DL dov)) :
    TransposeBrownianEvolution W (REF01.DL dov) :=
  transpose_of_forward hw (REF01.reference dov).1 (reversal dv) (REF06.reference hw dov dv)

/-- The zero-drift comparison interface, including time zero. -/
theorem transpose {A : IN02.SheetLaw} {W : ProfileLaw} (hw : TwoSided W)
    (dov : IN02.Source A) (dv : IN03.Source (REF01.DL dov)) :
    TransposeEquilibrium W (REF01.DL dov) :=
  (reference hw dov dv).equilibrium

end KSZ.Work.REF07

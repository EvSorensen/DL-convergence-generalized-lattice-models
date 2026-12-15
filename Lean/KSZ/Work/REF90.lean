import KSZ.Work.REF02
import KSZ.Work.REF05

/-!
# Reference balance in the one-sided comparison (§6.1, eq:adjoint)

The reference throughout is the single DOV witness of REF-01. The
symmetric model in REF-05 supplies the staggered-layer reversal
(Stationary.stationary_reverse and LatticeBalance.aligned_mark).
Stationary.pin_limit keeps the change of height with the two centered
profiles. Stationary.balance_at_limit passes their involution to the
limit. Trial.Balance.integrated then integrates the free pin and
Trial.IntegratedBalance.balance recovers the pinned law by a unit slice.

The rational durations here include every Test.t and Test.duration m
for m positive. No symmetry of a candidate kernel is used.
-/

open MeasureTheory
open scoped ENNReal
noncomputable section
namespace KSZ.Work.REF90
open Window

variable {A : IN02.SheetLaw} {W : ProfileLaw} {δ : ℝ}
  (dov : IN02.Source A) (dv : IN03.Source (REF01.DL dov))

include dv in
/-- Swap and negate the two profiles after integrating over their common pin. -/
theorem adjoint : ReferenceAdjoint (REF01.DL dov) :=
  (REF05.reference dov dv).adjoint (REF02.square dov)

include dv in
/-- This supplies the reference balance field used by the comparison. -/
theorem balance (hw : TwoSided W) : ReferenceBalance W (REF01.DL dov) :=
  (adjoint dov dv).balance W hw

/-- The trial's lifted output is the actual evolution from the shifted input.
One exceptional set works for every real pin and every output coordinate. -/
theorem lifted_flow (hw : TwoSided W) (hd : 0 < δ) (hr : ∃ q : ℚ, δ = (q:ℝ))
    (T : Trial W (REF01.DL dov) δ) :
    ∀ᵐ p ∂inputLaw W (REF01.DL dov), ∀ c y : ℝ,
      (T.lifted (p,c)).2 y = flowAt p.2 δ (T.lifted (p,c)).1 y := by
  obtain ⟨q,rfl⟩ := hr
  let τ : Times := ⟨0,q,by simpa using hd⟩
  filter_upwards [T.eq, Measure.quasiMeasurePreserving_fst.ae (PairBounds.slow hw),
    Measure.quasiMeasurePreserving_snd.ae (REF02.upper dov τ)] with p ht hb hk c y
  obtain ⟨a,ha⟩ := hb
  have hm : Probe.Mild p.1 := ⟨a,fun x => by linarith [ha x,abs_nonneg x]⟩
  have hs := (OrderIso.addRight c).map_ciSup ((Probe.coercive hk hm).boundedAbove y)
  change T.Y p y + c = flowAt p.2 τ.t (fun x => p.1 x + c) y
  rw [ht y, τ.flowAt_eq rfl, τ.flowAt_eq rfl]
  refine hs.trans ?_
  apply congrArg iSup
  funext x
  exact add_right_comm _ _ _

section
include dv

/-- The two laws are equal with the first profile pinned at zero. In particular,
the same height Y(0) is used in both coordinates of the reversed pair. -/
theorem pinned (hw : TwoSided W) (hd : 0 < δ) (hr : ∃ q : ℚ, δ = (q:ℝ))
    (T : Trial W (REF01.DL dov) δ) :
    (inputLaw W (REF01.DL dov)).map (fun p =>
      (ContinuousMap.const ℝ (T.Y p 0) - T.Y p, ContinuousMap.const ℝ (T.Y p 0) - p.1)) =
    (inputLaw W (REF01.DL dov)).map (fun p => (p.1,T.Y p)) :=
  balance dov dv hw δ hd hr T

/-- A measurable Brownian evolution exists at each comparison duration.
Neither balance identity needs to be assumed for this version. -/
theorem realization (hw : TwoSided W) (hd : 0 < δ) (hr : ∃ q : ℚ, δ = (q:ℝ)) :
    ∃ T : Trial W (REF01.DL dov) δ, T.Balance ∧ T.IntegratedBalance := by
  obtain ⟨T⟩ := trial_exists hw (REF02.upper dov) hd hr
  exact ⟨T, balance dov dv hw δ hd hr T, adjoint dov dv W hw δ hd hr T⟩

/-- Equality on the Lebesgue lift for arbitrary nonnegative measurable pair
tests. Neither test integral is required to be finite. -/
theorem integrated (hw : TwoSided W) (hd : 0 < δ) (hr : ∃ q : ℚ, δ = (q:ℝ))
    (T : Trial W (REF01.DL dov) δ) {F : Profile × Profile → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, F (T.lifted z) ∂(inputLaw W (REF01.DL dov)).prod volume) =
      ∫⁻ z, F (-(T.lifted z).2, -(T.lifted z).1)
        ∂(inputLaw W (REF01.DL dov)).prod volume := by
  have he := adjoint dov dv W hw δ hd hr T
  unfold Trial.IntegratedBalance at he
  rw [← lintegral_map hF T.lifted_meas, ← he,
    lintegral_map hF (Trial.dual_meas.comp T.lifted_meas)]
  rfl

/-- Product tests for the adjoint. If the lifted pair is (B+c,Y+c), then
F and G on the right read −Y−c and −B−c, respectively. -/
theorem adjoint_test (hw : TwoSided W) (hd : 0 < δ) (hr : ∃ q : ℚ, δ = (q:ℝ))
    (T : Trial W (REF01.DL dov) δ) {F G : Profile → ℝ≥0∞}
    (hF : Measurable F) (hG : Measurable G) :
    (∫⁻ z, F (T.lifted z).1 * G (T.lifted z).2
        ∂(inputLaw W (REF01.DL dov)).prod volume) =
      ∫⁻ z, F (-(T.lifted z).2) * G (-(T.lifted z).1)
        ∂(inputLaw W (REF01.DL dov)).prod volume :=
  integrated dov dv hw hd hr T (F := fun p => F p.1 * G p.2)
    ((hF.comp measurable_fst).mul (hG.comp measurable_snd))

/-- Exchange the two barriers at the exact short duration in each hybrid
step, retaining the same real shift. -/
theorem barrier_test (hw : TwoSided W) (D : Test W) {m : ℕ} (hm : 0 < m)
    (T : Trial W (REF01.DL dov) (D.duration m)) (L V : ProfileLaw) (s : ℝ) :
    T.test L V s = T.test V L s :=
  T.balance_test (balance dov dv hw _ (D.duration_pos hm) (D.duration_rat m) T) L V s

end

/-! ### The adjoint on nonnegative tests with respect to the free height measure -/

/-- Add a common height to a profile pinned at zero. -/
def liftPin (z : Profile × ℝ) : Profile := z.1 + ContinuousMap.const ℝ z.2

/-- The measure 𝔪 of §6.1, with Lebesgue measure on the height. -/
def freeLaw (W : ProfileLaw) : Measure Profile :=
  ((W : Measure Profile).prod volume).map liftPin

theorem liftPin_meas : Measurable liftPin := by
  have hc : Measurable (fun z : Profile × ℝ => ContinuousMap.const ℝ z.2) :=
    ContinuousMap.measurable_iff_eval.mpr fun _ => measurable_snd
  exact measurable_fst.add hc

theorem freeLaw_sign (hw : TwoSided W) :
    MeasurePreserving (fun f : Profile => -f) (freeLaw W) (freeLaw W) := by
  have hs := hw.sign.prod (Measure.measurePreserving_neg (volume : Measure ℝ))
  have he : (fun f : Profile => -f) ∘ liftPin =
      liftPin ∘ Prod.map (fun f : Profile => -f) (fun c : ℝ => -c) := by
    funext z
    ext x
    simp [liftPin, add_comm]
  refine ⟨measurable_id.neg, ?_⟩
  unfold freeLaw
  rw [Measure.map_map (show Measurable (fun f : Profile => -f) from measurable_id.neg)
    liftPin_meas, he, ← Measure.map_map liftPin_meas hs.measurable, hs.map_eq]

theorem freeLaw_test {F : Profile → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ f, F f ∂freeLaw W) =
      ∫⁻ c : ℝ, ∫⁻ B, F (B + ContinuousMap.const ℝ c) ∂(W : Measure Profile) := by
  rw [freeLaw, lintegral_map hF liftPin_meas]
  exact lintegral_prod_symm _ (hF.comp liftPin_meas).aemeasurable

private def splitPin (f : Profile) : Profile × ℝ :=
  (f - ContinuousMap.const ℝ (f 0), f 0)

private theorem split_meas : Measurable splitPin := by
  have hc : Measurable (fun f : Profile => ContinuousMap.const ℝ (f 0)) :=
    ContinuousMap.measurable_iff_eval.mpr fun _ => ContinuousMap.measurable_eval _
  exact (measurable_id.sub hc).prodMk (ContinuousMap.measurable_eval _)

private theorem split_preserves (hw : TwoSided W) :
    MeasurePreserving splitPin (freeLaw W) ((W : Measure Profile).prod volume) := by
  have hz : ∀ᵐ f ∂(W : Measure Profile), f 0 = 0 := by
    simpa using hw.1.eval_zero_ae_eq_zero
  refine ⟨split_meas, ?_⟩
  rw [freeLaw, Measure.map_map split_meas liftPin_meas]
  refine (Measure.map_congr ?_).trans Measure.map_id
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hz] with z h
  change z.1 0 = 0 at h
  ext <;> simp [liftPin, splitPin, h]

/-- Restricting the height at the origin to bounded bands makes 𝔪 finite. -/
theorem freeLaw_sigmaFinite (hw : TwoSided W) : SigmaFinite (freeLaw W) :=
  (split_preserves hw).sigmaFinite

variable {ν : Law}

/-- Restore the original input height after evaluating the pinned trial.
The output height change is retained. -/
def freeOutput (T : Trial W ν δ) (p : LocalSample) : Profile :=
  T.Y ((splitPin p.1).1, p.2) + ContinuousMap.const ℝ (p.1 0)

theorem freeOutput_meas (T : Trial W ν δ) : Measurable (freeOutput T) := by
  have hc : Measurable (fun p : LocalSample => ContinuousMap.const ℝ (p.1 0)) :=
    ContinuousMap.measurable_iff_eval.mpr fun _ =>
      (ContinuousMap.measurable_eval (0 : ℝ)).comp (measurable_fst (α := Profile) (β := Kernel))
  exact (T.meas.comp ((split_meas.comp measurable_fst).fst.prodMk measurable_snd)).add hc

private def coords (p : LocalSample) : LocalSample × ℝ :=
  (((splitPin p.1).1, p.2), p.1 0)

private theorem coords_preserves (hw : TwoSided W) (ν : Law) :
    MeasurePreserving coords ((freeLaw W).prod (ν : Measure Kernel))
      ((inputLaw W ν).prod volume) := by
  let := freeLaw_sigmaFinite hw
  let B := (W : Measure Profile)
  let K := (ν : Measure Kernel)
  let V := (volume : Measure ℝ)
  have h₁ := (split_preserves hw).prod (MeasurePreserving.id K)
  have h₂ := (measurePreserving_prodAssoc B V K).comp h₁
  have h₃ := ((MeasurePreserving.id B).prod
    (Measure.measurePreserving_swap (μ := V) (ν := K))).comp h₂
  exact ((measurePreserving_prodAssoc B K V).symm MeasurableEquiv.prodAssoc).comp h₃

private theorem coords_input (T : Trial W ν δ) (p : LocalSample) :
    (T.lifted (coords p)).1 = p.1 := by
  ext x
  simp [Trial.lifted, Trial.translatePair, Trial.chain, coords, splitPin]

/-- Identification with the variational formula under 𝔪 times the independent
landscape law. The exceptional set does not depend on the output location. -/
theorem freeOutput_flow (hw : TwoSided W) (hd : 0 < δ) (hr : ∃ q : ℚ, δ = (q:ℝ))
    (T : Trial W (REF01.DL dov) δ) :
    ∀ᵐ p ∂(freeLaw W).prod (REF01.DL dov : Measure Kernel), ∀ y : ℝ,
      freeOutput T p y = flowAt p.2 δ p.1 y := by
  have h := Measure.quasiMeasurePreserving_fst.comp
    (coords_preserves hw (REF01.DL dov)).quasiMeasurePreserving
  filter_upwards [h.ae (lifted_flow dov hw hd hr T)] with p hp y
  have he := hp (p.1 0) y
  change freeOutput T p y = flowAt p.2 δ (T.lifted (coords p)).1 y at he
  rwa [coords_input] at he

/-- Q applied to a nonnegative profile test. -/
def action (T : Trial W ν δ) (G : Profile → ℝ≥0∞) (f : Profile) : ℝ≥0∞ :=
  ∫⁻ K, G (freeOutput T (f,K)) ∂(ν : Measure Kernel)

theorem action_meas (T : Trial W ν δ) {G : Profile → ℝ≥0∞} (hG : Measurable G) :
    Measurable (action T G) :=
  Measurable.lintegral_prod_right (hG.comp (freeOutput_meas T))

private theorem pairing (hw : TwoSided W) (T : Trial W ν δ)
    {F G : Profile → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G) :
    (∫⁻ f, F f * action T G f ∂freeLaw W) =
      ∫⁻ z, F (T.lifted z).1 * G (T.lifted z).2 ∂(inputLaw W ν).prod volume := by
  let H := fun z => F (T.lifted z).1 * G (T.lifted z).2
  have hH : Measurable H := (hF.comp T.lifted_meas.fst).mul (hG.comp T.lifted_meas.snd)
  have hc := coords_preserves hw ν
  refine Eq.trans ?_ (hc.lintegral_comp hH)
  refine Eq.trans ?_ (lintegral_prod (μ := freeLaw W) (ν := (ν : Measure Kernel))
    (H ∘ coords) (hH.comp hc.measurable).aemeasurable).symm
  refine lintegral_congr fun f => ?_
  have hm : Measurable (fun K => G (freeOutput T (f,K))) :=
    (hG.comp (freeOutput_meas T)).comp (measurable_const.prodMk measurable_id)
  rw [action, ← lintegral_const_mul _ hm]
  refine lintegral_congr fun K => ?_
  dsimp only [Function.comp_apply, H]
  rw [coords_input]
  rfl

include dv in
/-- The operator form of (adjoint), Q* = ℛ Q ℛ with ℛF(f) = F(−f).
It holds on all nonnegative measurable tests, even for infinite pairings. -/
theorem operator_adjoint (hw : TwoSided W) (hd : 0 < δ) (hr : ∃ q : ℚ, δ = (q:ℝ))
    (T : Trial W (REF01.DL dov) δ) {F G : Profile → ℝ≥0∞}
    (hF : Measurable F) (hG : Measurable G) :
    (∫⁻ f, F f * action T G f ∂freeLaw W) =
      ∫⁻ f, G f * action T (fun g => F (-g)) (-f) ∂freeLaw W := by
  have hRF : Measurable (fun g : Profile => F (-g)) := hF.comp measurable_id.neg
  have hRG : Measurable (fun g : Profile => G (-g)) := hG.comp measurable_id.neg
  have hflip := (freeLaw_sign hw).lintegral_comp
    (f := fun f => G (-f) * action T (fun g => F (-g)) f) (hRG.mul (action_meas T hRF))
  rw [pairing hw T hRG hRF] at hflip
  rw [pairing hw T hF hG, adjoint_test dov dv hw hd hr T hF hG]
  refine Eq.trans ?_ (Eq.trans hflip.symm ?_)
  · exact lintegral_congr fun _ => mul_comm _ _
  · simp

/-- Different measurable versions of the pinned trial give the same
transition for almost every input, simultaneously for all tests. -/
theorem action_eq (hw : TwoSided W) (hd : 0 < δ) (hr : ∃ q : ℚ, δ = (q:ℝ))
    (T S : Trial W (REF01.DL dov) δ) :
    ∀ᵐ f ∂freeLaw W, ∀ G : Profile → ℝ≥0∞, action T G f = action S G f := by
  have he : ∀ᵐ p ∂(freeLaw W).prod (REF01.DL dov : Measure Kernel),
      freeOutput T p = freeOutput S p := by
    filter_upwards [freeOutput_flow dov hw hd hr T, freeOutput_flow dov hw hd hr S]
      with p ht hs
    exact ContinuousMap.ext fun y => (ht y).trans (hs y).symm
  filter_upwards [Measure.ae_ae_of_ae_prod he] with f hf G
  exact lintegral_congr_ae (hf.mono fun _ h => congrArg G h)

include dv in
/-- The free height measure is invariant for the reference transition. -/
theorem action_invariant (hw : TwoSided W) (hd : 0 < δ) (hr : ∃ q : ℚ, δ = (q:ℝ))
    (T : Trial W (REF01.DL dov) δ) {G : Profile → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ f, action T G f ∂freeLaw W) = ∫⁻ f, G f ∂freeLaw W := by
  have h := operator_adjoint dov dv hw hd hr T (F := fun _ => 1) measurable_const hG
  simpa [action] using h

end KSZ.Work.REF90

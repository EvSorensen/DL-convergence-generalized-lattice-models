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

end KSZ.Work.REF90

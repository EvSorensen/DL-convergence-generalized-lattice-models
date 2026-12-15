import KSZ.Harris
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
Integrating over the absolute pin and the independent shift on one cell.
The unscaled height integral is actual Lebesgue measure. The conditional
Brownian comparison works on any ordered increment space satisfying Harris.
-/

open MeasureTheory Set Filter
noncomputable section

namespace KSZ
namespace Cell

variable {Z Ω : Type*}

/-- A close cell with center x and U-minimizer y. The witness z can depend
on the shift. We include the good-event inequalities in the integrand. -/
def pins (L U B Y : Z → ℝ) (x y : Z) (η s : ℝ) : Set ℝ :=
  {c | (∀ a, L a + s ≤ B a + c ∧ Y a + c ≤ U a) ∧
       (∀ a, B a - Y a ≤ η) ∧ L x - L y ≤ η ∧ B x - B y ≤ η ∧
       ∃ z, U y ≤ U z ∧ L z - L x ≤ η ∧ U z - (L z + s) < 10 * η}

def mass (L U B Y : Z → ℝ) (x y : Z) (η s : ℝ) : ℝ :=
  volume.real (pins L U B Y x y η s)

theorem necessary {L U B Y : Z → ℝ} {x y : Z} {η s c : ℝ}
    (h : c ∈ pins L U B Y x y η s) :
    s ∈ Icc (U y - L x - 11*η) (U y - L x + 2*η) ∧
    c ∈ Icc (L x + s - B x) (L x + s - B x + 13*η) ∧
    LowerContact L x η (fun a => B a - B x) ∧
    UpperContact U (U y) η (fun a => B a - B x) := by
  rcases h with ⟨ht, he, hl, hb, z, hy, hz, hgap⟩
  have ha : Admissible L U B s η c := by
    intro a
    exact ⟨(ht a).1, by linarith [(ht a).2, he a]⟩
  obtain ⟨hs, hp, h₁, h₂⟩ := contactWindows hy hl hz hb hgap ha
  exact ⟨hs, hp c ha, h₁, h₂⟩

theorem pinBound (L U B Y : Z → ℝ) (x y : Z) {η : ℝ} (hη : 0 ≤ η) (s : ℝ) :
    mass L U B Y x y η s ≤
    (Icc (U y - L x - 11*η) (U y - L x + 2*η)).indicator (fun _ => 13*η) s := by
  by_cases h : s ∈ Icc (U y - L x - 11*η) (U y - L x + 2*η)
  · rw [indicator_of_mem h]
    have hi : pins L U B Y x y η s ⊆ Icc (L x + s - B x) (L x + s - B x + 13*η) :=
      fun _ hc => (necessary hc).2.1
    unfold mass
    apply (measureReal_mono hi measure_Icc_lt_top.ne).trans
    rw [Real.volume_real_Icc]
    exact max_le (by linarith) (by linarith)
  · have he : pins L U B Y x y η s = ∅ :=
      eq_empty_of_forall_notMem fun _ hc => h (necessary hc).1
    simp [mass, he, h]

/-- Bounded density only enters via interval probabilities. -/
def IntervalBound (σ : Measure ℝ) (D : ℝ) : Prop :=
  ∀ a b : ℝ, a ≤ b → σ.real (Icc a b) ≤ D * (b-a)

theorem shiftBound (L U B Y : Z → ℝ) (x y : Z) {η D : ℝ}
    (hη : 0 ≤ η) (σ : Measure ℝ) [IsProbabilityMeasure σ]
    (hd : IntervalBound σ D) (hi : Integrable (mass L U B Y x y η) σ) :
    (∫ s, mass L U B Y x y η s ∂σ) ≤ 169*D*η^2 := by
  have hb := integral_mono hi
    ((integrable_const (13*η)).indicator measurableSet_Icc) (pinBound L U B Y x y hη)
  rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul] at hb
  refine hb.trans ?_
  have h := hd (U y - L x - 11*η) (U y - L x + 2*η) (by linarith)
  refine (mul_le_mul_of_nonneg_right h (show 0 ≤ 13*η by linarith)).trans ?_
  exact le_of_eq (by ring)

variable [MeasurableSpace Ω] [Preorder Ω]

/-- Fixing the barriers, integrate over the independent shift, then the
increment process. The output profile Y can still depend on the input.
The only dependence assumption is Harris for the increment coordinates.
No modulus of continuity or distributional assumption is imposed on U. -/
theorem integrated (L U : Z → ℝ) (x y : Z) (B Y : Ω → Z → ℝ) {η D : ℝ}
    (hη : 0 ≤ η) (hD : 0 ≤ D)
    (σ : Measure ℝ) [IsProbabilityMeasure σ] (hd : IntervalBound σ D)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hh : Harris μ)
    (hm : Monotone (fun w a => B w a - B w x))
    (he : MeasurableSet {w | LowerContact L x η (fun a => B w a - B w x)})
    (hu : MeasurableSet {w | UpperContact U (U y) η (fun a => B w a - B w x)})
    (hi : ∀ w, Integrable (mass L U (B w) (Y w) x y η) σ)
    (ha : Integrable (fun w => ∫ s, mass L U (B w) (Y w) x y η s ∂σ) μ) :
    (∫ w, ∫ s, mass L U (B w) (Y w) x y η s ∂σ ∂μ) ≤
      μ.real {w | LowerContact L x η (fun a => B w a - B w x)} *
      μ.real {w | UpperContact U (U y) η (fun a => B w a - B w x)} *
      (169*D*η^2) := by
  let E := {w | LowerContact L x η (fun a => B w a - B w x)}
  let H := {w | UpperContact U (U y) η (fun a => B w a - B w x)}
  have hb : ∀ w, (∫ s, mass L U (B w) (Y w) x y η s ∂σ) ≤
      (E ∩ H).indicator (fun _ => 169*D*η^2) w := by
    intro w
    by_cases hw : w ∈ E ∩ H
    · rw [indicator_of_mem hw]
      exact shiftBound _ _ _ _ x y hη σ hd (hi w)
    · rw [indicator_of_notMem hw]
      have hempty (s : ℝ) : pins L U (B w) (Y w) x y η s = ∅ :=
        eq_empty_of_forall_notMem fun _ hc => hw (necessary hc).2.2
      simp [mass, hempty]
  have ht := integral_mono ha ((integrable_const _).indicator (he.inter hu)) hb
  rw [integral_indicator_const _ (he.inter hu), smul_eq_mul] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right
    (hh.contacts L U x (U y) η _ hm he hu)
    (mul_nonneg (mul_nonneg (by norm_num) hD) (sq_nonneg η)))

end Cell
end KSZ

import KSZ.Contact
import Mathlib.MeasureTheory.Integral.Prod

/-!
Harris inequality for functions with opposite monotonicities on a product
probability space. Independent outward increments enter through a monotone
map. Indicators may involve all the coordinates of the product at once.
-/

open MeasureTheory
noncomputable section
namespace KSZ

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Measurable tests with values in the unit interval. -/
structure UnitTest (f : X → ℝ) : Prop where
  meas : Measurable f
  range : ∀ x, 0 ≤ f x ∧ f x ≤ 1

namespace UnitTest

theorem mul {f g : X → ℝ} (hf : UnitTest f) (hg : UnitTest g) :
    UnitTest (fun x => f x * g x) := by
  refine ⟨hf.meas.mul hg.meas, fun x => ⟨mul_nonneg (hf.range x).1 (hg.range x).1, ?_⟩⟩
  simpa using mul_le_mul (hf.range x).2 (hg.range x).2 (hg.range x).1 zero_le_one

theorem int {f : X → ℝ} (hf : UnitTest f) (μ : Measure X) [IsFiniteMeasure μ] :
    Integrable f μ := by
  apply (integrable_const (1 : ℝ)).mono' hf.meas.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hf.range x).1]
    exact (hf.range x).2

theorem slice {f : X × Y → ℝ} (hf : UnitTest f) (x : X) :
    UnitTest (fun y => f (x,y)) :=
  ⟨hf.meas.comp (measurable_const.prodMk measurable_id), fun y => hf.range (x,y)⟩

theorem average {f : X × Y → ℝ} (hf : UnitTest f) (ν : Measure Y) [IsProbabilityMeasure ν] :
    UnitTest (fun x => ∫ y, f (x,y) ∂ν) := by
  refine ⟨hf.meas.stronglyMeasurable.integral_prod_right'.measurable, fun x => ⟨?_, ?_⟩⟩
  · exact integral_nonneg fun y => (hf.range (x,y)).1
  · have h := integral_mono ((hf.slice x).int ν) (integrable_const (1 : ℝ))
      (fun y => (hf.range (x,y)).2)
    simpa using h

theorem indicator {s : Set X} (hs : MeasurableSet s) : UnitTest (s.indicator fun _ => (1 : ℝ)) := by
  refine ⟨measurable_const.indicator hs, ?_⟩
  intro x
  by_cases h : x ∈ s <;> simp [h]

end UnitTest

/-- Opposite-monotonicity form of the association inequality. -/
def Harris [Preorder X] (μ : Measure X) : Prop :=
  ∀ f g : X → ℝ, UnitTest f → UnitTest g → Monotone f → Antitone g →
    (∫ x, f x * g x ∂μ) ≤ (∫ x, f x ∂μ) * ∫ x, g x ∂μ

theorem harrisReal (μ : Measure ℝ) [IsProbabilityMeasure μ] : Harris μ := by
  intro f g uf ug hf hg
  have hi := uf.int μ
  have hj := ug.int μ
  have hij := (uf.mul ug).int μ
  have one (x y : ℝ) : f x * g x + f y * g y ≤ f x * g y + f y * g x := by
    rcases le_total x y with h | h
    · nlinarith [mul_nonneg (sub_nonneg.mpr (hf h)) (sub_nonneg.mpr (hg h))]
    · nlinarith [mul_nonneg (sub_nonneg.mpr (hf h)) (sub_nonneg.mpr (hg h))]
  have first (x : ℝ) : f x * g x + (∫ y, f y * g y ∂μ) ≤
      f x * (∫ y, g y ∂μ) + (∫ y, f y ∂μ) * g x := by
    have h := integral_mono ((integrable_const (f x * g x)).add hij)
      ((hj.const_mul (f x)).add (hi.mul_const (g x))) (one x)
    simp only [Pi.add_apply] at h
    rw [integral_add (integrable_const _) hij, integral_add (hj.const_mul _) (hi.mul_const _),
      integral_const_mul (f x) g, integral_mul_const (g x) f] at h
    simpa using h
  have h := integral_mono (hij.add (integrable_const (∫ y, f y * g y ∂μ)))
    ((hi.mul_const (∫ y, g y ∂μ)).add (hj.const_mul (∫ y, f y ∂μ))) first
  simp only [Pi.add_apply] at h
  rw [integral_add hij (integrable_const _), integral_add (hi.mul_const _) (hj.const_mul _),
    integral_mul_const, integral_const_mul] at h
  simp at h
  linarith

variable [Preorder X] [Preorder Y]

/-- Tensorization. In particular any finite iterated product of real increment
laws satisfies the inequality, with no assumption on their densities. -/
theorem Harris.prod {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hx : Harris μ) (hy : Harris ν) : Harris (μ.prod ν) := by
  intro f g uf ug hf hg
  rw [integral_prod _ ((uf.mul ug).int _), integral_prod _ (uf.int _),
    integral_prod _ (ug.int _)]
  have hF := uf.average ν
  have hG := ug.average ν
  refine (integral_mono (((uf.mul ug).average ν).int μ) ((hF.mul hG).int μ) ?_).trans
    (hx _ _ hF hG ?_ ?_)
  · intro x
    exact hy _ _ (uf.slice x) (ug.slice x) (fun _ _ h => hf ⟨le_rfl,h⟩)
      (fun _ _ h => hg ⟨le_rfl,h⟩)
  · intro a b h
    exact integral_mono ((uf.slice a).int ν) ((uf.slice b).int ν) fun _ => hf ⟨h,le_rfl⟩
  · intro a b h
    exact integral_mono ((ug.slice b).int ν) ((ug.slice a).int ν) fun _ => hg ⟨h,le_rfl⟩

theorem Harris.events {μ : Measure X} (h : Harris μ) (s t : Set X)
    (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hup : ∀ ⦃x y⦄, x ≤ y → x ∈ s → y ∈ s)
    (hdown : ∀ ⦃x y⦄, x ≤ y → y ∈ t → x ∈ t) :
    μ.real (s ∩ t) ≤ μ.real s * μ.real t := by
  have hf : Monotone (s.indicator fun _ => (1 : ℝ)) := by
    intro x y hxy
    by_cases hx : x ∈ s
    · simp [hx, hup hxy hx]
    · simpa [hx] using ((UnitTest.indicator hs).range y).1
  have hg : Antitone (t.indicator fun _ => (1 : ℝ)) := by
    intro x y hxy
    by_cases hy : y ∈ t
    · simp [hy, hdown hxy hy]
    · simpa [hy] using ((UnitTest.indicator ht).range x).1
  have hi : (fun x => s.indicator (fun _ => (1 : ℝ)) x * t.indicator (fun _ => (1 : ℝ)) x) =
      (s ∩ t).indicator (fun _ => (1 : ℝ)) := by
    funext x
    by_cases a : x ∈ s <;> by_cases b : x ∈ t <;> simp [a,b]
  have h' := h _ _ (UnitTest.indicator hs) (UnitTest.indicator ht) hf hg
  rw [hi, integral_indicator_const 1 (hs.inter ht), integral_indicator_const 1 hs,
    integral_indicator_const 1 ht] at h'
  simpa using h'

/-- Fixed-barrier estimate. The increments map may include two independent
outward walks and need not be invertible. -/
theorem Harris.contacts {Z : Type*} {μ : Measure X} (h : Harris μ)
    (L U : Z → ℝ) (x : Z) (u η : ℝ) (b : X → Z → ℝ) (hb : Monotone b)
    (he : MeasurableSet {w | LowerContact L x η (b w)})
    (hh : MeasurableSet {w | UpperContact U u η (b w)}) :
    μ.real ({w | LowerContact L x η (b w)} ∩ {w | UpperContact U u η (b w)}) ≤
    μ.real {w | LowerContact L x η (b w)} * μ.real {w | UpperContact U u η (b w)} :=
  h.events _ _ he hh (fun _ _ hw => lower_inc L x η (hb hw))
    (fun _ _ hw => upper_dec U u η (hb hw))

end KSZ

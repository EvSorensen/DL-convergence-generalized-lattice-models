import KSZ.Work.IN02
import PathLaws.LastPassage.ContinuumLandscapeLawInterface
import Mathlib.Probability.Independence.InfinitePi

/-!
# Coordinate transport for the DOV landscape law

The upstream DOV point is ordered as (x,y,s,t).  The KSZ source uses
((x,s),(y,t)).  This file preserves the two time directions and uses
one continuous-field transformation simultaneously on all time slices.
-/

open MeasureTheory ProbabilityTheory Set PathLaws.DL KSZ.Work.IN02

noncomputable section
namespace KSZ.Work.DOV

abbrev UpPoint := {z : Fin 4 → ℝ // z 2 < z 3}
abbrev UpField := C(UpPoint, ℝ)

local instance : LocallyCompactSpace UpPoint :=
  IsOpen.locallyCompactSpace (isOpen_lt (continuous_apply 2) (continuous_apply 3))

/-- Rearrange coordinates before applying KSZ's time-first convention in REF01. -/
def coordinates : UpPoint ≃ₜ Point where
  toFun p := ⟨((p.val 0, p.val 2), (p.val 1, p.val 3)), p.property⟩
  invFun p := continuumMetricPoint p.val.1.1 p.val.2.1 p.val.1.2 p.val.2.2 p.property
  left_inv p := by
    apply Subtype.ext
    funext i
    fin_cases i <;> rfl
  right_inv _ := rfl
  continuous_toFun := by
    have h : ∀ i : Fin 4, Continuous (fun p : UpPoint => p.val i) :=
      fun i => (continuous_apply i).comp continuous_subtype_val
    exact (((h 0).prodMk (h 2)).prodMk ((h 1).prodMk (h 3))).subtype_mk _
  continuous_invFun := by
    unfold continuumMetricPoint
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop

def toNative : UpField ≃ₜ Landscape :=
  coordinates.arrowCongr (Homeomorph.refl ℝ)

theorem toNative_apply (L : UpField) (p : Point) :
    toNative L p = L (continuumMetricPoint p.val.1.1 p.val.2.1 p.val.1.2 p.val.2.2 p.property) :=
  rfl

def native (P : ProbabilityMeasure UpField) : NativeLaw := P.map toNative

theorem preserves (P : ProbabilityMeasure UpField) :
    MeasurePreserving toNative P.toMeasure (native P).toMeasure :=
  ⟨toNative.continuous.measurable, rfl⟩

theorem preserves_inv (P : ProbabilityMeasure UpField) :
    MeasurePreserving toNative.symm (native P).toMeasure P.toMeasure := by
  refine ⟨toNative.symm.continuous.measurable, ?_⟩
  rw [← (preserves P).map_eq,
    Measure.map_map toNative.symm.continuous.measurable (preserves P).measurable]
  simp

theorem native_inverse (Q : NativeLaw) : native (Q.map toNative.symm) = Q := by
  apply ProbabilityMeasure.toMeasure_injective
  change (Q.toMeasure.map toNative.symm).map toNative = Q.toMeasure
  rw [Measure.map_map toNative.continuous.measurable toNative.symm.continuous.measurable]
  simp

theorem slab_eq (t s : ℝ) (h : t < s) :
    continuumLandscapeSlab t s h = increment h ∘ toNative := by
  funext g
  ext p
  rfl

/-- The scale parameter in the local definition is the positive cube root of
the duration used by the upstream definition. -/
theorem scale_eq (a : ℝ) (ha : 0 < a) :
    continuumLandscapeScaleSheet (a ^ 3) (pow_pos ha 3) = scaledSheet a := by
  have h₁ : (a ^ 3) ^ ((1 : ℝ) / 3) = a := by
    rw [← Real.rpow_natCast_mul ha.le 3, show (↑(3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num,
      Real.rpow_one]
  have h₂ : (a ^ 3) ^ (-(2 : ℝ) / 3) = (a ^ 2)⁻¹ := by
    rw [← Real.rpow_natCast_mul ha.le 3,
      show (↑(3 : ℕ) : ℝ) * (-2 / 3) = -(↑(2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg ha.le, Real.rpow_natCast]
  funext f
  ext z
  change (a ^ 3) ^ ((1 : ℝ) / 3) *
    f (z.1 * (a ^ 3) ^ (-(2 : ℝ) / 3), z.2 * (a ^ 3) ^ (-(2 : ℝ) / 3)) =
    a * f (z.1 / a ^ 2, z.2 / a ^ 2)
  rw [h₁, h₂, div_eq_mul_inv, div_eq_mul_inv]

private theorem scale_duration (t a : ℝ) (ha : 0 < a) (h : t < t + a ^ 3) :
    continuumLandscapeScaleSheet (t + a ^ 3 - t) (sub_pos.mpr h) = scaledSheet a := by
  have aux (d : ℝ) (hd : 0 < d) (he : d = a ^ 3) :
      continuumLandscapeScaleSheet d hd = scaledSheet a := by
    subst d
    exact scale_eq a ha
  exact aux _ _ (add_sub_cancel_left _ _)

private theorem slab_map (P : ProbabilityMeasure UpField) (t s : ℝ) (h : t < s) :
    (native P).toMeasure.map (increment h) =
      P.toMeasure.map (continuumLandscapeSlab t s h) := by
  rw [← (preserves P).map_eq, Measure.map_map (increment_cont h).measurable
    (preserves P).measurable, slab_eq]

/-- Independence of whole continuous sheets, including the case of adjacent
intervals. The equality of the joint laws is used in both directions. -/
private theorem slab_indep (P : ProbabilityMeasure UpField) {n : ℕ}
    (t s : Fin n → ℝ) (h : ∀ i, t i < s i) :
    iIndepFun (fun i => increment (h i)) (native P).toMeasure ↔
      iIndepFun (fun i g => continuumLandscapeSlab (t i) (s i) (h i) g) P.toMeasure := by
  have hm : ∀ i, Measurable (increment (h i)) := fun i => (increment_cont _).measurable
  have hs : ∀ i, Measurable (continuumLandscapeSlab (t i) (s i) (h i)) := by
    intro i
    rw [slab_eq]
    exact (hm i).comp (preserves P).measurable
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (hm i).aemeasurable),
    iIndepFun_iff_map_fun_eq_pi_map (fun i => (hs i).aemeasurable)]
  have hj : (native P).toMeasure.map (fun g i => increment (h i) g) =
      P.toMeasure.map (fun g i => continuumLandscapeSlab (t i) (s i) (h i) g) := by
    rw [← (preserves P).map_eq, Measure.map_map (Measurable.of_eval hm)
      (preserves P).measurable]
    rfl
  rw [hj]
  simp only [slab_map]

/-- The upstream definition and KSZ's native definition agree at a fixed
unit sheet. In particular the supremum is attained, simultaneously at every
cut, on a single event of probability one. -/
theorem native_iff {σ : SheetLaw} {P : ProbabilityMeasure UpField} :
    IsLandscape σ (native P) ↔ IsContinuumLandscapeLaw σ P := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro t s hts
      obtain ⟨a, ha, rfl⟩ : ∃ a : ℝ, 0 < a ∧ s = t + a ^ 3 := by
        refine ⟨(s - t) ^ (↑(3 : ℕ) : ℝ)⁻¹, Real.rpow_pos_of_pos (sub_pos.mpr hts) _, ?_⟩
        rw [Real.rpow_inv_natCast_pow (sub_pos.mpr hts).le (by decide)]
        ring
      rw [← slab_map, scale_duration t a ha hts]
      exact h.marginal t a ha
    · intro n t s hs hd
      exact (slab_indep P t s hs).mp (h.indep n t s hs hd)
    · filter_upwards [(preserves P).quasiMeasurePreserving.ae h.composition] with g hg
      intro x y t r s htr hrs
      have hmax := hg t r s htr hrs x y
      exact ⟨fun z => hmax.2 ⟨z, rfl⟩, hmax.1⟩
  · rintro ⟨hm, hi, hc⟩
    constructor
    · intro t a ha
      have h : t < t + a ^ 3 := lt_add_of_pos_right t (pow_pos ha 3)
      rw [slab_map, hm t _ h, scale_duration t a ha h]
    · intro n t s hs hd
      exact (slab_indep P t s hs).mpr (hi n t s hs hd)
    · filter_upwards [(preserves_inv P).quasiMeasurePreserving.ae hc] with L hL
      rw [← toNative.apply_symm_apply L]
      intro t r s htr hrs x y
      obtain ⟨hu, he⟩ := hL x y t r s htr hrs
      refine ⟨he, ?_⟩
      rintro _ ⟨z, rfl⟩
      exact hu z

theorem native_unique_of {σ : SheetLaw} {P : ProbabilityMeasure UpField}
    (h : IsContinuumLandscapeLaw σ P)
    (hu : ∀ Q, IsContinuumLandscapeLaw σ Q → Q = P) :
    ∃! Q : NativeLaw, IsLandscape σ Q := by
  refine ⟨native P, native_iff.mpr h, ?_⟩
  intro Q hQ
  have h' : IsContinuumLandscapeLaw σ (Q.map toNative.symm) := by
    apply native_iff.mp
    rwa [native_inverse]
  exact (native_inverse Q).symm.trans (congrArg native (hu _ h'))

/-- The upstream fixed-sheet uniqueness theorem applies after inverse transport. -/
theorem native_unique {σ : SheetLaw} {P : ProbabilityMeasure UpField}
    (h : IsContinuumLandscapeLaw σ P) : ∃! Q : NativeLaw, IsLandscape σ Q :=
  native_unique_of h (fun Q hQ => continuumLandscapeLawInterface_unique σ Q P hQ h)

end KSZ.Work.DOV

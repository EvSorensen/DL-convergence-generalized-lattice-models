import KSZ.CopySubset
import KSZ.SmoothTransform

/-!
# Replacing all output coordinates simultaneously

The exterior endpoints use the same localized output as the interior
vector. Pay for agreement once per expanded center. On the complement
of this exceptional set the common output height cancels in every
coordinate, leaving the forward increment law.
-/

open MeasureTheory Set
noncomputable section
namespace KSZ.Window
open Endpoints

variable {W : ProfileLaw} {σ : ProbabilityMeasure ℝ} {μ : Law}
  {δ : ℝ} {t : Trial W μ δ} {c : Copies W μ} {F : Finset ℝ}
  {m : ℕ} {a b : ℝ}

variable (d : Window W σ)

/-- Both exterior heights and all observed heights read the same
profile. Unobserved entries of the middle vector are zero. -/
def fullVector (F : Finset ℝ) (a b : ℝ) (Y : ℝ → ℝ) : OutputVector :=
  (Y (d.physical a) - Y (d.physical (a-2*d.η)),
   fun x => if x ∈ F ∧ x ∈ Icc a b then Y (d.physical x) - Y (d.physical a) else 0,
   Y (d.physical (b+2*d.η)) - Y (d.physical b))

theorem fullVector_meas (F : Finset ℝ) (a b : ℝ) : Measurable (d.fullVector F a b) := by
  have hh (x : ℝ) : Measurable fun Y : ℝ → ℝ => Y (d.physical x) := measurable_pi_apply _
  refine ((hh a).sub (hh _)).prodMk (Measurable.prodMk ?_ ((hh _).sub (hh b)))
  apply Measurable.of_eval
  intro x
  by_cases hx : x ∈ F ∧ x ∈ Icc a b
  · simp only [ite_eq_left hx]
    exact (hh x).sub (hh a)
  · simp only [ite_eq_right hx]
    exact measurable_const

theorem fullVector_profile_meas (F : Finset ℝ) (a b : ℝ) :
    Measurable (fun B : Profile => d.fullVector F a b B) :=
  (d.fullVector_meas F a b).comp (Measurable.of_eval fun x => ContinuousMap.measurable_eval x)

theorem fullVector_centered (t : Trial W μ δ) (F : Finset ℝ) (a b : ℝ) (p : LocalSample) :
    d.fullVector F a b (t.centered p) = d.fullVector F a b (t.Y p) := by
  simp only [fullVector,Trial.centered,ContinuousMap.coe_mk,sub_sub_sub_cancel_right]

theorem fullVector_congr (ha : a ∈ F) (hb : b ∈ F) {Y Z : ℝ → ℝ}
    (he : ∀ x ∈ d.expanded F, Y (d.physical x) = Z (d.physical x)) :
    d.fullVector F a b Y = d.fullVector F a b Z := by
  have hl : a-2*d.η ∈ d.expanded F :=
    Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha))
  have hr : b+2*d.η ∈ d.expanded F :=
    Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb))
  have h : ∀ x ∈ F, Y (d.physical x) = Z (d.physical x) :=
    fun x hx => he x (d.subset_expanded F hx)
  unfold fullVector
  rw [he _ hl,he _ hr,h _ ha,h _ hb]
  congr 2
  funext x
  by_cases hx : x ∈ F ∧ x ∈ Icc a b
  · rw [ite_eq_left hx,ite_eq_left hx,h x hx.1]
  · rw [ite_eq_right hx,ite_eq_right hx]

private theorem full_budget {n m : ℕ} (hm : 4 ≤ m) (hc : n ≤ 3*m^370) :
    2 * ((n:ℝ) * ((m:ℝ)^1100)⁻¹) ≤ ((m:ℝ)^260)⁻¹ := by
  have hm4 : (4:ℝ) ≤ m := by exact_mod_cast hm
  have hp : 0 < (m:ℝ) := by linarith
  have hn : (n:ℝ) ≤ 3*(m:ℝ)^370 := by exact_mod_cast hc
  have h6 : 6 ≤ (m:ℝ)^470 := by
    have h2 : 6 ≤ (m:ℝ)^2 := by nlinarith only [hm4]
    exact h2.trans (pow_le_pow_right₀ (by linarith only [hm4]) (by decide))
  calc
    _ ≤ 2 * ((3*(m:ℝ)^370) * ((m:ℝ)^1100)⁻¹) := by gcongr
    _ = 6 * (m:ℝ)^370 * ((m:ℝ)^1100)⁻¹ := by ring
    _ ≤ (m:ℝ)^470 * (m:ℝ)^370 * ((m:ℝ)^1100)⁻¹ := by gcongr
    _ = _ := by field_simp

variable {d}

/-- A single coupling bound for any measurable complex test bounded by
one, with both exterior coordinates included. -/
theorem LocalErrors.full_compare (h : d.LocalErrors t c (d.expanded F) m) (hf : t.Forward)
    (hm : 4 ≤ m) (hc : F.card ≤ m^370) (ha : a ∈ F) (hb : b ∈ F)
    (g : OutputVector → ℂ) (hg : Measurable g) (hg' : ∀ y, ‖g y‖ ≤ 1) :
    ‖(∫ w, g (d.fullVector F a b w.2) ∂(c.law : Measure LocalizedSample)) -
      (∫ B : Profile, g (d.fullVector F a b B) ∂(W : Measure Profile))‖ ≤
        ((m:ℝ)^260)⁻¹ := by
  let P := (c.law : Measure LocalizedSample)
  let E (x : ℝ) : Set LocalizedSample := {w | w.2 (d.physical x) ≠ t.Y w.1 (d.physical x)}
  let A := ⋃ x ∈ d.expanded F, E x
  have hprob : P.real A ≤ (d.expanded F).card * ((m:ℝ)^1100)⁻¹ := by
    refine (measureReal_biUnion_finset_le (d.expanded F) E).trans ?_
    simpa using (d.expanded F).sum_le_card_nsmul (fun x => P.real (E x))
      (((m:ℝ)^1100)⁻¹) h.agree
  let X := fun w : LocalizedSample => d.fullVector F a b w.2
  let Y := fun w : LocalizedSample => d.fullVector F a b (t.centered w.1)
  have ht := hf.preserving.comp c.base
  have hbrown : (∫ B : Profile, g (d.fullVector F a b B) ∂(W : Measure Profile)) =
      ∫ w, g (Y w) ∂P := by
    rw [← ht.map_eq]
    exact integral_map ht.measurable.aemeasurable
      (hg.comp (d.fullVector_profile_meas F a b)).aestronglyMeasurable
  have hi (Z : LocalizedSample → OutputVector) (hZ : Measurable Z) :
      Integrable (fun w => g (Z w)) P :=
    (integrable_const (1:ℝ)).mono' (hg.comp hZ).aestronglyMeasurable
      (ae_of_all _ fun _ => hg' _)
  have hiX := hi X ((d.fullVector_meas F a b).comp measurable_snd)
  have hiY := hi Y ((d.fullVector_profile_meas F a b).comp ht.measurable)
  have heq : (fun w => g (X w) - g (Y w)) =
      (toMeasurable P A).indicator (fun w => g (X w) - g (Y w)) := by
    funext w
    by_cases hw : w ∈ toMeasurable P A
    · rw [indicator_of_mem hw]
    rw [indicator_of_notMem hw]
    have hagree (x : ℝ) (hx : x ∈ d.expanded F) :
        w.2 (d.physical x) = t.Y w.1 (d.physical x) := by
      by_contra hn
      have hn' : w ∈ E x := hn
      exact hw (subset_toMeasurable P A (mem_iUnion₂_of_mem hx hn'))
    have he : X w = Y w := by
      unfold X Y
      rw [d.fullVector_centered]
      exact d.fullVector_congr ha hb hagree
    rw [he,sub_self]
  rw [hbrown]
  change ‖(∫ w, g (X w) ∂P) - (∫ w, g (Y w) ∂P)‖ ≤ _
  rw [← integral_sub hiX hiY,heq,integral_indicator (measurableSet_toMeasurable P A)]
  have hbnd (w : LocalizedSample) (_ : w ∈ toMeasurable P A) :
      ‖g (X w) - g (Y w)‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by linarith only [hg' (X w),hg' (Y w)])
  refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) hbnd).trans ?_
  rw [measureReal_def,measure_toMeasurable,← measureReal_def]
  exact (mul_le_mul_of_nonneg_left hprob (by norm_num : (0:ℝ) ≤ 2)).trans
    (full_budget hm ((d.card_expanded F).trans (Nat.mul_le_mul_left 3 hc)))

/-- In the all-output transform, the true forward law can be substituted
for the localized one uniformly over frequencies and middle tests. -/
theorem LocalErrors.full_transform (h : d.LocalErrors t c (d.expanded F) m) (hf : t.Forward)
    (hm : 4 ≤ m) (hc : F.card ≤ m^370) (ha : a ∈ F) (hb : b ∈ F)
    {ψ : Middle → ℝ} (hψ : UnitTest ψ) (q : Plane) :
    ‖transform (c.law : Measure LocalizedSample)
        (fun w => d.fullVector F a b w.2) ψ q -
      transform (W : Measure Profile) (fun B => d.fullVector F a b B) ψ q‖ ≤
        ((m:ℝ)^260)⁻¹ := by
  let H (y : OutputVector) := (ψ (middle y) : ℂ) * phase (-ends y) q
  have hp := measurable_phase.comp (ends_meas.neg.prodMk (measurable_const (a := q)))
  have hu := Complex.measurable_ofReal.comp (hψ.meas.comp middle_meas)
  have hH : Measurable H := hu.mul hp
  have hbound (y : OutputVector) : ‖H y‖ ≤ 1 := by
    unfold H
    rw [norm_mul,norm_phase,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (hψ.range _).1]
    exact (hψ.range _).2
  exact h.full_compare hf hm hc ha hb H hH hbound

end KSZ.Window


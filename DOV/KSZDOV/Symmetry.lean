import KSZ.Work.IN02

/-!
# Full landscape symmetries from the law of a fixed sheet

For each transformation of the landscape, prove the three defining properties
of the pushed-forward law and apply uniqueness for the same unit sheet.
Translation and reflection symmetries of each *single* scaled sheet suffice.
The uniqueness step is what gives joint equality of laws over all time slabs.
-/

open MeasureTheory ProbabilityTheory Set
noncomputable section

namespace KSZ.Work.DOV
open IN02

/-- Reverse both spatial coordinates and interchange the endpoints. -/
def sheetReflect (f : Sheet) : Sheet :=
  f.comp ⟨fun p => (-p.2, -p.1), by fun_prop⟩

/-- Translate the two spatial coordinates of a duration-d sheet independently,
including the deterministic difference of parabolas. -/
def sheetShift (d α β : ℝ) (f : Sheet) : Sheet :=
  ⟨fun p => f (p.1 + α, p.2 + β) +
    (2 * (p.2 - p.1) * (β - α) + (β - α) ^ 2) / d, by fun_prop⟩

private theorem reflect_meas : Measurable sheetReflect :=
  ContinuousMap.measurable_iff_eval.mpr fun _ => ContinuousMap.measurable_eval _

private theorem shift_meas (d α β : ℝ) : Measurable (sheetShift d α β) :=
  ContinuousMap.measurable_iff_eval.mpr fun _ =>
    (ContinuousMap.measurable_eval _).add measurable_const

variable {A : SheetLaw} {P : NativeLaw}

/-- A marginal with an arbitrary expression for the terminal time. -/
private theorem marginal (h : IsLandscape A P) {t u : ℝ} (htu : t < u)
    {a : ℝ} (ha : 0 < a) (he : u = t + a ^ 3) :
    (P : Measure Landscape).map (increment htu) = (A : Measure Sheet).map (scaledSheet a) := by
  subst u
  exact h.marginal t a ha

private theorem map_eq (h : IsLandscape A P)
    (hu : ∀ Q, IsLandscape A Q → Q = P) (G : Landscape → Landscape)
    (hg : Measurable G) (hinj : Function.Injective G)
    (hmarg : ∀ (t a : ℝ) (ha : 0 < a),
      (P : Measure Landscape).map
        (increment (show t < t + a ^ 3 by linarith [pow_pos ha 3]) ∘ G) =
          (A : Measure Sheet).map (scaledSheet a))
    (hind : ∀ (n : ℕ) (t u : Fin n → ℝ) (hlt : ∀ i, t i < u i),
      (∀ i j, i ≠ j → u i ≤ t j ∨ u j ≤ t i) →
        iIndepFun (fun i => increment (hlt i) ∘ G) (P : Measure Landscape))
    (hcomp : ∀ L, Composes L → Composes (G L)) :
    (P : Measure Landscape).map G = P := by
  let Q := P.map G
  have eq : (Q : Measure Landscape) = (P : Measure Landscape).map G := P.toMeasure_map
  suffices hQ : IsLandscape A Q by rw [← eq, hu Q hQ]
  constructor
  · intro t a ha
    rw [eq, Measure.map_map (increment_cont _).measurable hg]
    exact hmarg t a ha
  · intro n t u hlt hsep
    rw [eq]
    have hm : ∀ i, Measurable (increment (hlt i)) := fun i => (increment_cont _).measurable
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hm i).aemeasurable)).mpr
    rw [Measure.map_map (Measurable.of_eval hm) hg]
    refine ((hind n t u hlt hsep).map_fun_eq_pi_map
      (fun i => ((hm i).comp hg).aemeasurable)).trans ?_
    congrm Measure.pi fun i => ?_
    exact (Measure.map_map (hm i) hg).symm
  · rw [eq, (hg.measurableEmbedding hinj).ae_map_iff]
    exact h.composition.mono hcomp

private theorem time_eq (h : IsLandscape A P)
    (hu : ∀ Q, IsLandscape A Q → Q = P) (c : ℝ) :
    (P : Measure Landscape).map (shiftTime c) = P := by
  refine map_eq h hu _ (shiftTime_meas c) ?_ ?_ ?_ ?_
  · have inv : Function.LeftInverse (shiftTime (-c)) (shiftTime c) := by
      intro L
      ext p
      simp [shiftTime]
    exact inv.injective
  · intro t a ha
    have ht : t < t + a ^ 3 := by linarith [pow_pos ha 3]
    exact marginal h (add_lt_add_left ht c) ha (by ring)
  · intro n t u hlt hsep
    exact h.indep n (fun i => t i + c) (fun i => u i + c)
      (fun i => add_lt_add_left (hlt i) c) (fun i j hij =>
        (hsep i j hij).imp (fun hh => add_le_add_left hh c) (fun hh => add_le_add_left hh c))
  · intro L hL r s t hrs hst x y
    exact hL _ _ _ (add_lt_add_left hrs c) (add_lt_add_left hst c) x y

private theorem space_eq (h : IsLandscape A P)
    (hu : ∀ Q, IsLandscape A Q → Q = P)
    (hshift : ∀ a : ℝ, 0 < a → ∀ α β : ℝ,
      ((A : Measure Sheet).map (scaledSheet a)).map (sheetShift (a ^ 3) α β) =
        (A : Measure Sheet).map (scaledSheet a)) (c : ℝ) :
    (P : Measure Landscape).map (shiftSpace c) = P := by
  have hi {t u : ℝ} (htu : t < u) (d : ℝ) :
      increment htu ∘ shiftSpace c = sheetShift d c c ∘ increment htu := by
    funext L
    ext z
    simp [increment, shiftSpace, sheetShift]
  refine map_eq h hu _ (shiftSpace_meas c) ?_ ?_ ?_ ?_
  · have inv : Function.LeftInverse (shiftSpace (-c)) (shiftSpace c) := by
      intro L
      ext p
      simp [shiftSpace]
    exact inv.injective
  · intro t a ha
    rw [hi _ (a ^ 3), ← Measure.map_map (shift_meas _ _ _) (increment_cont _).measurable,
      h.marginal t a ha, hshift a ha]
  · intro n t u hlt hsep
    simp only [fun i => hi (hlt i) 1]
    exact (h.indep n t u hlt hsep).comp (fun _ => sheetShift 1 c c) (fun _ => shift_meas _ _ _)
  · intro L hL r s t hrs hst x y
    obtain ⟨⟨z,hz⟩,hb⟩ := hL _ _ _ hrs hst (x + c) (y + c)
    constructor
    · refine ⟨z-c, ?_⟩
      change increment hrs L (x+c, z-c+c) + increment hst L (z-c+c, y+c) =
        increment (hrs.trans hst) L (x+c,y+c)
      simpa only [sub_add_cancel] using hz
    · rintro _ ⟨z,rfl⟩
      exact hb ⟨z+c, rfl⟩

private theorem reversal_eq (h : IsLandscape A P)
    (hu : ∀ Q, IsLandscape A Q → Q = P)
    (hflip : ∀ a : ℝ, 0 < a →
      ((A : Measure Sheet).map (scaledSheet a)).map sheetReflect =
        (A : Measure Sheet).map (scaledSheet a)) :
    (P : Measure Landscape).map IN02.flip = P := by
  have hi {t u : ℝ} (htu : t < u) :
      increment htu ∘ IN02.flip = sheetReflect ∘ increment (neg_lt_neg htu) := rfl
  refine map_eq h hu _ flip_meas ?_ ?_ ?_ ?_
  · have inv : Function.LeftInverse IN02.flip IN02.flip := by
      intro L
      ext p
      simp [IN02.flip]
    exact inv.injective
  · intro t a ha
    have ht : t < t + a ^ 3 := by linarith [pow_pos ha 3]
    rw [hi ht, ← Measure.map_map reflect_meas (increment_cont _).measurable,
      marginal h (neg_lt_neg ht) ha (by ring), hflip a ha]
  · intro n t u hlt hsep
    have hrev := h.indep n (fun i => -u i) (fun i => -t i)
      (fun i => neg_lt_neg (hlt i)) (fun i j hij =>
        (hsep i j hij).symm.imp neg_le_neg neg_le_neg)
    exact hrev.comp (fun _ => sheetReflect) (fun _ => reflect_meas)
  · intro L hL r s t hrs hst x y
    obtain ⟨⟨z,hz⟩,hb⟩ := hL _ _ _ (neg_lt_neg hst) (neg_lt_neg hrs) (-y) (-x)
    constructor
    · refine ⟨-z, ?_⟩
      change increment (neg_lt_neg hrs) L (- -z,-x) +
        increment (neg_lt_neg hst) L (-y,- -z) = increment (neg_lt_neg (hrs.trans hst)) L (-y,-x)
      rw [neg_neg, add_comm]
      exact hz
    · rintro _ ⟨z,rfl⟩
      dsimp only
      rw [add_comm]
      exact hb ⟨-z, rfl⟩

private theorem shear_eval {r s : ℝ} (hrs : r < s) (L : Landscape) (c x y : ℝ) :
    increment hrs (shear c L) (x,y) = increment hrs L (x+c*r,y+c*s) +
      (2*c*(y-x) + c^2*(s-r)) := by
  change L (shearPoint c ⟨((x,r),(y,s)),hrs⟩) +
    ((x-y-(s-r)*c)^2 - (x-y)^2) / (s-r) =
    L (shearPoint c ⟨((x,r),(y,s)),hrs⟩) + _
  congr 1
  apply (div_eq_iff (sub_ne_zero.mpr hrs.ne')).mpr
  ring

private theorem shear_inc {r s : ℝ} (hrs : r < s) (c : ℝ) :
    increment hrs ∘ shear c = sheetShift (s-r) (c*r) (c*s) ∘ increment hrs := by
  funext L
  ext ⟨x,y⟩
  change increment hrs (shear c L) (x,y) = increment hrs L (x+c*r,y+c*s) +
    (2*(y-x)*(c*s-c*r)+(c*s-c*r)^2)/(s-r)
  rw [shear_eval]
  congr 1
  apply (eq_div_iff (sub_ne_zero.mpr hrs.ne')).mpr
  ring

private theorem shear_eq (h : IsLandscape A P)
    (hu : ∀ Q, IsLandscape A Q → Q = P)
    (hshift : ∀ a : ℝ, 0 < a → ∀ α β : ℝ,
      ((A : Measure Sheet).map (scaledSheet a)).map (sheetShift (a ^ 3) α β) =
        (A : Measure Sheet).map (scaledSheet a)) (c : ℝ) :
    (P : Measure Landscape).map (shear c) = P := by
  refine map_eq h hu _ (shear_meas c) ?_ ?_ ?_ ?_
  · have inv : Function.LeftInverse (shear (-c)) (shear c) := by
      intro L
      ext ⟨⟨⟨x,r⟩,⟨y,s⟩⟩,hrs⟩
      change increment hrs (shear (-c) (shear c L)) (x,y) = increment hrs L (x,y)
      rw [shear_eval, shear_eval, show x + -c*r + c*r = x by ring,
        show y + -c*s + c*s = y by ring]
      ring
    exact inv.injective
  · intro t a ha
    rw [shear_inc, ← Measure.map_map (shift_meas _ _ _) (increment_cont _).measurable,
      h.marginal t a ha, add_sub_cancel_left, hshift a ha]
  · intro n t u hlt hsep
    simp only [shear_inc]
    exact (h.indep n t u hlt hsep).comp
      (fun i => sheetShift (u i-t i) (c*t i) (c*u i)) (fun _ => shift_meas _ _ _)
  · intro L hL r s t hrs hst x y
    obtain ⟨⟨z,hz⟩,hb⟩ := hL _ _ _ hrs hst (x+c*r) (y+c*t)
    dsimp only at hz
    constructor
    · refine ⟨z-c*s, ?_⟩
      dsimp only
      rw [shear_eval, shear_eval, shear_eval, sub_add_cancel]
      linarith
    · rintro _ ⟨z,rfl⟩
      dsimp only
      rw [shear_eval, shear_eval, shear_eval]
      have hk := hb (show increment hrs L (x+c*r,z+c*s) +
          increment hst L (z+c*s,y+c*t) ∈ _ from ⟨z+c*s, rfl⟩)
      linarith

private theorem dilate_eq (h : IsLandscape A P)
    (hu : ∀ Q, IsLandscape A Q → Q = P) (q : ℝ) (hq : 0 < q) :
    (P : Measure Landscape).map (dilate hq) = P := by
  have hq2 := pow_pos hq 2
  have hq3 := pow_pos hq 3
  have hi {t u : ℝ} (htu : t < u) :
      increment htu ∘ dilate hq =
        scaledSheet q ∘ increment (div_lt_div_of_pos_right htu hq3) := rfl
  refine map_eq h hu _ (dilate_meas hq) ?_ ?_ ?_ ?_
  · have inv : Function.LeftInverse (dilate (inv_pos.mpr hq)) (dilate hq) := by
      intro L
      ext ⟨⟨⟨x,r⟩,⟨y,s⟩⟩,hrs⟩
      simp [dilate, dilatePoint, inv_pow, div_inv_eq_mul, hq.ne']
    exact inv.injective
  · intro t a ha
    have ht : t < t + a ^ 3 := by linarith [pow_pos ha 3]
    have he : scaledSheet q ∘ scaledSheet (a/q) = scaledSheet a := by
      funext F
      ext ⟨x,y⟩
      simp only [Function.comp_apply, scaledSheet, ContinuousMap.coe_mk]
      have hc (z : ℝ) : z / q ^ 2 / (a / q) ^ 2 = z / a ^ 2 := by
        field_simp
      rw [hc, hc]
      field_simp
    rw [hi ht, ← Measure.map_map (scaledSheet_cont _).measurable (increment_cont _).measurable,
      marginal h (div_lt_div_of_pos_right ht hq3) (div_pos ha hq) (by rw [add_div, div_pow]),
      Measure.map_map (scaledSheet_cont _).measurable (scaledSheet_cont _).measurable, he]
  · intro n t u hlt hsep
    have hdiv := h.indep n (fun i => t i / q^3) (fun i => u i / q^3)
      (fun i => div_lt_div_of_pos_right (hlt i) hq3) (fun i j hij =>
        (hsep i j hij).imp (fun hh => div_le_div_of_nonneg_right hh hq3.le)
          (fun hh => div_le_div_of_nonneg_right hh hq3.le))
    exact hdiv.comp (fun _ => scaledSheet q) (fun _ => (scaledSheet_cont _).measurable)
  · intro L hL r s t hrs hst x y
    have h₁ := div_lt_div_of_pos_right hrs hq3
    have h₂ := div_lt_div_of_pos_right hst hq3
    obtain ⟨⟨z,hz⟩,hb⟩ := hL _ _ _ h₁ h₂ (x / q^2) (y / q^2)
    constructor
    · refine ⟨z*q^2, ?_⟩
      change q * increment h₁ L (x/q^2, z*q^2/q^2) + q * increment h₂ L (z*q^2/q^2, y/q^2) =
        q * increment (h₁.trans h₂) L (x/q^2,y/q^2)
      rw [mul_div_cancel_right₀ _ hq2.ne', ← mul_add]
      exact congrArg (q * ·) hz
    · rintro _ ⟨z,rfl⟩
      change q * increment h₁ L (x/q^2, z/q^2) + q * increment h₂ L (z/q^2, y/q^2) ≤
        q * increment (h₁.trans h₂) L (x/q^2,y/q^2)
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (hb ⟨z / q ^ 2, rfl⟩) hq.le

/-- DOV Lemma 10.2 for the fixed unit sheet of the integration.
All changes of coordinates use the same law and the same uniqueness proof. -/
theorem symmetries (h : IsLandscape A P)
    (hu : ∀ Q, IsLandscape A Q → Q = P)
    (hflip : ∀ a : ℝ, 0 < a →
      ((A : Measure Sheet).map (scaledSheet a)).map sheetReflect =
        (A : Measure Sheet).map (scaledSheet a))
    (hshift : ∀ a : ℝ, 0 < a → ∀ α β : ℝ,
      ((A : Measure Sheet).map (scaledSheet a)).map (sheetShift (a ^ 3) α β) =
        (A : Measure Sheet).map (scaledSheet a)) :
    Symmetries P where
  time := time_eq h hu
  space := space_eq h hu hshift
  reversal := reversal_eq h hu hflip
  skew := shear_eq h hu hshift
  scaling := dilate_eq h hu

end KSZ.Work.DOV

import KSZ.Work.LAT01
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The mixed boundary transform (KSZ, Proposition 3.2)

Adapted from the argument of `LatticeGrowth.ConditionalUpdate.rains_ejs`
in [lattice-growth-lean](https://github.com/kolodziejek/lattice-growth-lean/blob/d1ca9e2c3dead7cdadb3d2f2a2de76c873b54132/LatticeGrowth/Stationary/RainsEJS.lean).
Here the inputs are finite arrays. After the change of measure, we recognize
the normalized density of the two outgoing sides under the staircase law.
This avoids extending either moment domain beyond the four given points.
-/

open MeasureTheory ProbabilityTheory KSZ.Model KSZ.Model.Stationary
open scoped ENNReal
noncomputable section
namespace KSZ.Work.LAT16

open IN01 LAT01

variable {m n : ℕ} {μ : Measure ℝ} {t : ℝ} {B : Boundary} {r : Rule} {a b : ℝ}

private def weight (μ : Measure ℝ) (t : ℝ) (x : Fin m → ℝ) : ℝ :=
  Real.exp (t * ∑ i, x i - m * cgf id μ t)

private theorem weight_meas : Measurable (weight (m := m) μ t) := by
  unfold weight
  fun_prop

private theorem weight_pos (x : Fin m → ℝ) : 0 < weight μ t x := Real.exp_pos _

/-- The finite product of single-edge tilts, including the empty product. -/
private theorem tilt_iid [IsProbabilityMeasure μ] (ht : t ∈ integrableExpSet id μ) (m : ℕ) :
    iid (Fin m) (expTilt μ t) =
      (iid (Fin m) μ).withDensity (fun x => ENNReal.ofReal (weight μ t x)) := by
  let := expTilt_probability ht
  let f := fun x : ℝ => Real.exp (t * x) / mgf id μ t
  have hi : Integrable f μ :=
    (show Integrable (fun x => Real.exp (t * x)) μ from ht).div_const _
  have hn (x : ℝ) : 0 ≤ f x := div_nonneg (Real.exp_pos _).le mgf_nonneg
  have hw : weight (m := m) μ t = fun x => ∏ i, f (x i) := by
    funext x
    simp only [weight, f, cgf, Real.exp_sub, Finset.mul_sum, Real.exp_sum,
      Real.exp_nat_mul, Real.exp_log (mgf_pos ht), Finset.prod_div_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp only [hw, iid, Measure.infinitePi_eq_pi]
  refine Measure.pi_eq fun s hs => ?_
  have hp := Integrable.fintype_prod (f := fun _ : Fin m => f)
    (μ := fun i => μ.restrict (s i)) (fun _ => hi.restrict)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi,
    ← ofReal_integral_eq_lintegral_ofReal hp
      (ae_of_all _ fun _ => Finset.prod_nonneg fun _ _ => hn _),
    integral_fintype_prod_eq_prod (fun _ : Fin m => f),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (fun x => hn x))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [expTilt, withDensity_apply _ (hs i)]
  exact ofReal_integral_eq_lintegral_ofReal hi.restrict (ae_of_all _ hn)

private theorem quantile (h : Original B r) : B.ConditionalQuantile r := by
  refine ⟨h.sample, ?_⟩
  intro v hv u hu w hw huw
  exact (h.quantile u hu v hv _).mpr ((ENNReal.ofReal_le_ofReal huw).trans
    ((h.quantile w hw v hv _).mp le_rfl))

private def outgoing (r : Rule) (ω : Input m n) : Edges m n :=
  edges (fieldAt r ω) (fun _ => n) (fun _ => m)

private theorem outgoing_law (h : Original B r) (m n : ℕ) :
    MeasurePreserving (outgoing r) (baseLaw B m n) (edgeLaw B m n) := by
  let : IsProbabilityMeasure Boundary.uniform :=
    ⟨by rw [Boundary.uniform, Measure.restrict_apply_univ, Real.volume_Ioo]; simp⟩
  exact measurePreserving_fst.comp (route_law (F := fieldAt r) (quantile h)
    (MeasurePreserving.id (baseLaw B m n)) (solves_fieldAt r) (top_right_route m n))

private theorem weight_integral [IsProbabilityMeasure μ] (ht : t ∈ integrableExpSet id μ)
    (m : ℕ) : (∫ x, weight μ t x ∂iid (Fin m) μ) = 1 := by
  let := expTilt_probability ht
  have h : (∫ _x, (1 : ℝ) ∂iid (Fin m) (expTilt μ t)) = 1 := by simp
  rw [tilt_iid ht, integral_withDensity_eq_integral_toReal_smul
    weight_meas.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h
  simpa only [ENNReal.toReal_ofReal (weight_pos _).le, smul_eq_mul, mul_one] using h

private theorem product_density {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (P : Measure X) (Q : Measure Y) (R : Measure Z)
    [SFinite Q] [SFinite R] {g : X → ℝ≥0∞} {h : Y → ℝ≥0∞}
    (hg : Measurable g) (hh : Measurable h) :
    (P.withDensity g).prod ((Q.withDensity h).prod R) =
      (P.prod (Q.prod R)).withDensity (fun ω => g ω.1 * h ω.2.1) := by
  rw [prod_withDensity_left hh]
  exact prod_withDensity hg (hh.comp measurable_fst)

/-- Tilt the two axes only. The bulk uniforms keep their original law. -/
private theorem change_axes (ha : Admissible B a b) (f : Input m n → ℝ) :
    (∫ ω, f ω ∂law B a b m n) =
      ∫ ω, weight B.μ a ω.1 * weight B.ν b ω.2.1 * f ω ∂baseLaw B m n := by
  let : IsProbabilityMeasure Boundary.uniform :=
    ⟨by rw [Boundary.uniform, Measure.restrict_apply_univ, Real.volume_Ioo]; simp⟩
  have hx := (weight_meas (m := m) (μ := B.μ) (t := a)).ennreal_ofReal
  have hy := (weight_meas (m := n) (μ := B.ν) (t := b)).ennreal_ofReal
  have hleft : Measurable (fun z : (Fin n → ℝ) × (Fin m × Fin n → ℝ) =>
      ENNReal.ofReal (weight B.ν b z.1)) := hy.comp measurable_fst
  have hd : Measurable (fun ω : Input m n => ENNReal.ofReal (weight B.μ a ω.1) *
      ENNReal.ofReal (weight B.ν b ω.2.1)) :=
    (hx.comp measurable_fst).mul (hleft.comp measurable_snd)
  unfold law baseLaw
  rw [tilt_iid ha.bottom, tilt_iid ha.left, product_density _ _ _ hx hy]
  rw [integral_withDensity_eq_integral_toReal_smul hd
    (ae_of_all _ fun _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (weight_pos _).le, smul_eq_mul]

private def exitWeight (B : Boundary) (a b : ℝ) (z : Edges m n) : ℝ :=
  weight B.μ (-b) z.1 * weight B.ν (-a) z.2

private theorem exit_integral (h : Original B r) (ha : Admissible B a b) (m n : ℕ) :
    (∫ ω, exitWeight B a b (outgoing r ω) ∂baseLaw B m n) = 1 := by
  have hm : Measurable (exitWeight (m := m) (n := n) B a b) :=
    (weight_meas.comp measurable_fst).mul (weight_meas.comp measurable_snd)
  refine ((outgoing_law h m n).hasLaw.integral_comp hm.aestronglyMeasurable).trans ?_
  unfold edgeLaw exitWeight
  rw [integral_prod_mul (weight _ _) (weight _ _), weight_integral ha.top,
    weight_integral ha.right, mul_one]

private theorem telescope (g : ℕ → ℝ) (m : ℕ) :
    (∑ i : Fin m, (g (i.val+1) - g i.val)) = g m - g 0 :=
  (Fin.sum_univ_eq_sum_range (fun i => g (i+1) - g i) m).trans (Finset.sum_range_sub g m)

/-- Telescoping on all four sides exchanges the two tilts and reverses their signs. -/
private theorem cancel (B : Boundary) (r : Rule) (a b : ℝ) (ω : Input m n) :
    weight B.μ a ω.1 * weight B.ν b ω.2.1 * Real.exp (-(a+b) * fieldAt r ω m n) =
      Real.exp (exponent B a b m n) * exitWeight B a b (outgoing r ω) := by
  let H := fieldAt r ω
  have hs : Solves r ω H := solves_fieldAt r ω
  have hb (i : Fin m) : ω.1 i = H (i.val+1) 0 - H i.val 0 := by
    rw [hs.bottom, add_sub_cancel_left]
  have hl (j : Fin n) : ω.2.1 j = H 0 (j.val+1) - H 0 j.val := by
    rw [hs.left, add_sub_cancel_left]
  simp only [exitWeight, outgoing, edges, weight, exponent, ← Real.exp_add]
  apply congrArg Real.exp
  simp_rw [hb, hl]
  rw [telescope (fun i => H i 0), telescope (H 0),
    telescope (fun i => H i n), telescope (H m), hs.apex]
  dsimp [H]
  ring

/-- KSZ Proposition 3.2 at all four finite moment arguments. -/
theorem rains_ejs : IN01.Source := by
  intro B r h a b ha m n
  rw [change_axes ha]
  simp_rw [cancel]
  rw [integral_const_mul, exit_integral h ha, mul_one]

end KSZ.Work.LAT16

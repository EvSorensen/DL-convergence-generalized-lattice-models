import KSZ.ExponentialSample
import KSZ.Lower

/-!
# Polymer convexity for the symmetric exponential model

The symmetric rate-one-half exponential boundary has full difference support `Set.univ`.
Together with the explicit conditional-quantile sampling law `sample` and the rate-one
mark `mark`, this discharges every field of `Boundary.PC` for `boundary` and `rule`.
-/

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace KSZ.Model.Exponential

private theorem pos_mem_supp_edge {x : ℝ} (hx : 0 < x) :
    x ∈ supp (edge : Measure ℝ) := by
  intro s hs
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
  let δ : ℝ := min (ε / 2) (x / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (half_pos hx)
  have ha : 0 < x - δ := by
    have : δ ≤ x / 2 := min_le_right _ _
    linarith
  have hsub : Ioc (x - δ) (x + δ) ⊆ s := by
    intro y hy
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have : δ ≤ ε / 2 := min_le_left _ _
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hunion : Ioi (x - δ) ⊆ Ioc (x - δ) (x + δ) ∪ Ioi (x + δ) := by
    intro y hy
    rcases le_or_gt y (x + δ) with hle | hgt
    · exact Or.inl ⟨hy, hle⟩
    · exact Or.inr hgt
  have hlt : (edge : Measure ℝ) (Ioi (x + δ)) < (edge : Measure ℝ) (Ioi (x - δ)) := by
    change expMeasure (1 / 2) (Ioi (x + δ)) < expMeasure (1 / 2) (Ioi (x - δ))
    rw [exp_Ioi (by norm_num : (0 : ℝ) < 1 / 2), exp_Ioi (by norm_num : (0 : ℝ) < 1 / 2),
      max_eq_left (by linarith : (0 : ℝ) ≤ x + δ), max_eq_left ha.le]
    exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr
      (Real.exp_lt_exp.mpr (by linarith))
  by_contra h0
  have hs0 : (edge : Measure ℝ) s = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
  have hIoc0 : (edge : Measure ℝ) (Ioc (x - δ) (x + δ)) = 0 :=
    nonpos_iff_eq_zero.mp ((measure_mono hsub).trans hs0.le)
  have hle : (edge : Measure ℝ) (Ioi (x - δ)) ≤ (edge : Measure ℝ) (Ioi (x + δ)) := by
    calc (edge : Measure ℝ) (Ioi (x - δ))
        ≤ (edge : Measure ℝ) (Ioc (x - δ) (x + δ) ∪ Ioi (x + δ)) := measure_mono hunion
      _ ≤ (edge : Measure ℝ) (Ioc (x - δ) (x + δ)) + (edge : Measure ℝ) (Ioi (x + δ)) :=
          measure_union_le _ _
      _ = (edge : Measure ℝ) (Ioi (x + δ)) := by rw [hIoc0, zero_add]
  exact not_lt_of_ge hle hlt

theorem support_eq_univ : boundary.I = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun v => ?_
  have hx : 0 < |v| + 1 := by linarith [abs_nonneg v]
  have hy : 0 < |v| + 1 - v := by linarith [le_abs_self v]
  have hmem := support_diff (b := boundary) (pos_mem_supp_edge hx) (pos_mem_supp_edge hy)
  rwa [show |v| + 1 - (|v| + 1 - v) = v by ring] at hmem

private theorem ordered : ∀ v ∈ boundary.I, MonotoneOn (fun u => rule.θ u v) (Ioo 0 1) := by
  intro v _ u₁ hu₁ u₂ hu₂ hle
  change mark u₁ + max v 0 ≤ mark u₂ + max v 0
  exact add_le_add (mark_mono hu₁ hu₂ hle) le_rfl

private theorem edges : boundary.Edges rule := by
  refine ae_of_all _ fun u => ?_
  have h0 : (0 : ℝ) ∈ boundary.I := by rw [support_eq_univ]; trivial
  refine ⟨IsLeast.isGLB ⟨?_, ?_⟩, IsLeast.isGLB ⟨?_, ?_⟩⟩
  · refine ⟨0, h0, ?_⟩
    change mark u + max (0 : ℝ) 0 = mark u
    simp
  · rintro _ ⟨v, _, rfl⟩
    change mark u ≤ mark u + max v 0
    linarith [le_max_right v (0 : ℝ)]
  · refine ⟨0, h0, ?_⟩
    change mark u + max (0 : ℝ) 0 - 0 = mark u
    simp
  · rintro _ ⟨v, _, rfl⟩
    change mark u ≤ mark u + max v 0 - v
    linarith [le_max_left v (0 : ℝ)]

private theorem edgeExp :
    ∃ c : ℝ, 0 < c ∧
      Integrable (fun u => Real.exp (c * (|rule.a u| + |rule.b u|))) Boundary.uniform := by
  refine ⟨1 / 4, by norm_num, ?_⟩
  have h1 : Integrable (fun x : ℝ => Real.exp ((1 / 2 : ℝ) * x)) (Boundary.uniform.map mark) := by
    rw [mark_law]
    exact exp_integrable (r := 1) (t := 1 / 2) one_pos (by norm_num)
  have h2 : Integrable (fun u : ℝ => Real.exp ((1 / 2 : ℝ) * mark u)) Boundary.uniform :=
    (integrable_map_measure
      (Continuous.aestronglyMeasurable (by fun_prop)) mark_meas.aemeasurable).mp h1
  refine h2.congr ((ae_restrict_mem measurableSet_Ioo).mono fun u hu => ?_)
  change Real.exp ((1 / 2 : ℝ) * mark u) = Real.exp ((1 / 4 : ℝ) * (|mark u| + |mark u|))
  rw [abs_of_nonneg (mark_nonneg hu)]
  congr 1
  ring

private theorem monoLip :
    ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ boundary.I, ∀ w ∈ boundary.I, v ≤ w →
      0 ≤ rule.θ u w - rule.θ u v ∧ rule.θ u w - rule.θ u v ≤ w - v := by
  intro u _ v _ w _ hvw
  change 0 ≤ (mark u + max w 0) - (mark u + max v 0) ∧
    (mark u + max w 0) - (mark u + max v 0) ≤ w - v
  rcases max_cases w (0 : ℝ) with ⟨hw, hw0⟩ | ⟨hw, hw0⟩ <;>
    rcases max_cases v (0 : ℝ) with ⟨hv, hv0⟩ | ⟨hv, hv0⟩ <;>
    constructor <;> linarith

private theorem exp_image_eq_Ioi : (fun v : ℝ => Real.exp (1 * v)) '' boundary.I = Ioi 0 := by
  ext x
  rw [support_eq_univ]
  constructor
  · rintro ⟨v, -, rfl⟩
    exact Real.exp_pos _
  · intro hx
    exact ⟨Real.log x, trivial, by dsimp only; rw [one_mul, Real.exp_log hx]⟩

private theorem transformed_eq {u x : ℝ} (hx : 0 < x) :
    Real.exp (1 * rule.θ u (Real.log x / 1)) = Real.exp (mark u) * max x 1 := by
  change Real.exp (1 * (mark u + max (Real.log x / 1) 0)) = Real.exp (mark u) * max x 1
  rw [one_mul, div_one, Real.exp_add]
  congr 1
  rcases le_total x 1 with hle | hge
  · rw [max_eq_right (Real.log_nonpos hx.le hle), Real.exp_zero, max_eq_right hle]
  · rw [max_eq_left (Real.log_nonneg hge), Real.exp_log hx, max_eq_left hge]

private theorem convex :
    ∃ γ : ℝ, 0 < γ ∧ ∀ u ∈ Ioo (0 : ℝ) 1,
      let J := (fun v => Real.exp (γ * v)) '' boundary.I
      let F := fun x => Real.exp (γ * rule.θ u (Real.log x / γ))
      ContinuousOn F J ∧ ConvexOn ℝ J F := by
  refine ⟨1, one_pos, fun u _ => ?_⟩
  dsimp only
  rw [exp_image_eq_Ioi]
  let F : ℝ → ℝ := fun x => Real.exp (1 * rule.θ u (Real.log x / 1))
  let G : ℝ → ℝ := fun x => Real.exp (mark u) * max x 1
  have heq : EqOn F G (Ioi 0) := fun x hx => transformed_eq hx
  have hcont : ContinuousOn F (Ioi 0) :=
    (Continuous.continuousOn (by fun_prop : Continuous G)).congr heq
  have hconv : ConvexOn ℝ (Ioi 0) F := by
    refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab => ?_⟩
    have hcomb : a • x + b • y ∈ Ioi (0 : ℝ) := convex_Ioi 0 hx hy ha hb hab
    rw [heq hcomb, heq hx, heq hy]
    simp only [G, smul_eq_mul]
    have hmax : max (a * x + b * y) 1 ≤ a * max x 1 + b * max y 1 := by
      refine max_le ?_ ?_
      · exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left x 1) ha)
          (mul_le_mul_of_nonneg_left (le_max_left y 1) hb)
      · have hx1 : a ≤ a * max x 1 := by nlinarith [le_max_right x (1 : ℝ)]
        have hy1 : b ≤ b * max y 1 := by nlinarith [le_max_right y (1 : ℝ)]
        linarith
    calc Real.exp (mark u) * max (a * x + b * y) 1
        ≤ Real.exp (mark u) * (a * max x 1 + b * max y 1) :=
          mul_le_mul_of_nonneg_left hmax (Real.exp_pos _).le
      _ = a * (Real.exp (mark u) * max x 1) + b * (Real.exp (mark u) * max y 1) := by ring
  exact ⟨hcont, hconv⟩

theorem pc : boundary.PC rule where
  sample := sample
  ordered := ordered
  edges := edges
  edgeExp := edgeExp
  interval := by rw [support_eq_univ]; exact ordConnected_univ
  monoLip := monoLip
  convex := convex

end KSZ.Model.Exponential

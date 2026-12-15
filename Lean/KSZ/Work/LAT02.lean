import KSZ.Work.IN01
import KSZ.StationaryGrid
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Probability.CDF
import Mathlib.Probability.Kernel.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Topology.UnitInterval

/-!
# Supporting paths, exponential comparisons, and monotone tilt couplings (LAT-02)

Implements §3.3 of `ksz.tex` (lines 560–593) for consumers `LAT-03` and `LAT-07`:

1. Measurable one-sided supporting slope `route` (right derivative in the interior, left derivative
   at a finite right endpoint) and its coordinate-swapped reflection `reflectedRoute` `1 - p(-v)`
   for the swapped quantile `θ_u(-v) + v`, discharging nontriviality of `b.I` from `b.hA`.
2. Measurable finite backward path Markov kernels stopped at quadrant axes (`UpRightPath`),
   intermediate quadrant layers (`stopAtLayer`), and whole layers (`LayerPath`), including already
   stopped starts, plus reflection symmetry and quadrant domination of whole-layer landings.
3. Ordinary (`D' = H' - H`) and exponential (`0 < r' ≤ γ`) iterated supporting inequalities,
   including zero exponential weights at missing parents via `KSZ.Model.Minor`, `Evaluates`,
   and `IN01.normalized_step` (never subtracting two infinite heights).
4. Common-quantile coupling of arbitrary (possibly atomic) tilted boundary laws on `IN01.Input`,
   edge monotonicity under increasing `a` and decreasing `b`, common-step-uniform path coupling
   handling ties, `p ∈ {0, 1}`, zero-length axes, and both quenched and annealed stochastic order
   of horizontal and vertical exits.

Proof patterns for upper Dini slopes, finite backward path weights, common-uniform exit coupling,
lower-quantile tilt ordering, and boundary/exponential path comparisons are adapted from
`kolodziejek/lattice-growth-lean` at revision `2c1e4ccb9109887d45d4531d14856012c2d60193` (Apache-2.0),
extended here to KSZ's `Boundary.PC`, coordinate reflection `1 - p(-v)`, layer-stopped Markov
kernels, and missing-parent zero weights.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal unitInterval Pointwise Classical
open KSZ.Model

noncomputable section

namespace KSZ.Work.LAT02

/-! ## Section 1: Gap set geometry and coordinate reflection -/

/-- The closed support `b.I` of `b.diffLaw` is closed. -/
theorem isClosed_I (b : Boundary) : IsClosed b.I := by
  have he : b.I = supp b.diffLaw := by
    ext x
    constructor
    · intro hx s hs
      obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hs
      exact (hx ε hε).trans_le (measure_mono hsub)
    · exact fun hx ε hε => hx _ (Metric.ball_mem_nhds _ hε)
  rw [he]
  exact supp_closed _

private theorem supp_nonempty (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (supp μ).Nonempty :=
  (supp_ae μ).exists

/-- Every KSZ boundary has a nontrivial difference support `b.I`, discharged from `0 < varOf b.μ`. -/
theorem nontrivial_I (b : Boundary) : b.I.Nontrivial := by
  obtain ⟨x₁, hx₁⟩ := supp_nonempty (b.μ : Measure ℝ)
  obtain ⟨y, hy⟩ := supp_nonempty (b.ν : Measure ℝ)
  have hx₂ : ∃ x₂ ∈ supp (b.μ : Measure ℝ), x₂ ≠ x₁ := by
    by_contra h
    push Not at h
    have hae : (id : ℝ → ℝ) =ᵐ[(b.μ : Measure ℝ)] fun _ => x₁ := by
      filter_upwards [supp_ae (b.μ : Measure ℝ)] with x hx
      exact h x hx
    have hv : varOf b.μ = 0 := by
      rw [varOf, variance_congr hae, variance_eq_integral measurable_const.aemeasurable]
      simp
    exact b.hA.ne' hv
  obtain ⟨x₂, hx₂, hne⟩ := hx₂
  refine ⟨x₁ - y, support_diff hx₁ hy, x₂ - y, support_diff hx₂ hy, ?_⟩
  intro heq
  exact hne (by linarith)

theorem nonempty_I (b : Boundary) : b.I.Nonempty :=
  (nontrivial_I b).nonempty

/-- Exchange the horizontal and vertical boundary distributions. -/
def swapBoundary (b : Boundary) : Boundary where
  μ := b.ν
  ν := b.μ
  hμ := b.hν
  hν := b.hμ
  hA := b.hB
  hB := b.hA

/-- Coordinate-swapped update rule: `θ̃(u, w) = θ(u, -w) + w`, swapping edge infima `a ↔ b`. -/
def swapRule (r : Rule) : Rule where
  θ u w := r.θ u (-w) + w
  a u := r.b u
  b u := r.a u
  hθ := (r.hθ.comp (measurable_fst.prodMk measurable_snd.neg)).add measurable_snd
  ha := r.hb
  hb := r.ha

theorem swapBoundary_diffLaw (b : Boundary) :
    (swapBoundary b).diffLaw = b.diffLaw.map Neg.neg := by
  have hdiff : Measurable Boundary.difference := measurable_fst.sub measurable_snd
  have hin : (swapBoundary b).incoming = b.incoming.map Prod.swap := by
    unfold swapBoundary Boundary.incoming
    exact (Measure.prod_swap (μ := (b.μ : Measure ℝ)) (ν := (b.ν : Measure ℝ))).symm
  rw [Boundary.diffLaw, hin, Measure.map_map hdiff measurable_swap,
    Boundary.diffLaw, Measure.map_map measurable_neg hdiff]
  congr 1
  funext p
  simp [Boundary.difference]

theorem swapBoundary_I (b : Boundary) : (swapBoundary b).I = -b.I := by
  ext w
  simp only [Boundary.I, Set.mem_neg, Set.mem_ofPred_eq, swapBoundary_diffLaw]
  have hball (ε : ℝ) : Neg.neg ⁻¹' Metric.ball w ε = Metric.ball (-w) ε := by
    ext x
    simp only [Set.mem_preimage, Metric.mem_ball, Real.dist_eq]
    rw [show -x - w = -(x - -w) by ring, abs_neg]
  constructor <;> intro h ε hε
  · have := h ε hε
    rwa [Measure.map_apply measurable_neg measurableSet_ball, hball] at this
  · rw [Measure.map_apply measurable_neg measurableSet_ball, hball]
    exact h ε hε

/-- Coordinate exchange preserves the exponential convexity rate `γ`. -/
theorem Rate.swap {b : Boundary} {r : Rule} {γ : ℝ} (hg : Rate b r γ) :
    Rate (swapBoundary b) (swapRule r) γ := by
  refine ⟨hg.pos, fun u hu => ?_⟩
  let J := (fun w => Real.exp (γ * w)) '' b.I
  let J' := (fun w => Real.exp (γ * w)) '' (swapBoundary b).I
  let F := fun x => Real.exp (γ * r.θ u (Real.log x / γ))
  let F' := fun x => Real.exp (γ * (swapRule r).θ u (Real.log x / γ))
  have hconv : ConvexOn ℝ J F := hg.convex u hu
  have hmem_inv : ∀ {x : ℝ}, x ∈ J' → 0 < x ∧ x⁻¹ ∈ J := by
    rintro x ⟨w, hw, rfl⟩
    rw [swapBoundary_I, Set.mem_neg] at hw
    refine ⟨Real.exp_pos _, -w, hw, ?_⟩
    dsimp only
    rw [mul_neg, Real.exp_neg]
  have hF'_eq : ∀ {x : ℝ}, 0 < x → F' x = x * F x⁻¹ := by
    intro x hx
    dsimp only [F', F, swapRule]
    rw [Real.log_inv, neg_div, mul_add, Real.exp_add, mul_div_cancel₀ _ hg.pos.ne',
      Real.exp_log hx, mul_comm]
  refine ⟨?_, ?_⟩
  · intro x hx y hy a c ha hc hac
    obtain ⟨hx_pos, hx_inv⟩ := hmem_inv hx
    obtain ⟨hy_pos, hy_inv⟩ := hmem_inv hy
    rcases hx with ⟨wx, hwx, rfl⟩
    rcases hy with ⟨wy, hwy, rfl⟩
    rw [swapBoundary_I, Set.mem_neg] at hwx hwy
    have hpos : 0 < a * Real.exp (γ * wx) + c * Real.exp (γ * wy) := by
      rcases ha.eq_or_lt with rfl | ha'
      · simp only [zero_mul, zero_add]
        have hc1 : c = 1 := by linarith
        rw [hc1, one_mul]; exact Real.exp_pos _
      · exact add_pos_of_pos_of_nonneg (mul_pos ha' (Real.exp_pos _))
          (mul_nonneg hc (Real.exp_pos _).le)
    let z := a * Real.exp (γ * wx) + c * Real.exp (γ * wy)
    have hinv_eq : (a * Real.exp (γ * wx) / z) * (Real.exp (γ * wx))⁻¹ +
        (c * Real.exp (γ * wy) / z) * (Real.exp (γ * wy))⁻¹ = z⁻¹ := by
      have h1 : Real.exp (γ * wx) ≠ 0 := (Real.exp_pos _).ne'
      have h2 : Real.exp (γ * wy) ≠ 0 := (Real.exp_pos _).ne'
      have h3 : z ≠ 0 := hpos.ne'
      field_simp
      linarith
    have hinv_mem : z⁻¹ ∈ J := by
      have hsub := hconv.1 hx_inv hy_inv
        (div_nonneg (mul_nonneg ha (Real.exp_pos _).le) hpos.le)
        (div_nonneg (mul_nonneg hc (Real.exp_pos _).le) hpos.le)
        (by rw [← add_div, div_self hpos.ne'])
      rw [smul_eq_mul, smul_eq_mul] at hsub
      change (a * Real.exp (γ * wx) / z) * (Real.exp (γ * wx))⁻¹ +
        (c * Real.exp (γ * wy) / z) * (Real.exp (γ * wy))⁻¹ ∈ J at hsub
      rwa [hinv_eq] at hsub
    rcases hinv_mem with ⟨w, hw, hw_eq⟩
    refine ⟨-w, ?_, ?_⟩
    · rw [swapBoundary_I, Set.mem_neg, neg_neg]; exact hw
    · dsimp only at hw_eq ⊢
      rw [mul_neg, Real.exp_neg, hw_eq, inv_inv]
      simp only [z, smul_eq_mul]
  · intro x hx y hy a c ha hc hac
    obtain ⟨hx_pos, hx_inv⟩ := hmem_inv hx
    obtain ⟨hy_pos, hy_inv⟩ := hmem_inv hy
    let z := a * x + c * y
    have hpos : 0 < z := by
      rcases ha.eq_or_lt with rfl | ha'
      · have hc1 : c = 1 := by linarith
        simp [z, hc1, hy_pos]
      · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx_pos) (mul_nonneg hc hy_pos.le)
    have hinv_eq : (a * x / z) * x⁻¹ + (c * y / z) * y⁻¹ = z⁻¹ := by
      have hx0 := hx_pos.ne'
      have hy0 := hy_pos.ne'
      have hz0 := hpos.ne'
      field_simp
      linarith
    have hc_ineq := hconv.2 hx_inv hy_inv
      (div_nonneg (mul_nonneg ha hx_pos.le) hpos.le)
      (div_nonneg (mul_nonneg hc hy_pos.le) hpos.le)
      (by rw [← add_div, div_self hpos.ne'])
    simp only [smul_eq_mul] at hc_ineq ⊢
    change F' z ≤ a * F' x + c * F' y
    rw [hF'_eq hpos, hF'_eq hx_pos, hF'_eq hy_pos, ← hinv_eq]
    calc
      z * F (a * x / z * x⁻¹ + c * y / z * y⁻¹)
          ≤ z * (a * x / z * F x⁻¹ + c * y / z * F y⁻¹) :=
            mul_le_mul_of_nonneg_left hc_ineq hpos.le
      _ = a * (x * F x⁻¹) + c * (y * F y⁻¹) := by
            have hz0 := hpos.ne'
            field_simp

/-- Coordinate exchange preserves `GoodMark`. -/
theorem GoodMark.swap {b : Boundary} {r : Rule} {u : ℝ} (hu : GoodMark b r u) :
    GoodMark (swapBoundary b) (swapRule r) u := by
  refine ⟨hu.inside, ?_, ?_⟩
  · have himg : (swapRule r).θ u '' (swapBoundary b).I = (fun v => r.θ u v - v) '' b.I := by
      ext y
      simp only [Set.mem_image, swapBoundary_I, Set.mem_neg, swapRule]
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨-w, hw, by ring⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨-v, by simpa using hv, by rw [neg_neg]; ring⟩
    rw [himg]
    exact hu.d
  · have himg : (fun w => (swapRule r).θ u w - w) '' (swapBoundary b).I = r.θ u '' b.I := by
      ext y
      simp only [Set.mem_image, swapBoundary_I, Set.mem_neg, swapRule]
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨-w, hw, by ring⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨-v, by simpa using hv, by rw [neg_neg]; ring⟩
    rw [himg]
    exact hu.a

/-- Coordinate exchange preserves the full `PC` structure. -/
theorem PC.swap {b : Boundary} {r : Rule} (h : b.PC r) :
    (swapBoundary b).PC (swapRule r) := by
  let : SFinite Boundary.uniform := by unfold Boundary.uniform; infer_instance
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · -- sample identity
    have hdiff : Measurable Boundary.difference := measurable_fst.sub measurable_snd
    have hmap : ((swapBoundary b).diffLaw.prod Boundary.uniform).map (Boundary.draw (swapRule r)) =
        ((b.diffLaw.prod Boundary.uniform).map (Boundary.draw r)).map
          (fun p : ℝ × ℝ => (-p.1, p.2 - p.1)) := by
      have hneg_prod : (swapBoundary b).diffLaw.prod Boundary.uniform =
          (b.diffLaw.prod Boundary.uniform).map (Prod.map Neg.neg id) := by
        rw [swapBoundary_diffLaw, ← Measure.map_id (μ := Boundary.uniform),
          Measure.map_prod_map b.diffLaw Boundary.uniform measurable_neg measurable_id,
          Measure.map_id]
      have hd : Measurable (Boundary.draw r) :=
        measurable_fst.prodMk (r.hθ.comp (measurable_snd.prodMk measurable_fst))
      have hd' : Measurable (Boundary.draw (swapRule r)) :=
        measurable_fst.prodMk ((swapRule r).hθ.comp (measurable_snd.prodMk measurable_fst))
      have ht : Measurable (fun p : ℝ × ℝ => (-p.1, p.2 - p.1)) :=
        measurable_fst.neg.prodMk (measurable_snd.sub measurable_fst)
      rw [hneg_prod, Measure.map_map hd' (measurable_neg.prodMap measurable_id),
        Measure.map_map ht hd]
      congr 1
      funext p
      simp [Boundary.draw, swapRule]
      ring
    rw [hmap, h.sample]
    have ht : Measurable (fun p : ℝ × ℝ => (-p.1, p.2 - p.1)) :=
      measurable_fst.neg.prodMk (measurable_snd.sub measurable_fst)
    have h1 : Measurable (fun p : ℝ × ℝ => (Boundary.difference p, p.1)) :=
      hdiff.prodMk measurable_fst
    have hin : (swapBoundary b).incoming = b.incoming.map Prod.swap := by
      unfold swapBoundary Boundary.incoming
      exact (Measure.prod_swap (μ := (b.μ : Measure ℝ)) (ν := (b.ν : Measure ℝ))).symm
    rw [Measure.map_map ht h1, hin, Measure.map_map h1 measurable_swap]
    congr 1
    funext p
    simp [Boundary.difference]
  · -- ordered
    intro w hw u₁ hu₁ u₂ hu₂ hle
    rw [swapBoundary_I, Set.mem_neg] at hw
    dsimp only [swapRule]
    linarith [h.ordered (-w) hw hu₁ hu₂ hle]
  · -- edges
    filter_upwards [h.edges] with u hu
    have h1 : (swapRule r).θ u '' (swapBoundary b).I = (fun v => r.θ u v - v) '' b.I := by
      ext y; simp only [Set.mem_image, swapBoundary_I, Set.mem_neg, swapRule]
      exact ⟨fun ⟨w, hw, h⟩ => ⟨-w, hw, by linarith⟩,
        fun ⟨v, hv, h⟩ => ⟨-v, by simpa using hv, by rw [neg_neg]; linarith⟩⟩
    have h2 : (fun w => (swapRule r).θ u w - w) '' (swapBoundary b).I = r.θ u '' b.I := by
      ext y; simp only [Set.mem_image, swapBoundary_I, Set.mem_neg, swapRule]
      exact ⟨fun ⟨w, hw, h⟩ => ⟨-w, hw, by linarith⟩,
        fun ⟨v, hv, h⟩ => ⟨-v, by simpa using hv, by rw [neg_neg]; linarith⟩⟩
    rw [h1, h2]
    exact ⟨hu.2, hu.1⟩
  · -- edgeExp
    obtain ⟨c, hc, hi⟩ := h.edgeExp
    refine ⟨c, hc, ?_⟩
    simpa only [swapRule, add_comm (|r.b _|)] using hi
  · -- interval
    rw [swapBoundary_I]
    exact ⟨fun x hx y hy z hz => by
      have := h.interval.out hy hx ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩
      simpa using this⟩
  · -- monoLip
    intro u hu w₁ hw₁ w₂ hw₂ hle
    rw [swapBoundary_I, Set.mem_neg] at hw₁ hw₂
    obtain ⟨h1, h2⟩ := h.monoLip u hu (-w₂) hw₂ (-w₁) hw₁ (neg_le_neg hle)
    dsimp only [swapRule]
    constructor <;> linarith
  · -- convex
    obtain ⟨γ, hg⟩ := h.rate
    have hgs := Rate.swap hg
    refine ⟨γ, hg.pos, fun u hu => ?_⟩
    refine ⟨?_, hgs.convex u hu⟩
    -- ContinuousOn follows from LipschitzOnWith 1 of (swapRule r).θ u
    have hF_eq : Set.EqOn
        (fun x => Real.exp (γ * (swapRule r).θ u (Real.log x / γ)))
        (fun x => x * Real.exp (γ * r.θ u (Real.log x⁻¹ / γ)))
        ((fun v => Real.exp (γ * v)) '' (swapBoundary b).I) := by
      rintro x ⟨w, _, rfl⟩
      have hx : 0 < Real.exp (γ * w) := Real.exp_pos _
      dsimp only [swapRule]
      rw [Real.log_inv, neg_div, mul_add, Real.exp_add, mul_div_cancel₀ _ hg.pos.ne',
        Real.exp_log hx, mul_comm]
    refine ContinuousOn.congr ?_ hF_eq
    have hcontθ : ContinuousOn (r.θ u) b.I := h.continuousOn hu
    have hinv_maps : MapsTo (fun x : ℝ => Real.log x⁻¹ / γ)
        ((fun v => Real.exp (γ * v)) '' (swapBoundary b).I) b.I := by
      rintro x ⟨w, hw, rfl⟩
      rw [swapBoundary_I, Set.mem_neg] at hw
      dsimp only
      rw [← Real.exp_neg, Real.log_exp, ← mul_neg, mul_div_cancel_left₀ _ hg.pos.ne']
      exact hw
    have hcont_log : ContinuousOn (fun x : ℝ => Real.log x⁻¹ / γ)
        ((fun v => Real.exp (γ * v)) '' (swapBoundary b).I) := by
      refine ContinuousOn.div_const ?_ γ
      refine ContinuousOn.log ?_ ?_
      · exact continuousOn_inv₀.mono (by rintro _ ⟨w, _, rfl⟩; exact (Real.exp_pos _).ne')
      · rintro _ ⟨w, _, rfl⟩; exact inv_ne_zero (Real.exp_pos _).ne'
    exact continuousOn_id.mul (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (hcontθ.comp hcont_log hinv_maps)))

/-! ## Section 2: Measurable one-sided supporting slope `route` and reflection -/

private def lowerEnd (S : Set ℝ) (x : ℝ) : ℝ := by
  classical
  exact if (S ∩ Iic x).Nonempty then sSup (S ∩ Iic x) else sInf S

private def upperEnd (S : Set ℝ) (x : ℝ) : ℝ := by
  classical
  exact if (S ∩ Ici x).Nonempty then sInf (S ∩ Ici x) else sSup S

private theorem lowerEnd_eq {S : Set ℝ} {a x : ℝ} (h : IsGreatest (S ∩ Iic x) a) :
    lowerEnd S x = a := by simp [lowerEnd, h.nonempty, h.csSup_eq]

private theorem upperEnd_eq {S : Set ℝ} {b x : ℝ} (h : IsLeast (S ∩ Ici x) b) :
    upperEnd S x = b := by simp [upperEnd, h.nonempty, h.csInf_eq]

/-- Affine extension of `f` outside a closed nonempty interval `S`, constant on exterior rays. -/
private def gapInterp (S : Set ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  let a := lowerEnd S x
  let b := upperEnd S x
  f a + (x - a) * ((f b - f a) / (b - a))

private theorem gapInterp_eq_of_mem {S : Set ℝ} (f : ℝ → ℝ) {x : ℝ} (hx : x ∈ S) :
    gapInterp S f x = f x := by
  have ha : IsGreatest (S ∩ Iic x) x := ⟨⟨hx, mem_Iic.mpr le_rfl⟩, fun _ h => h.2⟩
  simp [gapInterp, lowerEnd_eq ha]

private theorem gapInterp_eq_of_le_isLeast {S : Set ℝ} (f : ℝ → ℝ) {b x : ℝ}
    (hb : IsLeast S b) (hx : x ≤ b) : gapInterp S f x = f b := by
  rcases hx.eq_or_lt with rfl | h
  · exact gapInterp_eq_of_mem f hb.1
  have he : ¬ (S ∩ Iic x).Nonempty := fun ⟨s, hs⟩ => h.not_ge ((hb.2 hs.1).trans hs.2)
  have hi : IsLeast (S ∩ Ici x) b := ⟨⟨hb.1, h.le⟩, fun _ hs => hb.2 hs.1⟩
  simp [gapInterp, lowerEnd, he, hb.csInf_eq, upperEnd_eq hi]

private theorem gapInterp_eq_of_isGreatest_le {S : Set ℝ} (f : ℝ → ℝ) {a x : ℝ}
    (ha : IsGreatest S a) (hx : a ≤ x) : gapInterp S f x = f a := by
  rcases hx.eq_or_lt with rfl | h
  · exact gapInterp_eq_of_mem f ha.1
  have he : ¬ (S ∩ Ici x).Nonempty := fun ⟨s, hs⟩ => h.not_ge (hs.2.trans (ha.2 hs.1))
  have hi : IsGreatest (S ∩ Iic x) a := ⟨⟨ha.1, h.le⟩, fun _ hs => ha.2 hs.1⟩
  simp [gapInterp, upperEnd, he, ha.csSup_eq, lowerEnd_eq hi]

private theorem below_of_no_left {S : Set ℝ} {x : ℝ} (h : ¬ (S ∩ Iic x).Nonempty) :
    x ∈ lowerBounds S :=
  fun _ hs => le_of_not_gt fun h' => h ⟨_, hs, h'.le⟩

private theorem above_of_no_right {S : Set ℝ} {x : ℝ} (h : ¬ (S ∩ Ici x).Nonempty) :
    x ∈ upperBounds S :=
  fun _ hs => le_of_not_gt fun h' => h ⟨_, hs, h'.le⟩

private theorem lowerEnd_mem {S : Set ℝ} (hc : IsClosed S) (hne : S.Nonempty) (x : ℝ) :
    lowerEnd S x ∈ S := by
  classical
  unfold lowerEnd
  split_ifs with h
  · exact ((hc.inter isClosed_Iic).csSup_mem h ⟨x, fun _ hs => hs.2⟩).1
  · exact hc.csInf_mem hne ⟨x, below_of_no_left h⟩

private theorem upperEnd_mem {S : Set ℝ} (hc : IsClosed S) (hne : S.Nonempty) (x : ℝ) :
    upperEnd S x ∈ S := by
  classical
  unfold upperEnd
  split_ifs with h
  · exact ((hc.inter isClosed_Ici).csInf_mem h ⟨x, fun _ hs => hs.2⟩).1
  · exact hc.csSup_mem hne ⟨x, above_of_no_right h⟩

private theorem lowerEnd_mono (S : Set ℝ) : Monotone (lowerEnd S) := by
  classical
  intro x y hxy
  have hsub : S ∩ Iic x ⊆ S ∩ Iic y := inter_subset_inter_right _ (Iic_subset_Iic.mpr hxy)
  by_cases hx : (S ∩ Iic x).Nonempty
  · simpa [lowerEnd, hx, hx.mono hsub] using
      csSup_le_csSup (show BddAbove (S ∩ Iic y) from ⟨y, fun _ hs => hs.2⟩) hx hsub
  · by_cases hy : (S ∩ Iic y).Nonempty
    · have hs := hy.choose_spec
      simpa [lowerEnd, hx, hy] using
        (csInf_le ⟨x, below_of_no_left hx⟩ hs.1).trans
          (le_csSup (show BddAbove (S ∩ Iic y) from ⟨y, fun _ ht => ht.2⟩) hs)
    · simp [lowerEnd, hx, hy]

private theorem upperEnd_mono (S : Set ℝ) : Monotone (upperEnd S) := by
  classical
  intro x y hxy
  have hsub : S ∩ Ici y ⊆ S ∩ Ici x := inter_subset_inter_right _ (Ici_subset_Ici.mpr hxy)
  by_cases hy : (S ∩ Ici y).Nonempty
  · simpa [upperEnd, hy, hy.mono hsub] using
      csInf_le_csInf (show BddBelow (S ∩ Ici x) from ⟨x, fun _ hs => hs.2⟩) hy hsub
  · by_cases hx : (S ∩ Ici x).Nonempty
    · have hs := hx.choose_spec
      simpa [upperEnd, hx, hy] using
        (csInf_le (show BddBelow (S ∩ Ici x) from ⟨x, fun _ ht => ht.2⟩) hs).trans
          (le_csSup ⟨y, above_of_no_right hy⟩ hs.1)
    · simp [upperEnd, hx, hy]

private theorem measurable_gapInterp {U : Type*} [MeasurableSpace U] {S : Set ℝ}
    (hc : IsClosed S) (hne : S.Nonempty) (F : U → ℝ → ℝ)
    (hF : ∀ s ∈ S, Measurable (fun u => F u s)) (hcont : ∀ u, ContinuousOn (F u) S) :
    Measurable (fun p : U × ℝ => gapInterp S (F p.1) p.2) := by
  have h : Measurable (fun p : S × U => F p.2 p.1) :=
    measurable_uncurry_of_continuous_of_measurable (u := fun (s : S) (u : U) => F u s)
      (fun u => continuousOn_iff_continuous_domRestrict.mp (hcont u)) (fun s => hF s s.2)
  have he (e : ℝ → ℝ) (hm : Monotone e) (hmem : ∀ x, e x ∈ S) :
      Measurable (fun p : U × ℝ => F p.1 (e p.2)) :=
    h.comp (((hm.measurable.comp measurable_snd).subtype_mk
      (h := fun p : U × ℝ => hmem p.2)).prodMk measurable_fst)
  have hl := he _ (lowerEnd_mono S) (lowerEnd_mem hc hne)
  have hr := he _ (upperEnd_mono S) (upperEnd_mem hc hne)
  have ha : Measurable (fun p : U × ℝ => lowerEnd S p.2) :=
    (lowerEnd_mono S).measurable.comp measurable_snd
  have hb : Measurable (fun p : U × ℝ => upperEnd S p.2) :=
    (upperEnd_mono S).measurable.comp measurable_snd
  exact hl.add ((measurable_snd.sub ha).mul ((hr.sub hl).div (hb.sub ha)))

/-- On a closed order-connected set `S`, `gapInterp` simply clamps exterior points to endpoints. -/
private theorem gapInterp_ordConnected_regular {S : Set ℝ} {f : ℝ → ℝ}
    (hc : IsClosed S) (hne : S.Nonempty) (hord : S.OrdConnected)
    (hf : ∀ a ∈ S, ∀ b ∈ S, a ≤ b → f b - f a ∈ Icc 0 (b - a)) :
    Monotone (gapInterp S f) ∧ LipschitzWith 1 (gapInterp S f) := by
  have hclamp : ∀ x : ℝ, (x ∈ S ∧ gapInterp S f x = f x) ∨
      (∃ a, IsGreatest S a ∧ a ≤ x ∧ gapInterp S f x = f a) ∨
      (∃ b, IsLeast S b ∧ x ≤ b ∧ gapInterp S f x = f b) := by
    intro x
    by_cases hx : x ∈ S
    · exact Or.inl ⟨hx, gapInterp_eq_of_mem f hx⟩
    · by_cases hL : (S ∩ Iic x).Nonempty
      · by_cases hR : (S ∩ Ici x).Nonempty
        · obtain ⟨a, haS, hax⟩ := hL
          obtain ⟨b, hbS, hxb⟩ := hR
          exact (hx (hord.out haS hbS ⟨hax, hxb⟩)).elim
        · have hbound : x ∈ upperBounds S := above_of_no_right hR
          have ha := hc.isGreatest_csSup hne ⟨x, hbound⟩
          exact Or.inr (Or.inl ⟨_, ha, hbound ha.1, gapInterp_eq_of_isGreatest_le f ha (hbound ha.1)⟩)
      · have hbound : x ∈ lowerBounds S := below_of_no_left hL
        have hb := hc.isLeast_csInf hne ⟨x, hbound⟩
        exact Or.inr (Or.inr ⟨_, hb, hbound hb.1, gapInterp_eq_of_le_isLeast f hb (hbound hb.1)⟩)
  have hinc : ∀ {x y : ℝ}, x ≤ y → gapInterp S f y - gapInterp S f x ∈ Icc 0 (y - x) := by
    intro x y hxy
    rcases hclamp x with ⟨hxS, hxe⟩ | ⟨a, ha, hax, hxe⟩ | ⟨b, hb, hxb, hxe⟩
    · rcases hclamp y with ⟨hyS, hye⟩ | ⟨a', ha', ha'y, hye⟩ | ⟨b', hb', hyb', hye⟩
      · rw [hxe, hye]; exact hf x hxS y hyS hxy
      · rw [hxe, hye]
        have hxa' : x ≤ a' := ha'.2 hxS
        have h := hf x hxS a' ha'.1 hxa'
        exact ⟨h.1, h.2.trans (by linarith)⟩
      · have : x = y := le_antisymm hxy (hyb'.trans (hb'.2 hxS))
        subst this; simp
    · rcases hclamp y with ⟨hyS, hye⟩ | ⟨a', ha', _, hye⟩ | ⟨b', hb', hyb', hye⟩
      · have : x = y := le_antisymm hxy ((ha.2 hyS).trans hax)
        subst this; simp
      · obtain rfl := ha.unique ha'
        rw [hxe, hye]; simp [sub_nonneg.mpr hxy]
      · have : x = y := le_antisymm hxy (hyb'.trans (by linarith [ha.2 hb'.1]))
        subst this; simp
    · rcases hclamp y with ⟨hyS, hye⟩ | ⟨a', ha', ha'y, hye⟩ | ⟨b', hb', _, hye⟩
      · rw [hxe, hye]
        have hby : b ≤ y := hb.2 hyS
        have h := hf b hb.1 y hyS hby
        exact ⟨h.1, h.2.trans (by linarith)⟩
      · rw [hxe, hye]
        have hba' : b ≤ a' := hb.2 ha'.1
        have h := hf b hb.1 a' ha'.1 hba'
        exact ⟨h.1, h.2.trans (by linarith)⟩
      · obtain rfl := hb.unique hb'
        rw [hxe, hye]; simp [sub_nonneg.mpr hxy]
  have hm : Monotone (gapInterp S f) := fun _ _ h => sub_nonneg.mp (hinc h).1
  refine ⟨hm, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rcases le_total x y with h | h
  · simpa [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h),
      abs_of_nonpos (sub_nonpos.mpr (hm h))] using (hinc h).2
  · simpa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr (hm h))] using (hinc h).2

private def rightDini (f : ℝ → ℝ) (v : ℝ) : ℝ :=
  limsup (fun w => (f w - f v) / (w - v)) (𝓝[>] v)

private def leftDini (f : ℝ → ℝ) (v : ℝ) : ℝ :=
  limsup (fun w => (f w - f v) / (w - v)) (𝓝[<] v)

private theorem eventually_secant_mem {f : ℝ → ℝ} (hm : Monotone f) (hL : LipschitzWith 1 f)
    (v : ℝ) : ∀ᶠ w in 𝓝[>] v, (f w - f v) / (w - v) ∈ Icc (0 : ℝ) 1 := by
  filter_upwards [self_mem_nhdsWithin] with w (hw : v < w)
  have hfv := sub_nonneg.mpr (hm hw.le)
  have hdist := hL.dist_le_mul w v
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, abs_of_nonneg hfv,
    abs_of_nonneg (sub_nonneg.mpr hw.le)] at hdist
  exact ⟨div_nonneg hfv (sub_nonneg.mpr hw.le), (div_le_one (sub_pos.mpr hw)).mpr hdist⟩

private theorem rightDini_mem_Icc {f : ℝ → ℝ} (hm : Monotone f) (hL : LipschitzWith 1 f)
    (v : ℝ) : rightDini f v ∈ Icc (0 : ℝ) 1 := by
  have he := eventually_secant_mem hm hL v
  have lo := he.mono (fun _ hw => hw.1)
  have hi := he.mono (fun _ hw => hw.2)
  exact ⟨le_limsup_of_frequently_le lo.frequently ⟨1, hi⟩,
    limsup_le_of_le (isCoboundedUnder_le_of_eventually_le _ lo) hi⟩

private theorem leftDini_reflect (f : ℝ → ℝ) (v : ℝ) :
    leftDini f v = rightDini (fun x => -f (-x)) (-v) := by
  have he : map (fun w : ℝ => -w) (𝓝[>] (-v)) = 𝓝[<] v := by
    change -(𝓝[>] (-v)) = _
    simp
  rw [leftDini, rightDini, ← he, ← limsup_comp]
  congr 1
  funext w
  simp only [Function.comp_apply, neg_neg, neg_sub_neg]
  rw [← neg_div_neg_eq]
  simp [add_comm]

private theorem leftDini_mem_Icc {f : ℝ → ℝ} (hm : Monotone f) (hL : LipschitzWith 1 f)
    (v : ℝ) : leftDini f v ∈ Icc (0 : ℝ) 1 := by
  rw [leftDini_reflect]
  exact rightDini_mem_Icc (fun _ _ h => neg_le_neg (hm (neg_le_neg h)))
    (LipschitzWith.of_dist_le_mul fun x y => by
      simpa only [Real.dist_eq, neg_sub_neg, abs_sub_comm] using hL.dist_le_mul (-x) (-y)) _

private theorem rightDini_lt_iff {f : ℝ → ℝ} (hm : Monotone f) (hL : LipschitzWith 1 f)
    (v a : ℝ) : rightDini f v < a ↔
      ∃ r q : ℚ, (r : ℝ) < a ∧ v < (q : ℝ) ∧ ∀ t : ℚ,
        v < (t : ℝ) → (t : ℝ) < q → f t - f v ≤ r * ((t : ℝ) - v) := by
  have he := eventually_secant_mem hm hL v
  constructor
  · intro h
    obtain ⟨r, hr, hra⟩ := exists_rat_btwn h
    have hu := eventually_lt_of_limsup_lt (u := fun w => (f w - f v) / (w - v))
      hr ⟨1, he.mono fun _ hw => hw.2⟩
    obtain ⟨b, hvb, hb⟩ := (nhdsGT_basis v).eventually_iff.mp hu
    obtain ⟨q, hvq, hqb⟩ := exists_rat_btwn hvb
    refine ⟨r, q, hra, hvq, fun t hvt htq => ?_⟩
    exact (div_le_iff₀ (sub_pos.mpr hvt)).mp (hb ⟨hvt, htq.trans hqb⟩).le
  · rintro ⟨r, q, hra, hvq, htest⟩
    apply lt_of_le_of_lt (b := (r : ℝ)) _ hra
    apply limsup_le_of_le (isCoboundedUnder_le_of_eventually_le _ (he.mono fun _ hw => hw.1))
    apply (nhdsGT_basis v).eventually_iff.mpr
    refine ⟨q, hvq, fun w hw => (div_le_iff₀ (sub_pos.mpr hw.1)).mpr ?_⟩
    by_contra! h
    have hopen : IsOpen (Ioo v (q : ℝ) ∩ {x : ℝ | r * (x - v) < f x - f v}) :=
      isOpen_Ioo.inter (isOpen_lt (continuous_const.mul (continuous_id.sub continuous_const))
        (hL.continuous.sub continuous_const))
    obtain ⟨t, htr⟩ := Rat.denseRange_cast.exists_mem_open hopen ⟨w, hw, h⟩
    exact (htest t htr.1.1 htr.1.2).not_gt htr.2

private theorem measurable_rightDini {ι : Type*} [MeasurableSpace ι] {F : ι → ℝ → ℝ}
    (hF : Measurable (Function.uncurry F))
    (hm : ∀ i, Monotone (F i)) (hL : ∀ i, LipschitzWith 1 (F i)) :
    Measurable (fun z : ι × ℝ => rightDini (F z.1) z.2) := by
  apply measurable_of_Iio
  intro a
  change MeasurableSet {z : ι × ℝ | rightDini (F z.1) z.2 < a}
  simp only [rightDini_lt_iff (hm _) (hL _)]
  apply Measurable.setOf
  apply Measurable.exists; intro r
  apply Measurable.exists; intro q
  refine measurable_const.and ((measurable_snd.lt measurable_const).and ?_)
  apply Measurable.forall; intro t
  refine (measurable_snd.lt measurable_const).imp (measurable_const.imp ?_)
  exact ((hF.comp (measurable_fst.prodMk measurable_const)).sub hF).le'
    (measurable_const.mul (measurable_const.sub measurable_snd))

private theorem measurable_leftDini {ι : Type*} [MeasurableSpace ι] {F : ι → ℝ → ℝ}
    (hF : Measurable (Function.uncurry F))
    (hm : ∀ i, Monotone (F i)) (hL : ∀ i, LipschitzWith 1 (F i)) :
    Measurable (fun z : ι × ℝ => leftDini (F z.1) z.2) := by
  let G (i : ι) (x : ℝ) := -F i (-x)
  have hflip : Measurable (fun z : ι × ℝ => (z.1, -z.2)) := measurable_fst.prodMk measurable_snd.neg
  have hG : Measurable (Function.uncurry G) := (hF.comp hflip).neg
  have hright := measurable_rightDini hG (fun i _ _ h => neg_le_neg (hm i (neg_le_neg h)))
    (fun i => LipschitzWith.of_dist_le_mul fun x y => by
      dsimp only [G]
      simpa only [Real.dist_eq, neg_sub_neg, abs_sub_comm] using (hL i).dist_le_mul (-x) (-y))
  have heq : (fun z : ι × ℝ => leftDini (F z.1) z.2) =
      (fun z : ι × ℝ => rightDini (G z.1) z.2) ∘ (fun z => (z.1, -z.2)) :=
    funext fun z => leftDini_reflect _ _
  exact heq ▸ hright.comp hflip

private def upperDiniOn (S : Set ℝ) (g : ℝ → ℝ) (v : ℝ) : ℝ := by
  classical
  exact if IsGreatest S v then leftDini g v else rightDini g v

private theorem upperDiniOn_mem_Icc (S : Set ℝ) {g : ℝ → ℝ} (hm : Monotone g)
    (hL : LipschitzWith 1 g) (v : ℝ) : upperDiniOn S g v ∈ Icc (0 : ℝ) 1 := by
  classical
  unfold upperDiniOn
  split_ifs
  · exact leftDini_mem_Icc hm hL v
  · exact rightDini_mem_Icc hm hL v

private theorem measurable_upperDiniOn {ι : Type*} [MeasurableSpace ι] (S : Set ℝ)
    {F : ι → ℝ → ℝ} (hF : Measurable (Function.uncurry F))
    (hm : ∀ i, Monotone (F i)) (hL : ∀ i, LipschitzWith 1 (F i)) :
    Measurable (fun z : ι × ℝ => upperDiniOn S (F z.1) z.2) := by
  classical
  have hs : {v | IsGreatest S v}.Subsingleton := fun _ h _ h' => h.unique h'
  exact Measurable.ite (hs.countable.measurableSet.preimage measurable_snd)
    (measurable_leftDini hF hm hL) (measurable_rightDini hF hm hL)

private theorem exists_right_supporting_deriv {S : Set ℝ} {f : ℝ → ℝ} {x y : ℝ}
    (hc : ConvexOn ℝ S f) (hx : x ∈ S) (hy : y ∈ S) (hxy : x < y)
    (hb : BddBelow (slope f x '' Ioo x y)) :
    ∃ p, HasDerivWithinAt f p (Ioi x) x ∧ ∀ w ∈ S, f x + p * (w - x) ≤ f w := by
  have hI := (convex_iff_ordConnected.mp hc.1).out hx hy
  have hmem {z : ℝ} (hz : z ∈ Ioo x y) : z ∈ S \ {x} := ⟨hI ⟨hz.1.le, hz.2.le⟩, hz.1.ne'⟩
  have ht := ((hc.slope_mono hx).mono (fun z hz => hmem hz)).tendsto_nhdsWithin_Ioo_right
    (Set.nonempty_Ioo.mpr hxy) hb
  refine ⟨sInf (slope f x '' Ioo x y), ?_, ?_⟩
  · simpa only [hasDerivWithinAt_iff_tendsto_slope, sdiff_singleton_eq_self
      (show x ∉ Ioi x from fun h => lt_irrefl x h)] using ht
  · intro w hw
    rcases lt_trichotomy x w with h | rfl | h
    · have hs : sInf (slope f x '' Ioo x y) ≤ slope f x w := by
        apply le_of_tendsto ht
        filter_upwards [Ioo_mem_nhdsGT hxy, Ioo_mem_nhdsGT h] with z hz hz'
        exact hc.slope_mono hx (hmem hz) ⟨hw, h.ne'⟩ hz'.2.le
      have hmul := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr h.le)
      rw [slope_def_field, div_mul_cancel₀ _ (sub_ne_zero.mpr h.ne')] at hmul
      linarith
    · simp
    · have hs : slope f x w ≤ sInf (slope f x '' Ioo x y) := by
        apply ge_of_tendsto ht
        filter_upwards [Ioo_mem_nhdsGT hxy] with z hz
        exact hc.slope_mono hx ⟨hw, h.ne⟩ (hmem hz) (h.trans hz.1).le
      have hmul := mul_le_mul_of_nonpos_right hs (sub_nonpos.mpr h.le)
      rw [slope_def_field, div_mul_cancel₀ _ (sub_ne_zero.mpr h.ne)] at hmul
      linarith

private theorem exists_left_supporting_deriv {S : Set ℝ} {f : ℝ → ℝ} {x y : ℝ}
    (hc : ConvexOn ℝ S f) (hx : x ∈ S) (hy : y ∈ S) (hyx : y < x)
    (hb : BddAbove (slope f x '' Ioo y x)) :
    ∃ p, HasDerivWithinAt f p (Iio x) x ∧ ∀ w ∈ S, f x + p * (w - x) ≤ f w := by
  have hI := (convex_iff_ordConnected.mp hc.1).out hy hx
  have hmem {z : ℝ} (hz : z ∈ Ioo y x) : z ∈ S \ {x} := ⟨hI ⟨hz.1.le, hz.2.le⟩, hz.2.ne⟩
  have ht := ((hc.slope_mono hx).mono (fun z hz => hmem hz)).tendsto_nhdsWithin_Ioo_left
    (Set.nonempty_Ioo.mpr hyx) hb
  refine ⟨sSup (slope f x '' Ioo y x), ?_, ?_⟩
  · simpa only [hasDerivWithinAt_iff_tendsto_slope, sdiff_singleton_eq_self
      (show x ∉ Iio x from fun h => lt_irrefl x h)] using ht
  · intro w hw
    rcases lt_trichotomy x w with h | rfl | h
    · have hs : sSup (slope f x '' Ioo y x) ≤ slope f x w := by
        apply le_of_tendsto ht
        filter_upwards [Ioo_mem_nhdsLT hyx] with z hz
        exact hc.slope_mono hx (hmem hz) ⟨hw, h.ne'⟩ (hz.2.trans h).le
      have hmul := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr h.le)
      rw [slope_def_field, div_mul_cancel₀ _ (sub_ne_zero.mpr h.ne')] at hmul
      linarith
    · simp
    · have hs : slope f x w ≤ sSup (slope f x '' Ioo y x) := by
        apply ge_of_tendsto ht
        filter_upwards [Ioo_mem_nhdsLT hyx, Ioo_mem_nhdsLT h] with z hz hz'
        exact hc.slope_mono hx ⟨hw, h.ne⟩ (hmem hz) hz'.1.le
      have hmul := mul_le_mul_of_nonpos_right hs (sub_nonpos.mpr h.le)
      rw [slope_def_field, div_mul_cancel₀ _ (sub_ne_zero.mpr h.ne)] at hmul
      linarith

/-- Clamped quantile: equals `r.θ u` for `u ∈ (0, 1)` and `0` otherwise, interpolated off `b.I`. -/
private def clampedTheta (b : Boundary) (r : Rule) (u v : ℝ) : ℝ :=
  gapInterp b.I (fun w => if u ∈ Ioo (0 : ℝ) 1 then r.θ u w else 0) v

private theorem clampedTheta_regular {b : Boundary} {r : Rule} (h : b.PC r) (u : ℝ) :
    Monotone (clampedTheta b r u) ∧ LipschitzWith 1 (clampedTheta b r u) := by
  refine gapInterp_ordConnected_regular (isClosed_I b) (nonempty_I b) h.interval ?_
  intro x hx y hy hxy
  by_cases hu : u ∈ Ioo (0 : ℝ) 1
  · simp only [ite_eq_left hu]
    exact h.monoLip u hu x hx y hy hxy
  · simp [hu, sub_nonneg.mpr hxy]

private theorem measurable_clampedTheta {b : Boundary} {r : Rule} (h : b.PC r) :
    Measurable (Function.uncurry (clampedTheta b r)) := by
  refine measurable_gapInterp (isClosed_I b) (nonempty_I b)
    (fun u w => if u ∈ Ioo (0 : ℝ) 1 then r.θ u w else 0) ?_ ?_
  · intro s _
    exact Measurable.ite measurableSet_Ioo
      (r.hθ.comp (measurable_id.prodMk measurable_const)) measurable_const
  · intro u
    by_cases hu : u ∈ Ioo (0 : ℝ) 1
    · simpa [hu] using h.continuousOn hu
    · simpa [hu] using continuousOn_const

/-- Measurable supported choice of the south probability `p = p_u(v) ∈ [0, 1]`: right derivative
in the interior and left derivative at a finite right endpoint of `b.I`. -/
def route (b : Boundary) (r : Rule) (h : b.PC r) (z : ℝ × ℝ) : I :=
  ⟨upperDiniOn b.I (clampedTheta b r z.1) z.2,
    upperDiniOn_mem_Icc b.I (clampedTheta_regular h z.1).1 (clampedTheta_regular h z.1).2 z.2⟩

/-- Reflected south probability `1 - p_u(-w)` after exchanging coordinates. -/
def reflectedRoute (b : Boundary) (r : Rule) (h : b.PC r) (z : ℝ × ℝ) : I :=
  ⟨1 - (route b r h (z.1, -z.2)).val,
    sub_nonneg.mpr (route b r h (z.1, -z.2)).property.2,
    by linarith [(route b r h (z.1, -z.2)).property.1]⟩

theorem measurable_route {b : Boundary} {r : Rule} (h : b.PC r) :
    Measurable (route b r h) :=
  (measurable_upperDiniOn b.I (measurable_clampedTheta h)
    (fun u => (clampedTheta_regular h u).1)
    (fun u => (clampedTheta_regular h u).2)).subtype_mk

theorem measurable_reflectedRoute {b : Boundary} {r : Rule} (h : b.PC r) :
    Measurable (reflectedRoute b r h) := by
  unfold reflectedRoute
  exact (measurable_const.sub (measurable_subtype_coe.comp
    ((measurable_route h).comp (measurable_fst.prodMk measurable_snd.neg)))).subtype_mk

/-- `route` is the exact one-sided derivative of `r.θ u` (right derivative away from a finite
right endpoint, left derivative at a finite right endpoint) and supports `r.θ u` on `b.I`. -/
theorem route_hasDerivWithinAt_and_supporting {b : Boundary} {r : Rule} (h : b.PC r)
    {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ b.I) :
    let p := (route b r h (u, v)).val
    HasDerivWithinAt (r.θ u) p (if IsGreatest b.I v then Iio v else Ioi v) v ∧
      ∀ w ∈ b.I, r.θ u v + p * (w - v) ≤ r.θ u w := by
  classical
  have hcl : ∀ w ∈ b.I, clampedTheta b r u w = r.θ u w := fun w hw => by
    rw [clampedTheta, gapInterp_eq_of_mem _ hw, ite_eq_left hu]
  have hc : ConvexOn ℝ b.I (clampedTheta b r u) :=
    (h.convexOn hu).congr (fun w hw => (hcl w hw).symm)
  have hL : LipschitzWith 1 (clampedTheta b r u) := (clampedTheta_regular h u).2
  have habs : ∀ z : ℝ, |slope (clampedTheta b r u) v z| ≤ 1 := fun z => by
    rcases eq_or_ne z v with rfl | hne
    · simp
    · rw [slope_def_field, abs_div, div_le_one (abs_pos.mpr (sub_ne_zero.mpr hne))]
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hL.dist_le_mul z v
  have hS := nontrivial_I b
  by_cases hmax : IsGreatest b.I v
  · obtain ⟨y, hy, hne⟩ := hS.exists_ne v
    have hlt : y < v := lt_of_le_of_ne (hmax.2 hy) hne
    obtain ⟨p, hp, hs⟩ := exists_left_supporting_deriv hc hv hy hlt
      ⟨1, fun _ ⟨z, _, he⟩ => he ▸ (le_abs_self _).trans (habs z)⟩
    have ht : Tendsto (slope (clampedTheta b r u) v) (𝓝[<] v) (𝓝 p) := by
      simpa only [hasDerivWithinAt_iff_tendsto_slope, sdiff_singleton_eq_self
        (show v ∉ Iio v from fun h => lt_irrefl v h)] using hp
    have he : leftDini (clampedTheta b r u) v = p := by
      simpa only [leftDini, slope_fun_def_field] using ht.limsup_eq
    have hp_eq : (route b r h (u, v)).val = p := by
      simp [route, upperDiniOn, hmax, he]
    refine ⟨?_, fun w hw => ?_⟩
    · rw [ite_eq_left hmax, hp_eq]
      refine hp.congr_of_eventuallyEq ?_ (hcl v hv).symm
      filter_upwards [Ioo_mem_nhdsLT hlt] with z hz
      exact (hcl z (h.interval.out hy hv ⟨hz.1.le, hz.2.le⟩)).symm
    · rw [hp_eq, ← hcl v hv, ← hcl w hw]
      exact hs w hw
  · obtain ⟨y, hy, hlt⟩ : ∃ y ∈ b.I, v < y := by
      by_contra! hle
      exact hmax ⟨hv, hle⟩
    obtain ⟨p, hp, hs⟩ := exists_right_supporting_deriv hc hv hy hlt
      ⟨-1, fun _ ⟨z, _, he⟩ => he ▸ (abs_le.mp (habs z)).1⟩
    have ht : Tendsto (slope (clampedTheta b r u) v) (𝓝[>] v) (𝓝 p) := by
      simpa only [hasDerivWithinAt_iff_tendsto_slope, sdiff_singleton_eq_self
        (show v ∉ Ioi v from fun h => lt_irrefl v h)] using hp
    have he : rightDini (clampedTheta b r u) v = p := by
      simpa only [rightDini, slope_fun_def_field] using ht.limsup_eq
    have hp_eq : (route b r h (u, v)).val = p := by
      simp [route, upperDiniOn, hmax, he]
    refine ⟨?_, fun w hw => ?_⟩
    · rw [ite_eq_right hmax, hp_eq]
      refine hp.congr_of_eventuallyEq ?_ (hcl v hv).symm
      filter_upwards [Ioo_mem_nhdsGT hlt] with z hz
      exact (hcl z (h.interval.out hv hy ⟨hz.1.le, hz.2.le⟩)).symm
    · rw [hp_eq, ← hcl v hv, ← hcl w hw]
      exact hs w hw

theorem route_hasDerivWithinAt {b : Boundary} {r : Rule} (h : b.PC r)
    {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ b.I) :
    HasDerivWithinAt (r.θ u) (route b r h (u, v)).val
      (if IsGreatest b.I v then Iio v else Ioi v) v :=
  (route_hasDerivWithinAt_and_supporting h hu hv).1

theorem route_supporting {b : Boundary} {r : Rule} (h : b.PC r)
    {u v w : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ b.I) (hw : w ∈ b.I) :
    r.θ u v + (route b r h (u, v)).val * (w - v) ≤ r.θ u w :=
  (route_hasDerivWithinAt_and_supporting h hu hv).2 w hw

theorem route_monotoneOn {b : Boundary} {r : Rule} (h : b.PC r)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    MonotoneOn (fun v => route b r h (u, v)) b.I := by
  intro v hv w hw hvw
  rcases hvw.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have h1 := route_supporting h hu hv hw
    have h2 := route_supporting h hu hw hv
    change (route b r h (u, v)).val ≤ (route b r h (u, w)).val
    exact le_of_mul_le_mul_right (by linarith only [h1, h2]) (sub_pos.mpr hlt)

/-- Reflected supporting inequality for `swapRule`: `1 - p_u(-w)` supports `θ_u(-w) + w`. -/
theorem reflectedRoute_supporting {b : Boundary} {r : Rule} (h : b.PC r)
    {u w z : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hw : w ∈ (swapBoundary b).I) (hz : z ∈ (swapBoundary b).I) :
    (swapRule r).θ u w + (reflectedRoute b r h (u, w)).val * (z - w) ≤ (swapRule r).θ u z := by
  rw [swapBoundary_I, Set.mem_neg] at hw hz
  have hs := route_supporting h hu hw hz
  dsimp only [swapRule, reflectedRoute]
  linarith

theorem reflectedRoute_monotoneOn {b : Boundary} {r : Rule} (h : b.PC r)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    MonotoneOn (fun w => reflectedRoute b r h (u, w)) (swapBoundary b).I := by
  intro w₁ hw₁ w₂ hw₂ hle
  rw [swapBoundary_I, Set.mem_neg] at hw₁ hw₂
  have hm := route_monotoneOn h hu hw₂ hw₁ (neg_le_neg hle)
  change 1 - (route b r h (u, -w₁)).val ≤ 1 - (route b r h (u, -w₂)).val
  linarith [show (route b r h (u, -w₂)).val ≤ (route b r h (u, -w₁)).val from hm]

/-- Reflected one-sided derivative: `1 - p_u(-w)` is the left derivative of `θ_u(-w) + w`
away from a finite left endpoint of `-b.I`, and the right derivative at a finite left endpoint. -/
theorem reflectedRoute_hasDerivWithinAt {b : Boundary} {r : Rule} (h : b.PC r)
    {u w : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hw : w ∈ (swapBoundary b).I) :
    HasDerivWithinAt ((swapRule r).θ u) (reflectedRoute b r h (u, w)).val
      (if IsLeast (swapBoundary b).I w then Ioi w else Iio w) w := by
  have hw' : -w ∈ b.I := by rwa [swapBoundary_I, Set.mem_neg] at hw
  have hd := route_hasDerivWithinAt h hu hw'
  have hiff : IsLeast (swapBoundary b).I w ↔ IsGreatest b.I (-w) := by
    rw [swapBoundary_I]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨by simpa using h1, fun z hz => ?_⟩
      have := h2 (show -z ∈ -b.I by simpa using hz)
      linarith
    · rintro ⟨h1, h2⟩
      refine ⟨by simpa using h1, fun z hz => ?_⟩
      have := h2 (show -z ∈ b.I by simpa using hz)
      linarith
  have hneg : HasDerivWithinAt (fun z : ℝ => -z) (-1)
      (if IsLeast (swapBoundary b).I w then Ioi w else Iio w) w :=
    (hasDerivAt_neg w).hasDerivWithinAt
  have hmaps : MapsTo (fun z : ℝ => -z)
      (if IsLeast (swapBoundary b).I w then Ioi w else Iio w)
      (if IsGreatest b.I (-w) then Iio (-w) else Ioi (-w)) := by
    by_cases hl : IsLeast (swapBoundary b).I w
    · have hg : IsGreatest b.I (-w) := hiff.mp hl
      simp only [ite_eq_left hl, ite_eq_left hg]
      intro z hz; exact neg_lt_neg (Set.mem_Ioi.mp hz)
    · have hg : ¬ IsGreatest b.I (-w) := fun h' => hl (hiff.mpr h')
      simp only [ite_eq_right hl, ite_eq_right hg]
      intro z hz; exact neg_lt_neg (Set.mem_Iio.mp hz)
  have hcomp := hd.comp w hneg hmaps
  have hadd := hcomp.add (hasDerivWithinAt_id w _)
  have heq : (route b r h (u, -w)).val * (-1) + 1 = (reflectedRoute b r h (u, w)).val := by
    simp [reflectedRoute]; ring
  rw [heq] at hadd
  exact hadd

/-- One-sided derivative of a convex function on an interval supports the function globally,
given an interior-direction witness so the one-sided limit is nontrivial. -/
private theorem convexOn_supporting_of_hasDerivWithinAt' {J : Set ℝ} {F : ℝ → ℝ}
    (hc : ConvexOn ℝ J F) {x d : ℝ} (hx : x ∈ J)
    (hderiv : (HasDerivWithinAt F d (Ioi x) x ∧ ∃ z ∈ J, x < z) ∨
      (HasDerivWithinAt F d (Iio x) x ∧ ∃ z ∈ J, z < x)) :
    ∀ y ∈ J, F x + d * (y - x) ≤ F y := by
  intro y hy
  rcases hderiv with ⟨hr, z₀, hz₀, hxz₀⟩ | ⟨hl, z₀, hz₀, hz₀x⟩
  · have ht : Tendsto (slope F x) (𝓝[>] x) (𝓝 d) := by
      simpa only [hasDerivWithinAt_iff_tendsto_slope, sdiff_singleton_eq_self
        (show x ∉ Ioi x from fun h => lt_irrefl x h)] using hr
    have hI := (convex_iff_ordConnected.mp hc.1).out hx hz₀
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · have hs : d ≤ slope F x y := by
        apply le_of_tendsto ht
        filter_upwards [Ioo_mem_nhdsGT hxz₀, Ioo_mem_nhdsGT hxy] with z hz hz'
        exact hc.slope_mono hx ⟨hI ⟨hz.1.le, hz.2.le⟩, hz.1.ne'⟩ ⟨hy, hxy.ne'⟩ hz'.2.le
      have hmul := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hxy.le)
      rw [slope_def_field, div_mul_cancel₀ _ (sub_ne_zero.mpr hxy.ne')] at hmul
      linarith
    · simp
    · have hs : slope F x y ≤ d := by
        apply ge_of_tendsto ht
        filter_upwards [Ioo_mem_nhdsGT hxz₀] with z hz
        exact hc.slope_mono hx ⟨hy, hyx.ne⟩ ⟨hI ⟨hz.1.le, hz.2.le⟩, hz.1.ne'⟩ (hyx.trans hz.1).le
      have hmul := mul_le_mul_of_nonpos_right hs (sub_nonpos.mpr hyx.le)
      rw [slope_def_field, div_mul_cancel₀ _ (sub_ne_zero.mpr hyx.ne)] at hmul
      linarith
  · have ht : Tendsto (slope F x) (𝓝[<] x) (𝓝 d) := by
      simpa only [hasDerivWithinAt_iff_tendsto_slope, sdiff_singleton_eq_self
        (show x ∉ Iio x from fun h => lt_irrefl x h)] using hl
    have hI := (convex_iff_ordConnected.mp hc.1).out hz₀ hx
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · have hs : d ≤ slope F x y := by
        apply le_of_tendsto ht
        filter_upwards [Ioo_mem_nhdsLT hz₀x] with z hz
        exact hc.slope_mono hx ⟨hI ⟨hz.1.le, hz.2.le⟩, hz.2.ne⟩ ⟨hy, hxy.ne'⟩ (hz.2.trans hxy).le
      have hmul := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hxy.le)
      rw [slope_def_field, div_mul_cancel₀ _ (sub_ne_zero.mpr hxy.ne')] at hmul
      linarith
    · simp
    · have hs : slope F x y ≤ d := by
        apply ge_of_tendsto ht
        filter_upwards [Ioo_mem_nhdsLT hz₀x, Ioo_mem_nhdsLT hyx] with z hz hz'
        exact hc.slope_mono hx ⟨hy, hyx.ne⟩ ⟨hI ⟨hz.1.le, hz.2.le⟩, hz.2.ne⟩ hz'.1.le
      have hmul := mul_le_mul_of_nonpos_right hs (sub_nonpos.mpr hyx.le)
      rw [slope_def_field, div_mul_cancel₀ _ (sub_ne_zero.mpr hyx.ne)] at hmul
      linarith

private theorem exp_supporting_of_deriv {S : Set ℝ} {f : ℝ → ℝ} {γ v p : ℝ}
    (hS : S.Nontrivial) (hγ : 0 < γ) (hv : v ∈ S)
    (hF_conv : ConvexOn ℝ ((fun z => Real.exp (γ * z)) '' S)
      (fun x => Real.exp (γ * f (Real.log x / γ))))
    (hd : HasDerivWithinAt f p (if IsGreatest S v then Iio v else Ioi v) v) :
    ∀ w ∈ S,
      (1 - p) * Real.exp (γ * f v) +
        (p * Real.exp (γ * (f v - v))) * Real.exp (γ * w) ≤
      Real.exp (γ * f w) := by
  intro w hw
  set J := (fun z => Real.exp (γ * z)) '' S
  set F : ℝ → ℝ := fun x => Real.exp (γ * f (Real.log x / γ))
  set x := Real.exp (γ * v)
  have hx_pos : 0 < x := Real.exp_pos _
  have hx_mem : x ∈ J := ⟨v, hv, rfl⟩
  have hval (z : ℝ) : F (Real.exp (γ * z)) = Real.exp (γ * f z) := by
    dsimp only [F]; rw [Real.log_exp, mul_div_cancel_left₀ _ hγ.ne']
  have hlog_eq : Real.log x / γ = v := by
    dsimp only [x]; rw [Real.log_exp, mul_div_cancel_left₀ _ hγ.ne']
  have hderiv_log (s : Set ℝ) :
      HasDerivWithinAt (fun z : ℝ => Real.log z / γ) (x⁻¹ / γ) s x :=
    ((Real.hasDerivAt_log hx_pos.ne').div_const γ).hasDerivWithinAt
  have hcoeff : Real.exp (γ * f v) * (γ * (p * (x⁻¹ / γ))) =
      p * Real.exp (γ * (f v - v)) := by
    have hg0 := hγ.ne'
    rw [mul_sub, Real.exp_sub, div_eq_mul_inv]
    dsimp only [x]
    field_simp
  have hderiv_F : (HasDerivWithinAt F (p * Real.exp (γ * (f v - v))) (Ioi x) x ∧
      ∃ z ∈ J, x < z) ∨
      (HasDerivWithinAt F (p * Real.exp (γ * (f v - v))) (Iio x) x ∧
      ∃ z ∈ J, z < x) := by
    by_cases hmax : IsGreatest S v
    · right
      obtain ⟨y, hy, hne⟩ := hS.exists_ne v
      have hyv : y < v := lt_of_le_of_ne (hmax.2 hy) hne
      rw [ite_eq_left hmax] at hd
      have hmaps : MapsTo (fun z : ℝ => Real.log z / γ) (Iio x ∩ Ioi 0) (Iio v) := by
        rintro z ⟨hz1, hz2⟩
        rw [Set.mem_Iio, div_lt_iff₀ hγ, mul_comm]
        exact (Real.log_lt_iff_lt_exp hz2).mpr hz1
      have hθ_at : HasDerivWithinAt f p (Iio v) (Real.log x / γ) := by rwa [hlog_eq]
      have hθ_comp : HasDerivWithinAt (f ∘ fun z : ℝ => Real.log z / γ)
          (p * (x⁻¹ / γ)) (Iio x ∩ Ioi 0) x :=
        @HasDerivWithinAt.comp ℝ _ x (Iio x ∩ Ioi 0) ℝ _ _ (Iio v)
          (fun z => Real.log z / γ) f (x⁻¹ / γ) p hθ_at (hderiv_log (Iio x ∩ Ioi 0)) hmaps
      have hmul_comp := hθ_comp.const_mul γ
      have hexp_comp := hmul_comp.exp
      change HasDerivWithinAt F
        (Real.exp (γ * f (Real.log x / γ)) * (γ * (p * (x⁻¹ / γ)))) (Iio x ∩ Ioi 0) x at hexp_comp
      rw [hlog_eq, hcoeff] at hexp_comp
      have hexp' : HasDerivWithinAt F (p * Real.exp (γ * (f v - v))) (Iio x) x :=
        hexp_comp.mono_of_mem_nhdsWithin
          (Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hx_pos)))
      exact ⟨hexp', Real.exp (γ * y), ⟨y, hy, rfl⟩,
        Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hyv hγ)⟩
    · left
      obtain ⟨y, hy, hvy⟩ : ∃ y ∈ S, v < y := by
        by_contra! hle; exact hmax ⟨hv, hle⟩
      rw [ite_eq_right hmax] at hd
      have hmaps : MapsTo (fun z : ℝ => Real.log z / γ) (Ioi x) (Ioi v) := by
        intro z hz
        have hz_pos : 0 < z := hx_pos.trans hz
        rw [Set.mem_Ioi, lt_div_iff₀ hγ, mul_comm]
        exact (Real.lt_log_iff_exp_lt hz_pos).mpr hz
      have hθ_at : HasDerivWithinAt f p (Ioi v) (Real.log x / γ) := by rwa [hlog_eq]
      have hθ_comp : HasDerivWithinAt (f ∘ fun z : ℝ => Real.log z / γ)
          (p * (x⁻¹ / γ)) (Ioi x) x :=
        @HasDerivWithinAt.comp ℝ _ x (Ioi x) ℝ _ _ (Ioi v)
          (fun z => Real.log z / γ) f (x⁻¹ / γ) p hθ_at (hderiv_log (Ioi x)) hmaps
      have hmul_comp := hθ_comp.const_mul γ
      have hexp_comp := hmul_comp.exp
      change HasDerivWithinAt F
        (Real.exp (γ * f (Real.log x / γ)) * (γ * (p * (x⁻¹ / γ)))) (Ioi x) x at hexp_comp
      rw [hlog_eq, hcoeff] at hexp_comp
      exact ⟨hexp_comp, Real.exp (γ * y), ⟨y, hy, rfl⟩,
        Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hvy hγ)⟩
  have hsup := convexOn_supporting_of_hasDerivWithinAt' hF_conv hx_mem hderiv_F
    (Real.exp (γ * w)) ⟨w, hw, rfl⟩
  rw [hval v, hval w] at hsup
  have hxmul : Real.exp (γ * (f v - v)) * x = Real.exp (γ * f v) := by
    dsimp only [x]
    rw [← Real.exp_add]; congr 1; ring
  have hlin : Real.exp (γ * f v) + p * Real.exp (γ * (f v - v)) * (Real.exp (γ * w) - x) =
      (1 - p) * Real.exp (γ * f v) + (p * Real.exp (γ * (f v - v))) * Real.exp (γ * w) := by
    linarith [mul_sub (p * Real.exp (γ * (f v - v))) (Real.exp (γ * w)) x,
      show p * Real.exp (γ * (f v - v)) * x = p * Real.exp (γ * f v) by rw [mul_assoc, hxmul]]
  linarith

/-- Exponential supporting inequality for the selected slope `p = route b r h (u, v)`.
Via the chain rule, `p` induces the exact nonnegative supporting line in exponential coordinates
`x = exp(γ v)`. -/
theorem route_exp_supporting {b : Boundary} {r : Rule} (h : b.PC r) {γ u v : ℝ}
    (hg : Rate b r γ) (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ b.I) :
    let p := (route b r h (u, v)).val
    ∀ w ∈ b.I,
      (1 - p) * Real.exp (γ * r.θ u v) +
        (p * Real.exp (γ * (r.θ u v - v))) * Real.exp (γ * w) ≤
      Real.exp (γ * r.θ u w) :=
  exp_supporting_of_deriv (nontrivial_I b) hg.pos hv (hg.convex u hu)
    (route_hasDerivWithinAt h hu hv)

/-- The selected slope `route` produces a genuine `KSZ.Model.Minor` at every `GoodMark`. -/
theorem route_minor {b : Boundary} {r : Rule} (h : b.PC r) {γ u v : ℝ}
    (hg : Rate b r γ) (hu : GoodMark b r u) (hv : v ∈ b.I) :
    let p := (route b r h (u, v)).val
    Minor b r γ u ((1 - p) * Real.exp (γ * r.θ u v))
      (p * Real.exp (γ * (r.θ u v - v))) := by
  intro p
  exact Minor.from_bulk hg.pos hu.a hu.d
    (mul_nonneg (sub_nonneg.mpr (route b r h (u, v)).property.2) (Real.exp_pos _).le)
    (mul_nonneg (route b r h (u, v)).property.1 (Real.exp_pos _).le)
    (route_exp_supporting h hg hu.inside hv)

/-- Single-step exponential supporting inequality for ALL `0 < r' ≤ γ` and ANY nonnegative
`Evaluates` triple `(X', Y', Z')`, including missing parents (`X' = 0` or `Y' = 0` or `Z' = 0`).
Built directly from `IN01.normalized_step` and concavity of `t ↦ t ^ (r' / γ)`. -/
theorem route_exp_step_evaluates {b : Boundary} {r : Rule} (h : b.PC r) {γ r' u Hw Hs : ℝ}
    (hg : Rate b r γ) (hr' : r' ∈ Ioc 0 γ) (hu : GoodMark b r u) (hv : Hs - Hw ∈ b.I)
    {X' Y' Z' : ℝ} (hX' : 0 ≤ X') (hY' : 0 ≤ Y')
    (heval : Evaluates b r γ u X' Y' Z') :
    let p := (route b r h (u, Hs - Hw)).val
    let Hc := Hw + r.θ u (Hs - Hw)
    (1 - p) * (X' / Real.exp (γ * Hw)) ^ (r' / γ) +
      p * (Y' / Real.exp (γ * Hs)) ^ (r' / γ) ≤
      (Z' / Real.exp (γ * Hc)) ^ (r' / γ) := by
  intro p Hc
  set v := Hs - Hw
  set c := (1 - p) * Real.exp (γ * r.θ u v)
  set d := p * Real.exp (γ * (r.θ u v - v))
  set X := Real.exp (γ * Hw)
  set Y := Real.exp (γ * Hs)
  set Z := Real.exp (γ * Hc)
  have hX : 0 < X := Real.exp_pos _
  have hY : 0 < Y := Real.exp_pos _
  have hZ : 0 < Z := Real.exp_pos _
  have hminor : Minor b r γ u c d := route_minor h hg hu hv
  have hlin : c * X + d * Y = Z := by
    dsimp only [c, d, X, Y, Z, Hc, v]
    have e1 : Real.exp (γ * r.θ u (Hs - Hw)) * Real.exp (γ * Hw) =
        Real.exp (γ * (Hw + r.θ u (Hs - Hw))) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (γ * (r.θ u (Hs - Hw) - (Hs - Hw))) * Real.exp (γ * Hs) =
        Real.exp (γ * (Hw + r.θ u (Hs - Hw))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [mul_assoc, e1, mul_assoc, e2]
    ring
  have hp_eq : d * Y / Z = p := by
    dsimp only [d, Y, Z, Hc, v]
    have e2 : Real.exp (γ * (r.θ u (Hs - Hw) - (Hs - Hw))) * Real.exp (γ * Hs) =
        Real.exp (γ * (Hw + r.θ u (Hs - Hw))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [mul_assoc, e2, mul_div_cancel_right₀ _ (Real.exp_pos _).ne']
  have hstep := (IN01.normalized_step hminor hX hY hZ hlin).2 X' Y' Z' heval
  rw [hp_eq] at hstep
  set α := r' / γ
  have hα0 : 0 ≤ α := div_nonneg hr'.1.le hg.pos.le
  have hα1 : α ≤ 1 := (div_le_one hg.pos).mpr hr'.2
  have hconc := Real.concaveOn_rpow hα0 hα1
  have hwx : 0 ≤ X' / X := div_nonneg hX' hX.le
  have hwy : 0 ≤ Y' / Y := div_nonneg hY' hY.le
  have hp0 : 0 ≤ p := (route b r h (u, v)).property.1
  have hp1 : 0 ≤ 1 - p := sub_nonneg.mpr (route b r h (u, v)).property.2
  have hjensen := hconc.2 hwx hwy hp1 hp0 (by ring)
  simp only [smul_eq_mul] at hjensen
  exact hjensen.trans (Real.rpow_le_rpow
    (add_nonneg (mul_nonneg hp1 hwx) (mul_nonneg hp0 hwy)) hstep hα0)

/-- Single-step exponential supporting inequality for finite heights and any `0 < r' ≤ γ`.
Requires only `u ∈ (0, 1)` and valid gaps `Hs - Hw ∈ b.I`, `Hs' - Hw' ∈ b.I`. -/
theorem route_exp_step_finite {b : Boundary} {r : Rule} (h : b.PC r) {γ r' u Hw Hs Hw' Hs' : ℝ}
    (hg : Rate b r γ) (hr' : r' ∈ Ioc 0 γ) (hu : u ∈ Ioo (0 : ℝ) 1)
    (hv : Hs - Hw ∈ b.I) (hw : Hs' - Hw' ∈ b.I) :
    let p := (route b r h (u, Hs - Hw)).val
    let Hc := Hw + r.θ u (Hs - Hw)
    let Hc' := Hw' + r.θ u (Hs' - Hw')
    (1 - p) * Real.exp (r' * (Hw' - Hw)) + p * Real.exp (r' * (Hs' - Hs)) ≤
      Real.exp (r' * (Hc' - Hc)) := by
  intro p Hc Hc'
  set v := Hs - Hw
  set w := Hs' - Hw'
  have hsup := route_exp_supporting h hg hu hv w hw
  have hbase : (1 - p) * Real.exp (γ * (Hw' - Hw)) + p * Real.exp (γ * (Hs' - Hs)) ≤
      Real.exp (γ * (Hc' - Hc)) := by
    have hmul := mul_le_mul_of_nonneg_right hsup
      (Real.exp_pos (γ * (Hw' - Hw - r.θ u v))).le
    have e1 : (1 - p) * Real.exp (γ * r.θ u v) * Real.exp (γ * (Hw' - Hw - r.θ u v)) =
        (1 - p) * Real.exp (γ * (Hw' - Hw)) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have e2 : p * Real.exp (γ * (r.θ u v - v)) * Real.exp (γ * w) *
        Real.exp (γ * (Hw' - Hw - r.θ u v)) = p * Real.exp (γ * (Hs' - Hs)) := by
      rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
      congr 2; dsimp only [v, w]; ring
    have e3 : Real.exp (γ * r.θ u w) * Real.exp (γ * (Hw' - Hw - r.θ u v)) =
        Real.exp (γ * (Hc' - Hc)) := by
      rw [← Real.exp_add]; congr 1; dsimp only [Hc, Hc', v, w]; ring
    rw [add_mul, e1, e2, e3] at hmul
    exact hmul
  set α := r' / γ
  have hα0 : 0 ≤ α := div_nonneg hr'.1.le hg.pos.le
  have hα1 : α ≤ 1 := (div_le_one hg.pos).mpr hr'.2
  have hp0 : 0 ≤ p := (route b r h (u, v)).property.1
  have hp1 : 0 ≤ 1 - p := sub_nonneg.mpr (route b r h (u, v)).property.2
  have hconc := (Real.concaveOn_rpow hα0 hα1).2
    (Real.exp_pos (γ * (Hw' - Hw))).le (Real.exp_pos (γ * (Hs' - Hs))).le hp1 hp0 (by ring)
  simp only [smul_eq_mul] at hconc
  have hpow (t : ℝ) : (Real.exp (γ * t)) ^ α = Real.exp (r' * t) := by
    rw [← Real.exp_mul]
    congr 1
    dsimp only [α]
    have hg0 := hg.pos.ne'
    field_simp
  rw [hpow, hpow] at hconc
  exact hconc.trans ((Real.rpow_le_rpow
    (add_nonneg (mul_nonneg hp1 (Real.exp_pos _).le) (mul_nonneg hp0 (Real.exp_pos _).le))
    hbase hα0).trans_eq (hpow (Hc' - Hc)))

/-- Single-step exponential supporting inequality for the reflected choice `reflectedRoute`
and `swapRule`, including missing parents (`Evaluates`). -/
theorem reflectedRoute_exp_step_evaluates {b : Boundary} {r : Rule} (h : b.PC r)
    {γ r' u Hw Hs : ℝ} (hg : Rate b r γ) (hr' : r' ∈ Ioc 0 γ) (hu : GoodMark b r u)
    (hv : Hs - Hw ∈ (swapBoundary b).I) {X' Y' Z' : ℝ} (hX' : 0 ≤ X') (hY' : 0 ≤ Y')
    (heval : Evaluates (swapBoundary b) (swapRule r) γ u X' Y' Z') :
    let p := (reflectedRoute b r h (u, Hs - Hw)).val
    let Hc := Hw + (swapRule r).θ u (Hs - Hw)
    (1 - p) * (X' / Real.exp (γ * Hw)) ^ (r' / γ) +
      p * (Y' / Real.exp (γ * Hs)) ^ (r' / γ) ≤
      (Z' / Real.exp (γ * Hc)) ^ (r' / γ) := by
  intro p Hc
  have hv' : Hw - Hs ∈ b.I := by
    have : -(Hs - Hw) ∈ b.I := by rwa [swapBoundary_I, Set.mem_neg] at hv
    simpa [neg_sub] using this
  have hHc : Hc = Hs + r.θ u (Hw - Hs) := by
    dsimp only [Hc, swapRule]; rw [neg_sub]; ring
  have h1p : 1 - p = (route b r h (u, Hw - Hs)).val := by
    dsimp only [p, reflectedRoute]; rw [neg_sub]; ring
  have hp : p = 1 - (route b r h (u, Hw - Hs)).val := by
    dsimp only [p, reflectedRoute]; rw [neg_sub]
  have heval_orig : Evaluates b r γ u Y' X' Z' := by
    have hminor_swap : ∀ c d, Minor b r γ u c d ↔ Minor (swapBoundary b) (swapRule r) γ u d c := by
      intro c d
      constructor <;> intro hm
      · refine ⟨hm.south, hm.west, hm.right, hm.left, fun w hw => ?_⟩
        rw [swapBoundary_I, Set.mem_neg] at hw
        have hb := hm.bulk (-w) hw
        have hmul := mul_le_mul_of_nonneg_right hb (Real.exp_pos (γ * w)).le
        have e1 : d * Real.exp (γ * -w) * Real.exp (γ * w) = d := by
          rw [mul_assoc, ← Real.exp_add, mul_neg, neg_add_cancel, Real.exp_zero, mul_one]
        have e2 : Real.exp (γ * r.θ u (-w)) * Real.exp (γ * w) =
            Real.exp (γ * (swapRule r).θ u w) := by
          rw [← Real.exp_add]; dsimp only [swapRule]; congr 1; ring
        rw [add_mul, e1, e2] at hmul
        linarith
      · refine ⟨hm.south, hm.west, hm.right, hm.left, fun v hv0 => ?_⟩
        have hv0' : -v ∈ (swapBoundary b).I := by rw [swapBoundary_I, Set.mem_neg, neg_neg]; exact hv0
        have hb := hm.bulk (-v) hv0'
        have hmul := mul_le_mul_of_nonneg_right hb (Real.exp_pos (γ * v)).le
        have e1 : c * Real.exp (γ * -v) * Real.exp (γ * v) = c := by
          rw [mul_assoc, ← Real.exp_add, mul_neg, neg_add_cancel, Real.exp_zero, mul_one]
        have e2 : Real.exp (γ * (swapRule r).θ u (-v)) * Real.exp (γ * v) =
            Real.exp (γ * r.θ u v) := by
          rw [← Real.exp_add]; dsimp only [swapRule]; rw [neg_neg]; congr 1; ring
        rw [add_mul, e1, e2] at hmul
        linarith
    constructor
    · intro c d hm
      have := heval.1 d c ((hminor_swap c d).mp hm)
      linarith
    · obtain ⟨d, c, hm, heq⟩ := heval.2
      exact ⟨c, d, (hminor_swap c d).mpr hm, by linarith⟩
  have hres := route_exp_step_evaluates h hg hr' hu hv' hY' hX' heval_orig
  rw [hHc, h1p, hp]
  linarith

/-- Finite-height exponential supporting inequality for the reflected choice `reflectedRoute`
and `swapRule`, for all `0 < r' ≤ γ`. -/
theorem reflectedRoute_exp_step_finite {b : Boundary} {r : Rule} (h : b.PC r)
    {γ r' u Hw Hs Hw' Hs' : ℝ} (hg : Rate b r γ) (hr' : r' ∈ Ioc 0 γ) (hu : u ∈ Ioo (0 : ℝ) 1)
    (hv : Hs - Hw ∈ (swapBoundary b).I) (hw : Hs' - Hw' ∈ (swapBoundary b).I) :
    let p := (reflectedRoute b r h (u, Hs - Hw)).val
    let Hc := Hw + (swapRule r).θ u (Hs - Hw)
    let Hc' := Hw' + (swapRule r).θ u (Hs' - Hw')
    (1 - p) * Real.exp (r' * (Hw' - Hw)) + p * Real.exp (r' * (Hs' - Hs)) ≤
      Real.exp (r' * (Hc' - Hc)) := by
  intro p Hc Hc'
  have hv' : Hw - Hs ∈ b.I := by
    have : -(Hs - Hw) ∈ b.I := by rwa [swapBoundary_I, Set.mem_neg] at hv
    simpa [neg_sub] using this
  have hw' : Hw' - Hs' ∈ b.I := by
    have : -(Hs' - Hw') ∈ b.I := by rwa [swapBoundary_I, Set.mem_neg] at hw
    simpa [neg_sub] using this
  have hHc : Hc = Hs + r.θ u (Hw - Hs) := by dsimp only [Hc, swapRule]; rw [neg_sub]; ring
  have hHc' : Hc' = Hs' + r.θ u (Hw' - Hs') := by dsimp only [Hc', swapRule]; rw [neg_sub]; ring
  have h1p : 1 - p = (route b r h (u, Hw - Hs)).val := by
    dsimp only [p, reflectedRoute]; rw [neg_sub]; ring
  have hp : p = 1 - (route b r h (u, Hw - Hs)).val := by
    dsimp only [p, reflectedRoute]; rw [neg_sub]
  have hres := route_exp_step_finite h hg hr' hu hv' hw'
  rw [hHc, hHc', h1p, hp]
  linarith

/-! ## Section 3: Quadrant backward paths, Markov kernel, reflection, and layer stopping -/

/-- `q i j` is the south-step probability at interior vertex `(i + 1, j + 1)`. -/
abbrev TransitionField := ℕ → ℕ → I

/-- Coordinate-reflected transition field: south probability becomes `1 - q i j` at `(j, i)`. -/
def TransitionField.reflect (q : TransitionField) : TransitionField :=
  fun j i => ⟨1 - (q i j).val, sub_nonneg.mpr (q i j).property.2, by linarith [(q i j).property.1]⟩

/-- Up-right lattice paths from `(0, 0)` to `(m, n)`, traversed backwards from `(m, n)`. -/
inductive UpRightPath : ℕ → ℕ → Type where
  | origin : UpRightPath 0 0
  | east {m n} : UpRightPath m n → UpRightPath (m + 1) n
  | north {m n} : UpRightPath m n → UpRightPath m (n + 1)

namespace UpRightPath

def bottom : (m : ℕ) → UpRightPath m 0
  | 0 => .origin
  | m + 1 => (bottom m).east

def left : (n : ℕ) → UpRightPath 0 n
  | 0 => .origin
  | n + 1 => (left n).north

instance (m : ℕ) : Unique (UpRightPath m 0) where
  default := bottom m
  uniq p := by
    induction m with
    | zero => cases p; rfl
    | succ m ih => cases p with | east p => exact congrArg east (ih p)

instance (n : ℕ) : Unique (UpRightPath 0 n) where
  default := left n
  uniq p := by
    induction n with
    | zero => cases p; rfl
    | succ n ih => cases p with | north p => exact congrArg north (ih p)

def lastStepEquiv (m n : ℕ) :
    UpRightPath m (n + 1) ⊕ UpRightPath (m + 1) n ≃ UpRightPath (m + 1) (n + 1) where
  toFun := Sum.elim east north
  invFun | .east π => .inl π | .north π => .inr π
  left_inv p := by cases p <;> rfl
  right_inv p := by cases p <;> rfl

instance instFinite : (m n : ℕ) → Finite (UpRightPath m n)
  | 0, _ => inferInstance
  | _ + 1, 0 => inferInstance
  | m + 1, n + 1 => by
    let := instFinite m (n + 1)
    let := instFinite (m + 1) n
    exact Finite.of_equiv _ (lastStepEquiv m n)
termination_by m n => m + n

noncomputable instance (m n : ℕ) : Fintype (UpRightPath m n) := Fintype.ofFinite _
instance (m n : ℕ) : MeasurableSpace (UpRightPath m n) := ⊤
instance (m n : ℕ) : DiscreteMeasurableSpace (UpRightPath m n) := ⟨fun _ => trivial⟩

/-- Reflect a path across the diagonal, swapping east and north steps. -/
def reflect : {m n : ℕ} → UpRightPath m n → UpRightPath n m
  | _, _, .origin => .origin
  | _, _, .east π => π.reflect.north
  | _, _, .north π => π.reflect.east

@[simp] theorem reflect_reflect : {m n : ℕ} → (π : UpRightPath m n) → π.reflect.reflect = π
  | _, _, .origin => rfl
  | _, _, .east π => congrArg east (reflect_reflect π)
  | _, _, .north π => congrArg north (reflect_reflect π)

def reflectEquiv (m n : ℕ) : UpRightPath m n ≃ UpRightPath n m where
  toFun := reflect
  invFun := reflect
  left_inv := reflect_reflect
  right_inv := reflect_reflect

def edgeWeights (q : TransitionField) : {m n : ℕ} → UpRightPath m n → List ℝ
  | _, _, .origin => []
  | _, _, @east _ 0 π => 1 :: edgeWeights q π
  | _, _, @east i (j + 1) π => (1 - (q i j).val) :: edgeWeights q π
  | _, _, @north 0 _ π => 1 :: edgeWeights q π
  | _, _, @north (i + 1) j π => (q i j).val :: edgeWeights q π

def weight (q : TransitionField) {m n : ℕ} (π : UpRightPath m n) : ℝ :=
  (π.edgeWeights q).prod

theorem weight_nonneg (q : TransitionField) {m n : ℕ} (π : UpRightPath m n) :
    0 ≤ π.weight q := by
  induction π with
  | origin => simp [weight, edgeWeights]
  | @east m n π ih =>
    cases n with
    | zero => simpa [weight, edgeWeights] using ih
    | succ j => exact mul_nonneg (sub_nonneg.mpr (q m j).property.2) ih
  | @north m n π ih =>
    cases m with
    | zero => simpa [weight, edgeWeights] using ih
    | succ i => exact mul_nonneg (q i n).property.1 ih

@[simp] theorem weight_bottom (q : TransitionField) (m : ℕ) : (bottom m).weight q = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => simpa [bottom, weight, edgeWeights] using ih

@[simp] theorem weight_left (q : TransitionField) (n : ℕ) : (left n).weight q = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [left, weight, edgeWeights] using ih

theorem weight_reflect (q : TransitionField) {m n : ℕ} (π : UpRightPath m n) :
    π.reflect.weight q.reflect = π.weight q := by
  induction π with
  | origin => rfl
  | @east m n π ih =>
    cases n with
    | zero => simpa [reflect, weight, edgeWeights] using ih
    | succ j =>
      simp only [reflect, weight, edgeWeights, List.prod_cons, TransitionField.reflect]
      exact congrArg ((1 - (q m j).val) * ·) ih
  | @north m n π ih =>
    cases m with
    | zero => simpa [reflect, weight, edgeWeights] using ih
    | succ i =>
      simp only [reflect, weight, edgeWeights, List.prod_cons, TransitionField.reflect]
      rw [show 1 - (1 - (q i n).val) = (q i n).val by ring]
      exact congrArg ((q i n).val * ·) ih

theorem measurable_weight {m n : ℕ} (π : UpRightPath m n) :
    Measurable (fun q : TransitionField => π.weight q) := by
  induction π with
  | origin => exact measurable_const
  | @east m n π ih =>
    cases n with
    | zero => simpa [weight, edgeWeights] using ih
    | succ j =>
      have hq : Measurable (fun q : TransitionField => (q m j).val) :=
        measurable_subtype_coe.comp ((measurable_pi_apply j).comp (measurable_pi_apply m))
      simp only [weight, edgeWeights, List.prod_cons]
      exact (measurable_const.sub hq).mul ih
  | @north m n π ih =>
    cases m with
    | zero => simpa [weight, edgeWeights] using ih
    | succ i =>
      have hq : Measurable (fun q : TransitionField => (q i n).val) :=
        measurable_subtype_coe.comp ((measurable_pi_apply n).comp (measurable_pi_apply i))
      simp only [weight, edgeWeights, List.prod_cons]
      exact hq.mul ih

private theorem sum_lastStep {m n : ℕ} (f : UpRightPath (m + 1) (n + 1) → ℝ) :
    ∑ π, f π = (∑ π : UpRightPath m (n + 1), f π.east) +
      (∑ π : UpRightPath (m + 1) n, f π.north) := by
  rw [← (lastStepEquiv m n).sum_comp f, Fintype.sum_sum_type]
  rfl

theorem sum_weight (q : TransitionField) (m n : ℕ) :
    ∑ π : UpRightPath m n, π.weight q = 1 := by
  induction m generalizing n with
  | zero => rw [Fintype.sum_unique, Subsingleton.elim default (left n), weight_left]
  | succ m west =>
    induction n with
    | zero => rw [Fintype.sum_unique, Subsingleton.elim default (bottom (m + 1)), weight_bottom]
    | succ n south =>
      rw [sum_lastStep]
      change (∑ π : UpRightPath m (n + 1), (1 - (q m n).val) * π.weight q) +
        (∑ π : UpRightPath (m + 1) n, (q m n).val * π.weight q) = 1
      rw [← Finset.mul_sum, ← Finset.mul_sum, west, south]
      ring

/-- First axis site reached backwards (`(τ_X, τ_Y)`), including already stopped axis starts. -/
def exit : {m n : ℕ} → UpRightPath m n → ℕ × ℕ
  | _, _, .origin => (0, 0)
  | _, _, @east i 0 _ => (i + 1, 0)
  | _, _, @east _ (_ + 1) π => π.exit
  | _, _, @north 0 j _ => (0, j + 1)
  | _, _, @north (_ + 1) _ π => π.exit

@[simp] theorem exit_bottom (m : ℕ) : (bottom m).exit = (m, 0) := by cases m <;> rfl
@[simp] theorem exit_left (n : ℕ) : (left n).exit = (0, n) := by cases n <;> rfl

theorem exit_on_axes {m n : ℕ} (π : UpRightPath m n) :
    (π.exit.1 ≤ m ∧ π.exit.2 = 0) ∨ (π.exit.1 = 0 ∧ π.exit.2 ≤ n) := by
  induction π with
  | origin => exact Or.inl ⟨le_rfl, rfl⟩
  | @east i j π ih => cases j <;> simp_all [exit]; omega
  | @north i j π ih => cases i <;> simp_all [exit]; omega

theorem exit_reflect {m n : ℕ} (π : UpRightPath m n) :
    π.reflect.exit = π.exit.swap := by
  induction π with
  | origin => rfl
  | @east i j π ih => cases j <;> simp [reflect, exit, ih]
  | @north i j π ih => cases i <;> simp [reflect, exit, ih]

/-- First site reached backwards upon hitting either an axis or layer `≤ k`, including already
stopped starts (`m = 0 ∨ n = 0 ∨ m + n ≤ k`). -/
def stopAtLayer (k : ℕ) : {m n : ℕ} → UpRightPath m n → ℕ × ℕ
  | _, _, .origin => (0, 0)
  | _, _, @east i 0 _ => (i + 1, 0)
  | _, _, @north 0 j _ => (0, j + 1)
  | _, _, @east i (j + 1) π =>
      if i + 1 + (j + 1) ≤ k then (i + 1, j + 1) else π.stopAtLayer k
  | _, _, @north (i + 1) j π =>
      if i + 1 + (j + 1) ≤ k then (i + 1, j + 1) else π.stopAtLayer k

@[simp] theorem stopAtLayer_bottom (k m : ℕ) : (bottom m).stopAtLayer k = (m, 0) := by
  cases m <;> rfl

@[simp] theorem stopAtLayer_left (k n : ℕ) : (left n).stopAtLayer k = (0, n) := by
  cases n <;> rfl

theorem stopAtLayer_zero {m n : ℕ} (π : UpRightPath m n) :
    π.stopAtLayer 0 = π.exit := by
  induction π with
  | origin => rfl
  | @east i j π ih => cases j <;> simp [stopAtLayer, exit, ih]
  | @north i j π ih => cases i <;> simp [stopAtLayer, exit, ih]

theorem stopAtLayer_of_le {m n k : ℕ} (h : m + n ≤ k) (π : UpRightPath m n) :
    π.stopAtLayer k = (m, n) := by
  cases π with
  | origin => rfl
  | @east i n π => cases n <;> simp [stopAtLayer, h]
  | @north m j π => cases m <;> simp [stopAtLayer, h]

theorem stopAtLayer_reflect (k : ℕ) {m n : ℕ} (π : UpRightPath m n) :
    π.reflect.stopAtLayer k = (π.stopAtLayer k).swap := by
  induction π with
  | origin => rfl
  | @east i j π ih =>
    cases j with
    | zero => simp [reflect, stopAtLayer]
    | succ j =>
      simp only [reflect, stopAtLayer, show j + 1 + (i + 1) = i + 1 + (j + 1) by omega]
      split_ifs <;> simp [ih]
  | @north i j π ih =>
    cases i with
    | zero => simp [reflect, stopAtLayer]
    | succ i =>
      simp only [reflect, stopAtLayer, show j + 1 + (i + 1) = i + 1 + (j + 1) by omega]
      split_ifs <;> simp [ih]

theorem stopAtLayer_bounds (k : ℕ) {m n : ℕ} (π : UpRightPath m n) :
    (π.stopAtLayer k).1 ≤ m ∧ (π.stopAtLayer k).2 ≤ n := by
  induction π with
  | origin => exact ⟨le_rfl, le_rfl⟩
  | @east i j π ih =>
    cases j with
    | zero => exact ⟨le_rfl, le_rfl⟩
    | succ j =>
      simp only [stopAtLayer]
      split_ifs
      · exact ⟨le_rfl, le_rfl⟩
      · exact ⟨by omega, ih.2⟩
  | @north i j π ih =>
    cases i with
    | zero => exact ⟨le_rfl, le_rfl⟩
    | succ i =>
      simp only [stopAtLayer]
      split_ifs
      · exact ⟨le_rfl, le_rfl⟩
      · exact ⟨ih.1, by omega⟩

/-- The stopped site `π.stopAtLayer k` lies on an axis, on layer `k`, or at the already-stopped
starting site `(m, n)` with `m + n ≤ k`. -/
theorem stopAtLayer_spec (k : ℕ) {m n : ℕ} (π : UpRightPath m n) :
    (π.stopAtLayer k).1 = 0 ∨ (π.stopAtLayer k).2 = 0 ∨
      (π.stopAtLayer k).1 + (π.stopAtLayer k).2 = k ∨
      (π.stopAtLayer k = (m, n) ∧ m + n ≤ k) := by
  induction π with
  | origin => exact Or.inl rfl
  | @east i j π ih =>
    cases j with
    | zero => exact Or.inr (Or.inl rfl)
    | succ j =>
      simp only [stopAtLayer]
      split_ifs with hk
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, hk⟩))
      · rcases ih with h | h | h | ⟨heq, hle⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inl (by rw [heq]; dsimp; omega)))
  | @north i j π ih =>
    cases i with
    | zero => exact Or.inl rfl
    | succ i =>
      simp only [stopAtLayer]
      split_ifs with hk
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, hk⟩))
      · rcases ih with h | h | h | ⟨heq, hle⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inl (by rw [heq]; dsimp; omega)))

end UpRightPath

/-- Quenched PMF on finite backward quadrant paths from `(m, n)`. -/
def quenchedPathPMF (q : TransitionField) (m n : ℕ) : PMF (UpRightPath m n) :=
  PMF.ofFintype (fun π => ENNReal.ofReal (π.weight q)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => UpRightPath.weight_nonneg ..),
      UpRightPath.sum_weight, ENNReal.ofReal_one])

/-- Quenched probability measure on finite backward quadrant paths from `(m, n)`. -/
def quenchedPathMeasure (q : TransitionField) (m n : ℕ) : Measure (UpRightPath m n) :=
  (quenchedPathPMF q m n).toMeasure

instance (q : TransitionField) (m n : ℕ) : IsProbabilityMeasure (quenchedPathMeasure q m n) :=
  inferInstanceAs (IsProbabilityMeasure (quenchedPathPMF q m n).toMeasure)

theorem quenchedPathMeasure_singleton (q : TransitionField) {m n : ℕ} (π : UpRightPath m n) :
    quenchedPathMeasure q m n {π} = ENNReal.ofReal (π.weight q) :=
  (quenchedPathPMF q m n).toMeasure_apply_singleton π (measurableSet_singleton _)

theorem quenchedPathMeasure_apply (q : TransitionField) {m n : ℕ} (s : Set (UpRightPath m n)) :
    quenchedPathMeasure q m n s = ∑' π, s.indicator (fun π => ENNReal.ofReal (π.weight q)) π := by
  rw [quenchedPathMeasure, PMF.toMeasure_apply_eq_tsum]
  rfl

theorem integral_quenchedPathMeasure (q : TransitionField) {m n : ℕ} (F : UpRightPath m n → ℝ) :
    (∫ π, F π ∂quenchedPathMeasure q m n) = ∑ π, π.weight q * F π := by
  rw [quenchedPathMeasure, PMF.integral_eq_sum]
  simp [quenchedPathPMF, ENNReal.toReal_ofReal (UpRightPath.weight_nonneg ..)]

theorem integral_quenchedPathMeasure_succ (q : TransitionField) (i j : ℕ)
    (F : UpRightPath (i + 1) (j + 1) → ℝ) :
    (∫ π, F π ∂quenchedPathMeasure q (i + 1) (j + 1)) =
      (1 - (q i j).val) * (∫ π, F π.east ∂quenchedPathMeasure q i (j + 1)) +
      (q i j).val * ∫ π, F π.north ∂quenchedPathMeasure q (i + 1) j := by
  simp only [integral_quenchedPathMeasure]
  rw [UpRightPath.sum_lastStep]
  simp only [UpRightPath.weight, UpRightPath.edgeWeights, List.prod_cons, mul_assoc, Finset.mul_sum]

/-- Measurability of the quadrant path law as a Markov kernel from `TransitionField`. -/
def pathKernel (m n : ℕ) : ProbabilityTheory.Kernel TransitionField (UpRightPath m n) where
  toFun q := quenchedPathMeasure q m n
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s _
    have hsum : (fun q => quenchedPathMeasure q m n s) =
        fun q => ∑ π : UpRightPath m n, s.indicator (fun π => ENNReal.ofReal (π.weight q)) π := by
      funext q
      rw [quenchedPathMeasure_apply, tsum_fintype]
    rw [hsum]
    refine Finset.measurable_sum Finset.univ fun π _ => ?_
    by_cases hπ : π ∈ s
    · simpa [Set.indicator_of_mem hπ] using (UpRightPath.measurable_weight π).ennreal_ofReal
    · simp [Set.indicator_of_notMem hπ]

instance (m n : ℕ) : IsMarkovKernel (pathKernel m n) :=
  ⟨fun q => inferInstanceAs (IsProbabilityMeasure (quenchedPathMeasure q m n))⟩

@[simp] theorem pathKernel_apply (m n : ℕ) (q : TransitionField) :
    pathKernel m n q = quenchedPathMeasure q m n := rfl

/-- Reflecting a path transforms `quenchedPathMeasure q m n` exactly to `quenchedPathMeasure q.reflect n m`. -/
theorem map_reflect_quenchedPathMeasure (q : TransitionField) (m n : ℕ) :
    (quenchedPathMeasure q m n).map UpRightPath.reflect = quenchedPathMeasure q.reflect n m := by
  refine Measure.ext_of_singleton fun π => ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
    quenchedPathMeasure_singleton]
  have hpre : (UpRightPath.reflect (m := m) (n := n)) ⁻¹' {π} = {π.reflect} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h => h ▸ p.reflect_reflect.symm, fun h => h ▸ π.reflect_reflect⟩
  rw [hpre, quenchedPathMeasure_singleton, ← UpRightPath.weight_reflect q π.reflect,
    UpRightPath.reflect_reflect]

/-- Iterated super-inequality for stopping at an axis or an intermediate layer `k`, including
already stopped starts (`m = 0 ∨ n = 0 ∨ m + n ≤ k`). -/
theorem stopPayoff_le_of_super (q : TransitionField) (g : ℕ → ℕ → ℝ) (k M N : ℕ)
    (hstep : ∀ i < M, ∀ j < N, k < i + 1 + (j + 1) →
      (1 - (q i j).val) * g i (j + 1) + (q i j).val * g (i + 1) j ≤ g (i + 1) (j + 1)) :
    ∀ m ≤ M, ∀ n ≤ N,
      (∫ π, g (π.stopAtLayer k).1 (π.stopAtLayer k).2 ∂quenchedPathMeasure q m n) ≤ g m n := by
  intro m hm
  induction m with
  | zero =>
    intro n _
    rw [integral_quenchedPathMeasure, Fintype.sum_unique,
      Subsingleton.elim default (UpRightPath.left n)]
    simp
  | succ m west =>
    intro n hn
    induction n with
    | zero =>
      rw [integral_quenchedPathMeasure, Fintype.sum_unique,
        Subsingleton.elim default (UpRightPath.bottom (m + 1))]
      simp
    | succ n south =>
      by_cases hk : m + 1 + (n + 1) ≤ k
      · have hconst : ∀ π : UpRightPath (m + 1) (n + 1),
            g (π.stopAtLayer k).1 (π.stopAtLayer k).2 = g (m + 1) (n + 1) := fun π => by
          rw [UpRightPath.stopAtLayer_of_le hk]
        simp_rw [hconst]
        rw [integral_const, probReal_univ, one_smul]
      · have hgt : k < m + 1 + (n + 1) := lt_of_not_ge hk
        rw [integral_quenchedPathMeasure_succ]
        have heast (π : UpRightPath m (n + 1)) :
            π.east.stopAtLayer k = π.stopAtLayer k := by
          simp [UpRightPath.stopAtLayer, hk]
        have hnorth (π : UpRightPath (m + 1) n) :
            π.north.stopAtLayer k = π.stopAtLayer k := by
          simp [UpRightPath.stopAtLayer, hk]
        simp_rw [heast, hnorth]
        exact (add_le_add
          (mul_le_mul_of_nonneg_left (west (Nat.le_of_succ_le hm) _ hn)
            (sub_nonneg.mpr (q m n).property.2))
          (mul_le_mul_of_nonneg_left (south (Nat.le_of_succ_le hn))
            (q m n).property.1)).trans (hstep m hm n hn hgt)

/-- Transition field associated to any quadrant height array `H` and bulk uniforms `U`. -/
def quadrantTransition (b : Boundary) (r : Rule) (h : b.PC r)
    (H : ℕ → ℕ → ℝ) (U : ℕ → ℕ → ℝ) : TransitionField :=
  fun i j => route b r h (U i j, H (i + 1) j - H i (j + 1))

/-- Iterated ordinary supporting comparison for `D' = H' - H` on a quadrant, stopped at axes
or layer `k`. -/
theorem quadrant_diff_comparison {b : Boundary} {r : Rule} (h : b.PC r)
    {H H' U : ℕ → ℕ → ℝ} {k m n : ℕ}
    (hU : ∀ i < m, ∀ j < n, k < i + 1 + (j + 1) → U i j ∈ Ioo (0 : ℝ) 1)
    (hH : ∀ i < m, ∀ j < n, k < i + 1 + (j + 1) →
      H (i + 1) (j + 1) = H i (j + 1) + r.θ (U i j) (H (i + 1) j - H i (j + 1)))
    (hH' : ∀ i < m, ∀ j < n, k < i + 1 + (j + 1) →
      H' (i + 1) (j + 1) = H' i (j + 1) + r.θ (U i j) (H' (i + 1) j - H' i (j + 1)))
    (hv : ∀ i < m, ∀ j < n, k < i + 1 + (j + 1) → H (i + 1) j - H i (j + 1) ∈ b.I)
    (hw : ∀ i < m, ∀ j < n, k < i + 1 + (j + 1) → H' (i + 1) j - H' i (j + 1) ∈ b.I) :
    (∫ π, (H' (π.stopAtLayer k).1 (π.stopAtLayer k).2 -
        H (π.stopAtLayer k).1 (π.stopAtLayer k).2)
      ∂quenchedPathMeasure (quadrantTransition b r h H U) m n) ≤ H' m n - H m n := by
  refine stopPayoff_le_of_super (quadrantTransition b r h H U)
    (fun i j => H' i j - H i j) k m n ?_ m le_rfl n le_rfl
  intro i hi j hj hk
  have hs := route_supporting h (hU i hi j hj hk) (hv i hi j hj hk) (hw i hi j hj hk)
  rw [hH i hi j hj hk, hH' i hi j hj hk]
  dsimp only [quadrantTransition]
  linarith

/-- Iterated exponential supporting comparison on a quadrant for ALL `0 < r' ≤ γ`, with
nonnegative comparison weights `Z'` allowing zero (missing parents) — never subtracting two
infinite heights. -/
theorem quadrant_exp_comparison_evaluates {b : Boundary} {r : Rule} (h : b.PC r) {γ r' : ℝ}
    (hg : Rate b r γ) (hr' : r' ∈ Ioc 0 γ)
    {H U Z' : ℕ → ℕ → ℝ} {k m n : ℕ}
    (hU : ∀ i < m, ∀ j < n, k < i + 1 + (j + 1) → GoodMark b r (U i j))
    (hH : ∀ i < m, ∀ j < n, k < i + 1 + (j + 1) →
      H (i + 1) (j + 1) = H i (j + 1) + r.θ (U i j) (H (i + 1) j - H i (j + 1)))
    (hv : ∀ i < m, ∀ j < n, k < i + 1 + (j + 1) → H (i + 1) j - H i (j + 1) ∈ b.I)
    (hZ0 : ∀ i ≤ m, ∀ j ≤ n, 0 ≤ Z' i j)
    (hZ : ∀ i < m, ∀ j < n, k < i + 1 + (j + 1) →
      Evaluates b r γ (U i j) (Z' i (j + 1)) (Z' (i + 1) j) (Z' (i + 1) (j + 1))) :
    (∫ π, (Z' (π.stopAtLayer k).1 (π.stopAtLayer k).2 /
        Real.exp (γ * H (π.stopAtLayer k).1 (π.stopAtLayer k).2)) ^ (r' / γ)
      ∂quenchedPathMeasure (quadrantTransition b r h H U) m n) ≤
      (Z' m n / Real.exp (γ * H m n)) ^ (r' / γ) := by
  refine stopPayoff_le_of_super (quadrantTransition b r h H U)
    (fun i j => (Z' i j / Real.exp (γ * H i j)) ^ (r' / γ)) k m n ?_ m le_rfl n le_rfl
  intro i hi j hj hk
  have hs := route_exp_step_evaluates h hg hr' (hU i hi j hj hk) (hv i hi j hj hk)
    (hZ0 i (by omega) (j + 1) (by omega)) (hZ0 (i + 1) (by omega) j (by omega))
    (hZ i hi j hj hk)
  rw [hH i hi j hj hk]
  exact hs

/-- Iterated finite-height exponential supporting comparison on a quadrant for ALL `0 < r' ≤ γ`,
stopped at axes (`k = 0`) or intermediate layer `k`. -/
theorem quadrant_exp_comparison {b : Boundary} {r : Rule} (h : b.PC r) {γ r' : ℝ}
    (hg : Rate b r γ) (hr' : r' ∈ Ioc 0 γ)
    {H H' U : ℕ → ℕ → ℝ} {k m n : ℕ}
    (hU : ∀ i < m, ∀ j < n, k < i + 1 + (j + 1) → U i j ∈ Ioo (0 : ℝ) 1)
    (hH : ∀ i < m, ∀ j < n, k < i + 1 + (j + 1) →
      H (i + 1) (j + 1) = H i (j + 1) + r.θ (U i j) (H (i + 1) j - H i (j + 1)))
    (hH' : ∀ i < m, ∀ j < n, k < i + 1 + (j + 1) →
      H' (i + 1) (j + 1) = H' i (j + 1) + r.θ (U i j) (H' (i + 1) j - H' i (j + 1)))
    (hv : ∀ i < m, ∀ j < n, k < i + 1 + (j + 1) → H (i + 1) j - H i (j + 1) ∈ b.I)
    (hw : ∀ i < m, ∀ j < n, k < i + 1 + (j + 1) → H' (i + 1) j - H' i (j + 1) ∈ b.I) :
    (∫ π, Real.exp (r' * (H' (π.stopAtLayer k).1 (π.stopAtLayer k).2 -
        H (π.stopAtLayer k).1 (π.stopAtLayer k).2))
      ∂quenchedPathMeasure (quadrantTransition b r h H U) m n) ≤
      Real.exp (r' * (H' m n - H m n)) := by
  refine stopPayoff_le_of_super (quadrantTransition b r h H U)
    (fun i j => Real.exp (r' * (H' i j - H i j))) k m n ?_ m le_rfl n le_rfl
  intro i hi j hj hk
  have hs := route_exp_step_finite h hg hr' (hU i hi j hj hk)
    (hv i hi j hj hk) (hw i hi j hj hk)
  rw [hH i hi j hj hk, hH' i hi j hj hk]
  exact hs

/-- Horizontal-exit exponential comparison for `LAT-03`: if `H ≤ H'` on the positive bottom axis,
then `Q_H(τ_X ≥ 1) ≤ exp(r' (H'(m, n) - H(m, n)))` for every `0 < r' ≤ γ`. -/
theorem quadrant_exp_exit_horizontal {b : Boundary} {r : Rule} (h : b.PC r) {γ r' : ℝ}
    (hg : Rate b r γ) (hr' : r' ∈ Ioc 0 γ)
    {H H' U : ℕ → ℕ → ℝ} {m n : ℕ}
    (hU : ∀ i < m, ∀ j < n, U i j ∈ Ioo (0 : ℝ) 1)
    (hH : ∀ i < m, ∀ j < n,
      H (i + 1) (j + 1) = H i (j + 1) + r.θ (U i j) (H (i + 1) j - H i (j + 1)))
    (hH' : ∀ i < m, ∀ j < n,
      H' (i + 1) (j + 1) = H' i (j + 1) + r.θ (U i j) (H' (i + 1) j - H' i (j + 1)))
    (hv : ∀ i < m, ∀ j < n, H (i + 1) j - H i (j + 1) ∈ b.I)
    (hw : ∀ i < m, ∀ j < n, H' (i + 1) j - H' i (j + 1) ∈ b.I)
    (hb : ∀ i, 1 ≤ i → i ≤ m → H i 0 ≤ H' i 0) :
    (quenchedPathMeasure (quadrantTransition b r h H U) m n).real {π | 1 ≤ π.exit.1} ≤
      Real.exp (r' * (H' m n - H m n)) := by
  have hexp := quadrant_exp_comparison h hg hr' (k := 0)
    (fun i hi j hj _ => hU i hi j hj) (fun i hi j hj _ => hH i hi j hj)
    (fun i hi j hj _ => hH' i hi j hj) (fun i hi j hj _ => hv i hi j hj)
    (fun i hi j hj _ => hw i hi j hj)
  simp_rw [UpRightPath.stopAtLayer_zero] at hexp
  have hind : (quenchedPathMeasure (quadrantTransition b r h H U) m n).real {π | 1 ≤ π.exit.1} =
      ∫ π, ({π' : UpRightPath m n | 1 ≤ π'.exit.1}).indicator (1 : UpRightPath m n → ℝ) π
        ∂quenchedPathMeasure (quadrantTransition b r h H U) m n :=
    (integral_indicator_one MeasurableSet.of_discrete).symm
  rw [hind]
  refine (integral_mono .of_finite .of_finite fun π => ?_).trans hexp
  by_cases hπ : 1 ≤ π.exit.1
  · rw [Set.indicator_of_mem hπ, Pi.one_apply]
    rcases π.exit_on_axes with ⟨hle, h0⟩ | ⟨h0, _⟩
    · rw [h0]
      exact Real.one_le_exp (mul_nonneg hr'.1.le (sub_nonneg.mpr (hb π.exit.1 hπ hle)))
    · omega
  · rw [Set.indicator_of_notMem hπ]
    exact (Real.exp_pos _).le

/-- Vertical-exit exponential comparison: if `H ≤ H'` on the positive left axis, then
`Q_H(τ_Y ≥ 1) ≤ exp(r' (H'(m, n) - H(m, n)))` for every `0 < r' ≤ γ`. -/
theorem quadrant_exp_exit_vertical {b : Boundary} {r : Rule} (h : b.PC r) {γ r' : ℝ}
    (hg : Rate b r γ) (hr' : r' ∈ Ioc 0 γ)
    {H H' U : ℕ → ℕ → ℝ} {m n : ℕ}
    (hU : ∀ i < m, ∀ j < n, U i j ∈ Ioo (0 : ℝ) 1)
    (hH : ∀ i < m, ∀ j < n,
      H (i + 1) (j + 1) = H i (j + 1) + r.θ (U i j) (H (i + 1) j - H i (j + 1)))
    (hH' : ∀ i < m, ∀ j < n,
      H' (i + 1) (j + 1) = H' i (j + 1) + r.θ (U i j) (H' (i + 1) j - H' i (j + 1)))
    (hv : ∀ i < m, ∀ j < n, H (i + 1) j - H i (j + 1) ∈ b.I)
    (hw : ∀ i < m, ∀ j < n, H' (i + 1) j - H' i (j + 1) ∈ b.I)
    (hl : ∀ j, 1 ≤ j → j ≤ n → H 0 j ≤ H' 0 j) :
    (quenchedPathMeasure (quadrantTransition b r h H U) m n).real {π | 1 ≤ π.exit.2} ≤
      Real.exp (r' * (H' m n - H m n)) := by
  have hexp := quadrant_exp_comparison h hg hr' (k := 0)
    (fun i hi j hj _ => hU i hi j hj) (fun i hi j hj _ => hH i hi j hj)
    (fun i hi j hj _ => hH' i hi j hj) (fun i hi j hj _ => hv i hi j hj)
    (fun i hi j hj _ => hw i hi j hj)
  simp_rw [UpRightPath.stopAtLayer_zero] at hexp
  have hind : (quenchedPathMeasure (quadrantTransition b r h H U) m n).real {π | 1 ≤ π.exit.2} =
      ∫ π, ({π' : UpRightPath m n | 1 ≤ π'.exit.2}).indicator (1 : UpRightPath m n → ℝ) π
        ∂quenchedPathMeasure (quadrantTransition b r h H U) m n :=
    (integral_indicator_one MeasurableSet.of_discrete).symm
  rw [hind]
  refine (integral_mono .of_finite .of_finite fun π => ?_).trans hexp
  by_cases hπ : 1 ≤ π.exit.2
  · rw [Set.indicator_of_mem hπ, Pi.one_apply]
    rcases π.exit_on_axes with ⟨_, h0⟩ | ⟨h0, hle⟩
    · omega
    · rw [h0]
      exact Real.one_le_exp (mul_nonneg hr'.1.le (sub_nonneg.mpr (hl π.exit.2 hπ hle)))
  · rw [Set.indicator_of_notMem hπ]
    exact (Real.exp_pos _).le

/-- Transition field of `IN01.fieldAt r ω` on the rectangle `m × n`. -/
def inputTransition (b : Boundary) (r : Rule) (h : b.PC r) {m n : ℕ}
    (ω : IN01.Input m n) : TransitionField :=
  quadrantTransition b r h (IN01.fieldAt r ω)
    (fun i j => if hij : i < m ∧ j < n then ω.2.2 (⟨i, hij.1⟩, ⟨j, hij.2⟩) else 0)

theorem measurable_inputTransition (b : Boundary) (r : Rule) (h : b.PC r) (m n : ℕ) :
    Measurable (inputTransition b r h (m := m) (n := n)) := by
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
  unfold inputTransition quadrantTransition
  refine (measurable_route h).comp (Measurable.prodMk ?_
    ((IN01.fieldAt_meas r (i + 1) j).sub (IN01.fieldAt_meas r i (j + 1))))
  by_cases hij : i < m ∧ j < n
  · simp only [dite_eq_left hij]
    exact (measurable_pi_apply ((⟨i, hij.1⟩ : Fin m), (⟨j, hij.2⟩ : Fin n))).comp
      measurable_snd.snd
  · simp only [dite_eq_right hij]
    exact measurable_const

/-- Measurable Markov kernel assigning the backward supporting path law to an `IN01.Input m n`. -/
def inputPathKernel (b : Boundary) (r : Rule) (h : b.PC r) (m n : ℕ) :
    ProbabilityTheory.Kernel (IN01.Input m n) (UpRightPath m n) :=
  (pathKernel m n).comap (inputTransition b r h) (measurable_inputTransition b r h m n)

instance (b : Boundary) (r : Rule) (h : b.PC r) (m n : ℕ) :
    IsMarkovKernel (inputPathKernel b r h m n) := by
  unfold inputPathKernel
  infer_instance

@[simp] theorem inputPathKernel_apply (b : Boundary) (r : Rule) (h : b.PC r) (m n : ℕ)
    (ω : IN01.Input m n) :
    inputPathKernel b r h m n ω = quenchedPathMeasure (inputTransition b r h ω) m n := rfl

/-- Coordinate swap on `IN01.Input m n`, exchanging horizontal and vertical axes and transposing
bulk uniforms. -/
def swapInput {m n : ℕ} (ω : IN01.Input m n) : IN01.Input n m :=
  (ω.2.1, ω.1, fun p => ω.2.2 (p.2, p.1))

theorem fieldAt_swapInput (r : Rule) {m n : ℕ} (ω : IN01.Input m n) {i j : ℕ}
    (hi : i ≤ m) (hj : j ≤ n) :
    IN01.fieldAt (swapRule r) (swapInput ω) j i = IN01.fieldAt r ω i j := by
  have hs : IN01.Solves (swapRule r) (swapInput ω) (fun a c => IN01.fieldAt r ω c a) := by
    have h0 := IN01.solves_fieldAt r ω
    refine ⟨h0.apex, fun j' => h0.left j', fun i' => h0.bottom i', fun j' i' => ?_⟩
    have hc := h0.cell i' j'
    dsimp only [swapRule, swapInput]
    rw [neg_sub]
    linarith
  exact (IN01.solves_fieldAt (swapRule r) (swapInput ω)).unique hs hj hi

/-- Transition field of `swapInput ω` using the reflected choice `reflectedRoute`. -/
def inputTransitionReflected (b : Boundary) (r : Rule) (h : b.PC r) {m n : ℕ}
    (ω : IN01.Input n m) : TransitionField :=
  fun j i => reflectedRoute b r h
    (if hij : j < n ∧ i < m then ω.2.2 (⟨j, hij.1⟩, ⟨i, hij.2⟩) else 0,
      IN01.fieldAt (swapRule r) ω (j + 1) i - IN01.fieldAt (swapRule r) ω j (i + 1))

theorem measurable_inputTransitionReflected (b : Boundary) (r : Rule) (h : b.PC r) (m n : ℕ) :
    Measurable (inputTransitionReflected b r h (m := m) (n := n)) := by
  refine measurable_pi_iff.mpr fun j => measurable_pi_iff.mpr fun i => ?_
  unfold inputTransitionReflected
  refine (measurable_reflectedRoute h).comp (Measurable.prodMk ?_
    ((IN01.fieldAt_meas (swapRule r) (j + 1) i).sub (IN01.fieldAt_meas (swapRule r) j (i + 1))))
  by_cases hij : j < n ∧ i < m
  · simp only [dite_eq_left hij]
    exact (measurable_pi_apply ((⟨j, hij.1⟩ : Fin n), (⟨i, hij.2⟩ : Fin m))).comp
      measurable_snd.snd
  · simp only [dite_eq_right hij]
    exact measurable_const

/-- Measurable Markov kernel for the coordinate-swapped backward path law driven by
`reflectedRoute`. -/
def inputPathKernelReflected (b : Boundary) (r : Rule) (h : b.PC r) (m n : ℕ) :
    ProbabilityTheory.Kernel (IN01.Input n m) (UpRightPath n m) :=
  (pathKernel n m).comap (inputTransitionReflected b r h)
    (measurable_inputTransitionReflected b r h m n)

instance (b : Boundary) (r : Rule) (h : b.PC r) (m n : ℕ) :
    IsMarkovKernel (inputPathKernelReflected b r h m n) := by
  unfold inputPathKernelReflected
  infer_instance

@[simp] theorem inputPathKernelReflected_apply (b : Boundary) (r : Rule) (h : b.PC r) (m n : ℕ)
    (ω : IN01.Input n m) :
    inputPathKernelReflected b r h m n ω =
      quenchedPathMeasure (inputTransitionReflected b r h ω) n m := rfl

theorem inputTransition_reflect_eq (b : Boundary) (r : Rule) (h : b.PC r) {m n : ℕ}
    (ω : IN01.Input m n) {i j : ℕ} (hi : i < m) (hj : j < n) :
    (inputTransition b r h ω).reflect j i =
      inputTransitionReflected b r h (swapInput ω) j i := by
  apply Subtype.ext
  have h1 : IN01.fieldAt (swapRule r) (swapInput ω) (j + 1) i = IN01.fieldAt r ω i (j + 1) :=
    fieldAt_swapInput r ω (by omega) (by omega)
  have h2 : IN01.fieldAt (swapRule r) (swapInput ω) j (i + 1) = IN01.fieldAt r ω (i + 1) j :=
    fieldAt_swapInput r ω (by omega) (by omega)
  simp only [TransitionField.reflect, inputTransition, quadrantTransition,
    inputTransitionReflected, reflectedRoute, dite_eq_left (And.intro hi hj),
    dite_eq_left (And.intro hj hi), h1, h2, neg_sub]
  rfl

/-- Exact equality of the reflected path measure on `IN01.Input m n` with the swapped-coordinate
path measure driven by `reflectedRoute`. -/
theorem map_reflect_inputPathKernel (b : Boundary) (r : Rule) (h : b.PC r) {m n : ℕ}
    (ω : IN01.Input m n) :
    (inputPathKernel b r h m n ω).map UpRightPath.reflect =
      quenchedPathMeasure (inputTransitionReflected b r h (swapInput ω)) n m := by
  change (quenchedPathMeasure (inputTransition b r h ω) m n).map UpRightPath.reflect = _
  rw [map_reflect_quenchedPathMeasure]
  refine Measure.ext_of_singleton fun π => ?_
  rw [quenchedPathMeasure_singleton, quenchedPathMeasure_singleton]
  congr 1
  have hwt : ∀ {a c : ℕ} (p : UpRightPath a c), a ≤ n → c ≤ m →
      p.weight (inputTransition b r h ω).reflect =
        p.weight (inputTransitionReflected b r h (swapInput ω)) := by
    intro a c p ha hc
    induction p with
    | origin => rfl
    | @east a c p ih =>
      cases c with
      | zero => simpa [UpRightPath.weight, UpRightPath.edgeWeights] using ih (by omega) (by omega)
      | succ c =>
        simp only [UpRightPath.weight, UpRightPath.edgeWeights, List.prod_cons]
        rw [inputTransition_reflect_eq b r h ω (by omega) (by omega)]
        exact congrArg ((1 - _) * ·) (ih (by omega) (by omega))
    | @north a c p ih =>
      cases a with
      | zero => simpa [UpRightPath.weight, UpRightPath.edgeWeights] using ih (by omega) (by omega)
      | succ a =>
        simp only [UpRightPath.weight, UpRightPath.edgeWeights, List.prod_cons]
        rw [inputTransition_reflect_eq b r h ω (by omega) (by omega)]
        exact congrArg (_ * ·) (ih (by omega) (by omega))
  exact hwt π le_rfl le_rfl

/-! ## Section 4: Whole-layer backward paths, Markov kernel, and quadrant exit domination -/

/-- `Q t i` is the south-step probability when stepping backwards from layer `t + 1`, station `i`
to `(t, i)` (versus west to `(t, i - 1)` with probability `1 - Q t i`). -/
abbrev LayerTransition := ℕ → ℤ → I

/-- Backward paths of `h` steps stopping at a designated layer (`h = 0` is already stopped). -/
inductive LayerPath : ℕ → Type where
  | nil : LayerPath 0
  | west {h : ℕ} : LayerPath h → LayerPath (h + 1)
  | south {h : ℕ} : LayerPath h → LayerPath (h + 1)

namespace LayerPath

def stepEquiv (h : ℕ) : LayerPath h ⊕ LayerPath h ≃ LayerPath (h + 1) where
  toFun := Sum.elim west south
  invFun | .west π => .inl π | .south π => .inr π
  left_inv p := by cases p <;> rfl
  right_inv p := by cases p <;> rfl

instance : Unique (LayerPath 0) where
  default := .nil
  uniq p := by cases p; rfl

instance instFinite : (h : ℕ) → Finite (LayerPath h)
  | 0 => inferInstance
  | h + 1 => by
    let := instFinite h
    exact Finite.of_equiv _ (stepEquiv h)

noncomputable instance (h : ℕ) : Fintype (LayerPath h) := Fintype.ofFinite _
instance (h : ℕ) : MeasurableSpace (LayerPath h) := ⊤
instance (h : ℕ) : DiscreteMeasurableSpace (LayerPath h) := ⟨fun _ => trivial⟩

/-- Number of west steps taken by a layer-stopped backward path. -/
def westSteps : {h : ℕ} → LayerPath h → ℕ
  | _, .nil => 0
  | _, .west π => π.westSteps + 1
  | _, .south π => π.westSteps

theorem westSteps_le {h : ℕ} (π : LayerPath h) : π.westSteps ≤ h := by
  induction π with
  | nil => exact le_rfl
  | west _ ih => simp only [westSteps]; omega
  | south _ ih => simp only [westSteps]; omega

/-- Landing station on the stopping layer when starting backwards from station `i`. -/
def landing (i : ℤ) {h : ℕ} (π : LayerPath h) : ℤ :=
  i - (π.westSteps : ℤ)

@[simp] theorem landing_nil (i : ℤ) : (LayerPath.nil).landing i = i := by simp [landing, westSteps]

@[simp] theorem landing_west (i : ℤ) {h : ℕ} (π : LayerPath h) :
    (LayerPath.west π).landing i = π.landing (i - 1) := by
  simp only [landing, westSteps, Nat.cast_add, Nat.cast_one]; ring

@[simp] theorem landing_south (i : ℤ) {h : ℕ} (π : LayerPath h) :
    (LayerPath.south π).landing i = π.landing i := rfl

theorem landing_mem_Icc (i : ℤ) {h : ℕ} (π : LayerPath h) :
    i - h ≤ π.landing i ∧ π.landing i ≤ i := by
  have := π.westSteps_le
  simp only [landing]
  omega

/-- Product weight of a backward path of `h` steps from `(t₀ + h, i)` down to layer `t₀`. -/
def weight (Q : LayerTransition) (t₀ : ℕ) : (i : ℤ) → {h : ℕ} → LayerPath h → ℝ
  | _, _, .nil => 1
  | i, h + 1, .west π => (1 - (Q (t₀ + h) i).val) * weight Q t₀ (i - 1) π
  | i, h + 1, .south π => (Q (t₀ + h) i).val * weight Q t₀ i π

theorem weight_nonneg (Q : LayerTransition) (t₀ : ℕ) (i : ℤ) {h : ℕ} (π : LayerPath h) :
    0 ≤ π.weight Q t₀ i := by
  induction π generalizing i with
  | nil => exact zero_le_one
  | @west h π ih => exact mul_nonneg (sub_nonneg.mpr (Q (t₀ + h) i).property.2) (ih (i - 1))
  | @south h π ih => exact mul_nonneg (Q (t₀ + h) i).property.1 (ih i)

theorem measurable_weight (t₀ : ℕ) (i : ℤ) {h : ℕ} (π : LayerPath h) :
    Measurable (fun Q : LayerTransition => π.weight Q t₀ i) := by
  induction π generalizing i with
  | nil => exact measurable_const
  | @west h π ih =>
    have hq : Measurable (fun Q : LayerTransition => (Q (t₀ + h) i).val) :=
      measurable_subtype_coe.comp ((measurable_pi_apply i).comp (measurable_pi_apply (t₀ + h)))
    exact (measurable_const.sub hq).mul (ih (i - 1))
  | @south h π ih =>
    have hq : Measurable (fun Q : LayerTransition => (Q (t₀ + h) i).val) :=
      measurable_subtype_coe.comp ((measurable_pi_apply i).comp (measurable_pi_apply (t₀ + h)))
    exact hq.mul (ih i)

private theorem sum_step {h : ℕ} (f : LayerPath (h + 1) → ℝ) :
    ∑ π, f π = (∑ π : LayerPath h, f π.west) + (∑ π : LayerPath h, f π.south) := by
  rw [← (stepEquiv h).sum_comp f, Fintype.sum_sum_type]
  rfl

theorem sum_weight (Q : LayerTransition) (t₀ h : ℕ) (i : ℤ) :
    ∑ π : LayerPath h, π.weight Q t₀ i = 1 := by
  induction h generalizing i with
  | zero =>
    rw [Fintype.sum_unique, Subsingleton.elim default LayerPath.nil]
    rfl
  | succ h ih =>
    rw [sum_step]
    change (∑ π : LayerPath h, (1 - (Q (t₀ + h) i).val) * π.weight Q t₀ (i - 1)) +
      (∑ π : LayerPath h, (Q (t₀ + h) i).val * π.weight Q t₀ i) = 1
    rw [← Finset.mul_sum, ← Finset.mul_sum, ih (i - 1), ih i]
    ring

end LayerPath

/-- Quenched PMF on layer-stopped backward paths of `h` steps from `(t₀ + h, i)` to layer `t₀`. -/
def layerPathPMF (Q : LayerTransition) (t₀ h : ℕ) (i : ℤ) : PMF (LayerPath h) :=
  PMF.ofFintype (fun π => ENNReal.ofReal (π.weight Q t₀ i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => LayerPath.weight_nonneg ..),
      LayerPath.sum_weight, ENNReal.ofReal_one])

/-- Quenched probability measure on layer-stopped backward paths. -/
def layerPathMeasure (Q : LayerTransition) (t₀ h : ℕ) (i : ℤ) : Measure (LayerPath h) :=
  (layerPathPMF Q t₀ h i).toMeasure

instance (Q : LayerTransition) (t₀ h : ℕ) (i : ℤ) :
    IsProbabilityMeasure (layerPathMeasure Q t₀ h i) :=
  inferInstanceAs (IsProbabilityMeasure (layerPathPMF Q t₀ h i).toMeasure)

theorem layerPathMeasure_singleton (Q : LayerTransition) (t₀ : ℕ) (i : ℤ) {h : ℕ}
    (π : LayerPath h) :
    layerPathMeasure Q t₀ h i {π} = ENNReal.ofReal (π.weight Q t₀ i) :=
  (layerPathPMF Q t₀ h i).toMeasure_apply_singleton π (measurableSet_singleton _)

theorem integral_layerPathMeasure (Q : LayerTransition) (t₀ h : ℕ) (i : ℤ)
    (F : LayerPath h → ℝ) :
    (∫ π, F π ∂layerPathMeasure Q t₀ h i) = ∑ π, π.weight Q t₀ i * F π := by
  rw [layerPathMeasure, PMF.integral_eq_sum]
  simp [layerPathPMF, ENNReal.toReal_ofReal (LayerPath.weight_nonneg ..)]

theorem integral_layerPathMeasure_zero (Q : LayerTransition) (t₀ : ℕ) (i : ℤ)
    (F : LayerPath 0 → ℝ) :
    (∫ π, F π ∂layerPathMeasure Q t₀ 0 i) = F .nil := by
  rw [integral_layerPathMeasure, Fintype.sum_unique, Subsingleton.elim default LayerPath.nil]
  simp [LayerPath.weight]

theorem integral_layerPathMeasure_succ (Q : LayerTransition) (t₀ h : ℕ) (i : ℤ)
    (F : LayerPath (h + 1) → ℝ) :
    (∫ π, F π ∂layerPathMeasure Q t₀ (h + 1) i) =
      (1 - (Q (t₀ + h) i).val) * (∫ π, F π.west ∂layerPathMeasure Q t₀ h (i - 1)) +
      (Q (t₀ + h) i).val * (∫ π, F π.south ∂layerPathMeasure Q t₀ h i) := by
  simp only [integral_layerPathMeasure]
  rw [LayerPath.sum_step]
  simp only [LayerPath.weight, mul_assoc, Finset.mul_sum]

/-- Measurable Markov kernel from `LayerTransition` to `LayerPath h`. -/
def layerPathKernel (t₀ h : ℕ) (i : ℤ) :
    ProbabilityTheory.Kernel LayerTransition (LayerPath h) where
  toFun Q := layerPathMeasure Q t₀ h i
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s _
    have hsum : (fun Q => layerPathMeasure Q t₀ h i s) =
        fun Q => ∑ π : LayerPath h, s.indicator (fun π => ENNReal.ofReal (π.weight Q t₀ i)) π := by
      funext Q
      rw [layerPathMeasure, PMF.toMeasure_apply_eq_tsum, tsum_fintype]
      rfl
    rw [hsum]
    refine Finset.measurable_sum Finset.univ fun π _ => ?_
    by_cases hπ : π ∈ s
    · simpa [Set.indicator_of_mem hπ] using (LayerPath.measurable_weight t₀ i π).ennreal_ofReal
    · simp [Set.indicator_of_notMem hπ]

instance (t₀ h : ℕ) (i : ℤ) : IsMarkovKernel (layerPathKernel t₀ h i) :=
  ⟨fun Q => inferInstanceAs (IsProbabilityMeasure (layerPathMeasure Q t₀ h i))⟩

@[simp] theorem layerPathKernel_apply (t₀ h : ℕ) (i : ℤ) (Q : LayerTransition) :
    layerPathKernel t₀ h i Q = layerPathMeasure Q t₀ h i := rfl

/-- Iterated super-inequality for stopping at layer `t₀` after `h` backward steps from `(t₀ + h, i)`,
including `h = 0` (already stopped). -/
theorem layerPayoff_le_of_super (Q : LayerTransition) (g : ℕ → ℤ → ℝ) (t₀ h : ℕ) (i : ℤ)
    (hstep : ∀ k < h, ∀ j : ℤ, i - ((h - 1 - k : ℕ) : ℤ) ≤ j → j ≤ i →
      (1 - (Q (t₀ + k) j).val) * g (t₀ + k) (j - 1) +
        (Q (t₀ + k) j).val * g (t₀ + k) j ≤ g (t₀ + k + 1) j) :
    (∫ π, g t₀ (π.landing i) ∂layerPathMeasure Q t₀ h i) ≤ g (t₀ + h) i := by
  induction h generalizing i with
  | zero =>
    rw [integral_layerPathMeasure_zero, LayerPath.landing_nil, Nat.add_zero]
  | succ h ih =>
    rw [integral_layerPathMeasure_succ]
    simp_rw [LayerPath.landing_west, LayerPath.landing_south]
    have hW := ih (i - 1) (fun k hk j hj1 hj2 => hstep k (by omega) j (by omega) (by omega))
    have hS := ih i (fun k hk j hj1 hj2 => hstep k (by omega) j (by omega) hj2)
    have hcur := hstep h (Nat.lt_succ_self h) i (by omega) le_rfl
    rw [← Nat.add_assoc]
    exact (add_le_add
      (mul_le_mul_of_nonneg_left hW (sub_nonneg.mpr (Q (t₀ + h) i).property.2))
      (mul_le_mul_of_nonneg_left hS (Q (t₀ + h) i).property.1)).trans hcur

/-- Layer transition field induced by a layer-indexed height field `H` and marks `U`. -/
def layerTransition (b : Boundary) (r : Rule) (h : b.PC r)
    (H : ℕ → ℤ → ℝ) (U : ℕ → ℤ → ℝ) : LayerTransition :=
  fun t j => route b r h (U t j, H t j - H t (j - 1))

/-- Iterated ordinary supporting comparison for `D' = H' - H` stopped at layer `t₀`
(for `LAT-07` restart inequality). -/
theorem layer_diff_comparison {b : Boundary} {r : Rule} (h : b.PC r)
    {H H' U : ℕ → ℤ → ℝ} {t₀ s : ℕ} {i : ℤ}
    (hU : ∀ k < s, ∀ j : ℤ, i - ((s - 1 - k : ℕ) : ℤ) ≤ j → j ≤ i →
      U (t₀ + k) j ∈ Ioo (0 : ℝ) 1)
    (hH : ∀ k < s, ∀ j : ℤ, i - ((s - 1 - k : ℕ) : ℤ) ≤ j → j ≤ i →
      H (t₀ + k + 1) j = H (t₀ + k) (j - 1) + r.θ (U (t₀ + k) j) (H (t₀ + k) j - H (t₀ + k) (j - 1)))
    (hH' : ∀ k < s, ∀ j : ℤ, i - ((s - 1 - k : ℕ) : ℤ) ≤ j → j ≤ i →
      H' (t₀ + k + 1) j = H' (t₀ + k) (j - 1) + r.θ (U (t₀ + k) j) (H' (t₀ + k) j - H' (t₀ + k) (j - 1)))
    (hv : ∀ k < s, ∀ j : ℤ, i - ((s - 1 - k : ℕ) : ℤ) ≤ j → j ≤ i →
      H (t₀ + k) j - H (t₀ + k) (j - 1) ∈ b.I)
    (hw : ∀ k < s, ∀ j : ℤ, i - ((s - 1 - k : ℕ) : ℤ) ≤ j → j ≤ i →
      H' (t₀ + k) j - H' (t₀ + k) (j - 1) ∈ b.I) :
    (∫ π, (H' t₀ (π.landing i) - H t₀ (π.landing i))
      ∂layerPathMeasure (layerTransition b r h H U) t₀ s i) ≤ H' (t₀ + s) i - H (t₀ + s) i := by
  refine layerPayoff_le_of_super (layerTransition b r h H U)
    (fun t j => H' t j - H t j) t₀ s i ?_
  intro k hk j hj1 hj2
  have hs := route_supporting h (hU k hk j hj1 hj2) (hv k hk j hj1 hj2) (hw k hk j hj1 hj2)
  rw [hH k hk j hj1 hj2, hH' k hk j hj1 hj2]
  dsimp only [layerTransition]
  linarith

/-- Iterated exponential supporting comparison stopped at layer `t₀` for ALL `0 < r' ≤ γ`,
allowing missing parents (`Z' = 0`, e.g. `KSZ.Model.Z`). -/
theorem layer_exp_comparison_evaluates {b : Boundary} {r : Rule} (h : b.PC r) {γ r' : ℝ}
    (hg : Rate b r γ) (hr' : r' ∈ Ioc 0 γ)
    {H U Z' : ℕ → ℤ → ℝ} {t₀ s : ℕ} {i : ℤ}
    (hU : ∀ k < s, ∀ j : ℤ, i - ((s - 1 - k : ℕ) : ℤ) ≤ j → j ≤ i →
      GoodMark b r (U (t₀ + k) j))
    (hH : ∀ k < s, ∀ j : ℤ, i - ((s - 1 - k : ℕ) : ℤ) ≤ j → j ≤ i →
      H (t₀ + k + 1) j = H (t₀ + k) (j - 1) + r.θ (U (t₀ + k) j) (H (t₀ + k) j - H (t₀ + k) (j - 1)))
    (hv : ∀ k < s, ∀ j : ℤ, i - ((s - 1 - k : ℕ) : ℤ) ≤ j → j ≤ i →
      H (t₀ + k) j - H (t₀ + k) (j - 1) ∈ b.I)
    (hZ0 : ∀ k ≤ s, ∀ j : ℤ, i - ((s - k : ℕ) : ℤ) ≤ j → j ≤ i → 0 ≤ Z' (t₀ + k) j)
    (hZ : ∀ k < s, ∀ j : ℤ, i - ((s - 1 - k : ℕ) : ℤ) ≤ j → j ≤ i →
      Evaluates b r γ (U (t₀ + k) j) (Z' (t₀ + k) (j - 1)) (Z' (t₀ + k) j) (Z' (t₀ + k + 1) j)) :
    (∫ π, (Z' t₀ (π.landing i) / Real.exp (γ * H t₀ (π.landing i))) ^ (r' / γ)
      ∂layerPathMeasure (layerTransition b r h H U) t₀ s i) ≤
      (Z' (t₀ + s) i / Real.exp (γ * H (t₀ + s) i)) ^ (r' / γ) := by
  refine layerPayoff_le_of_super (layerTransition b r h H U)
    (fun t j => (Z' t j / Real.exp (γ * H t j)) ^ (r' / γ)) t₀ s i ?_
  intro k hk j hj1 hj2
  have hs := route_exp_step_evaluates h hg hr' (hU k hk j hj1 hj2) (hv k hk j hj1 hj2)
    (hZ0 k (by omega) (j - 1) (by omega) (by omega))
    (hZ0 k (by omega) j (by omega) hj2)
    (hZ k hk j hj1 hj2)
  rw [hH k hk j hj1 hj2]
  exact hs

/-- Iterated finite-height exponential supporting comparison stopped at layer `t₀` for `0 < r' ≤ γ`. -/
theorem layer_exp_comparison {b : Boundary} {r : Rule} (h : b.PC r) {γ r' : ℝ}
    (hg : Rate b r γ) (hr' : r' ∈ Ioc 0 γ)
    {H H' U : ℕ → ℤ → ℝ} {t₀ s : ℕ} {i : ℤ}
    (hU : ∀ k < s, ∀ j : ℤ, i - ((s - 1 - k : ℕ) : ℤ) ≤ j → j ≤ i →
      U (t₀ + k) j ∈ Ioo (0 : ℝ) 1)
    (hH : ∀ k < s, ∀ j : ℤ, i - ((s - 1 - k : ℕ) : ℤ) ≤ j → j ≤ i →
      H (t₀ + k + 1) j = H (t₀ + k) (j - 1) + r.θ (U (t₀ + k) j) (H (t₀ + k) j - H (t₀ + k) (j - 1)))
    (hH' : ∀ k < s, ∀ j : ℤ, i - ((s - 1 - k : ℕ) : ℤ) ≤ j → j ≤ i →
      H' (t₀ + k + 1) j = H' (t₀ + k) (j - 1) + r.θ (U (t₀ + k) j) (H' (t₀ + k) j - H' (t₀ + k) (j - 1)))
    (hv : ∀ k < s, ∀ j : ℤ, i - ((s - 1 - k : ℕ) : ℤ) ≤ j → j ≤ i →
      H (t₀ + k) j - H (t₀ + k) (j - 1) ∈ b.I)
    (hw : ∀ k < s, ∀ j : ℤ, i - ((s - 1 - k : ℕ) : ℤ) ≤ j → j ≤ i →
      H' (t₀ + k) j - H' (t₀ + k) (j - 1) ∈ b.I) :
    (∫ π, Real.exp (r' * (H' t₀ (π.landing i) - H t₀ (π.landing i)))
      ∂layerPathMeasure (layerTransition b r h H U) t₀ s i) ≤
      Real.exp (r' * (H' (t₀ + s) i - H (t₀ + s) i)) := by
  refine layerPayoff_le_of_super (layerTransition b r h H U)
    (fun t j => Real.exp (r' * (H' t j - H t j))) t₀ s i ?_
  intro k hk j hj1 hj2
  have hs := route_exp_step_finite h hg hr' (hU k hk j hj1 hj2)
    (hv k hk j hj1 hj2) (hw k hk j hj1 hj2)
  rw [hH k hk j hj1 hj2, hH' k hk j hj1 hj2]
  exact hs

/-- Stationary whole-layer transition field starting from initial layer `k` in `KSZ.Model.Stationary`. -/
def stationaryLayerTransition (b : Boundary) (r : Rule) (h : b.PC r) (k : ℤ)
    (p : Stationary.Layer × Noise) : LayerTransition :=
  layerTransition b r h (fun t j => Stationary.H r p k t j)
    (fun t j => p.2 (j, k + ((t + 1 : ℕ) : ℤ) - j))

theorem measurable_stationary_H (r : Rule) (k : ℤ) (t : ℕ) (i : ℤ) :
    Measurable (fun p : Stationary.Layer × Noise => Stationary.H r p k t i) := by
  induction t generalizing i with
  | zero =>
    simp only [Stationary.H_zero, Stationary.pinned]
    exact (Finset.measurable_sum _ fun j _ =>
        (measurable_pi_apply (a := j) (X := fun _ : ℤ => ℝ)).comp measurable_fst).sub
      (Finset.measurable_sum _ fun j _ =>
        (measurable_pi_apply (a := j) (X := fun _ : ℤ => ℝ)).comp measurable_fst)
  | succ t ih =>
    simp_rw [Stationary.H_step, Stationary.increments]
    exact (ih (i - 1)).add (r.hθ.comp
      (((measurable_pi_apply _).comp measurable_snd).prodMk ((ih i).sub (ih (i - 1)))))

theorem measurable_stationaryLayerTransition (b : Boundary) (r : Rule) (h : b.PC r) (k : ℤ) :
    Measurable (stationaryLayerTransition b r h k) := by
  refine measurable_pi_iff.mpr fun t => measurable_pi_iff.mpr fun j => ?_
  unfold stationaryLayerTransition layerTransition
  exact (measurable_route h).comp
    (((measurable_pi_apply _).comp measurable_snd).prodMk
      ((measurable_stationary_H r k t j).sub (measurable_stationary_H r k t (j - 1))))

/-- Measurable Markov kernel for the stationary whole-layer backward supporting path from
`(k + s, i)` down to initial layer `k` (for `LAT-03` and `LAT-07`). -/
def stationaryLayerKernel (b : Boundary) (r : Rule) (h : b.PC r) (k : ℤ) (s : ℕ) (i : ℤ) :
    ProbabilityTheory.Kernel (Stationary.Layer × Noise) (LayerPath s) :=
  (layerPathKernel 0 s i).comap (stationaryLayerTransition b r h k)
    (measurable_stationaryLayerTransition b r h k)

instance (b : Boundary) (r : Rule) (h : b.PC r) (k : ℤ) (s : ℕ) (i : ℤ) :
    IsMarkovKernel (stationaryLayerKernel b r h k s i) := by
  unfold stationaryLayerKernel
  infer_instance

@[simp] theorem stationaryLayerKernel_apply (b : Boundary) (r : Rule) (h : b.PC r)
    (k : ℤ) (s : ℕ) (i : ℤ) (p : Stationary.Layer × Noise) :
    stationaryLayerKernel b r h k s i p =
      layerPathMeasure (stationaryLayerTransition b r h k p) 0 s i := rfl

/-! ## Section 5: Common-uniform path coupling, layer-to-quadrant exit domination, and tilt order -/

/-- Independent i.i.d. `Uniform(0, 1)` stream for backward path sampling. -/
def pathUniforms : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ => Boundary.uniform)

private local instance : IsProbabilityMeasure Boundary.uniform :=
  ⟨by rw [Boundary.uniform, Measure.restrict_apply_univ, Real.volume_Ioo]; simp⟩

instance : IsProbabilityMeasure pathUniforms := by unfold pathUniforms; infer_instance

private abbrev streamTail (u : ℕ → ℝ) : ℕ → ℝ := fun k => u (k + 1)

private theorem measurable_streamTail : Measurable streamTail :=
  Measurable.of_eval fun _ => measurable_pi_apply _

private theorem split_pathUniforms (S : Set ℝ) (T : Set (ℕ → ℝ))
    (hS : MeasurableSet S) (hT : MeasurableSet T) :
    pathUniforms ((fun u => u 0) ⁻¹' S ∩ streamTail ⁻¹' T) =
      Boundary.uniform S * pathUniforms T := by
  let P := fun _ : ℕ => Boundary.uniform
  have hi : iIndepFun (fun (i : ℕ) (u : ℕ → ℝ) => u i) pathUniforms :=
    iIndepFun_infinitePi (P := P) (X := fun _ x => x) (fun _ => measurable_id)
  let Z : Set ℕ := {0}
  have hd := hi.indepFun_set Z Zᶜ disjoint_compl_right (fun k => measurable_pi_apply k)
  have h : IndepFun (fun u : ℕ → ℝ => u 0) streamTail pathUniforms :=
    hd.comp (measurable_pi_apply (⟨0, rfl⟩ : Z))
      (Measurable.of_eval fun k : ℕ => measurable_pi_apply (⟨k + 1, by simp [Z]⟩ : ↥(Zᶜ)))
  rw [h.measure_inter_preimage_eq_mul S T hS hT,
    ← Measure.map_apply (measurable_pi_apply 0) hS,
    ← Measure.map_apply measurable_streamTail hT,
    show pathUniforms.map (fun u => u 0) = Boundary.uniform from Measure.infinitePi_map_eval P 0,
    show pathUniforms.map streamTail = pathUniforms from
      Measure.map_infinitePi_infinitePi_of_inj (P := P) Nat.succ_injective]

private theorem uniform_lt (p : I) : Boundary.uniform (Iio p.val) = ENNReal.ofReal p.val := by
  rw [Boundary.uniform, Measure.restrict_apply measurableSet_Iio]
  have heq : Iio p.val ∩ Ioo (0 : ℝ) 1 = Ioo 0 p.val := by
    ext x
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans_le p.property.2⟩⟩
  simp [heq, Real.volume_Ioo]

private theorem uniform_ge (p : I) : Boundary.uniform (Iio p.val)ᶜ = ENNReal.ofReal (1 - p.val) := by
  rw [measure_compl measurableSet_Iio (measure_ne_top Boundary.uniform _), measure_univ, uniform_lt,
    ENNReal.ofReal_sub _ p.property.1, ENNReal.ofReal_one]

/-- Sample a backward quadrant path from a uniform stream, continuing deterministically on axes. -/
def drawPath (q : TransitionField) : (m n : ℕ) → (ℕ → ℝ) → UpRightPath m n
  | 0, n, _ => UpRightPath.left n
  | m + 1, 0, _ => UpRightPath.bottom (m + 1)
  | m + 1, n + 1, u =>
      if u 0 < (q m n).val then (drawPath q (m + 1) n (streamTail u)).north
      else (drawPath q m (n + 1) (streamTail u)).east
termination_by m n _ => m + n

theorem measurable_drawPath (q : TransitionField) (m n : ℕ) : Measurable (drawPath q m n) := by
  change Measurable (fun u => drawPath q m n u)
  induction m generalizing n with
  | zero => simpa only [drawPath] using (measurable_const (a := UpRightPath.left n) (β := ℕ → ℝ))
  | succ i west =>
    induction n with
    | zero =>
      simpa only [drawPath] using (measurable_const (a := UpRightPath.bottom (i + 1)) (β := ℕ → ℝ))
    | succ j south =>
      simp only [drawPath]
      exact Measurable.ite (measurableSet_lt (measurable_pi_apply 0) measurable_const)
        (Measurable.of_discrete.comp (south.comp measurable_streamTail))
        (Measurable.of_discrete.comp ((west _).comp measurable_streamTail))

private theorem axis_singleton {α : Type*} [Subsingleton α] (π : α) : ({π} : Set α) = univ :=
  eq_univ_of_forall fun x => Subsingleton.elim x π

private theorem drawPath_preimage (q : TransitionField) {m n : ℕ} (π : UpRightPath m n) :
    pathUniforms (drawPath q m n ⁻¹' {π}) = ENNReal.ofReal (π.weight q) := by
  induction π with
  | origin => simp [axis_singleton, UpRightPath.weight, UpRightPath.edgeWeights]
  | @east m n π ih =>
    cases n with
    | zero =>
      rw [Subsingleton.elim π.east (UpRightPath.bottom (m + 1)), UpRightPath.weight_bottom]
      simp [axis_singleton]
    | succ j =>
      have heq : drawPath q (m + 1) (j + 1) ⁻¹' {π.east} =
          (fun u => u 0) ⁻¹' (Iio (q m j).val)ᶜ ∩
            streamTail ⁻¹' (drawPath q m (j + 1) ⁻¹' {π}) := by
        ext u
        by_cases hu : u 0 < (q m j).val
        · simp [drawPath, hu, Set.preimage]
        · simp [drawPath, hu, Set.preimage, le_of_not_gt hu]
      rw [heq, split_pathUniforms _ _ measurableSet_Iio.compl
          ((measurable_drawPath ..) (measurableSet_singleton _)),
        uniform_ge, ih, ← ENNReal.ofReal_mul (sub_nonneg.mpr (q m j).property.2)]
      rfl
  | @north m n π ih =>
    cases m with
    | zero =>
      rw [Subsingleton.elim π.north (UpRightPath.left (n + 1)), UpRightPath.weight_left]
      simp [axis_singleton]
    | succ i =>
      have heq : drawPath q (i + 1) (n + 1) ⁻¹' {π.north} =
          (fun u => u 0) ⁻¹' (Iio (q i n).val) ∩
            streamTail ⁻¹' (drawPath q (i + 1) n ⁻¹' {π}) := by
        ext u
        by_cases hu : u 0 < (q i n).val <;> simp [drawPath, hu, Set.preimage]
      rw [heq, split_pathUniforms _ _ measurableSet_Iio
          ((measurable_drawPath ..) (measurableSet_singleton _)),
        uniform_lt, ih, ← ENNReal.ofReal_mul (q i n).property.1]
      rfl

theorem drawPath_hasLaw (q : TransitionField) (m n : ℕ) :
    HasLaw (drawPath q m n) (quenchedPathMeasure q m n) pathUniforms := by
  refine ⟨(measurable_drawPath ..).aemeasurable, Measure.ext_of_singleton fun π => ?_⟩
  rw [Measure.map_apply (measurable_drawPath ..) (measurableSet_singleton _), drawPath_preimage,
    quenchedPathMeasure_singleton]

private theorem exit_bounds {m n : ℕ} (π : UpRightPath m n) : π.exit.1 ≤ m ∧ π.exit.2 ≤ n := by
  induction π with
  | origin => decide
  | @east m n π ih => cases n <;> simp_all [UpRightPath.exit]; omega
  | @north m n π ih => cases m <;> simp_all [UpRightPath.exit]; omega

/-- Common-uniform path ordering up to first axis hit (handling ties, `p = 0` or `1`,
and zero-length axes). -/
theorem drawPath_exit_order {q r : TransitionField} (hqr : ∀ i j, q i j ≤ r i j)
    (m n a c : ℕ) (hdiag : m + n = a + c) (hm : m ≤ a) (u : ℕ → ℝ) :
    (drawPath q m n u).exit.1 ≤ (drawPath r a c u).exit.1 ∧
    (drawPath r a c u).exit.2 ≤ (drawPath q m n u).exit.2 := by
  cases m with
  | zero =>
    simp only [drawPath, UpRightPath.exit_left, Nat.zero_le, true_and]
    exact (exit_bounds (drawPath r a c u)).2.trans (by omega)
  | succ i =>
    cases c with
    | zero =>
      obtain ⟨a₀, rfl⟩ : ∃ a₀, a = a₀ + 1 := ⟨a - 1, by omega⟩
      simp only [drawPath, UpRightPath.exit_bottom, Nat.zero_le, and_true]
      exact (exit_bounds (drawPath q (i + 1) n u)).1.trans hm
    | succ l =>
      cases a with
      | zero => omega
      | succ k =>
        cases n with
        | zero => omega
        | succ j =>
          by_cases hq : u 0 < (q i j).val <;> by_cases hr : u 0 < (r k l).val
          · simp only [drawPath, ite_eq_left hq, ite_eq_left hr, UpRightPath.exit]
            exact drawPath_exit_order hqr (i + 1) j (k + 1) l (by omega) hm (streamTail u)
          · have hlt : i < k := by
              by_contra! h
              obtain rfl : i = k := by omega
              obtain rfl : j = l := by omega
              exact hr (hq.trans_le (hqr i j))
            simp only [drawPath, ite_eq_left hq, ite_eq_right hr, UpRightPath.exit]
            exact drawPath_exit_order hqr (i + 1) j k (l + 1) (by omega) (by omega) (streamTail u)
          · simp only [drawPath, ite_eq_right hq, ite_eq_left hr, UpRightPath.exit]
            exact drawPath_exit_order hqr i (j + 1) (k + 1) l (by omega) (by omega) (streamTail u)
          · simp only [drawPath, ite_eq_right hq, ite_eq_right hr, UpRightPath.exit]
            exact drawPath_exit_order hqr i (j + 1) k (l + 1) (by omega) (by omega) (streamTail u)
termination_by m + n

/-- Quenched stochastic ordering of both first-hit coordinates for ordered transition fields. -/
theorem quenched_exit_tail_order {q r : TransitionField} (hqr : ∀ i j, q i j ≤ r i j)
    (m n : ℕ) (t : ℝ) :
    (quenchedPathMeasure q m n).real {π | t ≤ (π.exit.1 : ℝ)} ≤
      (quenchedPathMeasure r m n).real {π | t ≤ (π.exit.1 : ℝ)} ∧
    (quenchedPathMeasure r m n).real {π | t ≤ (π.exit.2 : ℝ)} ≤
      (quenchedPathMeasure q m n).real {π | t ≤ (π.exit.2 : ℝ)} := by
  have hX := drawPath_hasLaw q m n
  have hY := drawPath_hasLaw r m n
  have hord := drawPath_exit_order hqr m n m n rfl le_rfl
  constructor
  · rw [← hX.measureReal_eq MeasurableSet.of_discrete, ← hY.measureReal_eq MeasurableSet.of_discrete]
    refine measureReal_mono (fun u hu => le_trans (show t ≤ ((drawPath q m n u).exit.1 : ℝ) from hu)
      (by exact_mod_cast (hord u).1)) (measure_ne_top _ _)
  · rw [← hY.measureReal_eq MeasurableSet.of_discrete, ← hX.measureReal_eq MeasurableSet.of_discrete]
    refine measureReal_mono (fun u hu => le_trans (show t ≤ ((drawPath r m n u).exit.2 : ℝ) from hu)
      (by exact_mod_cast (hord u).2)) (measure_ne_top _ _)

/-- Sample a layer-stopped backward path from the same uniform stream `pathUniforms`. -/
def drawLayerPath (Q : LayerTransition) (t₀ : ℕ) : (h : ℕ) → ℤ → (ℕ → ℝ) → LayerPath h
  | 0, _, _ => .nil
  | h + 1, i, u =>
      if u 0 < (Q (t₀ + h) i).val then (drawLayerPath Q t₀ h i (streamTail u)).south
      else (drawLayerPath Q t₀ h (i - 1) (streamTail u)).west

theorem measurable_drawLayerPath (Q : LayerTransition) (t₀ h : ℕ) (i : ℤ) :
    Measurable (drawLayerPath Q t₀ h i) := by
  induction h generalizing i with
  | zero => exact measurable_const
  | succ h ih =>
    simp only [drawLayerPath]
    exact Measurable.ite (measurableSet_lt (measurable_pi_apply 0) measurable_const)
      (Measurable.of_discrete.comp ((ih i).comp measurable_streamTail))
      (Measurable.of_discrete.comp ((ih (i - 1)).comp measurable_streamTail))

private theorem drawLayerPath_preimage (Q : LayerTransition) (t₀ : ℕ) (i : ℤ)
    {h : ℕ} (π : LayerPath h) :
    pathUniforms (drawLayerPath Q t₀ h i ⁻¹' {π}) = ENNReal.ofReal (π.weight Q t₀ i) := by
  induction π generalizing i with
  | nil => simp [axis_singleton, LayerPath.weight]
  | @west h π ih =>
    have heq : drawLayerPath Q t₀ (h + 1) i ⁻¹' {π.west} =
        (fun u => u 0) ⁻¹' (Iio (Q (t₀ + h) i).val)ᶜ ∩
          streamTail ⁻¹' (drawLayerPath Q t₀ h (i - 1) ⁻¹' {π}) := by
      ext u
      by_cases hu : u 0 < (Q (t₀ + h) i).val
      · simp [drawLayerPath, hu, Set.preimage]
      · simp [drawLayerPath, hu, Set.preimage, le_of_not_gt hu]
    rw [heq, split_pathUniforms _ _ measurableSet_Iio.compl
        ((measurable_drawLayerPath ..) (measurableSet_singleton _)),
      uniform_ge, ih (i - 1), ← ENNReal.ofReal_mul (sub_nonneg.mpr (Q (t₀ + h) i).property.2)]
    rfl
  | @south h π ih =>
    have heq : drawLayerPath Q t₀ (h + 1) i ⁻¹' {π.south} =
        (fun u => u 0) ⁻¹' (Iio (Q (t₀ + h) i).val) ∩
          streamTail ⁻¹' (drawLayerPath Q t₀ h i ⁻¹' {π}) := by
      ext u
      by_cases hu : u 0 < (Q (t₀ + h) i).val <;> simp [drawLayerPath, hu, Set.preimage]
    rw [heq, split_pathUniforms _ _ measurableSet_Iio
        ((measurable_drawLayerPath ..) (measurableSet_singleton _)),
      uniform_lt, ih i, ← ENNReal.ofReal_mul (Q (t₀ + h) i).property.1]
    rfl

theorem drawLayerPath_hasLaw (Q : LayerTransition) (t₀ h : ℕ) (i : ℤ) :
    HasLaw (drawLayerPath Q t₀ h i) (layerPathMeasure Q t₀ h i) pathUniforms := by
  refine ⟨(measurable_drawLayerPath ..).aemeasurable, Measure.ext_of_singleton fun π => ?_⟩
  rw [Measure.map_apply (measurable_drawLayerPath ..) (measurableSet_singleton _),
    drawLayerPath_preimage, layerPathMeasure_singleton]

/-- Pathwise monotonicity of whole-layer landings under ordered layer transition fields. -/
theorem drawLayerPath_landing_order {Q R : LayerTransition} (hQR : ∀ t j, Q t j ≤ R t j)
    (t₀ h : ℕ) {i j : ℤ} (hij : i ≤ j) (u : ℕ → ℝ) :
    (drawLayerPath Q t₀ h i u).landing i ≤ (drawLayerPath R t₀ h j u).landing j := by
  induction h generalizing i j u with
  | zero => simpa [drawLayerPath] using hij
  | succ h ih =>
    by_cases hQ : u 0 < (Q (t₀ + h) i).val <;> by_cases hR : u 0 < (R (t₀ + h) j).val
    · simp only [drawLayerPath, ite_eq_left hQ, ite_eq_left hR, LayerPath.landing_south]
      exact ih hij (streamTail u)
    · have hlt : i < j := by
        by_contra! hge
        obtain rfl : i = j := le_antisymm hij hge
        exact hR (hQ.trans_le (hQR (t₀ + h) i))
      simp only [drawLayerPath, ite_eq_left hQ, ite_eq_right hR, LayerPath.landing_south,
        LayerPath.landing_west]
      exact ih (by omega) (streamTail u)
    · simp only [drawLayerPath, ite_eq_right hQ, ite_eq_left hR, LayerPath.landing_west,
        LayerPath.landing_south]
      exact ih (by omega) (streamTail u)
    · simp only [drawLayerPath, ite_eq_right hQ, ite_eq_right hR, LayerPath.landing_west]
      exact ih (by omega) (streamTail u)

theorem layer_landing_tail_order {Q R : LayerTransition} (hQR : ∀ t j, Q t j ≤ R t j)
    (t₀ h : ℕ) (i : ℤ) (x : ℝ) :
    (layerPathMeasure Q t₀ h i).real {π | x ≤ (π.landing i : ℝ)} ≤
      (layerPathMeasure R t₀ h i).real {π | x ≤ (π.landing i : ℝ)} := by
  have hX := drawLayerPath_hasLaw Q t₀ h i
  have hY := drawLayerPath_hasLaw R t₀ h i
  rw [← hX.measureReal_eq MeasurableSet.of_discrete, ← hY.measureReal_eq MeasurableSet.of_discrete]
  refine measureReal_mono (fun u hu =>
    le_trans (show x ≤ ((drawLayerPath Q t₀ h i u).landing i : ℝ) from hu) ?_) (measure_ne_top _ _)
  exact_mod_cast drawLayerPath_landing_order hQR t₀ h le_rfl u

/-- Pathwise coupling between a whole-layer backward path of `h = m + n` steps from
`(t₀ + h, b + m)` and a quadrant path anchored at apex `(t₀, b)`: when `Q` agrees with `q` inside
the quadrant, `landing - b ≤ exit.1` and `b - landing ≤ exit.2` hold deterministically for every
uniform stream. Directly supplies the reduction from whole-layer landing tails to quadrant exits
in `LAT-03`. -/
private theorem drawLayerPath_vs_drawPath_aux {Q : LayerTransition} {q : TransitionField}
    {t₀ : ℕ} {b : ℤ} :
    ∀ {h m n : ℕ}, m + n = h →
      (∀ i < m, ∀ j < n, Q (t₀ + i + j + 1) (b + i + 1) = q i j) → ∀ u : ℕ → ℝ,
      (drawLayerPath Q t₀ h (b + m) u).landing (b + m) ≤
        b + ((drawPath q m n u).exit.1 : ℤ) ∧
      b - ((drawPath q m n u).exit.2 : ℤ) ≤
        (drawLayerPath Q t₀ h (b + m) u).landing (b + m)
  | h, 0, n, hh, _, u => by
    have hhn : h = n := by omega
    subst hhn
    simp only [Nat.cast_zero, add_zero, drawPath, UpRightPath.exit_left]
    have hmem := (drawLayerPath Q t₀ h b u).landing_mem_Icc b
    exact ⟨hmem.2, hmem.1⟩
  | h, i + 1, 0, hh, _, u => by
    obtain rfl : h = i + 1 := by omega
    simp only [drawPath, UpRightPath.exit_bottom, Nat.cast_zero, sub_zero]
    have hmem := (drawLayerPath Q t₀ (i + 1) (b + ↑(i + 1)) u).landing_mem_Icc (b + ↑(i + 1))
    exact ⟨hmem.2, by omega⟩
  | 0, i + 1, j + 1, hh, _, _ => by omega
  | h + 1, i + 1, j + 1, hh, hmatch, u => by
    have heqQ : Q (t₀ + h) (b + ↑(i + 1)) = q i j := by
      have hm := hmatch i (Nat.lt_succ_self i) j (Nat.lt_succ_self j)
      convert hm using 2 <;> omega
    by_cases hu : u 0 < (q i j).val
    · have huQ : u 0 < (Q (t₀ + h) (b + ↑(i + 1))).val := by rwa [heqQ]
      simp only [drawLayerPath, ite_eq_left huQ, LayerPath.landing_south,
        drawPath, ite_eq_left hu, UpRightPath.exit]
      exact drawLayerPath_vs_drawPath_aux (h := h) (m := i + 1) (n := j) (by omega)
        (fun i' hi' j' hj' => hmatch i' hi' j' (by omega)) (streamTail u)
    · have huQ : ¬ u 0 < (Q (t₀ + h) (b + ↑(i + 1))).val := by rwa [heqQ]
      simp only [drawLayerPath, ite_eq_right huQ, LayerPath.landing_west,
        drawPath, ite_eq_right hu, UpRightPath.exit]
      have hb' : b + ↑(i + 1) - 1 = b + ↑i := by push_cast; ring
      rw [hb']
      exact drawLayerPath_vs_drawPath_aux (h := h) (m := i) (n := j + 1) (by omega)
        (fun i' hi' j' hj' => hmatch i' (by omega) j' hj') (streamTail u)

theorem drawLayerPath_vs_drawPath {Q : LayerTransition} {q : TransitionField}
    {t₀ : ℕ} {b : ℤ} {m n : ℕ}
    (hmatch : ∀ i < m, ∀ j < n, Q (t₀ + i + j + 1) (b + i + 1) = q i j) (u : ℕ → ℝ) :
    (drawLayerPath Q t₀ (m + n) (b + m) u).landing (b + m) ≤
      b + ((drawPath q m n u).exit.1 : ℤ) ∧
    b - ((drawPath q m n u).exit.2 : ℤ) ≤
      (drawLayerPath Q t₀ (m + n) (b + m) u).landing (b + m) :=
  drawLayerPath_vs_drawPath_aux rfl hmatch u

/-- Right and left tails of a whole-layer landing are bounded by the horizontal and vertical
exit tails of any inscribed quadrant anchored at `(t₀, b)` (for `LAT-03` eq. `(landing)`). -/
theorem layer_landing_tails_le_quadrant_exits {Q : LayerTransition} {q : TransitionField}
    {t₀ : ℕ} {b : ℤ} {m n : ℕ}
    (hmatch : ∀ i < m, ∀ j < n, Q (t₀ + i + j + 1) (b + i + 1) = q i j) (w : ℕ) :
    (layerPathMeasure Q t₀ (m + n) (b + m)).real {π | b + w ≤ π.landing (b + m)} ≤
      (quenchedPathMeasure q m n).real {π | w ≤ π.exit.1} ∧
    (layerPathMeasure Q t₀ (m + n) (b + m)).real {π | π.landing (b + m) ≤ b - w} ≤
      (quenchedPathMeasure q m n).real {π | w ≤ π.exit.2} := by
  have hL := drawLayerPath_hasLaw Q t₀ (m + n) (b + m)
  have hQ := drawPath_hasLaw q m n
  constructor
  · rw [← hL.measureReal_eq MeasurableSet.of_discrete, ← hQ.measureReal_eq MeasurableSet.of_discrete]
    refine measureReal_mono (fun u hu => ?_) (measure_ne_top _ _)
    have h1 := (drawLayerPath_vs_drawPath hmatch u).1
    have h2 : b + (w : ℤ) ≤ (drawLayerPath Q t₀ (m + n) (b + m) u).landing (b + m) := hu
    show w ≤ (drawPath q m n u).exit.1
    omega
  · rw [← hL.measureReal_eq MeasurableSet.of_discrete, ← hQ.measureReal_eq MeasurableSet.of_discrete]
    refine measureReal_mono (fun u hu => ?_) (measure_ne_top _ _)
    have h1 := (drawLayerPath_vs_drawPath hmatch u).2
    have h2 : (drawLayerPath Q t₀ (m + n) (b + m) u).landing (b + m) ≤ b - (w : ℤ) := hu
    show w ≤ (drawPath q m n u).exit.2
    omega

/-! ### Common-quantile boundary coupling for arbitrary (possibly atomic) laws -/

/-- Lower quantile `F⁻¹(u) = inf {x | u ≤ cdf μ x}` for `u ∈ (0, 1)`, extended by `0` outside. -/
def lowerQuantile (μ : Measure ℝ) (u : ℝ) : ℝ :=
  if u ∈ Ioo (0 : ℝ) 1 then sInf {x : ℝ | u ≤ cdf μ x} else 0

theorem lowerQuantile_le_iff (μ : Measure ℝ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    lowerQuantile μ u ≤ x ↔ u ≤ cdf μ x := by
  let s := {y : ℝ | u ≤ cdf μ y}
  obtain ⟨hi, hhi⟩ := ((tendsto_cdf_atTop μ).eventually_const_lt hu.2).exists
  obtain ⟨lo, hlo⟩ := ((tendsto_cdf_atBot μ).eventually_lt_const hu.1).exists
  have hne : s.Nonempty := ⟨hi, hhi.le⟩
  have hb : BddBelow s := ⟨lo, fun y hy => le_of_not_gt fun h =>
    (not_lt_of_ge hy) (((monotone_cdf μ) h.le).trans_lt hlo)⟩
  have hq : u ≤ cdf μ (sInf s) := by
    apply ge_of_tendsto (((cdf μ).right_continuous (sInf s)).mono Ioi_subset_Ici_self)
    filter_upwards [self_mem_nhdsWithin (s := Ioi (sInf s))] with y hy
    obtain ⟨z, hz, hzy⟩ := exists_lt_of_csInf_lt hne hy
    exact hz.trans ((monotone_cdf μ) hzy.le)
  change (if u ∈ Ioo (0 : ℝ) 1 then sInf s else 0) ≤ x ↔ _
  simp only [hu, ↓reduceIte]
  exact ⟨fun h => hq.trans ((monotone_cdf μ) h), fun h => csInf_le hb h⟩

theorem measurable_lowerQuantile (μ : Measure ℝ) : Measurable (lowerQuantile μ) := by
  apply measurable_of_Iic
  intro x
  have heq : lowerQuantile μ ⁻¹' Iic x =
      (Ioo (0 : ℝ) 1 ∩ {u | u ≤ cdf μ x}) ∪
        ((Ioo (0 : ℝ) 1)ᶜ ∩ Set.ofPred (fun _ : ℝ => 0 ≤ x)) := by
    ext u
    by_cases h : u ∈ Ioo (0 : ℝ) 1
    · simp [h, lowerQuantile_le_iff μ h]
    · simp [h, lowerQuantile]
  rw [heq]
  exact (measurableSet_Ioo.inter (measurableSet_le measurable_id measurable_const)).union
    (measurableSet_Ioo.compl.inter (MeasurableSet.const _))

theorem map_lowerQuantile (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Boundary.uniform.map (lowerQuantile μ) = μ := by
  have hf := measurable_lowerQuantile μ
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.map_apply hf measurableSet_Iic, Boundary.uniform,
    Measure.restrict_apply (hf measurableSet_Iic)]
  have heq : lowerQuantile μ ⁻¹' Iic x ∩ Ioo (0 : ℝ) 1 = Iic (cdf μ x) ∩ Ioo 0 1 := by
    ext u
    by_cases hu : u ∈ Ioo (0 : ℝ) 1
    · simp [hu, lowerQuantile_le_iff μ hu]
    · simp [hu]
  rw [heq, ← ofReal_cdf μ x]
  calc
    volume (Iic (cdf μ x) ∩ Ioo 0 1) = volume (Iic (cdf μ x) ∩ Ioc 0 1) := by
      apply measure_congr
      filter_upwards [Ioo_ae_eq_Ioc (μ := volume) (a := (0 : ℝ)) (b := 1)] with y hy
      simp only [Set.mem_inter_iff]
      rw [hy]
    _ = ENNReal.ofReal (cdf μ x) := by
      rw [Iic_inter_Ioc_of_le (cdf_le_one μ x), Real.volume_Ioc, sub_zero]

theorem lowerQuantile_mem_supp (μ : Measure ℝ) [IsProbabilityMeasure μ] {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) : lowerQuantile μ u ∈ supp μ := by
  intro U hU
  obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
  have ha : cdf μ a < u := lt_of_not_ge fun h => hab.1.not_ge ((lowerQuantile_le_iff μ hu a).2 h)
  have hq := (lowerQuantile_le_iff μ hu _).1 le_rfl
  have hpos : 0 < μ (Ioc a (lowerQuantile μ u)) := by
    calc
      0 < ENNReal.ofReal (cdf μ (lowerQuantile μ u) - cdf μ a) :=
        ENNReal.ofReal_pos.mpr (sub_pos.mpr (ha.trans_le hq))
      _ = μ (Ioc a (lowerQuantile μ u)) := by rw [← StieltjesFunction.measure_Ioc, measure_cdf]
  exact hpos.trans_le (measure_mono (fun _ hy => hsub ⟨hy.1, hy.2.trans_lt hab.2⟩))

private theorem cdf_expTilt_eq_ratio (μ : Measure ℝ) [IsProbabilityMeasure μ] {s : ℝ}
    (hs : s ∈ integrableExpSet id μ) (t : ℝ) :
    cdf (expTilt μ s) t = (∫ x in Iic t, Real.exp (s * x) ∂μ) / mgf id μ s := by
  let := expTilt_probability hs
  rw [cdf_eq_real, measureReal_def, expTilt, withDensity_apply _ measurableSet_Iic]
  have hi : Integrable (fun x => Real.exp (s * x)) μ := hs
  have hp : 0 < mgf id μ s := mgf_pos hs
  have hres : IntegrableOn (fun x => Real.exp (s * x) / mgf id μ s) (Iic t) μ :=
    (hi.div_const _).integrableOn
  unfold expWeight
  rw [← ofReal_integral_eq_lintegral_ofReal hres
      (ae_of_all _ fun _ => (div_pos (Real.exp_pos _) hp).le),
    ENNReal.toReal_ofReal (integral_nonneg fun _ => (div_pos (Real.exp_pos _) hp).le),
    integral_div]

/-- Monotone likelihood ratio: larger exponential tilts produce smaller CDFs everywhere
(without any continuity assumption on `μ`). -/
theorem cdf_expTilt_antitone (μ : Measure ℝ) [IsProbabilityMeasure μ] {a b : ℝ} (hab : a ≤ b)
    (ha : a ∈ integrableExpSet id μ) (hb : b ∈ integrableExpSet id μ) (t : ℝ) :
    cdf (expTilt μ b) t ≤ cdf (expTilt μ a) t := by
  let low (s : ℝ) := ∫ x in Iic t, Real.exp (s * x) ∂μ
  let high (s : ℝ) := ∫ x in Ioi t, Real.exp (s * x) ∂μ
  let c := Real.exp ((b - a) * t)
  have factor (x : ℝ) : Real.exp (b * x) = Real.exp ((b - a) * x) * Real.exp (a * x) := by
    rw [← Real.exp_add]; congr 1; ring
  have below : low b ≤ c * low a := by
    unfold low
    rw [← integral_const_mul]
    exact setIntegral_mono_on (Integrable.integrableOn hb)
      (Integrable.integrableOn (Integrable.const_mul ha c)) measurableSet_Iic
      fun x hx => by
        rw [factor x]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hab))) (Real.exp_pos _).le
  have above : c * high a ≤ high b := by
    unfold high
    rw [← integral_const_mul]
    exact setIntegral_mono_on (Integrable.integrableOn (Integrable.const_mul ha c))
      (Integrable.integrableOn hb) measurableSet_Ioi
      fun x hx => by
        rw [factor x]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (le_of_lt hx) (sub_nonneg.mpr hab))) (Real.exp_pos _).le
  have cross : low b * high a ≤ low a * high b := calc
    low b * high a ≤ (c * low a) * high a :=
      mul_le_mul_of_nonneg_right below (integral_nonneg fun _ => (Real.exp_pos _).le)
    _ = low a * (c * high a) := by ring
    _ ≤ low a * high b := mul_le_mul_of_nonneg_left above (integral_nonneg fun _ => (Real.exp_pos _).le)
  have total {s : ℝ} (h : s ∈ integrableExpSet id μ) : low s + high s = mgf id μ s := by
    simpa only [low, high, compl_Iic, mgf, id_eq] using
      integral_add_compl (measurableSet_Iic (a := t)) h
  rw [cdf_expTilt_eq_ratio μ hb, cdf_expTilt_eq_ratio μ ha,
    div_le_div_iff₀ (mgf_pos hb) (mgf_pos ha), ← total ha, ← total hb]
  change low b * (low a + high a) ≤ low a * (low b + high b)
  linarith

theorem lowerQuantile_expTilt_mono (μ : Measure ℝ) [IsProbabilityMeasure μ] {a b : ℝ} (hab : a ≤ b)
    (ha : a ∈ integrableExpSet id μ) (hb : b ∈ integrableExpSet id μ)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    lowerQuantile (expTilt μ a) u ≤ lowerQuantile (expTilt μ b) u := by
  let := expTilt_probability ha
  let := expTilt_probability hb
  exact (lowerQuantile_le_iff _ hu _).2
    (((lowerQuantile_le_iff _ hu _).1 le_rfl).trans (cdf_expTilt_antitone μ hab ha hb _))

theorem lowerQuantile_expTilt_mem_supp (μ : Measure ℝ) [IsProbabilityMeasure μ] {a : ℝ}
    (ha : a ∈ integrableExpSet id μ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    lowerQuantile (expTilt μ a) u ∈ supp μ := by
  let := expTilt_probability ha
  have hmem := lowerQuantile_mem_supp (expTilt μ a) hu
  intro s hs
  exact pos_iff_ne_zero.mpr fun hz => (hmem s hs).ne' ((expTilt_equiv ha).2 hz)

/-- Common i.i.d. `Uniform(0, 1)` probability law on `IN01.Input m n`. -/
def uniformInputLaw (m n : ℕ) : Measure (IN01.Input m n) :=
  (Stationary.iid (Fin m) Boundary.uniform).prod
    ((Stationary.iid (Fin n) Boundary.uniform).prod
      (Stationary.iid (Fin m × Fin n) Boundary.uniform))

instance (m n : ℕ) : IsProbabilityMeasure (uniformInputLaw m n) := by
  unfold uniformInputLaw Stationary.iid
  infer_instance

/-- Common-quantile boundary coupling map realizing `IN01.law b a b' m n` from `uniformInputLaw m n`. -/
def coupleInput (b : Boundary) (a c : ℝ) (m n : ℕ) (ω : IN01.Input m n) : IN01.Input m n :=
  (fun i => lowerQuantile (expTilt (b.μ : Measure ℝ) a) (ω.1 i),
   fun j => lowerQuantile (expTilt (b.ν : Measure ℝ) c) (ω.2.1 j),
   ω.2.2)

theorem coupleInput_measurePreserving (b : Boundary) {a c : ℝ}
    (ha : a ∈ integrableExpSet id (b.μ : Measure ℝ))
    (hc : c ∈ integrableExpSet id (b.ν : Measure ℝ)) (m n : ℕ) :
    MeasurePreserving (coupleInput b a c m n) (uniformInputLaw m n) (IN01.law b a c m n) := by
  let := expTilt_probability ha
  let := expTilt_probability hc
  have h1 : MeasurePreserving
      (fun x : Fin m → ℝ => fun i => lowerQuantile (expTilt (b.μ : Measure ℝ) a) (x i))
      (Stationary.iid (Fin m) Boundary.uniform)
      (Stationary.iid (Fin m) (expTilt (b.μ : Measure ℝ) a)) := by
    refine ⟨Measurable.of_eval fun i =>
        (measurable_lowerQuantile _).comp (measurable_pi_apply i), ?_⟩
    rw [Stationary.iid, Measure.infinitePi_map_pi _ (fun _ => measurable_lowerQuantile _)]
    simp only [map_lowerQuantile, Stationary.iid]
  have h2 : MeasurePreserving
      (fun y : Fin n → ℝ => fun j => lowerQuantile (expTilt (b.ν : Measure ℝ) c) (y j))
      (Stationary.iid (Fin n) Boundary.uniform)
      (Stationary.iid (Fin n) (expTilt (b.ν : Measure ℝ) c)) := by
    refine ⟨Measurable.of_eval fun j =>
        (measurable_lowerQuantile _).comp (measurable_pi_apply j), ?_⟩
    rw [Stationary.iid, Measure.infinitePi_map_pi _ (fun _ => measurable_lowerQuantile _)]
    simp only [map_lowerQuantile, Stationary.iid]
  exact h1.prod (h2.prod (MeasurePreserving.id _))

/-- Deterministic edge-support and edge-order induction on `IN01.fieldAt`:
increasing horizontal boundary increments and decreasing vertical boundary increments with shared
bulk uniforms raises every horizontal increment, lowers every vertical increment, and raises every
incoming gap (keeping all gaps in `b.I`). -/
theorem fieldAt_edge_order {b : Boundary} {r : Rule} (h : b.PC r) {m n : ℕ}
    {ω ω' : IN01.Input m n}
    (h1 : ∀ i : Fin m, ω.1 i ∈ supp (b.μ : Measure ℝ))
    (h2 : ∀ j : Fin n, ω.2.1 j ∈ supp (b.ν : Measure ℝ))
    (h1' : ∀ i : Fin m, ω'.1 i ∈ supp (b.μ : Measure ℝ))
    (h2' : ∀ j : Fin n, ω'.2.1 j ∈ supp (b.ν : Measure ℝ))
    (hU : ∀ p : Fin m × Fin n, ω.2.2 p ∈ Ioo (0 : ℝ) 1 ∧ ∀ v ∈ b.I, Pairs b r (ω.2.2 p) v)
    (hUeq : ω.2.2 = ω'.2.2)
    (hb : ∀ i : Fin m, ω.1 i ≤ ω'.1 i)
    (hl : ∀ j : Fin n, ω'.2.1 j ≤ ω.2.1 j) :
    (∀ i < m, ∀ j ≤ n,
      IN01.fieldAt r ω (i + 1) j - IN01.fieldAt r ω i j ∈ supp (b.μ : Measure ℝ) ∧
      IN01.fieldAt r ω' (i + 1) j - IN01.fieldAt r ω' i j ∈ supp (b.μ : Measure ℝ) ∧
      IN01.fieldAt r ω (i + 1) j - IN01.fieldAt r ω i j ≤
        IN01.fieldAt r ω' (i + 1) j - IN01.fieldAt r ω' i j) ∧
    (∀ i ≤ m, ∀ j < n,
      IN01.fieldAt r ω i (j + 1) - IN01.fieldAt r ω i j ∈ supp (b.ν : Measure ℝ) ∧
      IN01.fieldAt r ω' i (j + 1) - IN01.fieldAt r ω' i j ∈ supp (b.ν : Measure ℝ) ∧
      IN01.fieldAt r ω' i (j + 1) - IN01.fieldAt r ω' i j ≤
        IN01.fieldAt r ω i (j + 1) - IN01.fieldAt r ω i j) := by
  have hS := IN01.solves_fieldAt r ω
  have hS' := IN01.solves_fieldAt r ω'
  let P (k : ℕ) : Prop :=
    (∀ i < m, ∀ j ≤ n, i + j ≤ k →
      IN01.fieldAt r ω (i + 1) j - IN01.fieldAt r ω i j ∈ supp (b.μ : Measure ℝ) ∧
      IN01.fieldAt r ω' (i + 1) j - IN01.fieldAt r ω' i j ∈ supp (b.μ : Measure ℝ) ∧
      IN01.fieldAt r ω (i + 1) j - IN01.fieldAt r ω i j ≤
        IN01.fieldAt r ω' (i + 1) j - IN01.fieldAt r ω' i j) ∧
    (∀ i ≤ m, ∀ j < n, i + j ≤ k →
      IN01.fieldAt r ω i (j + 1) - IN01.fieldAt r ω i j ∈ supp (b.ν : Measure ℝ) ∧
      IN01.fieldAt r ω' i (j + 1) - IN01.fieldAt r ω' i j ∈ supp (b.ν : Measure ℝ) ∧
      IN01.fieldAt r ω' i (j + 1) - IN01.fieldAt r ω' i j ≤
        IN01.fieldAt r ω i (j + 1) - IN01.fieldAt r ω i j)
  have hP : ∀ k, P k := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun i hi j _ hij => ?_, fun i _ j hj hij => ?_⟩
      · obtain rfl : i = 0 := by omega
        obtain rfl : j = 0 := by omega
        have e1 := hS.bottom ⟨0, hi⟩
        have e2 := hS'.bottom ⟨0, hi⟩
        simpa [e1, e2] using ⟨h1 ⟨0, hi⟩, h1' ⟨0, hi⟩, hb ⟨0, hi⟩⟩
      · obtain rfl : i = 0 := by omega
        obtain rfl : j = 0 := by omega
        have e1 := hS.left ⟨0, hj⟩
        have e2 := hS'.left ⟨0, hj⟩
        simpa [e1, e2] using ⟨h2 ⟨0, hj⟩, h2' ⟨0, hj⟩, hl ⟨0, hj⟩⟩
    | succ k ih =>
      refine ⟨fun i hi j hj hij => ?_, fun i hi j hj hij => ?_⟩
      · cases j with
        | zero =>
          have e1 := hS.bottom ⟨i, hi⟩
          have e2 := hS'.bottom ⟨i, hi⟩
          simpa [e1, e2] using ⟨h1 ⟨i, hi⟩, h1' ⟨i, hi⟩, hb ⟨i, hi⟩⟩
        | succ j =>
          have hH := ih.1 i hi j (by omega) (by omega)
          have hV := ih.2 i (by omega) j (by omega) (by omega)
          have hv : IN01.fieldAt r ω (i + 1) j - IN01.fieldAt r ω i (j + 1) ∈ b.I := by
            have := support_diff hH.1 hV.1; convert this using 1; ring
          have hv' : IN01.fieldAt r ω' (i + 1) j - IN01.fieldAt r ω' i (j + 1) ∈ b.I := by
            have := support_diff hH.2.1 hV.2.1; convert this using 1; ring
          have hgap : IN01.fieldAt r ω (i + 1) j - IN01.fieldAt r ω i (j + 1) ≤
              IN01.fieldAt r ω' (i + 1) j - IN01.fieldAt r ω' i (j + 1) := by linarith
          have ec := hS.cell ⟨i, hi⟩ ⟨j, by omega⟩
          have ec' := hS'.cell ⟨i, hi⟩ ⟨j, by omega⟩
          rw [← hUeq] at ec'
          have hpair := (hU (⟨i, hi⟩, ⟨j, by omega⟩)).2
          have hml := h.monoLip _ (hU (⟨i, hi⟩, ⟨j, by omega⟩)).1 _ hv _ hv' hgap
          rw [ec, ec', add_sub_cancel_left, add_sub_cancel_left]
          exact ⟨(hpair _ hv).1, (hpair _ hv').1, by linarith⟩
      · cases i with
        | zero =>
          have e1 := hS.left ⟨j, hj⟩
          have e2 := hS'.left ⟨j, hj⟩
          simpa [e1, e2] using ⟨h2 ⟨j, hj⟩, h2' ⟨j, hj⟩, hl ⟨j, hj⟩⟩
        | succ i =>
          have hH := ih.1 i (by omega) j (by omega) (by omega)
          have hV := ih.2 i (by omega) j hj (by omega)
          have hv : IN01.fieldAt r ω (i + 1) j - IN01.fieldAt r ω i (j + 1) ∈ b.I := by
            have := support_diff hH.1 hV.1; convert this using 1; ring
          have hv' : IN01.fieldAt r ω' (i + 1) j - IN01.fieldAt r ω' i (j + 1) ∈ b.I := by
            have := support_diff hH.2.1 hV.2.1; convert this using 1; ring
          have hgap : IN01.fieldAt r ω (i + 1) j - IN01.fieldAt r ω i (j + 1) ≤
              IN01.fieldAt r ω' (i + 1) j - IN01.fieldAt r ω' i (j + 1) := by linarith
          have ec := hS.cell ⟨i, by omega⟩ ⟨j, hj⟩
          have ec' := hS'.cell ⟨i, by omega⟩ ⟨j, hj⟩
          rw [← hUeq] at ec'
          have hpair := (hU (⟨i, by omega⟩, ⟨j, hj⟩)).2
          have hml := h.monoLip _ (hU (⟨i, by omega⟩, ⟨j, hj⟩)).1 _ hv _ hv' hgap
          have sub_eq (x y z : ℝ) : x + z - y = z - (y - x) := by ring
          rw [ec, ec', sub_eq, sub_eq]
          exact ⟨(hpair _ hv).2, (hpair _ hv').2, by linarith⟩
  exact ⟨fun i hi j hj => (hP (i + j)).1 i hi j hj le_rfl,
    fun i hi j hj => (hP (i + j)).2 i hi j hj le_rfl⟩

/-- Single-environment support preservation: supported boundary increments and good bulk uniforms
keep every incoming gap of `IN01.fieldAt r ω` inside `b.I`. -/
theorem fieldAt_gaps_mem {b : Boundary} {r : Rule} (h : b.PC r) {m n : ℕ} {ω : IN01.Input m n}
    (h1 : ∀ i : Fin m, ω.1 i ∈ supp (b.μ : Measure ℝ))
    (h2 : ∀ j : Fin n, ω.2.1 j ∈ supp (b.ν : Measure ℝ))
    (hU : ∀ p : Fin m × Fin n, ω.2.2 p ∈ Ioo (0 : ℝ) 1 ∧ ∀ v ∈ b.I, Pairs b r (ω.2.2 p) v) :
    ∀ i < m, ∀ j < n, IN01.fieldAt r ω (i + 1) j - IN01.fieldAt r ω i (j + 1) ∈ b.I := by
  have he := fieldAt_edge_order h h1 h2 h1 h2 hU rfl (fun _ => le_rfl) (fun _ => le_rfl)
  intro i hi j hj
  have := support_diff (he.1 i hi j (by omega)).1 (he.2 i (by omega) j hj).1
  convert this using 1
  ring

/-- Good uniform event on `IN01.Input m n`: all boundary uniforms in `(0, 1)`, and all bulk
uniforms in `(0, 1)` preserving `Pairs b r`. Holds a.s. under `uniformInputLaw m n`,
simultaneously for all tilts. -/
def GoodUniformInput (b : Boundary) (r : Rule) (m n : ℕ) (ω : IN01.Input m n) : Prop :=
  (∀ i : Fin m, ω.1 i ∈ Ioo (0 : ℝ) 1) ∧
  (∀ j : Fin n, ω.2.1 j ∈ Ioo (0 : ℝ) 1) ∧
  (∀ p : Fin m × Fin n, ω.2.2 p ∈ Ioo (0 : ℝ) 1 ∧ ∀ v ∈ b.I, Pairs b r (ω.2.2 p) v)

theorem ae_goodUniformInput {b : Boundary} {r : Rule} (h : b.PC r) (m n : ℕ) :
    ∀ᵐ ω ∂uniformInputLaw m n, GoodUniformInput b r m n ω := by
  have hinside : ∀ᵐ u ∂Boundary.uniform, u ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have h1 : ∀ᵐ ω ∂uniformInputLaw m n, ∀ i : Fin m, ω.1 i ∈ Ioo (0 : ℝ) 1 := by
    refine ae_all_iff.mpr fun i => ?_
    have hmp : MeasurePreserving (fun ω : IN01.Input m n => ω.1 i)
        (uniformInputLaw m n) Boundary.uniform := by
      refine ⟨(measurable_pi_apply i).comp measurable_fst, ?_⟩
      rw [← show (fun x : Fin m → ℝ => x i) ∘ Prod.fst = (fun ω : IN01.Input m n => ω.1 i) from rfl,
        ← Measure.map_map (measurable_pi_apply i) measurable_fst, uniformInputLaw,
        Measure.map_fst_prod, measure_univ, one_smul]
      exact Measure.infinitePi_map_eval (fun _ => Boundary.uniform) i
    exact hmp.quasiMeasurePreserving.ae hinside
  have h2 : ∀ᵐ ω ∂uniformInputLaw m n, ∀ j : Fin n, ω.2.1 j ∈ Ioo (0 : ℝ) 1 := by
    refine ae_all_iff.mpr fun j => ?_
    have hmp : MeasurePreserving (fun ω : IN01.Input m n => ω.2.1 j)
        (uniformInputLaw m n) Boundary.uniform := by
      refine ⟨(measurable_pi_apply j).comp measurable_snd.fst, ?_⟩
      rw [← show (fun x : Fin n → ℝ => x j) ∘ (fun ω : IN01.Input m n => ω.2.1) =
            (fun ω : IN01.Input m n => ω.2.1 j) from rfl,
        ← Measure.map_map (measurable_pi_apply j) measurable_snd.fst,
        show (fun ω : IN01.Input m n => ω.2.1) = Prod.fst ∘ Prod.snd from rfl,
        ← Measure.map_map measurable_fst measurable_snd, uniformInputLaw,
        Measure.map_snd_prod, measure_univ, one_smul,
        Measure.map_fst_prod, measure_univ, one_smul]
      exact Measure.infinitePi_map_eval (fun _ => Boundary.uniform) j
    exact hmp.quasiMeasurePreserving.ae hinside
  have h3 : ∀ᵐ ω ∂uniformInputLaw m n,
      ∀ p : Fin m × Fin n, ω.2.2 p ∈ Ioo (0 : ℝ) 1 ∧ ∀ v ∈ b.I, Pairs b r (ω.2.2 p) v := by
    refine ae_all_iff.mpr fun p => ?_
    have hmp : MeasurePreserving (fun ω : IN01.Input m n => ω.2.2 p)
        (uniformInputLaw m n) Boundary.uniform := by
      refine ⟨(measurable_pi_apply p).comp measurable_snd.snd, ?_⟩
      rw [← show (fun x : Fin m × Fin n → ℝ => x p) ∘ (fun ω : IN01.Input m n => ω.2.2) =
            (fun ω : IN01.Input m n => ω.2.2 p) from rfl,
        ← Measure.map_map (measurable_pi_apply p) measurable_snd.snd,
        show (fun ω : IN01.Input m n => ω.2.2) = Prod.snd ∘ Prod.snd from rfl,
        ← Measure.map_map measurable_snd measurable_snd, uniformInputLaw,
        Measure.map_snd_prod, measure_univ, one_smul,
        Measure.map_snd_prod, measure_univ, one_smul]
      exact Measure.infinitePi_map_eval (fun _ => Boundary.uniform) p
    exact hmp.quasiMeasurePreserving.ae (hinside.and (IN01.supported h))
  filter_upwards [h1, h2, h3] with ω ha hb hc
  exact ⟨ha, hb, hc⟩

/-- Pointwise comparison of transition probabilities under increasing `a` and decreasing `c`
on any good uniform input. -/
theorem coupled_inputTransition_le {b : Boundary} {r : Rule} (h : b.PC r) {m n : ℕ}
    {ω : IN01.Input m n} (hω : GoodUniformInput b r m n ω)
    {a c a' c' : ℝ} (haa : a ≤ a') (hcc : c' ≤ c)
    (ha : a ∈ integrableExpSet id (b.μ : Measure ℝ))
    (hc : c ∈ integrableExpSet id (b.ν : Measure ℝ))
    (ha' : a' ∈ integrableExpSet id (b.μ : Measure ℝ))
    (hc' : c' ∈ integrableExpSet id (b.ν : Measure ℝ))
    (i j : ℕ) :
    inputTransition b r h (coupleInput b a c m n ω) i j ≤
      inputTransition b r h (coupleInput b a' c' m n ω) i j := by
  by_cases hij : i < m ∧ j < n
  · have he := fieldAt_edge_order h
      (ω := coupleInput b a c m n ω) (ω' := coupleInput b a' c' m n ω)
      (fun k => lowerQuantile_expTilt_mem_supp (b.μ : Measure ℝ) ha (hω.1 k))
      (fun k => lowerQuantile_expTilt_mem_supp (b.ν : Measure ℝ) hc (hω.2.1 k))
      (fun k => lowerQuantile_expTilt_mem_supp (b.μ : Measure ℝ) ha' (hω.1 k))
      (fun k => lowerQuantile_expTilt_mem_supp (b.ν : Measure ℝ) hc' (hω.2.1 k))
      hω.2.2 rfl
      (fun k => lowerQuantile_expTilt_mono (b.μ : Measure ℝ) haa ha ha' (hω.1 k))
      (fun k => lowerQuantile_expTilt_mono (b.ν : Measure ℝ) hcc hc' hc (hω.2.1 k))
    have hH := he.1 i hij.1 j (by omega)
    have hV := he.2 i (by omega) j hij.2
    have hv : IN01.fieldAt r (coupleInput b a c m n ω) (i + 1) j -
        IN01.fieldAt r (coupleInput b a c m n ω) i (j + 1) ∈ b.I := by
      have := support_diff hH.1 hV.1; convert this using 1; ring
    have hv' : IN01.fieldAt r (coupleInput b a' c' m n ω) (i + 1) j -
        IN01.fieldAt r (coupleInput b a' c' m n ω) i (j + 1) ∈ b.I := by
      have := support_diff hH.2.1 hV.2.1; convert this using 1; ring
    have hgap : IN01.fieldAt r (coupleInput b a c m n ω) (i + 1) j -
        IN01.fieldAt r (coupleInput b a c m n ω) i (j + 1) ≤
        IN01.fieldAt r (coupleInput b a' c' m n ω) (i + 1) j -
        IN01.fieldAt r (coupleInput b a' c' m n ω) i (j + 1) := by linarith
    simp only [inputTransition, quadrantTransition, dite_eq_left hij]
    exact route_monotoneOn h (hω.2.2 (⟨i, hij.1⟩, ⟨j, hij.2⟩)).1 hv hv' hgap
  · simp only [inputTransition, quadrantTransition, dite_eq_right hij]
    have hzero (v : ℝ) : (route b r h (0, v)).val = 0 := by
      have hcl : clampedTheta b r 0 = fun _ => 0 := by
        funext w
        have h00 : (0 : ℝ) ∉ Ioo (0 : ℝ) 1 := by simp
        simp only [clampedTheta, ite_eq_right h00]
        unfold gapInterp
        simp
      have hr0 : rightDini (fun _ : ℝ => (0 : ℝ)) v = 0 := by
        simp [rightDini, limsup_const]
      have hl0 : leftDini (fun _ : ℝ => (0 : ℝ)) v = 0 := by
        simp [leftDini, limsup_const]
      simp only [route, upperDiniOn, hcl]
      split_ifs <;> assumption
    change (route b r h (0, _)).val ≤ (route b r h (0, _)).val
    rw [hzero, hzero]

/-- Simultaneous quenched stochastic ordering of both first-hit coordinates under boundary tilts
on one common-uniform probability-1 event. -/
theorem coupled_quenched_exit_order {b : Boundary} {r : Rule} (h : b.PC r) (m n : ℕ) :
    ∀ᵐ ω ∂uniformInputLaw m n,
      ∀ {a c a' c' : ℝ}, a ≤ a' → c' ≤ c →
        a ∈ integrableExpSet id (b.μ : Measure ℝ) →
        c ∈ integrableExpSet id (b.ν : Measure ℝ) →
        a' ∈ integrableExpSet id (b.μ : Measure ℝ) →
        c' ∈ integrableExpSet id (b.ν : Measure ℝ) →
        ∀ t : ℝ,
          (inputPathKernel b r h m n (coupleInput b a c m n ω)).real {π | t ≤ (π.exit.1 : ℝ)} ≤
            (inputPathKernel b r h m n (coupleInput b a' c' m n ω)).real {π | t ≤ (π.exit.1 : ℝ)} ∧
          (inputPathKernel b r h m n (coupleInput b a' c' m n ω)).real {π | t ≤ (π.exit.2 : ℝ)} ≤
            (inputPathKernel b r h m n (coupleInput b a c m n ω)).real {π | t ≤ (π.exit.2 : ℝ)} := by
  filter_upwards [ae_goodUniformInput h m n] with ω hω
  intro a c a' c' haa hcc ha hc ha' hc' t
  exact quenched_exit_tail_order (coupled_inputTransition_le h hω haa hcc ha hc ha' hc') m n t

/-- Annealed (integrated over the field law `IN01.law`) stochastic monotonicity of horizontal and
vertical first-hit coordinates under increasing `a` and decreasing `c`. -/
theorem annealed_exit_tail_order {b : Boundary} {r : Rule} (h : b.PC r) (m n : ℕ)
    {a c a' c' : ℝ} (haa : a ≤ a') (hcc : c' ≤ c)
    (ha : a ∈ integrableExpSet id (b.μ : Measure ℝ))
    (hc : c ∈ integrableExpSet id (b.ν : Measure ℝ))
    (ha' : a' ∈ integrableExpSet id (b.μ : Measure ℝ))
    (hc' : c' ∈ integrableExpSet id (b.ν : Measure ℝ)) (t : ℝ) :
    (∫ ω, (inputPathKernel b r h m n ω).real {π | t ≤ (π.exit.1 : ℝ)} ∂IN01.law b a c m n) ≤
      (∫ ω, (inputPathKernel b r h m n ω).real {π | t ≤ (π.exit.1 : ℝ)} ∂IN01.law b a' c' m n) ∧
    (∫ ω, (inputPathKernel b r h m n ω).real {π | t ≤ (π.exit.2 : ℝ)} ∂IN01.law b a' c' m n) ≤
      (∫ ω, (inputPathKernel b r h m n ω).real {π | t ≤ (π.exit.2 : ℝ)} ∂IN01.law b a c m n) := by
  have := expTilt_probability ha
  have := expTilt_probability hc
  have := expTilt_probability ha'
  have := expTilt_probability hc'
  have hmp1 := coupleInput_measurePreserving b ha hc m n
  have hmp2 := coupleInput_measurePreserving b ha' hc' m n
  have hmeas (s : Set (UpRightPath m n)) :
      Measurable (fun ω : IN01.Input m n => (inputPathKernel b r h m n ω).real s) := by
    simpa only [measureReal_def] using
      ((inputPathKernel b r h m n).measurable_coe MeasurableSet.of_discrete).ennreal_toReal
  have hint (s : Set (UpRightPath m n)) (f : IN01.Input m n → IN01.Input m n) (hf : Measurable f) :
      Integrable (fun ω => (inputPathKernel b r h m n (f ω)).real s) (uniformInputLaw m n) := by
    refine Integrable.of_bound ((hmeas s).comp hf).aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg measureReal_nonneg, measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have heq (s : Set (UpRightPath m n)) {x y : ℝ}
      (hx : x ∈ integrableExpSet id (b.μ : Measure ℝ))
      (hy : y ∈ integrableExpSet id (b.ν : Measure ℝ)) :
      (∫ ω, (inputPathKernel b r h m n ω).real s ∂IN01.law b x y m n) =
        ∫ ω, (inputPathKernel b r h m n (coupleInput b x y m n ω)).real s ∂uniformInputLaw m n := by
    have hmp := coupleInput_measurePreserving b hx hy m n
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (hmeas s).aestronglyMeasurable]
  constructor
  · rw [heq _ ha hc, heq _ ha' hc']
    refine integral_mono_ae (hint _ _ hmp1.measurable) (hint _ _ hmp2.measurable) ?_
    filter_upwards [coupled_quenched_exit_order h m n] with ω hω
    exact (hω haa hcc ha hc ha' hc' t).1
  · rw [heq _ ha' hc', heq _ ha hc]
    refine integral_mono_ae (hint _ _ hmp2.measurable) (hint _ _ hmp1.measurable) ?_
    filter_upwards [coupled_quenched_exit_order h m n] with ω hω
    exact (hω haa hcc ha hc ha' hc' t).2

/-! ## Section 6: Direct `IN01.Input` and point-source `KSZ.Model.Z` specializations -/

/-- Ordinary supporting comparison directly on two `IN01.Input m n` configurations sharing bulk
uniforms, stopped at quadrant axes (`k = 0`) or intermediate layer `k`. -/
theorem input_diff_comparison {b : Boundary} {r : Rule} (h : b.PC r) {m n k : ℕ}
    {ω ω' : IN01.Input m n}
    (h1 : ∀ i : Fin m, ω.1 i ∈ supp (b.μ : Measure ℝ))
    (h2 : ∀ j : Fin n, ω.2.1 j ∈ supp (b.ν : Measure ℝ))
    (h1' : ∀ i : Fin m, ω'.1 i ∈ supp (b.μ : Measure ℝ))
    (h2' : ∀ j : Fin n, ω'.2.1 j ∈ supp (b.ν : Measure ℝ))
    (hU : ∀ p : Fin m × Fin n, ω.2.2 p ∈ Ioo (0 : ℝ) 1 ∧ ∀ v ∈ b.I, Pairs b r (ω.2.2 p) v)
    (hUeq : ω.2.2 = ω'.2.2) :
    (∫ π, (IN01.fieldAt r ω' (π.stopAtLayer k).1 (π.stopAtLayer k).2 -
        IN01.fieldAt r ω (π.stopAtLayer k).1 (π.stopAtLayer k).2)
      ∂inputPathKernel b r h m n ω) ≤
      IN01.fieldAt r ω' m n - IN01.fieldAt r ω m n := by
  have hg := fieldAt_gaps_mem h h1 h2 hU
  have hg' := fieldAt_gaps_mem h h1' h2' (hUeq ▸ hU)
  have hS := IN01.solves_fieldAt r ω
  have hS' := IN01.solves_fieldAt r ω'
  refine quadrant_diff_comparison h (k := k)
    (U := fun i j => if hij : i < m ∧ j < n then ω.2.2 (⟨i, hij.1⟩, ⟨j, hij.2⟩) else 0)
    (fun i hi j hj _ => by simpa [dite_eq_left (And.intro hi hj)] using (hU (⟨i, hi⟩, ⟨j, hj⟩)).1)
    (fun i hi j hj _ => by simpa [dite_eq_left (And.intro hi hj)] using hS.cell ⟨i, hi⟩ ⟨j, hj⟩)
    (fun i hi j hj _ => by
      simpa [dite_eq_left (And.intro hi hj), hUeq] using hS'.cell ⟨i, hi⟩ ⟨j, hj⟩)
    (fun i hi j hj _ => hg i hi j hj)
    (fun i hi j hj _ => hg' i hi j hj)

/-- Exponential supporting comparison directly on two `IN01.Input m n` configurations sharing bulk
uniforms, for every `0 < r' ≤ γ`, stopped at axes (`k = 0`) or intermediate layer `k`. -/
theorem input_exp_comparison {b : Boundary} {r : Rule} (h : b.PC r) {γ r' : ℝ}
    (hg : Rate b r γ) (hr' : r' ∈ Ioc 0 γ) {m n k : ℕ} {ω ω' : IN01.Input m n}
    (h1 : ∀ i : Fin m, ω.1 i ∈ supp (b.μ : Measure ℝ))
    (h2 : ∀ j : Fin n, ω.2.1 j ∈ supp (b.ν : Measure ℝ))
    (h1' : ∀ i : Fin m, ω'.1 i ∈ supp (b.μ : Measure ℝ))
    (h2' : ∀ j : Fin n, ω'.2.1 j ∈ supp (b.ν : Measure ℝ))
    (hU : ∀ p : Fin m × Fin n, ω.2.2 p ∈ Ioo (0 : ℝ) 1 ∧ ∀ v ∈ b.I, Pairs b r (ω.2.2 p) v)
    (hUeq : ω.2.2 = ω'.2.2) :
    (∫ π, Real.exp (r' * (IN01.fieldAt r ω' (π.stopAtLayer k).1 (π.stopAtLayer k).2 -
        IN01.fieldAt r ω (π.stopAtLayer k).1 (π.stopAtLayer k).2))
      ∂inputPathKernel b r h m n ω) ≤
      Real.exp (r' * (IN01.fieldAt r ω' m n - IN01.fieldAt r ω m n)) := by
  have hg1 := fieldAt_gaps_mem h h1 h2 hU
  have hg2 := fieldAt_gaps_mem h h1' h2' (hUeq ▸ hU)
  have hS := IN01.solves_fieldAt r ω
  have hS' := IN01.solves_fieldAt r ω'
  refine quadrant_exp_comparison h hg hr' (k := k)
    (U := fun i j => if hij : i < m ∧ j < n then ω.2.2 (⟨i, hij.1⟩, ⟨j, hij.2⟩) else 0)
    (fun i hi j hj _ => by simpa [dite_eq_left (And.intro hi hj)] using (hU (⟨i, hi⟩, ⟨j, hj⟩)).1)
    (fun i hi j hj _ => by simpa [dite_eq_left (And.intro hi hj)] using hS.cell ⟨i, hi⟩ ⟨j, hj⟩)
    (fun i hi j hj _ => by
      simpa [dite_eq_left (And.intro hi hj), hUeq] using hS'.cell ⟨i, hi⟩ ⟨j, hj⟩)
    (fun i hi j hj _ => hg1 i hi j hj)
    (fun i hi j hj _ => hg2 i hi j hj)

/-- Horizontal-exit exponential bound directly for coupled tilted `IN01.Input` fields
(e.g. `(s + ε, -s)` vs `(s + ε, -s - 2ε)` in `LAT-03`). -/
theorem input_exp_exit_horizontal {b : Boundary} {r : Rule} (h : b.PC r) {γ r' : ℝ}
    (hg : Rate b r γ) (hr' : r' ∈ Ioc 0 γ) {m n : ℕ} {ω ω' : IN01.Input m n}
    (h1 : ∀ i : Fin m, ω.1 i ∈ supp (b.μ : Measure ℝ))
    (h2 : ∀ j : Fin n, ω.2.1 j ∈ supp (b.ν : Measure ℝ))
    (h1' : ∀ i : Fin m, ω'.1 i ∈ supp (b.μ : Measure ℝ))
    (h2' : ∀ j : Fin n, ω'.2.1 j ∈ supp (b.ν : Measure ℝ))
    (hU : ∀ p : Fin m × Fin n, ω.2.2 p ∈ Ioo (0 : ℝ) 1 ∧ ∀ v ∈ b.I, Pairs b r (ω.2.2 p) v)
    (hUeq : ω.2.2 = ω'.2.2)
    (hb : ∀ i : Fin m, ω.1 i ≤ ω'.1 i) :
    (inputPathKernel b r h m n ω).real {π | 1 ≤ π.exit.1} ≤
      Real.exp (r' * (IN01.fieldAt r ω' m n - IN01.fieldAt r ω m n)) := by
  have hg1 := fieldAt_gaps_mem h h1 h2 hU
  have hg2 := fieldAt_gaps_mem h h1' h2' (hUeq ▸ hU)
  have hS := IN01.solves_fieldAt r ω
  have hS' := IN01.solves_fieldAt r ω'
  have hbot : ∀ i, i ≤ m → IN01.fieldAt r ω i 0 ≤ IN01.fieldAt r ω' i 0 := by
    intro i hi
    induction i with
    | zero => rw [hS.apex, hS'.apex]
    | succ i ih =>
      rw [hS.bottom ⟨i, hi⟩, hS'.bottom ⟨i, hi⟩]
      exact add_le_add (ih (by omega)) (hb ⟨i, hi⟩)
  refine quadrant_exp_exit_horizontal h hg hr'
    (U := fun i j => if hij : i < m ∧ j < n then ω.2.2 (⟨i, hij.1⟩, ⟨j, hij.2⟩) else 0)
    (fun i hi j hj => by simpa [dite_eq_left (And.intro hi hj)] using (hU (⟨i, hi⟩, ⟨j, hj⟩)).1)
    (fun i hi j hj => by simpa [dite_eq_left (And.intro hi hj)] using hS.cell ⟨i, hi⟩ ⟨j, hj⟩)
    (fun i hi j hj => by
      simpa [dite_eq_left (And.intro hi hj), hUeq] using hS'.cell ⟨i, hi⟩ ⟨j, hj⟩)
    hg1 hg2 (fun i _ hi => hbot i hi)

/-- Vertical-exit exponential bound directly for coupled tilted `IN01.Input` fields. -/
theorem input_exp_exit_vertical {b : Boundary} {r : Rule} (h : b.PC r) {γ r' : ℝ}
    (hg : Rate b r γ) (hr' : r' ∈ Ioc 0 γ) {m n : ℕ} {ω ω' : IN01.Input m n}
    (h1 : ∀ i : Fin m, ω.1 i ∈ supp (b.μ : Measure ℝ))
    (h2 : ∀ j : Fin n, ω.2.1 j ∈ supp (b.ν : Measure ℝ))
    (h1' : ∀ i : Fin m, ω'.1 i ∈ supp (b.μ : Measure ℝ))
    (h2' : ∀ j : Fin n, ω'.2.1 j ∈ supp (b.ν : Measure ℝ))
    (hU : ∀ p : Fin m × Fin n, ω.2.2 p ∈ Ioo (0 : ℝ) 1 ∧ ∀ v ∈ b.I, Pairs b r (ω.2.2 p) v)
    (hUeq : ω.2.2 = ω'.2.2)
    (hl : ∀ j : Fin n, ω.2.1 j ≤ ω'.2.1 j) :
    (inputPathKernel b r h m n ω).real {π | 1 ≤ π.exit.2} ≤
      Real.exp (r' * (IN01.fieldAt r ω' m n - IN01.fieldAt r ω m n)) := by
  have hg1 := fieldAt_gaps_mem h h1 h2 hU
  have hg2 := fieldAt_gaps_mem h h1' h2' (hUeq ▸ hU)
  have hS := IN01.solves_fieldAt r ω
  have hS' := IN01.solves_fieldAt r ω'
  have hleft : ∀ j, j ≤ n → IN01.fieldAt r ω 0 j ≤ IN01.fieldAt r ω' 0 j := by
    intro j hj
    induction j with
    | zero => rw [hS.apex, hS'.apex]
    | succ j ih =>
      rw [hS.left ⟨j, hj⟩, hS'.left ⟨j, hj⟩]
      exact add_le_add (ih (by omega)) (hl ⟨j, hj⟩)
  refine quadrant_exp_exit_vertical h hg hr'
    (U := fun i j => if hij : i < m ∧ j < n then ω.2.2 (⟨i, hij.1⟩, ⟨j, hij.2⟩) else 0)
    (fun i hi j hj => by simpa [dite_eq_left (And.intro hi hj)] using (hU (⟨i, hi⟩, ⟨j, hj⟩)).1)
    (fun i hi j hj => by simpa [dite_eq_left (And.intro hi hj)] using hS.cell ⟨i, hi⟩ ⟨j, hj⟩)
    (fun i hi j hj => by
      simpa [dite_eq_left (And.intro hi hj), hUeq] using hS'.cell ⟨i, hi⟩ ⟨j, hj⟩)
    hg1 hg2 (fun j _ hj => hleft j hj)

/-- Exponential supporting comparison between a point-source exponential field `KSZ.Model.Z`
(which vanishes at missing parents outside its forward cone) and a stationary layer evolution
`Stationary.H`, for every `0 < r' ≤ γ`. -/
theorem stationary_point_exp_comparison {b : Boundary} {r : Rule} (h : b.PC r) {γ r' : ℝ}
    (hg : Rate b r γ) (hr' : r' ∈ Ioc 0 γ) {p : Stationary.Layer × Noise}
    (hv : Gradients b r p.2) (hm : Marks b r p.2) (hl : Stationary.ValidLayer b r p)
    (src : Site) (t₀ s : ℕ) (i : ℤ) :
    let k := src.1 + src.2
    (∫ π, (Z r γ p.2 src t₀ (π.landing i - src.1) /
        Real.exp (γ * Stationary.H r p k t₀ (π.landing i))) ^ (r' / γ)
      ∂layerPathMeasure (stationaryLayerTransition b r h k p) t₀ s i) ≤
      (Z r γ p.2 src (t₀ + s) (i - src.1) /
        Real.exp (γ * Stationary.H r p k (t₀ + s) i)) ^ (r' / γ) := by
  intro k
  refine layer_exp_comparison_evaluates h hg hr'
    (H := fun t j => Stationary.H r p k t j)
    (U := fun t j => p.2 (j, k + ((t + 1 : ℕ) : ℤ) - j))
    (Z' := fun t j => Z r γ p.2 src t (j - src.1))
    (fun u _ j _ _ => hm.good _)
    (fun u _ j _ _ => Stationary.H_step r p k (t₀ + u) j)
    (fun u _ j _ _ => hl k (t₀ + u) j)
    (fun u _ j _ _ => Z_nonneg r γ p.2 src (t₀ + u) (j - src.1))
    (fun u _ j _ _ => ?_)
  have hpt : point src (t₀ + u + 1) (j - src.1) = (j, k + ((t₀ + u + 1 : ℕ) : ℤ) - j) := by
    ext <;> simp only [point, k] <;> omega
  have hev := evaluation h hg hv hm src (t₀ + u) (j - src.1)
  rw [hpt, show j - src.1 - 1 = j - 1 - src.1 by ring] at hev
  exact hev

end KSZ.Work.LAT02

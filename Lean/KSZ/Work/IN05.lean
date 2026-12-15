import KSZ.Velocity
import KSZ.Forms
import KSZ.Quantile
import KSZ.Stationary
import KSZ.Round

/-!
# Translating the point-source model in §§1.1–1.2

The public entry points use the data of Theorem 1.1.

* `boundaryOfLaws` takes nondegenerate laws with moments near zero.
* `sample_iff_conditional` identifies the sampling law via disintegration.
  `pc_of_quantile` constructs the rule and its PC proof, including measurable
  representatives of the edges. `edgeMoment_iff` handles infinite infima.
* `environmentOfMarks` accepts a common iid family on any probability space.
  `valid_simultaneously` and `version_independence` track the null sets.
* `existsUnique_pointSource` covers the source, missing parents and both rays.
  `compact_interp_congr` shows why the choice of padding has no effect on a
  fixed compact set once the mesh is sufficiently fine.
* `base_constants`, `tilt_constants` and `scaled_at_sites` recover the
  centering, velocity and normalization at every interior working tilt.

Theorems here identify the finite model. Convergence is a separate step.
-/

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace KSZ.Model.Paper

/-! ### Boundary laws and nondegeneracy -/

/-- The probability law is not concentrated at a single real value. -/
def Nondegenerate (μ : ProbabilityMeasure ℝ) : Prop :=
  ∀ x : ℝ, (μ : Measure ℝ) {x} ≠ 1

theorem nondegenerate_iff_not_dirac (μ : ProbabilityMeasure ℝ) :
    Nondegenerate μ ↔ ∀ x : ℝ, (μ : Measure ℝ) ≠ Measure.dirac x := by
  constructor
  · intro hn x hx
    apply hn x
    rw [hx]
    simp
  · intro hn x hx
    have hae : id =ᵐ[(μ : Measure ℝ)] (fun _ => x) :=
      (mem_ae_iff_prob_eq_one (measurableSet_singleton x)).mpr hx
    exact hn x (by simpa [Measure.map_const] using Measure.map_congr hae)

/-- The two-sided moment domain used by the model is equivalent to one
positive exponential moment of the absolute boundary variable. -/
theorem expMoments_iff_radial (μ : ProbabilityMeasure ℝ) :
    ExpMoments μ ↔ ∃ c : ℝ, 0 < c ∧ Integrable (fun x : ℝ => Real.exp (c * |x|)) (μ : Measure ℝ) := by
  change 0 ∈ interior (integrableExpSet id (μ : Measure ℝ)) ↔ _
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  constructor
  · rintro ⟨d, hd, h⟩
    have hp : d/2 ∈ Metric.ball (0:ℝ) d := by
      simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity : 0 < d/2)]
      linarith
    have hm : -(d/2) ∈ Metric.ball (0:ℝ) d := by simpa [Metric.mem_ball, Real.dist_eq] using hp
    exact ⟨d/2, by positivity, integrable_exp_mul_abs (X := id) (h hp) (h hm)⟩
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, fun t ht => ?_⟩
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    apply h.mono' (measurable_const.mul measurable_id).exp.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp]
    calc
      t * x ≤ |t * x| := le_abs_self _
      _ = |t| * |x| := abs_mul _ _
      _ ≤ c * |x| := mul_le_mul_of_nonneg_right ht.le (abs_nonneg x)

/-- With the paper's moment hypothesis, strictly positive variance is
exactly the exclusion of a point mass. -/
theorem var_pos_iff_nondegenerate {μ : ProbabilityMeasure ℝ} (h : ExpMoments μ) :
    0 < varOf μ ↔ Nondegenerate μ := by
  have h₂ : MemLp id 2 (μ : Measure ℝ) := by
    simpa using memLp_of_mem_interior_integrableExpSet h 2
  constructor
  · intro hv x hx
    have hae : id =ᵐ[(μ : Measure ℝ)] (fun _ => x) :=
      (mem_ae_iff_prob_eq_one (measurableSet_singleton x)).mpr hx
    change 0 < variance id (μ : Measure ℝ) at hv
    rw [variance_congr hae, variance_eq_integral aemeasurable_const] at hv
    simp at hv
  · intro hn
    apply lt_of_le_of_ne (variance_nonneg _ _) fun he => ?_
    have hz := ae_eq_integral_of_variance_eq_zero h₂ he.symm
    exact hn (meanOf μ) ((mem_ae_iff_prob_eq_one (measurableSet_singleton (meanOf μ))).mp hz)

/-- Construct the model boundary from the hypotheses on the two laws in §1.1–1.2. -/
def boundaryOfLaws (μ ν : ProbabilityMeasure ℝ) (hμ : ExpMoments μ) (hν : ExpMoments ν)
    (nμ : Nondegenerate μ) (nν : Nondegenerate ν) : Boundary :=
  ⟨μ, ν, hμ, hν, (var_pos_iff_nondegenerate hμ).mpr nμ, (var_pos_iff_nondegenerate hν).mpr nν⟩

/-! ### The conditional quantile and the two edges -/

/-- The joint law of the difference and the first incoming increment. -/
def differenceFirst (b : Boundary) : Measure (ℝ × ℝ) :=
  b.incoming.map (fun p => (Boundary.difference p, p.1))

private theorem incoming_prob (b : Boundary) : IsProbabilityMeasure b.incoming := by
  unfold Boundary.incoming
  infer_instance

instance differenceFirst_probability (b : Boundary) : IsProbabilityMeasure (differenceFirst b) := by
  let := incoming_prob b
  exact (Measure.isProbabilityMeasure_map_iff
    ((measurable_fst.sub measurable_snd).prodMk measurable_fst).aemeasurable).mpr inferInstance

private theorem fst_differenceFirst (b : Boundary) : (differenceFirst b).fst = b.diffLaw := by
  have hm : Measurable (fun p : ℝ × ℝ => (Boundary.difference p, p.1)) :=
    (measurable_fst.sub measurable_snd).prodMk measurable_fst
  rw [Measure.fst, differenceFirst, Measure.map_map measurable_fst hm]
  rfl

/-- Pointwise conditional sampling is only required up to difference-law null sets. -/
theorem sample_of_conditional {b : Boundary} {r : Rule}
    (hs : ∀ᵐ v ∂b.diffLaw, Boundary.uniform.map (fun u => r.θ u v) =
      (differenceFirst b).condKernel v) :
    (b.diffLaw.prod Boundary.uniform).map (Boundary.draw r) = differenceFirst b := by
  let : SFinite Boundary.uniform := by unfold Boundary.uniform; infer_instance
  let : SFinite b.diffLaw := by unfold Boundary.diffLaw Boundary.incoming; infer_instance
  have hd : Measurable (Boundary.draw r) :=
    measurable_fst.prodMk (r.hθ.comp (measurable_snd.prodMk measurable_fst))
  have dis := Measure.disintegrate (ρ := differenceFirst b) (ρCond := (differenceFirst b).condKernel)
  rw [fst_differenceFirst] at dis
  ext T hT
  rw [← dis, Measure.compProd_apply hT, Measure.map_apply hd hT, Measure.prod_apply (hd hT)]
  apply lintegral_congr_ae
  filter_upwards [hs] with v hv
  have hr : Measurable (fun u => r.θ u v) := r.hθ.comp (measurable_id.prodMk measurable_const)
  rw [← hv, Measure.map_apply hr (measurable_prodMk_left hT)]
  rfl

private def denseGaps (b : Boundary) : Set b.I :=
  Classical.choose (TopologicalSpace.exists_countable_dense b.I)

private theorem denseGaps_spec (b : Boundary) : (denseGaps b).Countable ∧ Dense (denseGaps b) :=
  Classical.choose_spec (TopologicalSpace.exists_countable_dense b.I)

/-- The gap interval used by the recursion is precisely the topological support. -/
theorem gapSupport_eq (b : Boundary) : b.I = b.diffLaw.support := by
  ext v
  rw [Measure.mem_support_iff_forall]
  constructor
  · intro hv S hS
    obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hS
    exact (hv ε hε).trans_le (measure_mono he)
  · intro hv ε hε
    exact hv _ (Metric.ball_mem_nhds _ hε)

/-- A quantile given on its natural Borel domain admits the total jointly
measurable version used by `Rule`, agreeing at every point of that domain. -/
theorem exists_total_quantile (b : Boundary)
    (q : (Ioo (0:ℝ) 1 ×ˢ b.I : Set (ℝ × ℝ)) → ℝ) (hq : Measurable q) :
    ∃ θ : ℝ → ℝ → ℝ, Measurable (Function.uncurry θ) ∧
      ∀ p : (Ioo (0:ℝ) 1 ×ˢ b.I : Set (ℝ × ℝ)), θ p.val.1 p.val.2 = q p := by
  have hI : MeasurableSet b.I := gapSupport_eq b ▸ Measure.isClosed_support.measurableSet
  obtain ⟨g, hg, he⟩ :=
    (MeasurableEmbedding.subtype_coe (measurableSet_Ioo.prod hI)).exists_measurable_extend
      hq (fun _ => inferInstance)
  exact ⟨Function.curry g, hg, fun p => congrFun he p⟩

/-- A fixed countable infimum gives a measurable representative even at exceptional marks. -/
private def edge (b : Boundary) (f : ℝ → ℝ → ℝ) (u : ℝ) :=
  ⨅ z : denseGaps b, f u z.val.val

private theorem edge_meas (b : Boundary) {f : ℝ → ℝ → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (edge b f) := by
  let : Countable (denseGaps b) := (denseGaps_spec b).1.to_subtype
  exact Measurable.iInf fun z => hf.comp (measurable_id.prodMk measurable_const)

private theorem edge_eq {b : Boundary} {f : ℝ → ℝ → ℝ} {u : ℝ}
    (hf : ContinuousOn (f u) b.I) : edge b f u = sInf (f u '' b.I) := by
  have he := (denseGaps_spec b).2.ciInf' (continuousOn_iff_continuous_domRestrict.mp hf)
  have hh : Set.range (fun z : b.I => f u z.val) = f u '' b.I := Set.range_domRestrict ..
  change edge b f u = sInf (Set.range (fun z : b.I => f u z.val)) at he
  rwa [hh] at he

/-- The point-source rule determined by the specified jointly measurable quantile. -/
def ruleOfQuantile (b : Boundary) (q : ℝ → ℝ → ℝ) (hq : Measurable (Function.uncurry q)) : Rule :=
  ⟨q, edge b q, edge b (fun u v => q u v-v), hq, edge_meas b hq, edge_meas b (hq.sub measurable_snd)⟩

/-- Gapwise a.e. quantile ordering extends to every supported gap under (M). -/
private theorem mark_order {b : Boundary} {q : ℝ → ℝ → ℝ}
    (hl : ∀ u ∈ Ioo (0:ℝ) 1, LipschitzOnWith 1 (q u) b.I)
    (ho : ∀ᵐ v ∂b.diffLaw, MonotoneOn (fun u => q u v) (Ioo 0 1)) :
    ∀ v ∈ b.I, MonotoneOn (fun u => q u v) (Ioo 0 1) := by
  intro v hv u hu w hw huw
  by_contra! hbad
  let ε := (q u v - q w v) / 3
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨t, ht, htI, htord⟩ := ((frequently_ae_mem_iff.mpr (hv ε hε).ne').and_eventually
    ((ae_I b).and ho)).exists
  have hu' := (hl u hu).dist_le_mul t htI v hv
  have hw' := (hl w hw).dist_le_mul t htI v hv
  have ht' : dist t v < ε := ht
  rw [Real.dist_eq] at ht'
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, abs_le] at hu' hw'
  have hor := htord hu hw huw
  dsimp [ε] at ht'
  linarith [hu'.1,hw'.2]

/-- The two infima in (edges), on the open interval of uniform marks. -/
theorem rule_edges_eq {b : Boundary} {q : ℝ → ℝ → ℝ} (hq : Measurable (Function.uncurry q))
    {u : ℝ} (hl : LipschitzOnWith 1 (q u) b.I) :
    (ruleOfQuantile b q hq).a u = sInf (q u '' b.I) ∧
    (ruleOfQuantile b q hq).b u = sInf ((fun v => q u v-v) '' b.I) :=
  ⟨edge_eq hl.continuousOn, edge_eq (f := fun t v => q t v-v) (u := u)
    (hl.continuousOn.sub continuous_id.continuousOn)⟩

open Classical in
/-- The exponential cost in Theorem 1.1. An unbounded-below edge set has
infimum minus infinity, so its cost is infinite for every positive rate. -/
def edgeCost (b : Boundary) (q : ℝ → ℝ → ℝ) (c u : ℝ) : ℝ≥0∞ :=
  let A := q u '' b.I
  let B := (fun v => q u v - v) '' b.I
  if BddBelow A ∧ BddBelow B then
    ENNReal.ofReal (Real.exp (c * (|sInf A| + |sInf B|)))
  else ⊤

/-- Finiteness of the actual exponential moment, before real-valued edge
representatives have been chosen. -/
def EdgeMoment (b : Boundary) (q : ℝ → ℝ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ AEMeasurable (edgeCost b q c) Boundary.uniform ∧
    (∫⁻ u, edgeCost b q c u ∂Boundary.uniform) < ⊤

/-- The single extended moment gives exactly the two conditions needed to
use real-valued infima. In particular a default real infimum cannot hide
an infinite edge score on a set of positive measure. -/
theorem edgeMoment_iff (b : Boundary) (q : ℝ → ℝ → ℝ) :
    EdgeMoment b q ↔
      (∀ᵐ u ∂Boundary.uniform, BddBelow (q u '' b.I) ∧
        BddBelow ((fun v => q u v - v) '' b.I)) ∧
      ∃ c : ℝ, 0 < c ∧ Integrable (fun u => Real.exp (c *
        (|sInf (q u '' b.I)| + |sInf ((fun v => q u v - v) '' b.I)|))) Boundary.uniform := by
  constructor
  · rintro ⟨c,hc,hm,hf⟩
    have hfin : ∀ᵐ u ∂Boundary.uniform, BddBelow (q u '' b.I) ∧
        BddBelow ((fun v => q u v - v) '' b.I) := by
      filter_upwards [ae_lt_top' hm hf.ne] with u hu
      by_contra hn
      simp [edgeCost, hn] at hu
    refine ⟨hfin, c, hc, (integrable_toReal_of_lintegral_ne_top hm hf.ne).congr ?_⟩
    filter_upwards [hfin] with u hu
    simp [edgeCost, hu, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  · rintro ⟨hfin,c,hc,h⟩
    let f := fun u => Real.exp (c *
      (|sInf (q u '' b.I)| + |sInf ((fun v => q u v - v) '' b.I)|))
    have he : (fun u => ENNReal.ofReal (f u)) =ᵐ[Boundary.uniform] edgeCost b q c := by
      filter_upwards [hfin] with u hu
      simp [edgeCost, hu, f]
    refine ⟨c, hc, h.aemeasurable.ennreal_ofReal.congr he, ?_⟩
    rw [← lintegral_congr_ae he]
    exact (hasFiniteIntegral_iff_ofReal (f := f)
      (ae_of_all _ fun _ => (Real.exp_pos _).le)).mp h.hasFiniteIntegral

/-- The assumptions of Theorem 1.1 on its chosen quantile version. The
boundary laws and their moments are carried by `b`. The two edge
representatives and their measurability follow from the quantile. -/
theorem pc_of_quantile {b : Boundary} {q : ℝ → ℝ → ℝ} (hq : Measurable (Function.uncurry q))
    (sample : ∀ᵐ v ∂b.diffLaw, Boundary.uniform.map (fun u => q u v) =
      (differenceFirst b).condKernel v)
    (order : ∀ᵐ v ∂b.diffLaw, MonotoneOn (fun u => q u v) (Ioo 0 1))
    (interval : Set.OrdConnected b.I)
    (mono : ∀ u ∈ Ioo (0:ℝ) 1, MonotoneOn (q u) b.I)
    (lip : ∀ u ∈ Ioo (0:ℝ) 1, LipschitzOnWith 1 (q u) b.I)
    (hedge : EdgeMoment b q)
    (polymer : ∃ γ : ℝ, 0 < γ ∧ ∀ u ∈ Ioo (0:ℝ) 1,
      let J := (fun v => Real.exp (γ*v)) '' b.I
      let F := fun x => Real.exp (γ * q u (Real.log x / γ))
      ContinuousOn F J ∧ ConvexOn ℝ J F) : b.PC (ruleOfQuantile b q hq) := by
  obtain ⟨finite, moment⟩ := (edgeMoment_iff b q).mp hedge
  have hU : ∀ᵐ u ∂Boundary.uniform, u ∈ Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have hI : b.I.Nonempty := b.support_nonempty
  refine ⟨⟨sample_of_conditional sample, mark_order lip order⟩, ?_, ?_, interval, ?_, polymer⟩
  · filter_upwards [hU, finite] with u hu hb
    obtain ⟨ha, hd⟩ := rule_edges_eq hq (lip _ hu)
    rw [ha, hd]
    exact ⟨isGLB_csInf (hI.image _) hb.1, isGLB_csInf (hI.image _) hb.2⟩
  · obtain ⟨c,hc,hm⟩ := moment
    refine ⟨c,hc,hm.congr ?_⟩
    filter_upwards [hU] with u hu
    obtain ⟨ha,hd⟩ := rule_edges_eq hq (lip _ hu)
    rw [ha,hd]
  · intro u hu v hv w hw hvw
    refine ⟨sub_nonneg.mpr (mono _ hu hv hw hvw), ?_⟩
    change q u w - q u v ≤ w - v
    have hb := (lip _ hu).dist_le_mul w hw v hv
    simpa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hvw),
      abs_of_nonneg (sub_nonneg.mpr (mono _ hu hv hw hvw))] using hb

/-- A common set of marks works for every supported incoming gap. -/
theorem supported_outputs {b : Boundary} {r : Rule} (h : b.PC r) :
    ∀ᵐ u ∂Boundary.uniform, ∀ v ∈ b.I, Pairs b r u v := by
  filter_upwards [show ∀ᵐ u ∂Boundary.uniform, u ∈ Ioo (0:ℝ) 1 from
    ae_restrict_mem measurableSet_Ioo, pair_ae h] with u hu hs
  exact pair_all h hu hs

/-- The project joint-law identity and the paper's conditional sampling law
are equivalent. The ordering in the uniform mark is a separate condition. -/
theorem sample_iff_conditional {b : Boundary} {r : Rule} :
    (b.diffLaw.prod Boundary.uniform).map (Boundary.draw r) = differenceFirst b ↔
      ∀ᵐ v ∂b.diffLaw, Boundary.uniform.map (fun u => r.θ u v) =
        (differenceFirst b).condKernel v := by
  refine ⟨?_, sample_of_conditional⟩
  intro hs
  let : IsFiniteMeasure Boundary.uniform := by
    unfold Boundary.uniform
    infer_instance
  let : SFinite b.diffLaw := by unfold Boundary.diffLaw Boundary.incoming; infer_instance
  let g := fun p : ℝ × ℝ => r.θ p.2 p.1
  have hg : Measurable g := r.hθ.comp (measurable_snd.prodMk measurable_fst)
  let κ : ProbabilityTheory.Kernel ℝ ℝ :=
    (ProbabilityTheory.Kernel.id.prod (ProbabilityTheory.Kernel.const ℝ Boundary.uniform)).map g
  have he (v : ℝ) : κ v = Boundary.uniform.map (fun u => r.θ u v) := by
    unfold κ
    rw [ProbabilityTheory.Kernel.map_apply _ hg,
      ProbabilityTheory.Kernel.prod_apply, ProbabilityTheory.Kernel.id_apply,
      ProbabilityTheory.Kernel.const_apply, Measure.dirac_prod,
      Measure.map_map hg measurable_prodMk_left]
    rfl
  have hdis : differenceFirst b = Measure.compProd (differenceFirst b).fst κ := by
    rw [fst_differenceFirst, ← hs]
    have hd : Measurable (Boundary.draw r) := measurable_fst.prodMk hg
    ext T hT
    rw [Measure.compProd_apply hT, Measure.map_apply hd hT, Measure.prod_apply (hd hT)]
    apply lintegral_congr_ae
    filter_upwards with v
    have hr : Measurable (fun u => r.θ u v) := r.hθ.comp (measurable_id.prodMk measurable_const)
    rw [he, Measure.map_apply hr (measurable_prodMk_left hT)]
    rfl
  have hu := eq_condKernel_of_measure_eq_compProd κ hdis
  rw [fst_differenceFirst] at hu
  exact hu.mono fun v hv => (he v).symm.trans hv

/-! ### Edge moments -/

/-- The project edge hypothesis gives every natural moment of the total absolute edge cost. -/
theorem edge_moment {b : Boundary} {r : Rule} (h : b.PC r) (n : ℕ) :
    Integrable (fun u => (|r.a u| + |r.b u|)^n) Boundary.uniform := by
  obtain ⟨c, hc, hint⟩ := h.edgeExp
  apply integrable_pow_of_integrable_exp_mul hc.ne' hint _ n
  have hm : Measurable (fun u => Real.exp (-c * (|r.a u| + |r.b u|))) :=
    Real.measurable_exp.comp (measurable_const.mul
      ((continuous_abs.measurable.comp r.ha).add (continuous_abs.measurable.comp r.hb)))
  apply hint.mono' hm.aestronglyMeasurable
  apply ae_of_all _ fun u => ?_
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_right (by linarith : -c ≤ c) (add_nonneg (abs_nonneg _) (abs_nonneg _))

/-- The manuscript's boundary integrability condition (BI). -/
theorem boundary_integrable {b : Boundary} {r : Rule} (h : b.PC r) :
    Integrable (fun u => (r.a u)^2 + (r.b u)^2) Boundary.uniform := by
  apply (edge_moment h 2).mono' ((r.ha.pow_const 2).add (r.hb.pow_const 2)).aestronglyMeasurable
  apply ae_of_all _ fun u => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  change (r.a u)^2 + (r.b u)^2 ≤ _
  nlinarith only [sq_abs (r.a u), sq_abs (r.b u),
    mul_nonneg (abs_nonneg (r.a u)) (abs_nonneg (r.b u))]

/-! ### Missing parents and point sources -/

/-- The manuscript's height on the full lattice. Bottom is minus infinity. -/
def pointSource (r : Rule) (ω : Noise) (p q : Site) : WithBot ℝ :=
  if p ≤ q then
    ↑(height r ω p (q.1 - p.1 + (q.2 - p.2)).toNat (q.1 - p.1).toNat)
  else ⊥

/-- One step at the arriving site, with west and south arguments in that order. -/
def arrival (r : Rule) (u : ℝ) : WithBot ℝ → WithBot ℝ → WithBot ℝ
  | none, none => ⊥
  | some h, none => ↑(h + r.a u)
  | none, some g => ↑(g + r.b u)
  | some h, some g => ↑(h + r.θ u (g - h))

/-- Equations (edges) and (update), with the source fixed at zero. -/
structure PointSourceEquations (r : Rule) (ω : Noise) (p : Site) (G : Site → WithBot ℝ) : Prop where
  outside : ∀ q, ¬p ≤ q → G q = ⊥
  source : G p = ↑(0 : ℝ)
  step : ∀ q, p ≤ q → q ≠ p → G q = arrival r (ω q) (G (q.1 - 1, q.2)) (G (q.1, q.2 - 1))

private theorem at_layer (r : Rule) (ω : Noise) (p : Site) (t : ℕ) (i : ℤ) :
    pointSource r ω p (point p t i) =
      if 0 ≤ i ∧ i ≤ (t : ℤ) then ↑(height r ω p t i.toNat) else ⊥ := by
  have hre : p ≤ point p t i ↔ 0 ≤ i ∧ i ≤ (t : ℤ) := by
    change (_ ≤ _ ∧ _ ≤ _) ↔ _
    simp only [point]
    omega
  simp only [pointSource, hre]
  simp only [point, add_sub_cancel_left, show i + (p.2 + t - i - p.2) = (t : ℤ) by omega, Int.toNat_natCast]

private theorem layer_arrival (r : Rule) (ω : Noise) (p : Site) (t : ℕ) (i : ℤ)
    (hi : 0 ≤ i ∧ i ≤ (t : ℤ) + 1) :
    pointSource r ω p (point p (t+1) i) = arrival r (ω (point p (t+1) i))
      (pointSource r ω p (point p t (i-1))) (pointSource r ω p (point p t i)) := by
  rw [at_layer, at_layer, at_layer]
  simp only [Nat.cast_add, Nat.cast_one, ite_eq_left hi, height, point]
  by_cases h0 : i = 0
  · subst i
    simp [arrival]
  by_cases htop : i = (t : ℤ) + 1
  · subst i
    simp [arrival, Nat.cast_succ]
  have hwest : 0 ≤ i-1 ∧ i-1 ≤ t := by omega
  have hsouth : 0 ≤ i ∧ i ≤ t := by omega
  have hp : i.toNat ≠ 0 := by omega
  have hm : i.toNat ≠ t+1 := by omega
  have hc : (i.toNat : ℤ) = i := by omega
  simp only [ite_eq_left hwest, ite_eq_left hsouth]
  simp [hp, hm, hc, arrival, show (i-1).toNat = i.toNat-1 by omega]

private theorem represent {p q : Site} (h : p ≤ q) :
    ∃ (t : ℕ) (i : ℤ), (0 ≤ i ∧ i ≤ t) ∧ point p t i = q := by
  refine ⟨(q.1 - p.1 + (q.2 - p.2)).toNat, q.1 - p.1, ?_, ?_⟩
  all_goals have hx := h.1; have hy := h.2
  · constructor <;> omega
  · ext <;> simp only [point] <;> omega

/-- The source omits its mark. All other reachable sites use the common field's arriving mark. -/
theorem pointSource_equations (r : Rule) (ω : Noise) (p : Site) :
    PointSourceEquations r ω p (pointSource r ω p) := by
  refine ⟨fun q h => ite_eq_right h, by simp [pointSource, height], ?_⟩
  intro q hq hne
  obtain ⟨t, i, hi, rfl⟩ := represent hq
  cases t with
  | zero =>
    have he : i = 0 := by omega
    simp [he, point] at hne
  | succ t =>
    convert layer_arrival r ω p t i (by exact_mod_cast hi) using 2 <;> congr 1 <;>
      ext <;> simp only [point, Nat.cast_succ] <;> omega

private theorem parents (p : Site) (t : ℕ) (i : ℤ) :
    let q := point p (t+1) i
    (q.1 - 1, q.2) = point p t (i-1) ∧ (q.1, q.2 - 1) = point p t i := by
  constructor <;> ext <;> simp only [point, Nat.cast_succ] <;> omega

/-- The full-lattice height is uniquely determined by the two edge rules, the
interior update, the outside value and the single zero at the source. -/
theorem PointSourceEquations.eq_pointSource {r : Rule} {ω : Noise} {p : Site}
    {G : Site → WithBot ℝ} (h : PointSourceEquations r ω p G) : G = pointSource r ω p := by
  have hG := pointSource_equations r ω p
  have layer (t : ℕ) : ∀ i : ℤ, G (point p t i) = pointSource r ω p (point p t i) := by
    induction t with
    | zero =>
      intro i
      by_cases hi : i = 0
      · subst i
        simpa [point] using h.source.trans hG.source.symm
      · have ho : ¬p ≤ point p 0 i := by
          change ¬(_ ≤ _ ∧ _ ≤ _)
          simp only [point, Nat.cast_zero]
          omega
        exact (h.outside _ ho).trans (hG.outside _ ho).symm
    | succ t ih =>
      intro i
      by_cases hr : p ≤ point p (t+1) i
      · have hne : point p (t+1) i ≠ p := by
          intro he
          have hx := congrArg Prod.fst he
          have hy := congrArg Prod.snd he
          simp only [point, Nat.cast_succ] at hx hy
          omega
        rw [h.step _ hr hne, hG.step _ hr hne, (parents p t i).1, (parents p t i).2, ih, ih]
      · exact (h.outside _ hr).trans (hG.outside _ hr).symm
  funext q
  by_cases hq : p ≤ q
  · obtain ⟨t, i, _, rfl⟩ := represent hq
    exact layer t i
  · exact (h.outside _ hq).trans (hG.outside _ hq).symm

theorem existsUnique_pointSource (r : Rule) (ω : Noise) (p : Site) :
    ∃! G, PointSourceEquations r ω p G :=
  ⟨pointSource r ω p, pointSource_equations r ω p, fun _ h => h.eq_pointSource⟩

/-- A point score is finite exactly on the coordinatewise forward quadrant. -/
theorem pointSource_ne_bot_iff (r : Rule) (ω : Noise) (p q : Site) :
    pointSource r ω p q ≠ ⊥ ↔ p ≤ q := by
  by_cases h : p ≤ q <;> simp [pointSource, h]

/-- Altering the uniform at the source (or outside its forward cone) cannot
change any height from that source. This includes restarting a path there. -/
theorem pointSource_congr {r : Rule} {ω ω' : Noise} {p : Site}
    (he : ∀ q, p ≤ q → q ≠ p → ω q = ω' q) :
    pointSource r ω p = pointSource r ω' p := by
  have h := pointSource_equations r ω p
  apply PointSourceEquations.eq_pointSource
  refine ⟨h.outside, h.source, ?_⟩
  intro q hq hne
  rw [← he q hq hne]
  exact h.step q hq hne

/-- The interpolation grid centers the finite height and fills an infeasible
pair with real zero. The unscaled variational height at that pair stays bottom. -/
theorem grid_from_pointSource (r : Rule) (c : Scales) (n : ℕ) (ω : Noise) (k i l j : ℤ) :
    grid r c n ω k i l j =
      match pointSource r ω (i,k-i) (j,l-j) with
      | none => 0
      | some g => (g - (c.mx * ((j-i : ℤ):ℝ) + c.my * ((l-j-(k-i) : ℤ):ℝ))) / vertical c n := by
  have hre : ((i, k-i) : Site) ≤ (j, l-j) ↔ i ≤ j ∧ k-i ≤ l-j := Iff.rfl
  simp only [grid, pointSource, hre]
  by_cases h : i ≤ j ∧ k-i ≤ l-j
  · simp only [ite_eq_left h, show j-i + (l-j-(k-i)) = l-k by omega]
  · simp only [ite_eq_right h]

/-! ### A common environment for every lattice pair -/

section
variable {Ω : Type} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω) (U : Site → Ω → ℝ)

/-- Push forward a realization of the paper's iid marks on any probability
space. No separate probability space is chosen for different sources. -/
def environmentOfMarks (hm : ∀ q, Measurable (U q)) (hi : iIndepFun U (P : Measure Ω))
    (hu : ∀ q, (P : Measure Ω).map (U q) = Boundary.uniform) : Environment where
  law := P.map (fun ω q => U q ω)
  independent := by
    let V := fun ω q => U q ω
    have hv : Measurable V := Measurable.of_eval hm
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun q => measurable_pi_apply q)]
    rw [ProbabilityMeasure.toMeasure_map]
    change ((P : Measure Ω).map V).map id = _
    rw [Measure.map_id]
    refine (hi.map_fun_eq_infinitePi_map hm).trans ?_
    congrm Measure.infinitePi fun q => ?_
    exact (Measure.map_map (measurable_pi_apply q) hv).symm
  uniform := by
    intro q
    exact (Measure.map_map (measurable_pi_apply q) (Measurable.of_eval hm)).trans (hu q)

theorem field_law_of_marks (hm : ∀ q, Measurable (U q)) (hi : iIndepFun U (P : Measure Ω))
    (hu : ∀ q, (P : Measure Ω).map (U q) = Boundary.uniform) (r : Rule) (c : Scales) (n : ℕ) :
    laws r c (environmentOfMarks P U hm hi hu) n =
      P.map (fun ω => field r c n (fun q => U q ω)) :=
  Subtype.ext (Measure.map_map (field_meas r c n) (Measurable.of_eval hm))

end

theorem environment_law (e : Environment) :
    (e.law : Measure Noise) = Measure.infinitePi (fun _ : Site => Boundary.uniform) := by
  have he := e.independent.map_fun_eq_infinitePi_map (fun q => measurable_pi_apply q)
  change (e.law : Measure Noise).map id = _ at he
  rw [Measure.map_id] at he
  simp_rw [e.uniform] at he
  exact he

/-- All arrivals, all supported gaps and all point sources share one full
measure event. This uses the support propagation in `KSZ.Lower`. -/
theorem valid_simultaneously {b : Boundary} {r : Rule} (e : Environment) (h : b.PC r) :
    ∀ᵐ ω ∂(e.law : Measure Noise), Marks b r ω ∧ Gradients b r ω ∧
      (∀ q : Site, ∀ v ∈ b.I, Pairs b r (ω q) v) ∧
      ∀ p : Site, PointSourceEquations r ω p (pointSource r ω p) := by
  have hall : ∀ᵐ ω ∂(e.law : Measure Noise), ∀ q : Site, ∀ v ∈ b.I, Pairs b r (ω q) v := by
    apply ae_all_iff.mpr
    intro q
    have hm : Measurable (fun ω : Noise => ω q) := measurable_pi_apply q
    refine ae_of_ae_map (p := fun u => ∀ v ∈ b.I, Pairs b r u v) hm.aemeasurable ?_
    rw [e.uniform]
    exact supported_outputs h
  filter_upwards [marks_ae b r e h, valid_of_PC b r e h, hall] with ω hm hg ha
  exact ⟨hm, hg, ha, pointSource_equations r ω⟩

/-! ### Independence of the extension outside the support -/

private theorem same_heights {b : Boundary} {r r' : Rule} {ω : Noise}
    (hg : Gradients b r ω) (hm : Marks b r ω) (hm' : Marks b r' ω)
    (he : ∀ q : Site, EqOn (r.θ (ω q)) (r'.θ (ω q)) b.I)
    (p : Site) (t i : ℕ) (hi : i ≤ t) :
    height r ω p t i = height r' ω p t i := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    let q : Site := (p.1 + i, p.2 + ((t+1 : ℕ) : ℤ) - i)
    have ha : r.a (ω q) = r'.a (ω q) := by
      have h := (hm q).2.1
      rw [Set.image_congr (he q)] at h
      exact h.unique (hm' q).2.1
    have hb : r.b (ω q) = r'.b (ω q) := by
      have h := (hm q).2.2
      have he' : EqOn (fun v => r.θ (ω q) v - v) (fun v => r'.θ (ω q) v - v) b.I :=
        fun _ hv => congrArg (fun x => x - _) (he q hv)
      rw [Set.image_congr he'] at h
      exact h.unique (hm' q).2.2
    rw [height, height]
    by_cases h0 : i = 0
    · simp only [ite_eq_left h0]
      exact congrArg₂ (· + ·) (ih 0 (Nat.zero_le _)) hb
    by_cases ht : i = t + 1
    · simp only [ite_eq_right h0, ite_eq_left ht]
      exact congrArg₂ (· + ·) (ih t le_rfl) ha
    simp only [ite_eq_right h0, ite_eq_right ht]
    have hgap := he q (hg p t i (by omega) (by omega))
    dsimp only [q] at hgap
    rw [hgap, ih (i-1) (by omega), ih i (by omega)]

/-- Agreement on supported gaps for almost every mark suffices for simultaneous
agreement at every source, every endpoint and every interpolation scale. -/
theorem version_independence {b : Boundary} {r r' : Rule} (e : Environment)
    (h : b.PC r) (h' : b.PC r')
    (he : ∀ᵐ u ∂Boundary.uniform, EqOn (r.θ u) (r'.θ u) b.I) :
    ∀ᵐ ω ∂(e.law : Measure Noise), pointSource r ω = pointSource r' ω ∧
      ∀ c n, field r c n ω = field r' c n ω := by
  have hall : ∀ᵐ ω ∂(e.law : Measure Noise), ∀ q, EqOn (r.θ (ω q)) (r'.θ (ω q)) b.I := by
    apply ae_all_iff.mpr
    intro q
    have hm : Measurable (fun ω : Noise => ω q) := measurable_pi_apply q
    refine ae_of_ae_map (p := fun u => EqOn (r.θ u) (r'.θ u) b.I) hm.aemeasurable ?_
    rw [e.uniform]
    exact he
  filter_upwards [hall, marks_ae b r e h, marks_ae b r' e h', valid_of_PC b r e h]
    with ω heq hm hm' hg
  have hp : pointSource r ω = pointSource r' ω := by
    funext p q
    by_cases hle : p ≤ q
    · simp only [pointSource, ite_eq_left hle]
      have h₂ := hle.2
      rw [same_heights hg hm hm' heq p _ _ (by omega)]
    · simp only [pointSource, ite_eq_right hle]
  refine ⟨hp, fun c n => ?_⟩
  have hgrid : grid r c n ω = grid r' c n ω := by
    funext k i l j
    rw [grid_from_pointSource, grid_from_pointSource, hp]
  ext d
  simp only [field, ContinuousMap.coe_mk, interp, hgrid]

/-! ### Interpolation on compact sets -/

/-- On each compact subset of positive durations, all four interpolation
indices are eventually feasible, uniformly over both endpoints. Each station
is measured in the moving frame of its own rounded time layer. -/
theorem compact_feasible (c : Scales) {K : Set Domain} (hK : IsCompact K) :
    ∀ᶠ n in atTop, ∀ p ∈ K, ∀ k l i j : ℤ,
      |(k : ℝ) - N n * p.val.1.1| ≤ 1 → |(l : ℝ) - N n * p.val.2.1| ≤ 1 →
      |(i : ℝ) - station c n k p.val.1.2| ≤ 1 → |(j : ℝ) - station c n l p.val.2.2| ≤ 1 →
      k < l ∧ i ≤ j ∧ k-i ≤ l-j := by
  have hgap : Continuous (fun p : Domain => p.val.2.1 - p.val.1.1) := by fun_prop
  have hpos (p : Domain) (_ : p ∈ K) : 0 < p.val.2.1 - p.val.1.1 := sub_pos.mpr p.property
  obtain ⟨b, hb, hsep⟩ := hK.exists_forall_le' hgap.continuousOn hpos
  have hspace : Continuous (fun p : Domain => max |p.val.1.2| |p.val.2.2|) := by fun_prop
  obtain ⟨R, hR⟩ := hK.bddAbove_image hspace.continuousOn
  filter_upwards [feasible_window c hb R] with n hn p hp
  have hs := hR (mem_image_of_mem _ hp)
  exact hn _ _ _ _ (hsep p hp) ((le_max_left _ _).trans hs) ((le_max_right _ _).trans hs)

/-- Interpolate arbitrary real entries in the same order and moving grids
as the model field. In particular `interpolateGrid c n (grid r c n ω) p`
is definitionally `field r c n ω p`. -/
def interpolateGrid (c : Scales) (n : ℕ) (g : ℤ → ℤ → ℤ → ℤ → ℝ) (p : Domain) : ℝ :=
  lin (fun k => lin (fun l => lin (fun i => lin (fun j => g k i l j)
    (station c n l p.val.2.2)) (station c n k p.val.1.2)) (N n * p.val.2.1)) (N n * p.val.1.1)

private theorem lin_congr_near {f g : ℤ → ℝ} {x : ℝ}
    (h : ∀ i : ℤ, |(i : ℝ) - x| ≤ 1 → f i = g i) : lin f x = lin g x := by
  have h0 := Int.floor_le x
  have h1 := Int.lt_floor_add_one x
  have ha : |(⌊x⌋ : ℝ) - x| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hb : |((⌊x⌋+1 : ℤ) : ℝ) - x| ≤ 1 := by
    rw [Int.cast_add, Int.cast_one, abs_le]
    constructor <;> linarith
  simp only [lin, h _ ha, h _ hb]

/-- Any change to the placeholder heights outside reachability leaves the
interpolated field exactly unchanged on a given compact set for large n.
The threshold is uniform in the rule, the noise and all replacement values. -/
theorem compact_interp_congr (c : Scales) {K : Set Domain} (hK : IsCompact K) :
    ∀ᶠ n in atTop, ∀ (r : Rule) (ω : Noise) (g : ℤ → ℤ → ℤ → ℤ → ℝ),
      (∀ k i l j, i ≤ j → k-i ≤ l-j → g k i l j = grid r c n ω k i l j) →
      ∀ p ∈ K, interpolateGrid c n g p = field r c n ω p := by
  filter_upwards [compact_feasible c hK] with n hn r ω g hg p hp
  change interpolateGrid c n g p = interpolateGrid c n (grid r c n ω) p
  unfold interpolateGrid
  exact lin_congr_near fun k hk => lin_congr_near fun l hl => lin_congr_near fun i hi =>
    lin_congr_near fun j hj =>
      let h := hn p hp k l i j hk hl hi hj
      hg k i l j h.2.1 h.2.2

/-! ### The plane and constants at any interior tilt -/

/-- The two log moment generating functions in §1.2. -/
def K (μ : ProbabilityMeasure ℝ) : ℝ → ℝ := cgf id (μ : Measure ℝ)

def varianceSum (b : Boundary) (s : ℝ) : ℝ :=
  iteratedDeriv 2 (K b.μ) s + iteratedDeriv 2 (K b.ν) (-s)

def speed (b : Boundary) (s : ℝ) : ℝ :=
  iteratedDeriv 2 (K b.ν) (-s) / varianceSum b s

/-- Both third derivatives have a plus sign. The second is evaluated at -s. -/
def curvature (b : Boundary) (s : ℝ) : ℝ :=
  speed b s * iteratedDeriv 3 (K b.μ) s + (1 - speed b s) * iteratedDeriv 3 (K b.ν) (-s)

def plane (b : Boundary) (s : ℝ) (p : Site) : ℝ :=
  (p.1 : ℝ) * deriv (K b.μ) s + (p.2 : ℝ) * deriv (K b.ν) (-s)

/-- All constants used in the grid, expressed in the original laws. -/
def Matches (b : Boundary) (s : ℝ) (c : Scales) : Prop :=
  c.mx = deriv (K b.μ) s ∧ c.my = deriv (K b.ν) (-s) ∧ c.v = speed b s ∧
  c.α = (curvature b s / 2) ^ (1 / 3 : ℝ) ∧ c.β = 2 * c.α^2 / varianceSum b s

theorem tilt_constants {b : Boundary} {r : Rule} (h : b.PC r) {s : ℝ} (hs : b.TiltDomain s) :
    0 < curvature b s ∧ Matches b s ((b.tilt hs).pcScales (h.tilt hs)) := by
  have hS : varianceSum b s = (b.tilt hs).S := by
    rw [varianceSum, K, K, ← tiltVar_eq_cgf hs.1, ← tiltVar_eq_cgf hs.2]
    rfl
  have hv : speed b s = (b.tilt hs).v := by
    rw [speed, hS, K, ← tiltVar_eq_cgf hs.2]
    rfl
  have hd : curvature b s = (b.tilt hs).D := by
    rw [curvature, hv, K, K, ← tiltThird_eq_cgf hs.1, ← tiltThird_eq_cgf hs.2]
    rfl
  rw [hd]
  refine ⟨(h.tilt hs).D_pos, ?_, ?_, hv.symm, ?_, ?_⟩
  · rw [K, ← tiltMean_eq_cgf hs.1]
    simp only [tiltMoment, pow_one]
    rfl
  · rw [K, ← tiltMean_eq_cgf hs.2]
    simp only [tiltMoment, pow_one]
    rfl
  · rw [hd]
    rfl
  · rw [hS]
    rfl

theorem base_constants {b : Boundary} {r : Rule} (h : b.PC r) :
    0 < curvature b 0 ∧ Matches b 0 (b.pcScales h) := by
  have eq : b.tilt b.tiltDomain_zero = b := by
    cases b
    simp [Boundary.tilt]
    rfl
  have ht := tilt_constants h b.tiltDomain_zero
  have he (d : Boundary) (hd : d.PC r) (heq : d = b) : d.pcScales hd = b.pcScales h := by
    subst d
    rfl
  rwa [he _ _ eq] at ht

/-- Site coordinates from equation (scaling), at scale N = n+1. -/
def location (c : Scales) (n : ℕ) (p : Site) : ℝ × ℝ :=
  (((p.1 + p.2 : ℤ) : ℝ) / ((n : ℝ) + 1),
    ((p.1 : ℝ) - c.v * ((p.1 + p.2 : ℤ) : ℝ)) / (c.β * ((n : ℝ) + 1)^(2/3 : ℝ)))

/-- The two stations use their own layers. Only the interpolation grid turns
an unreachable pair into a real zero. -/
theorem scaled_at_sites (r : Rule) (ω : Noise) {b : Boundary} {s : ℝ} {c : Scales}
    (hc : Matches b s c) (n : ℕ) (p q : Site) :
    interp r c n ω (location c n p).1 (location c n p).2
      (location c n q).1 (location c n q).2 =
      match pointSource r ω p q with
      | none => 0
      | some g => (g - plane b s (q-p)) / (c.α * ((n : ℝ) + 1)^(1/3 : ℝ)) := by
  obtain ⟨i,k⟩ := p
  obtain ⟨j,l⟩ := q
  refine (at_grid r c n ω (i+k) i (j+l) j).trans ?_
  rw [grid_from_pointSource, add_sub_cancel_left, add_sub_cancel_left, hc.1, hc.2.1]
  simp only [plane, Prod.fst_sub, Prod.snd_sub, mul_comm (deriv _ _)]
  rfl

end KSZ.Model.Paper

import KSZ.Scales
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Opposite exponential tilts

The change of law for two independent edges factors through their difference.
Weighting the joint sampling identity therefore leaves the sampling function
unchanged. At every interior tilt the new pair is a boundary and the entire
PC condition transfers. In particular this can be applied to the product
invariance theorems for arbitrary finite and infinite layers.
-/

open Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace KSZ.Model

/-- Density of the exponential tilt. Its probabilistic interpretation
requires c in the domain of the moment generating function. -/
def expWeight (μ : Measure ℝ) (c x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (c * x) / mgf id μ c)

def expTilt (μ : Measure ℝ) (c : ℝ) : Measure ℝ := μ.withDensity (expWeight μ c)

theorem measurable_expWeight (μ : Measure ℝ) (c : ℝ) : Measurable (expWeight μ c) := by
  unfold expWeight
  fun_prop

private theorem expWeight_toReal (μ : Measure ℝ) (c x : ℝ) :
    (expWeight μ c x).toReal = Real.exp (c * x) / mgf id μ c :=
  ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le mgf_nonneg)

theorem integral_expTilt (μ : Measure ℝ) (c : ℝ) (f : ℝ → ℝ) :
    (∫ x, f x ∂expTilt μ c) = (∫ x, Real.exp (c * x) * f x ∂μ) / mgf id μ c := by
  rw [expTilt, integral_withDensity_eq_integral_toReal_smul (measurable_expWeight μ c)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_div]
  simp only [expWeight_toReal, smul_eq_mul, div_mul_eq_mul_div]

theorem mgf_expTilt (μ : Measure ℝ) (c t : ℝ) :
    mgf id (expTilt μ c) t = mgf id μ (c + t) / mgf id μ c := by
  rw [mgf, integral_expTilt]
  simp only [mgf, id_eq, add_mul, Real.exp_add]

theorem expTilt_probability {μ : Measure ℝ} [IsProbabilityMeasure μ] {c : ℝ}
    (hc : c ∈ integrableExpSet id μ) : IsProbabilityMeasure (expTilt μ c) := by
  have hi : Integrable (fun x => Real.exp (c * x)) μ := hc
  have hp : 0 < mgf id μ c := mgf_pos hc
  constructor
  rw [expTilt, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  unfold expWeight
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.div_const _)
    (ae_of_all _ fun x => (div_pos (Real.exp_pos (c * x)) hp).le), integral_div]
  change ENNReal.ofReal (mgf id μ c / mgf id μ c) = 1
  rw [div_self hp.ne', ENNReal.ofReal_one]

theorem expTilt_equiv {μ : Measure ℝ} [IsProbabilityMeasure μ] {c : ℝ}
    (hc : c ∈ integrableExpSet id μ) : μ ≪ expTilt μ c ∧ expTilt μ c ≪ μ := by
  have hp : 0 < mgf id μ c := mgf_pos hc
  exact ⟨withDensity_absolutelyContinuous' (measurable_expWeight μ c).aemeasurable
    (ae_of_all _ fun _ => (ENNReal.ofReal_pos.mpr (div_pos (Real.exp_pos _) hp)).ne'),
    withDensity_absolutelyContinuous _ _⟩

/-- In the interior of the original domain the tilted law still has
exponential moments in a neighborhood of zero. -/
theorem expTilt_interior {μ : Measure ℝ} {c : ℝ}
    (hc : c ∈ interior (integrableExpSet id μ)) :
    0 ∈ interior (integrableExpSet id (expTilt μ c)) := by
  have ht : Tendsto (fun t => c + t) (𝓝 0) (𝓝 c) := by
    have h : Continuous (fun t : ℝ => c + t) := continuous_const.add continuous_id
    simpa using h.tendsto 0
  apply mem_interior_iff_mem_nhds.mpr
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), c + t ∈ integrableExpSet id μ :=
    ht.eventually (mem_interior_iff_mem_nhds.mp hc)
  refine he.mono fun t h => ?_
  change Integrable (fun x => Real.exp (t * x)) (μ.withDensity (expWeight μ c))
  rw [integrable_withDensity_iff_integrable_smul' (measurable_expWeight μ c)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hi : Integrable (fun x => Real.exp ((c + t) * x)) μ := h
  simpa only [add_mul, Real.exp_add, expWeight_toReal, smul_eq_mul, div_mul_eq_mul_div]
    using hi.div_const (mgf id μ c)

/-- The tilted probability measure is nondegenerate whenever the original
one is. Equivalence of the measures rules out a new deterministic law. -/
theorem expTilt_variance_pos {μ : Measure ℝ} [IsProbabilityMeasure μ] {c : ℝ}
    (hc : c ∈ interior (integrableExpSet id μ)) (hp : 0 < variance id μ) :
    0 < variance id (expTilt μ c) := by
  have hd := interior_subset hc
  let : IsProbabilityMeasure (expTilt μ c) := expTilt_probability hd
  have hLp : MemLp id 2 (expTilt μ c) := by
    simpa using memLp_of_mem_interior_integrableExpSet (expTilt_interior hc) 2
  refine lt_of_le_of_ne (variance_nonneg _ _) ?_
  intro e
  let m := ∫ x, id x ∂expTilt μ c
  have hdet : id =ᵐ[expTilt μ c] fun _ => m :=
    ae_eq_integral_of_variance_eq_zero hLp e.symm
  have hv := variance_congr ((expTilt_equiv hd).1.ae_eq hdet)
  rw [hv, variance_eq_integral measurable_const.aemeasurable] at hp
  simp at hp

/-- A weight that depends only on the image variable can be applied before
or after pushing a measure forward. -/
private theorem map_weight {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {f : X → Y} {w : Y → ℝ≥0∞} (hf : Measurable f) (hw : Measurable w) :
    (μ.withDensity (w ∘ f)).map f = (μ.map f).withDensity w := by
  ext s hs
  rw [Measure.map_apply hf hs, withDensity_apply _ (hf hs), withDensity_apply _ hs,
    Measure.restrict_map hf hs, lintegral_map hw hf]
  rfl

namespace Boundary

variable (b : Boundary)

private theorem diff_meas : Measurable difference := measurable_fst.sub measurable_snd

private theorem exp_difference (c : ℝ) :
    (fun p => Real.exp (c * difference p)) =
      fun p => Real.exp (c * p.1) * Real.exp (-c * p.2) := by
  funext p
  rw [difference, mul_sub, sub_eq_add_neg, Real.exp_add, neg_mul]

/-- Exact factorization of the normalizing constant of the difference tilt. -/
theorem mgf_difference (c : ℝ) :
    mgf id b.diffLaw c = mgf id (b.μ : Measure ℝ) c * mgf id (b.ν : Measure ℝ) (-c) := by
  rw [diffLaw, mgf_id_map diff_meas.aemeasurable, mgf, exp_difference, incoming,
    integral_prod_mul (fun x => Real.exp (c * x)) (fun y => Real.exp (-c * y))]
  rfl

/-- Opposite tilts of the two independent incoming edges are exactly one
tilt of their joint law by their difference. -/
theorem tilt_incoming (c : ℝ) :
    (expTilt (b.μ : Measure ℝ) c).prod (expTilt (b.ν : Measure ℝ) (-c)) =
    b.incoming.withDensity (expWeight b.diffLaw c ∘ difference) := by
  rw [expTilt, expTilt, prod_withDensity (measurable_expWeight _ _) (measurable_expWeight _ _)]
  unfold incoming
  apply congrArg (Measure.withDensity _)
  funext p
  simp only [Function.comp_apply, expWeight, b.mgf_difference]
  rw [← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le mgf_nonneg),
    div_mul_div_comm, congrFun (exp_difference c) p]

/-- The new difference has the marginal obtained by tilting the old one. -/
theorem tilt_diffLaw (c : ℝ) :
    ((expTilt (b.μ : Measure ℝ) c).prod (expTilt (b.ν : Measure ℝ) (-c))).map difference =
      expTilt b.diffLaw c := by
  rw [b.tilt_incoming, map_weight _ diff_meas (measurable_expWeight _ _)]
  rfl

/-- The same mark and the same conditional quantile work at every admissible
tilt. Both sides are weighted by a function of the first coordinate alone. -/
theorem ConditionalQuantile.tilt_sample {b : Boundary} {r : Rule}
    (h : b.ConditionalQuantile r) (c : ℝ) :
    ((expTilt b.diffLaw c).prod uniform).map (draw r) =
      ((expTilt (b.μ : Measure ℝ) c).prod (expTilt (b.ν : Measure ℝ) (-c))).map
        (fun p => (difference p, p.1)) := by
  let : SFinite uniform := by unfold uniform; infer_instance
  have hd : Measurable (draw r) :=
    measurable_fst.prodMk (r.hθ.comp (measurable_snd.prodMk measurable_fst))
  have hg : Measurable (fun p => (difference p, p.1)) := diff_meas.prodMk measurable_fst
  let w : ℝ × ℝ → ℝ≥0∞ := expWeight b.diffLaw c ∘ Prod.fst
  have hw : Measurable w := (measurable_expWeight _ _).comp measurable_fst
  rw [b.tilt_incoming, expTilt, prod_withDensity_left (measurable_expWeight _ _)]
  exact (map_weight (b.diffLaw.prod uniform) hd hw).trans
    ((congrArg (fun m : Measure (ℝ × ℝ) => m.withDensity w) h.sample).trans
      (map_weight b.incoming hg hw).symm)

/-- At an interior tilt the shifted pair itself satisfies all boundary
moment and nondegeneracy assumptions. -/
def TiltDomain (c : ℝ) : Prop :=
  c ∈ interior (integrableExpSet id (b.μ : Measure ℝ)) ∧
  -c ∈ interior (integrableExpSet id (b.ν : Measure ℝ))

theorem tiltDomain_nhds : ∀ᶠ c in 𝓝 (0 : ℝ), b.TiltDomain c := by
  have hn : Tendsto (fun x : ℝ => -x) (𝓝 0) (𝓝 0) := by
    have h : Continuous (fun x : ℝ => -x) := continuous_neg
    simpa using h.tendsto 0
  exact (isOpen_interior.eventually_mem b.hμ).and
    (hn.eventually (isOpen_interior.eventually_mem b.hν))

variable {c : ℝ}

def tilt (hc : b.TiltDomain c) : Boundary where
  μ := ⟨expTilt (b.μ : Measure ℝ) c, expTilt_probability (interior_subset hc.1)⟩
  ν := ⟨expTilt (b.ν : Measure ℝ) (-c), expTilt_probability (interior_subset hc.2)⟩
  hμ := expTilt_interior hc.1
  hν := expTilt_interior hc.2
  hA := expTilt_variance_pos hc.1 b.hA
  hB := expTilt_variance_pos hc.2 b.hB

theorem tilt_diffLaw_eq (hc : b.TiltDomain c) :
    (b.tilt hc).diffLaw = expTilt b.diffLaw c := b.tilt_diffLaw c

/-- The support of the difference does not change because its density is
strictly positive everywhere. This includes any atoms at the endpoints. -/
theorem tilt_I (hc : b.TiltDomain c) : (b.tilt hc).I = b.I := by
  have hp : 0 < mgf id b.diffLaw c := by
    rw [b.mgf_difference]
    exact mul_pos (mgf_pos (interior_subset hc.1)) (mgf_pos (interior_subset hc.2))
  have h₁ : b.diffLaw ≪ (b.tilt hc).diffLaw := by
    rw [b.tilt_diffLaw_eq hc]
    exact withDensity_absolutelyContinuous' (measurable_expWeight _ _).aemeasurable
      (ae_of_all _ fun _ => (ENNReal.ofReal_pos.mpr (div_pos (Real.exp_pos _) hp)).ne')
  have h₂ : (b.tilt hc).diffLaw ≪ b.diffLaw := by
    rw [b.tilt_diffLaw_eq hc]
    exact withDensity_absolutelyContinuous _ _
  ext x
  constructor
  · intro h ε hε
    exact pos_iff_ne_zero.mpr fun hz => (h ε hε).ne' (h₂ hz)
  · intro h ε hε
    exact pos_iff_ne_zero.mpr fun hz => (h ε hε).ne' (h₁ hz)

theorem ConditionalQuantile.tilt {b : Boundary} {r : Rule}
    (h : b.ConditionalQuantile r) (hc : b.TiltDomain c) :
    (b.tilt hc).ConditionalQuantile r where
  sample := by
    rw [b.tilt_diffLaw_eq hc]
    exact h.tilt_sample c
  ordered := by
    rw [b.tilt_I hc]
    exact h.ordered

/-- Opposite tilts preserve the entire PC condition, with unchanged rule,
edge variables and convexity parameter. -/
theorem PC.tilt {b : Boundary} {r : Rule} (h : b.PC r) (hc : b.TiltDomain c) :
    (b.tilt hc).PC r where
  toConditionalQuantile := h.toConditionalQuantile.tilt hc
  edges := by
    rw [Edges, b.tilt_I hc]
    exact h.edges
  edgeExp := h.edgeExp
  interval := by
    rw [b.tilt_I hc]
    exact h.interval
  monoLip := by
    rw [b.tilt_I hc]
    exact h.monoLip
  convex := by
    rw [b.tilt_I hc]
    exact h.convex

end Boundary
end KSZ.Model

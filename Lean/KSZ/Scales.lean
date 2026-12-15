import KSZ.Model
import KSZ.Core
import Mathlib.Probability.Moments.IntegrableExpMul
import Mathlib.Analysis.Convex.Function
open Filter Topology MeasureTheory ProbabilityTheory

/-!
# Boundary laws, normalization and the conditional-quantile rule

All quantities are evaluated at the working stationary laws. To center at
a different tilt, use its two tilted probability measures as the input.
The proof of the strict sign from (PC) is in Curvature.lean.
-/

noncomputable section
namespace KSZ.Model

/-- Finite exponential moments near zero. -/
def ExpMoments (μ : ProbabilityMeasure ℝ) : Prop :=
  0 ∈ interior (integrableExpSet id (μ : Measure ℝ))

def meanOf (μ : ProbabilityMeasure ℝ) : ℝ := ∫ x, x ∂(μ : Measure ℝ)
def varOf (μ : ProbabilityMeasure ℝ) : ℝ := variance id (μ : Measure ℝ)
def thirdOf (μ : ProbabilityMeasure ℝ) : ℝ := centralMoment id 3 (μ : Measure ℝ)

theorem varOf_eq (μ : ProbabilityMeasure ℝ) :
    varOf μ = ∫ x, (x - meanOf μ)^2 ∂(μ : Measure ℝ) :=
  variance_eq_integral measurable_id.aemeasurable

theorem thirdOf_eq (μ : ProbabilityMeasure ℝ) :
    thirdOf μ = ∫ x, (x - meanOf μ)^3 ∂(μ : Measure ℝ) := rfl

theorem ExpMoments.integrable {μ : ProbabilityMeasure ℝ} (h : ExpMoments μ) :
    Integrable id (μ : Measure ℝ) := by
  change Integrable (fun x : ℝ => x) (μ : Measure ℝ)
  simpa using integrable_pow_of_mem_interior_integrableExpSet h 1

theorem ExpMoments.centered {μ : ProbabilityMeasure ℝ} (h : ExpMoments μ) (n : ℕ) :
    Integrable (fun x => (x - meanOf μ)^n) (μ : Measure ℝ) := by
  have hLp : MemLp id n (μ : Measure ℝ) := by
    simpa using memLp_of_mem_interior_integrableExpSet h n
  have hi := (hLp.sub (memLp_const (meanOf μ))).integrable_norm_pow'
  have hm : Measurable (fun x : ℝ => (x - meanOf μ)^n) :=
    (measurable_id.sub measurable_const).pow_const _
  apply (integrable_norm_iff hm.aestronglyMeasurable).mp
  simpa only [norm_pow, Pi.sub_apply, id_eq] using hi

/-- Positive variances make the velocity interior. The strict sign for the
height scale is derived separately from the local rule. -/
structure Boundary where
  μ : ProbabilityMeasure ℝ
  ν : ProbabilityMeasure ℝ
  hμ : ExpMoments μ
  hν : ExpMoments ν
  hA : 0 < varOf μ
  hB : 0 < varOf ν

namespace Boundary
variable (b : Boundary)

def A : ℝ := varOf b.μ
def B : ℝ := varOf b.ν
def S : ℝ := b.A + b.B
def v : ℝ := b.B / b.S
def C3 : ℝ := thirdOf b.μ / b.A + thirdOf b.ν / b.B
def D : ℝ := b.v * thirdOf b.μ + (1 - b.v) * thirdOf b.ν
def α : ℝ := (b.D / 2) ^ (1 / 3 : ℝ)
def β : ℝ := 2 * b.α^2 / b.S

theorem S_pos : 0 < b.S := add_pos b.hA b.hB

theorem v_interior : 0 < b.v ∧ b.v < 1 := by
  refine ⟨div_pos b.hB b.S_pos, (div_lt_one b.S_pos).mpr ?_⟩
  exact lt_add_of_pos_left _ b.hA

theorem characteristic : b.v * b.A = (1 - b.v) * b.B := by
  have hs := b.S_pos.ne'
  unfold v
  field_simp
  unfold S
  ring

theorem D_eq : b.D = b.A * b.B * b.C3 / b.S := by
  have hs := b.S_pos.ne'
  have ha : b.A ≠ 0 := b.hA.ne'
  have hb : b.B ≠ 0 := b.hB.ne'
  unfold D C3 v
  field_simp
  unfold S
  ring

variable (hsign : 0 < b.C3)
include hsign

theorem D_pos : 0 < b.D := by
  rw [b.D_eq]
  exact div_pos (mul_pos (mul_pos b.hA b.hB) hsign) b.S_pos

theorem α_pos : 0 < b.α :=
  Real.rpow_pos_of_pos (div_pos (b.D_pos hsign) (by norm_num)) _

theorem β_pos : 0 < b.β :=
  div_pos (mul_pos (by norm_num) (pow_pos (b.α_pos hsign) _)) b.S_pos

theorem α_cube : b.α^3 = b.D / 2 := by
  unfold α
  rw [← Real.rpow_mul_natCast (div_pos (b.D_pos hsign) (by norm_num : (0 : ℝ) < 2)).le]
  norm_num

omit hsign in
theorem S_mul_β : b.S * b.β = 2 * b.α^2 :=
  mul_div_cancel₀ _ b.S_pos.ne'

/-- The constants used by the actual grid, interpolation and field laws. -/
def scales : Scales where
  mx := meanOf b.μ
  my := meanOf b.ν
  v := b.v
  α := b.α
  β := b.β
  hv := b.v_interior
  ha := (b.α_pos hsign)
  hb := (b.β_pos hsign)

/-- Stationary variance, unit parabola, and mean evolution at a tilted slope. -/
theorem normalized (θ t : ℝ) :
    b.S * (b.scales hsign).β / (b.scales hsign).α^2 = 2 ∧
    b.S^2 * (b.scales hsign).β^2 / (2 * b.D * (b.scales hsign).α) = 1 ∧
    t * b.D * θ^2 / (2 * (b.scales hsign).α) =
      t * (b.S * (b.scales hsign).β * θ / (b.scales hsign).α)^2 / 4 :=
  KSZ.normalization (b.α_pos hsign) (b.α_cube hsign) b.S_mul_β θ t

omit hsign

/-- Incoming pair distribution and the law of its difference. -/
def incoming : Measure (ℝ × ℝ) := (b.μ : Measure ℝ).prod (b.ν : Measure ℝ)
def difference (p : ℝ × ℝ) : ℝ := p.1 - p.2
def diffLaw : Measure ℝ := b.incoming.map difference

/-- The closed support of the difference law, expressed using metric balls. -/
def I : Set ℝ := {v | ∀ ε > 0, 0 < b.diffLaw (Metric.ball v ε)}

def uniform : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioo 0 1)

def draw (r : Rule) (p : ℝ × ℝ) : ℝ × ℝ := (p.1, r.θ p.2 p.1)

/-- Conditional sampling in joint-law form. The first coordinate is the
given difference and the second coordinate is the newly sampled X.
Monotonicity in the mark fixes the quantile coupling up to null sets. -/
structure ConditionalQuantile (r : Rule) : Prop where
  sample : (b.diffLaw.prod uniform).map (draw r) =
    b.incoming.map (fun p => (difference p, p.1))
  ordered : ∀ v ∈ b.I, MonotoneOn (fun u => r.θ u v) (Set.Ioo 0 1)

/-- Genuine finite infima at the two edges, without any convention for a
real-valued infimum of an unbounded set. -/
def Edges (r : Rule) : Prop :=
  ∀ᵐ u ∂uniform, IsGLB (r.θ u '' b.I) (r.a u) ∧
    IsGLB ((fun v => r.θ u v - v) '' b.I) (r.b u)

/-- The PC theorem's hypotheses on a specified update, including edge tails. -/
structure PC (r : Rule) : Prop extends b.ConditionalQuantile r where
  edges : b.Edges r
  edgeExp : ∃ c : ℝ, 0 < c ∧
    Integrable (fun u => Real.exp (c * (|r.a u| + |r.b u|))) uniform
  interval : Set.OrdConnected b.I
  monoLip : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ v ∈ b.I, ∀ w ∈ b.I, v ≤ w →
    0 ≤ r.θ u w - r.θ u v ∧ r.θ u w - r.θ u v ≤ w-v
  convex : ∃ γ : ℝ, 0 < γ ∧ ∀ u ∈ Set.Ioo (0 : ℝ) 1,
    let J := (fun v => Real.exp (γ*v)) '' b.I
    let F := fun x => Real.exp (γ * r.θ u (Real.log x / γ))
    ContinuousOn F J ∧ ConvexOn ℝ J F

/-- A single corner flip with independent incoming pair and fresh mark. -/
def flip (r : Rule) (p : (ℝ × ℝ) × ℝ) : ℝ × ℝ :=
  let v := difference p.1
  (r.θ p.2 v, r.θ p.2 v - v)

theorem flip_product {r : Rule} (h : b.ConditionalQuantile r) :
    (b.incoming.prod uniform).map (flip r) = b.incoming := by
  let : SFinite uniform := by unfold uniform; infer_instance
  have hm : Measurable difference := measurable_fst.sub measurable_snd
  have hd : Measurable (draw r) :=
    measurable_fst.prodMk (r.hθ.comp (measurable_snd.prodMk measurable_fst))
  let g (p : ℝ × ℝ) : ℝ × ℝ := (p.2, p.2 - p.1)
  have hg : Measurable g := measurable_snd.prodMk (measurable_snd.sub measurable_fst)
  have he : (b.diffLaw.prod uniform).map (draw r) =
      (b.incoming.prod uniform).map (draw r ∘ Prod.map difference id) := by
    have hm' := Measure.map_prod_map b.incoming uniform hm measurable_id
    rw [Measure.map_id] at hm'
    rw [diffLaw, hm', Measure.map_map hd (hm.prodMap measurable_id)]
  have hh := congrArg (Measure.map g) h.sample
  rw [he, Measure.map_map hg (hd.comp (hm.prodMap measurable_id)),
    Measure.map_map hg (hm.prodMk measurable_fst)] at hh
  have hid : g ∘ (fun p => (difference p, p.1)) = id := by
    funext p
    simp [g, difference]
  rw [hid, Measure.map_id] at hh
  exact hh

end Boundary
end KSZ.Model

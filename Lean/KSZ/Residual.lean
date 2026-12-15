import KSZ.Scales
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Support

/-!
# Conditional moments of the boundary residual

The conditional sampling identity recovers the incoming product measure
from a difference and a fresh mark. First compute polynomial moments on
that product, then use Fubini to integrate out the mark. Integrability
at every point of the support follows separately by the Lipschitz bound.
-/

open MeasureTheory Filter
noncomputable section
namespace KSZ.Model.Boundary

variable (b : Boundary) {r : Rule}

local instance : IsProbabilityMeasure uniform where
  measure_univ := by
    rw [uniform, Measure.restrict_apply_univ, Real.volume_Ioo]
    simp

local instance incoming_probability (b : Boundary) : IsProbabilityMeasure b.incoming := by
  unfold incoming
  infer_instance

local instance diff_probability (b : Boundary) : IsProbabilityMeasure b.diffLaw := by
  have hm : Measurable difference := measurable_fst.sub measurable_snd
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr (incoming_probability b)

/-- Conditional average of the sum of the two centered, variance-scaled
coordinates given their difference. -/
def residual (r : Rule) (v : ℝ) : ℝ :=
  ∫ u, ((r.θ u v - meanOf b.μ) / b.A + (r.θ u v - v - meanOf b.ν) / b.B) ∂uniform

private def sampled (r : Rule) (p : ℝ × ℝ) : ℝ × ℝ :=
  (r.θ p.2 p.1, r.θ p.2 p.1 - p.1)

private theorem transported (h : b.PC r) :
    MeasurePreserving (sampled r) (b.diffLaw.prod uniform) b.incoming := by
  have hm : Measurable difference := measurable_fst.sub measurable_snd
  have hd : Measurable (draw r) :=
    measurable_fst.prodMk (r.hθ.comp (measurable_snd.prodMk measurable_fst))
  let g (p : ℝ × ℝ) : ℝ × ℝ := (p.2, p.2 - p.1)
  have hg : Measurable g := measurable_snd.prodMk (measurable_snd.sub measurable_fst)
  have hh := congrArg (Measure.map g) h.sample
  rw [Measure.map_map hg hd, Measure.map_map hg (hm.prodMk measurable_fst)] at hh
  have hid : g ∘ (fun p => (difference p, p.1)) = id := by
    funext p
    simp [g, difference]
  rw [hid, Measure.map_id] at hh
  exact ⟨hg.comp hd, hh⟩

/-- One integrable section, supplied by Fubini, controls every other
section on the support. This includes points of zero mass. -/
theorem theta_integrable (h : b.PC r) (v : ℝ) (hv : v ∈ b.I) :
    Integrable (fun u => r.θ u v) uniform := by
  have hf : Integrable (fun p => p.1) b.incoming :=
    b.hμ.integrable.comp_fst (b.ν : Measure ℝ)
  have hi : Integrable (fun p => r.θ p.2 p.1) (b.diffLaw.prod uniform) :=
    ((b.transported h).integrable_comp hf.aestronglyMeasurable).mpr hf
  have hs : ∀ᵐ w ∂b.diffLaw, w ∈ b.diffLaw.support := Measure.support_mem_ae
  obtain ⟨w, hw, hsw⟩ := (hi.prod_right_ae.and hs).exists
  have hwI : w ∈ b.I := fun ε hε =>
    (Measure.mem_support_iff_forall w).mp hsw _ (Metric.ball_mem_nhds _ hε)
  have hmv : Measurable (fun u => r.θ u v) :=
    r.hθ.comp (measurable_id.prodMk measurable_const)
  apply (hw.abs.add (integrable_const |v-w|)).mono' hmv.aestronglyMeasurable
  filter_upwards [show ∀ᵐ u ∂uniform, u ∈ Set.Ioo (0 : ℝ) 1 from
    ae_restrict_mem measurableSet_Ioo] with u hu
  change ‖r.θ u v‖ ≤ |r.θ u w| + |v-w|
  rw [Real.norm_eq_abs]
  apply abs_le.mpr
  rcases le_total v w with hvw | hwv
  · obtain ⟨h₁, h₂⟩ := h.monoLip u hu v hv w hwI hvw
    constructor <;> linarith [le_abs_self (r.θ u w), neg_le_abs (r.θ u w), neg_le_abs (v-w)]
  · obtain ⟨h₁, h₂⟩ := h.monoLip u hu w hwI v hv hwv
    constructor <;> linarith [le_abs_self (r.θ u w), neg_le_abs (r.θ u w), le_abs_self (v-w)]

/- Retain integrability alongside each moment calculation, including
every use of linearity. -/
private def Expected {X : Type} [MeasurableSpace X] (P : Measure X) (f : X → ℝ) (a : ℝ) : Prop :=
  Integrable f P ∧ (∫ x, f x ∂P) = a

namespace Expected
variable {X : Type} [MeasurableSpace X] {P : Measure X} {f g : X → ℝ} {a c : ℝ}

private theorem add (hf : Expected P f a) (hg : Expected P g c) :
    Expected P (fun x => f x + g x) (a+c) :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2]⟩

private theorem sub (hf : Expected P f a) (hg : Expected P g c) :
    Expected P (fun x => f x - g x) (a-c) :=
  ⟨hf.1.sub hg.1, by rw [integral_sub hf.1 hg.1, hf.2, hg.2]⟩

private theorem scale (hf : Expected P f a) (d : ℝ) :
    Expected P (fun x => f x * d) (a*d) :=
  ⟨hf.1.mul_const d, by rw [integral_mul_const, hf.2]⟩

private theorem div (hf : Expected P f a) (d : ℝ) :
    Expected P (fun x => f x / d) (a/d) :=
  ⟨hf.1.div_const d, by rw [integral_div, hf.2]⟩

private theorem congr (hf : Expected P f a) (hfg : ∀ x, f x = g x) (hac : a = c) :
    Expected P g c := by
  rw [← funext hfg, ← hac]
  exact hf

end Expected

private def central (μ : ProbabilityMeasure ℝ) (i : ℕ) :=
  ∫ x, (x - meanOf μ)^i ∂(μ : Measure ℝ)

private theorem central_zero (μ : ProbabilityMeasure ℝ) : central μ 0 = 1 := by
  simp [central]

private theorem central_one {μ : ProbabilityMeasure ℝ} (h : ExpMoments μ) : central μ 1 = 0 := by
  have hi : Integrable (fun x => x) (μ : Measure ℝ) := h.integrable
  simp only [central, pow_one, integral_sub hi (integrable_const _)]
  simp [meanOf]

private theorem central_two (μ : ProbabilityMeasure ℝ) : central μ 2 = varOf μ :=
  (varOf_eq μ).symm

private theorem central_three (μ : ProbabilityMeasure ℝ) : central μ 3 = thirdOf μ :=
  (thirdOf_eq μ).symm

private def monomial (i j : ℕ) (p : ℝ × ℝ) :=
  (p.1 - meanOf b.μ)^i * (p.2 - meanOf b.ν)^j

private theorem moment (i j : ℕ) :
    Expected b.incoming (b.monomial i j) (central b.μ i * central b.ν j) :=
  ⟨(b.hμ.centered i).mul_prod (b.hν.centered j),
    integral_prod_mul (fun x => (x - meanOf b.μ)^i) (fun y => (y - meanOf b.ν)^j)⟩

private def score (p : ℝ × ℝ) :=
  (p.1 - meanOf b.μ) / b.A + (p.2 - meanOf b.ν) / b.B

private theorem score_zero : Expected b.incoming b.score 0 := by
  apply (((b.moment 1 0).div b.A).add ((b.moment 0 1).div b.B)).congr
  · intro p
    simp [score, monomial]
  · simp [central_one b.hμ, central_one b.hν]

private theorem score_one : Expected b.incoming (fun p => difference p * b.score p) 0 := by
  have hμ := ((b.moment 2 0).sub (b.moment 1 1)).div b.A
  have hν := ((b.moment 1 1).sub (b.moment 0 2)).div b.B
  have hshift := b.score_zero.scale (meanOf b.μ - meanOf b.ν)
  apply ((hμ.add hν).add hshift).congr
  · intro p
    unfold difference score monomial
    ring
  · simp [central_zero, central_one b.hμ, central_one b.hν, central_two, A, B,
      b.hA.ne', b.hB.ne']

private theorem score_two :
    Expected b.incoming (fun p => difference p ^ 2 * b.score p) b.C3 := by
  have hμ := (((b.moment 3 0).sub ((b.moment 2 1).scale 2)).add (b.moment 1 2)).div b.A
  have hν := (((b.moment 2 1).sub ((b.moment 1 2).scale 2)).add (b.moment 0 3)).div b.B
  let m := meanOf b.μ - meanOf b.ν
  apply (((hμ.add hν).add (b.score_one.scale (2*m))).sub (b.score_zero.scale (m^2))).congr
  · intro p
    dsimp [difference, score, monomial, m]
    ring
  · simp [central_zero, central_one b.hμ, central_one b.hν, central_three, C3]

/-- Integrate in the conditional mark after reconstructing the product pair. -/
private theorem condition (h : b.PC r) (p : ℝ → ℝ) {a : ℝ}
    (hp : Expected b.incoming (fun z => p (difference z) * b.score z) a) :
    Expected b.diffLaw (fun v => p v * b.residual r v) a := by
  let f (z : ℝ × ℝ) := p (difference z) * b.score z
  have ht := b.transported h
  have hi : Integrable (f ∘ sampled r) (b.diffLaw.prod uniform) :=
    (ht.integrable_comp hp.1.aestronglyMeasurable).mpr hp.1
  have hm : AEStronglyMeasurable f ((b.diffLaw.prod uniform).map (sampled r)) := by
    rw [ht.map_eq]
    exact hp.1.aestronglyMeasurable
  have hE : Expected b.diffLaw (fun v => ∫ u, f (sampled r (v,u)) ∂uniform) a := by
    refine ⟨hi.integral_prod_left, ?_⟩
    calc
      _ = ∫ z, (f ∘ sampled r) z ∂(b.diffLaw.prod uniform) := (integral_prod _ hi).symm
      _ = ∫ z, f z ∂((b.diffLaw.prod uniform).map (sampled r)) :=
        (integral_map ht.measurable.aemeasurable hm).symm
      _ = a := by rw [ht.map_eq]; exact hp.2
  apply hE.congr _ rfl
  intro v
  unfold residual
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  simp [f, sampled, difference, score]

private theorem residual_zero (h : b.PC r) : Expected b.diffLaw (b.residual r) 0 := by
  have ht := b.condition h (fun _ => 1) (a := 0) (by simpa using b.score_zero)
  simpa using ht

theorem residual_integrable (h : b.PC r) : Integrable (b.residual r) b.diffLaw :=
  (b.residual_zero h).1

theorem mul_residual_integrable (h : b.PC r) :
    Integrable (fun v => v * b.residual r v) b.diffLaw :=
  (b.condition h id b.score_one).1

theorem sq_residual_integrable (h : b.PC r) :
    Integrable (fun v => v^2 * b.residual r v) b.diffLaw :=
  (b.condition h (fun v => v^2) b.score_two).1

theorem integral_residual (h : b.PC r) : (∫ v, b.residual r v ∂b.diffLaw) = 0 :=
  (b.residual_zero h).2

theorem integral_mul_residual (h : b.PC r) : (∫ v, v * b.residual r v ∂b.diffLaw) = 0 :=
  (b.condition h id b.score_one).2

theorem integral_sq_residual (h : b.PC r) : (∫ v, v^2 * b.residual r v ∂b.diffLaw) = b.C3 :=
  (b.condition h (fun v => v^2) b.score_two).2

end KSZ.Model.Boundary


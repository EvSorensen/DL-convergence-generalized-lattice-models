import KSZ.Curvature
import KSZ.Tilts
import Mathlib.Probability.Moments.MGFAnalytic

/-!
# Differentiating the characteristic velocity

The derivative of each tilted variance is the third central moment of
the same tilted law. The two opposite tilts give v'(t) = -D(t)/S(t).
The curvature theorem applies to every such pair, so the characteristic
velocity decreases strictly throughout the common open domain.
-/

open Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace KSZ.Model

def tiltMoment (μ : ProbabilityMeasure ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∫ x, x^n ∂expTilt (μ : Measure ℝ) t

def tiltVar (μ : ProbabilityMeasure ℝ) (t : ℝ) : ℝ :=
  variance id (expTilt (μ : Measure ℝ) t)

def tiltThird (μ : ProbabilityMeasure ℝ) (t : ℝ) : ℝ :=
  centralMoment id 3 (expTilt (μ : Measure ℝ) t)

variable {μ : ProbabilityMeasure ℝ} {t : ℝ}

@[simp] theorem expTilt_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    expTilt μ 0 = μ := by
  have he : expWeight μ 0 = 1 := by
    funext x
    simp [expWeight, mgf]
  rw [expTilt, he]
  simp

theorem tiltMoment_ratio (μ : ProbabilityMeasure ℝ) (n : ℕ) (t : ℝ) :
    tiltMoment μ n t =
      (∫ x, x^n * Real.exp (t*x) ∂(μ : Measure ℝ)) / mgf id (μ : Measure ℝ) t := by
  rw [tiltMoment, integral_expTilt]
  simp only [mul_comm (Real.exp _)]

/-- Differentiating a normalized moment produces its covariance with the
sampled boundary increment. -/
theorem tiltMoment_hasDerivAt (ht : t ∈ interior (integrableExpSet id (μ : Measure ℝ))) (n : ℕ) :
    HasDerivAt (tiltMoment μ n) (tiltMoment μ (n+1) t - tiltMoment μ n t * tiltMoment μ 1 t) t := by
  have hp : 0 < mgf id (μ : Measure ℝ) t :=
    mgf_pos (interior_subset (s := integrableExpSet id (μ : Measure ℝ)) ht)
  have hd := (hasDerivAt_integral_pow_mul_exp_real ht n).div (hasDerivAt_mgf ht) hp.ne'
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall ?_)
  · simp only [tiltMoment_ratio, pow_one, id_eq]
    field_simp
  · intro s
    exact tiltMoment_ratio μ n s

theorem tiltVar_eq (ht : t ∈ interior (integrableExpSet id (μ : Measure ℝ))) :
    tiltVar μ t = tiltMoment μ 2 t - tiltMoment μ 1 t ^ 2 := by
  let : IsProbabilityMeasure (expTilt (μ : Measure ℝ) t) := expTilt_probability (interior_subset ht)
  have hLp : MemLp id 2 (expTilt (μ : Measure ℝ) t) := by
    simpa using memLp_of_mem_interior_integrableExpSet (expTilt_interior ht) 2
  rw [tiltVar, variance_eq_sub hLp]
  simp [tiltMoment]

theorem tiltMean_hasDerivAt (ht : t ∈ interior (integrableExpSet id (μ : Measure ℝ))) :
    HasDerivAt (tiltMoment μ 1) (tiltVar μ t) t := by
  rw [tiltVar_eq ht, pow_two]
  exact tiltMoment_hasDerivAt ht 1

private theorem expand_cube (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (h₁ : Integrable (fun x : ℝ => x) ρ) (h₂ : Integrable (fun x => x^2) ρ)
    (h₃ : Integrable (fun x => x^3) ρ) (a : ℝ) :
    (∫ x, (x-a)^3 ∂ρ) = (∫ x, x^3 ∂ρ) - 3*a * (∫ x, x^2 ∂ρ) +
      3*a^2 * (∫ x, x ∂ρ) - a^3 := by
  have hc : Integrable (fun x => x^3 - 3*a * x^2) ρ := h₃.sub (h₂.const_mul _)
  have hlin := h₁.const_mul (3*a^2)
  have hsum : Integrable (fun x => x^3 - 3*a * x^2 + 3*a^2 * x) ρ := hc.add hlin
  have hpow (x : ℝ) : (x-a)^3 = x^3 - 3*a * x^2 + 3*a^2 * x - a^3 := by ring
  simp only [hpow]
  rw [integral_sub hsum (integrable_const _),
    integral_add hc hlin, integral_sub h₃ (h₂.const_mul _),
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]

theorem tiltThird_eq (ht : t ∈ interior (integrableExpSet id (μ : Measure ℝ))) :
    tiltThird μ t = tiltMoment μ 3 t - 3 * tiltMoment μ 1 t * tiltMoment μ 2 t +
      2 * tiltMoment μ 1 t ^ 3 := by
  let : IsProbabilityMeasure (expTilt (μ : Measure ℝ) t) := expTilt_probability (interior_subset ht)
  let a := ∫ x, x ∂expTilt (μ : Measure ℝ) t
  have hp := integrable_pow_of_mem_interior_integrableExpSet (expTilt_interior ht)
  have h₁ : Integrable (fun x => x) (expTilt (μ : Measure ℝ) t) := by simpa using hp 1
  simp only [tiltThird, centralMoment, Pi.pow_apply, Pi.sub_apply, id_eq]
  rw [expand_cube _ h₁ (hp 2) (hp 3) a]
  have he : tiltMoment μ 1 t = a := by simp only [tiltMoment, pow_one, a]
  rw [he]
  have halg (c d e : ℝ) : c - 3 * d * e + 3*d^2*d - d^3 = c - 3*d*e + 2*d^3 := by ring
  exact halg (tiltMoment μ 3 t) a (tiltMoment μ 2 t)

theorem tiltVar_hasDerivAt (ht : t ∈ interior (integrableExpSet id (μ : Measure ℝ))) :
    HasDerivAt (tiltVar μ) (tiltThird μ t) t := by
  have hd := (tiltMoment_hasDerivAt ht 2).sub ((tiltMoment_hasDerivAt ht 1).pow 2)
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [tiltThird_eq ht]
    norm_num
    ring
  · filter_upwards [isOpen_interior.eventually_mem ht] with s hs
    exact tiltVar_eq (μ := μ) hs

theorem tiltMean_eq_cgf (ht : t ∈ interior (integrableExpSet id (μ : Measure ℝ))) :
    tiltMoment μ 1 t = deriv (cgf id (μ : Measure ℝ)) t := by
  rw [tiltMoment_ratio, deriv_cgf ht]
  simp

theorem tiltVar_eq_cgf (ht : t ∈ interior (integrableExpSet id (μ : Measure ℝ))) :
    tiltVar μ t = iteratedDeriv 2 (cgf id (μ : Measure ℝ)) t := by
  have he : tiltMoment μ 1 =ᶠ[𝓝 t] deriv (cgf id (μ : Measure ℝ)) := by
    filter_upwards [isOpen_interior.eventually_mem ht] with s hs using tiltMean_eq_cgf hs
  rw [← (tiltMean_hasDerivAt ht).deriv, he.deriv_eq, iteratedDeriv_succ, iteratedDeriv_one]

theorem tiltThird_eq_cgf (ht : t ∈ interior (integrableExpSet id (μ : Measure ℝ))) :
    tiltThird μ t = iteratedDeriv 3 (cgf id (μ : Measure ℝ)) t := by
  have he : tiltVar μ =ᶠ[𝓝 t] iteratedDeriv 2 (cgf id (μ : Measure ℝ)) := by
    filter_upwards [isOpen_interior.eventually_mem ht] with s hs using tiltVar_eq_cgf hs
  rw [← (tiltVar_hasDerivAt ht).deriv, he.deriv_eq, iteratedDeriv_succ (n := 2)]

namespace Boundary

variable (b : Boundary)

def velocity (t : ℝ) : ℝ := tiltVar b.ν (-t) / (tiltVar b.μ t + tiltVar b.ν (-t))

theorem velocity_eq (ht : b.TiltDomain t) : b.velocity t = (b.tilt ht).v := rfl

@[simp] theorem velocity_zero : b.velocity 0 = b.v := by
  simp [velocity, tiltVar, v, S, A, B, varOf]

theorem tiltDomain_zero : b.TiltDomain 0 := by
  exact ⟨b.hμ, by rw [neg_zero]; exact b.hν⟩

theorem tiltDomain_convex : Convex ℝ {t | b.TiltDomain t} :=
  (convex_integrableExpSet (X := id) (μ := (b.μ : Measure ℝ))).interior.inter
    (convex_integrableExpSet (X := id) (μ := (b.ν : Measure ℝ))).interior.neg

/-- The velocity derivative at every interior pair of opposite tilts. -/
theorem velocity_hasDerivAt (ht : b.TiltDomain t) :
    HasDerivAt b.velocity (-(b.tilt ht).D / (b.tilt ht).S) t := by
  have ha := tiltVar_hasDerivAt (μ := b.μ) ht.1
  have hb := (tiltVar_hasDerivAt (μ := b.ν) ht.2).comp t (hasDerivAt_neg' t)
  have hs := (b.tilt ht).S_pos
  refine (hb.div (ha.add hb) hs.ne').congr_deriv ?_
  let d := b.tilt ht
  change (thirdOf d.ν * -1 * d.S - d.B * (thirdOf d.μ + thirdOf d.ν * -1)) / d.S^2 =
    -d.D / d.S
  have hs' : 0 < d.S := hs
  unfold D v
  field_simp
  ring

theorem velocity_deriv (ht : b.TiltDomain t) :
    deriv b.velocity t = -(b.tilt ht).D / (b.tilt ht).S :=
  (b.velocity_hasDerivAt ht).deriv

theorem velocity_deriv_zero : deriv b.velocity 0 = -b.D / b.S := by
  rw [b.velocity_deriv b.tiltDomain_zero]
  simp [tilt, D, S, A, B, v, varOf, thirdOf]

theorem PC.velocity_deriv_neg {b : Boundary} {r : Rule} (h : b.PC r) (ht : b.TiltDomain t) :
    deriv b.velocity t < 0 := by
  rw [b.velocity_deriv ht]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (h.tilt ht).D_pos) (b.tilt ht).S_pos

/-- No additional curvature assumption is needed, even away from zero. -/
theorem PC.velocity_strictAntiOn {b : Boundary} {r : Rule} (h : b.PC r) :
    StrictAntiOn b.velocity {t | b.TiltDomain t} := by
  apply strictAntiOn_of_deriv_neg b.tiltDomain_convex
  · exact fun _ ht => (b.velocity_hasDerivAt ht).continuousAt.continuousWithinAt
  · exact fun _ ht => h.velocity_deriv_neg (interior_subset ht)

end Boundary
end KSZ.Model

import KSZ.Outward
import KSZ.BrownianIncrements
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-!
The near-contact term for independent random barriers. The upper-cell
selection uses only the upper barrier. In particular nothing about the
transpose of the candidate is postulated in the correlation argument.
-/
open Filter Topology MeasureTheory
noncomputable section
namespace KSZ

abbrev LocalSample := Profile × Kernel

/-- The Brownian law gives the independent outward representation at
any center, including when the sampled intervals cross the origin. -/
theorem TwoSided.finiteOutward {W : ProfileLaw} (hw : TwoSided W) (x : ℝ) :
    Continuum.FiniteOutward (W : Measure Profile) id x :=
  Continuum.finiteOutward_of_increments (W := W)
    (fun a b ha hd => hw.increments a b ha hd) x

structure CellData where
  D : Set ℝ
  A : Set ℝ
  J : Set ℝ
  x : D
  y : Profile → D
  hA : A.Nonempty
  hJ : J.Nonempty
  ha : A ⊆ D
  hj : J ⊆ D
  input : ProbabilityMeasure LocalSample
  left : ProfileLaw
  right : ProfileLaw
  shift : ProbabilityMeasure ℝ
  Y : LocalSample → ℝ → ℝ
  η : ℝ
  C : ℝ
  hη : 0 ≤ η
  hC : 0 ≤ C
  density : Cell.IntervalBound (shift : Measure ℝ) C
  motion : ∃ W : ProfileLaw, TwoSided W ∧
    (input : Measure LocalSample).map Prod.fst = (W : Measure Profile)

namespace CellData

variable (d : CellData)

/-- The two sampled grids depend only on the first marginal. No
independence between that profile and the auxiliary kernel is needed. -/
theorem increments : Continuum.FiniteOutward (d.input : Measure LocalSample) Prod.fst d.x := by
  obtain ⟨W, hw, hW⟩ := d.motion
  intro n a b
  obtain ⟨p,ps,g,hg,hm,he⟩ := hw.finiteOutward d.x n a b
  have hev (z : ℝ) : Measurable (fun w : Profile => w z) := ContinuousMap.measurable_eval z
  have hs : Measurable (Continuum.sample id d.x a b) :=
    (Measurable.of_eval fun i => (hev (a i)).sub (hev d.x)).prodMk
      (Measurable.of_eval fun i => (hev (b i)).sub (hev d.x))
  refine ⟨p,ps,g,hg,hm,?_⟩
  change (d.input : Measure LocalSample).map (Continuum.sample id d.x a b ∘ Prod.fst) = _
  rw [← Measure.map_map hs measurable_fst, hW, he]

def lo (L : Profile) : ℝ :=
  (d.input : Measure LocalSample).real
    {ω | ∀ z ∈ d.A, L z - L d.x - (ω.1 z - ω.1 d.x) ≤ 13*d.η}

def hi (U : Profile) : ℝ :=
  (d.input : Measure LocalSample).real
    {ω | ∀ z ∈ d.J, U (d.y U) + (ω.1 z - ω.1 d.x) ≤ U z + 12*d.η}

def mass (L U : Profile) (ω : LocalSample) (s : ℝ) : ℝ :=
  Continuum.windowMass d.x (d.y U) L U Prod.fst d.Y d.η ω s

def pay (L U : Profile) : ℝ :=
  ∫ ω, ∫ s, d.mass L U ω s ∂(d.shift : Measure ℝ) ∂(d.input : Measure LocalSample)

def lower : ℝ := ∫ L, d.lo L ∂(d.left : Measure Profile)
def upper : ℝ := ∫ U, d.hi U ∂(d.right : Measure Profile)
def cost : ℝ :=
  ∫ L, ∫ U, d.pay L U ∂(d.right : Measure Profile) ∂(d.left : Measure Profile)

structure Regular : Prop where
  shift : ∀ᵐ L ∂(d.left : Measure Profile), ∀ᵐ U ∂(d.right : Measure Profile),
    (∀ ω, Integrable (d.mass L U ω) (d.shift : Measure ℝ)) ∧
    Integrable (fun ω => ∫ s, d.mass L U ω s ∂(d.shift : Measure ℝ))
      (d.input : Measure LocalSample)
  inner : ∀ᵐ L ∂(d.left : Measure Profile), Integrable (d.pay L) (d.right : Measure Profile)
  outer : Integrable (fun L => ∫ U, d.pay L U ∂(d.right : Measure Profile))
    (d.left : Measure Profile)
  lo : Integrable d.lo (d.left : Measure Profile)
  hi : Integrable d.hi (d.right : Measure Profile)

/-- At independent random barriers, the two factors now involve
different one-barrier marginals. -/
theorem cost_le (h : d.Regular) :
    d.cost ≤ d.lower * d.upper * (169*d.C*d.η^2) := by
  let c := 169*d.C*d.η^2
  have hm (z : ℝ) : Measurable fun ω : LocalSample => ω.1 z :=
    (ContinuousMap.measurable_eval z).comp measurable_fst
  have hcond : ∀ᵐ L ∂(d.left : Measure Profile),
      (∫ U, d.pay L U ∂(d.right : Measure Profile)) ≤ d.lo L * d.upper * c := by
    filter_upwards [h.shift,h.inner] with L hL hiL
    have hp : ∀ᵐ U ∂(d.right : Measure Profile), d.pay L U ≤ d.lo L * d.hi U * c := by
      filter_upwards [hL] with U hU
      exact Continuum.integratedContacts d.x (d.y U) d.Y hm d.increments
        d.A d.J d.hA d.hJ d.ha d.hj L U d.hη d.hC (d.shift : Measure ℝ)
        d.density hU.1 hU.2
    have he := integral_mono_ae hiL ((h.hi.const_mul (d.lo L)).mul_const c) hp
    rw [integral_mul_const,integral_const_mul] at he
    exact he
  have ho := integral_mono_ae h.outer ((h.lo.mul_const d.upper).mul_const c) hcond
  rw [integral_mul_const,integral_mul_const] at ho
  exact ho

theorem upper_pos : 0 ≤ d.upper := integral_nonneg fun _ => measureReal_nonneg

end CellData
end KSZ

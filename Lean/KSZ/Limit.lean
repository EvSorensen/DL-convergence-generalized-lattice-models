import KSZ.Comparison
import KSZ.Wedges
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.BrownianMotion.Basic

/-!
A conditional convergence theorem for laws on the space of continuous
space-time kernels, with the topology of uniform convergence on compacta.
The probability inputs are arguments, not global assumptions.
-/

open Filter Topology TopologicalSpace MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace KSZ

def slab := {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1.1 < p.2.1}
abbrev Domain := ↥slab
instance : LocallyCompactSpace Domain :=
  IsOpen.locallyCompactSpace (isOpen_lt continuous_fst.fst continuous_snd.fst)

abbrev Kernel := C(Domain, ℝ)
abbrev Profile := C(ℝ, ℝ)

scoped instance : MeasurableSpace Kernel := borel Kernel
scoped instance : BorelSpace Kernel := ⟨rfl⟩
scoped instance : MeasurableSpace Profile := borel Profile
scoped instance : BorelSpace Profile := ⟨rfl⟩

abbrev Law := ProbabilityMeasure Kernel
abbrev ProfileLaw := ProbabilityMeasure Profile

/-- Standard Brownian motions run at twice the spatial speed, one on each
side of the origin. -/
def TwoSided (W : ProfileLaw) : Prop :=
  IsBrownianReal (fun (t : ℝ≥0) (b : Profile) => b ((t:ℝ)/2)) (W : Measure Profile) ∧
  IsBrownianReal (fun (t : ℝ≥0) (b : Profile) => b (-(t:ℝ)/2)) (W : Measure Profile) ∧
  IndepFun (fun (b : Profile) (t : ℝ≥0) => b (t:ℝ))
    (fun (b : Profile) (t : ℝ≥0) => b (-(t:ℝ))) (W : Measure Profile)

def drift (c : ℝ) (b : Profile) : Profile :=
  ⟨fun x => b x - |x| + c, (b.continuous.sub continuous_id.abs).add continuous_const⟩

def DominatedBarrier (W lower : ProfileLaw) : Prop :=
  ∃ (c : ℝ) (C : ℝ≥0), ∀ A : Set Profile, MeasurableSet A →
    (lower : Measure Profile) A ≤ C * (W : Measure Profile) (drift c ⁻¹' A)

/-- The random upper profile has the law of minus V. The identification
only uses tests with positive rational durations. -/
structure Test (W : ProfileLaw) where
  t : ℝ
  positive : 0 < t
  L : ProfileLaw
  V : ProfileLaw
  domL : DominatedBarrier W L
  domV : DominatedBarrier W V
  rational : ∃ t' : ℚ, t = (t':ℝ)

abbrev Sample := Kernel × Profile × Profile × Profile

variable {W : ProfileLaw}

/-- Independent samples K, B, L, V. -/
def sampleLaw (μ : Law) (d : Test W) : Measure Sample :=
  (μ : Measure Kernel).prod ((W : Measure Profile).prod
    ((d.L : Measure Profile).prod (d.V : Measure Profile)))

instance (μ : Law) (d : Test W) : IsProbabilityMeasure (sampleLaw μ d) := by
  unfold sampleLaw
  infer_instance

def evolution (K : Kernel) (B : Profile) (t : ℝ) (ht : 0 < t) (y : ℝ) :=
  ⨆ x : ℝ, B x + K ⟨((0,x), (t,y)), ht⟩

def pinGap (d : Test W) (ω : Sample) : ℝ :=
  (⨅ y : ℝ, -ω.2.2.2 y - evolution ω.1 ω.2.1 d.t d.positive y) -
  (⨆ x : ℝ, ω.2.2.1 x - ω.2.1 x)

/-- Integrating out the absolute height gives the admissible interval length. -/
def pairing (μ : Law) (d : Test W) (s : ℝ) : ℝ :=
  ∫ ω, max (pinGap d ω - s) 0 ∂sampleLaw μ d

/-- Explicit bounds prevent the junk-value convention of real infima or
suprema from affecting the pairings. -/
structure RegularPair (μ : Law) (d : Test W) : Prop where
  finite : ∀ᵐ ω ∂sampleLaw μ d,
    (∀ y : ℝ, BddAbove (Set.range (fun x : ℝ =>
      ω.2.1 x + ω.1 ⟨((0,x),(d.t,y)),d.positive⟩))) ∧
    BddBelow (Set.range (fun y : ℝ =>
      -ω.2.2.2 y - evolution ω.1 ω.2.1 d.t d.positive y)) ∧
    BddAbove (Set.range (fun x : ℝ => ω.2.2.1 x - ω.2.1 x))
  integrable : ∀ s : ℝ, Integrable (fun ω => max (pinGap d ω - s) 0) (sampleLaw μ d)

/-- Removing the random shift costs at most the radius of its support. -/
theorem RegularPair.lipschitz {μ : Law} {d : Test W} (h : RegularPair μ d) :
    LipschitzWith 1 (pairing μ d) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  simp only [Real.dist_eq, NNReal.coe_one, one_mul, pairing]
  rw [← integral_sub (h.integrable s) (h.integrable t)]
  refine abs_integral_le_integral_abs.trans ?_
  have hb (ω : Sample) :
      |max (pinGap d ω - s) 0 - max (pinGap d ω - t) 0| ≤ |s-t| := by
    apply (abs_max_sub_max_le_abs _ _ _).trans
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
  have hi := ((h.integrable s).sub (h.integrable t)).abs
  simpa only [integral_const, probReal_univ, one_smul, Pi.sub_apply] using
    integral_mono hi (integrable_const |s-t|) hb

theorem unshift {f : ℝ → ℝ} (hf : LipschitzWith 1 f) (σ : ProbabilityMeasure ℝ)
    {ε : ℝ} (hσ : ∀ᵐ s ∂(σ : Measure ℝ), |s| ≤ ε) :
    |f 0 - (∫ s, f s ∂(σ : Measure ℝ))| ≤ ε := by
  have h : ∀ᵐ s ∂(σ : Measure ℝ), |f 0 - f s| ≤ ε := by
    filter_upwards [hσ] with s hs
    have hd := hf.dist_le_mul 0 s
    simp only [Real.dist_eq, NNReal.coe_one, one_mul, zero_sub, abs_neg] at hd
    exact hd.trans hs
  have hdiff : Integrable (fun s => f 0 - f s) (σ : Measure ℝ) := by
    apply (integrable_const ε).mono'
      (continuous_const.sub hf.continuous).aestronglyMeasurable
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using h
  have hi : Integrable f (σ : Measure ℝ) := by
    have hh := (integrable_const (f 0)).sub hdiff
    simpa only [Pi.sub_def, sub_sub_cancel] using hh
  have h₁ := abs_integral_le_integral_abs.trans
    (integral_mono_ae hdiff.abs (integrable_const ε) h)
  rw [integral_sub (integrable_const _) hi] at h₁
  simpa using h₁

/-- The stochastic part of the short step estimates. The subdivision threshold
can depend on the test and the smoothing law. -/
structure ShortSteps (μ ν : Law) (d : Test W) : Prop where
  left : RegularPair μ d
  right : RegularPair ν d
  estimates : ∀ ε : ℝ, 0 < ε → ∃ σ : ProbabilityMeasure ℝ,
    (∀ᵐ s ∂(σ : Measure ℝ), |s| ≤ ε) ∧
    ∃ M : ℕ, ∀ m ≥ M, Nonempty (Hybrid m (∫ s, pairing μ d s ∂(σ : Measure ℝ))
      (∫ s, pairing ν d s ∂(σ : Measure ℝ)))

theorem ShortSteps.equal {μ ν : Law} {d : Test W} (h : ShortSteps μ ν d) :
    pairing μ d 0 = pairing ν d 0 := by
  apply Comparable.eq
  intro ε hε
  obtain ⟨σ,hσ,hM⟩ := h.estimates ε hε
  exact ⟨_, _, unshift h.left.lipschitz σ hσ, unshift h.right.lipschitz σ hσ, hM⟩

/-- A rational pair of time cuts. -/
structure Times where
  s : ℚ
  t : ℚ
  lt : (s:ℝ) < (t:ℝ)

def Times.sectionAt (q : Times) (K : Kernel) (x y : ℝ) : ℝ :=
  K ⟨(((q.s:ℝ),x), ((q.t:ℝ),y)), q.lt⟩

theorem Times.continuous (q : Times) (K : Kernel) :
    Continuous (Function.uncurry (q.sectionAt K)) := by
  apply K.continuous.comp
  exact ((continuous_const.prodMk continuous_fst).prodMk
    (continuous_const.prodMk continuous_snd)).subtype_mk _

def atRationals (q : Times) (f : ℝ → ℝ) (K : Kernel) (y : ℚ) :=
  profileOut (q.sectionAt K) f (y:ℝ)

abbrev Observable := BoundedContinuousFunction (ℚ → ℝ) ℝ

def expectation (μ : Law) (q : Times) (ψ : Observable) (f : ℝ → ℝ) :=
  ∫ K, ψ (atRationals q f K) ∂(μ : Measure Kernel)

def pinnedLaw (W : ProfileLaw) : Measure (ℝ × Profile) :=
  (volume : Measure ℝ).prod (W : Measure Profile)

def input (b : ℝ × Profile) (x : ℝ) := b.1 + b.2 x

def nearInput (f : ℝ → ℝ) (r : ℝ) (b : ℝ × Profile) : Prop :=
  ∀ x, |input b x - f x| ≤ r * (1 + |x|)

def bounded (f : ℝ → ℝ) : Prop := ∃ m M : ℝ, ∀ x, m ≤ f x ∧ f x ≤ M

/-- Continuity in the weighted norm, required only at bounded inputs.
The parabolic envelope is the one used in the narrow wedge theorem. -/
structure RegularTransition (μ : Law) : Prop where
  upper : ∀ q : Times, ∀ᵐ K ∂(μ : Measure Kernel), ParabolicUpper (q.sectionAt K)
  measurable : ∀ q f, Continuous f → bounded f →
    AEMeasurable (atRationals q f) (μ : Measure Kernel)
  continuous : ∀ q ψ f, Continuous f → bounded f → ∀ ε : ℝ, 0 < ε →
    ∃ r : ℝ, 0 < r ∧ ∀ b, nearInput f r b →
      |expectation μ q ψ f - expectation μ q ψ (input b)| ≤ ε

/-- The recovery inputs isolate the construction of the joint measure and
its disintegration. Only almost-everywhere agreement for random inputs
appears here. -/
structure Recovery (W : ProfileLaw) (μ ν : Law) : Prop where
  left : RegularTransition μ
  right : RegularTransition ν
  support : ∀ f, Continuous f → bounded f → ∀ r, 0 < r →
    pinnedLaw W {b | nearInput f r b} ≠ 0
  disintegrate : (∀ d : Test W, pairing μ d 0 = pairing ν d 0) →
    ∀ q ψ, ∀ᵐ b ∂pinnedLaw W,
      expectation μ q ψ (input b) = expectation ν q ψ (input b)

/-- Upgrade almost-everywhere agreement to arbitrary bounded continuous inputs. -/
theorem Recovery.probes {μ ν : Law} (h : Recovery W μ ν)
    (he : ∀ d : Test W, pairing μ d 0 = pairing ν d 0)
    (q : Times) (ψ : Observable) (f : ℝ → ℝ) (hf : Continuous f) (hb : bounded f) :
    expectation μ q ψ f = expectation ν q ψ f := by
  by_contra hne
  let gap := |expectation μ q ψ f - expectation ν q ψ f|
  have hp : 0 < gap := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨r,hr,ha⟩ := h.left.continuous q ψ f hf hb (gap/3) (by linarith)
  obtain ⟨s,hs,hb'⟩ := h.right.continuous q ψ f hf hb (gap/3) (by linarith)
  apply h.support f hf hb (min r s) (lt_min hr hs)
  apply measure_mono_null _ (ae_iff.mp (h.disintegrate he q ψ))
  intro b hn eq
  have hn' : nearInput f (min r s) b := hn
  have h₁ := ha b (fun x => (hn' x).trans (mul_le_mul_of_nonneg_right
    (min_le_left r s) (by linarith [abs_nonneg x])))
  have h₂ := hb' b (fun x => (hn' x).trans (mul_le_mul_of_nonneg_right
    (min_le_right r s) (by linarith [abs_nonneg x])))
  rw [eq] at h₁
  rw [abs_sub_comm] at h₂
  have htri := abs_sub_le (expectation μ q ψ f)
    (expectation ν q ψ (input b)) (expectation ν q ψ f)
  change gap ≤ _ at htri
  linarith

theorem Recovery.profiles {μ ν : Law} (h : Recovery W μ ν)
    (he : ∀ d : Test W, pairing μ d 0 = pairing ν d 0)
    (q : Times) (f : ℝ → ℝ) (hf : Continuous f) (hb : bounded f) :
    (μ : Measure Kernel).map (atRationals q f) =
      (ν : Measure Kernel).map (atRationals q f) := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro ψ
  rw [integral_map (h.left.measurable q f hf hb) ψ.continuous.aestronglyMeasurable,
    integral_map (h.right.measurable q f hf hb) ψ.continuous.aestronglyMeasurable]
  exact h.probes he q ψ f hf hb

/-- All rational target values jointly, for any one finite initial wedge. -/
def SameWedges (μ ν : Law) : Prop :=
  ∀ (q : Times) (s : Finset ℚ) (hs : s.Nonempty) (a : ℚ → ℚ),
    (μ : Measure Kernel).map (fun K (y : ℚ) =>
      wedgeOut (q.sectionAt K) hs (fun i => (i:ℝ)) (fun i => (a i:ℝ)) (y:ℝ)) =
    (ν : Measure Kernel).map (fun K (y : ℚ) =>
      wedgeOut (q.sectionAt K) hs (fun i => (i:ℝ)) (fun i => (a i:ℝ)) (y:ℝ))

theorem sameWedges {μ ν : Law} (h : ∀ d : Test W, ShortSteps μ ν d)
    (hr : Recovery W μ ν) : SameWedges μ ν := by
  intro q s hs a
  have reg {law : Law} (k : RegularTransition law) :
      ∀ᵐ K ∂(law : Measure Kernel), Continuous (Function.uncurry (q.sectionAt K)) ∧
        ParabolicUpper (q.sectionAt K) := by
    filter_upwards [k.upper q] with K hk using ⟨q.continuous K,hk⟩
  exact narrow_wedge_law (reg hr.left) (reg hr.right) hs
    (fun i => (i:ℝ)) (fun i => (a i:ℝ)) (fun y : ℚ => (y:ℝ))
    (fun f hf hb => ⟨hr.left.measurable q f hf hb, hr.right.measurable q f hf hb,
      hr.profiles (fun d => (h d).equal) q f hf hb⟩)

/-- Conditional weak convergence in the actual compact-open function space.
The sequence is the law of the rescaled fields and DL is the reference law.
The last argument is the common-landscape uniqueness input for limit laws. -/
theorem directedLandscapeConvergence (laws : ℕ → Law) (DL : Law)
    (htight : IsTightMeasureSet {((μ : Law) : Measure Kernel) | μ ∈ Set.range laws})
    (steps : ∀ μ : Law, (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (laws ∘ φ) atTop (𝓝 μ)) →
      ∃ W : ProfileLaw, TwoSided W ∧ (∀ d : Test W, ShortSteps μ DL d) ∧ Recovery W μ DL)
    (characterize : ∀ μ : Law, (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (laws ∘ φ) atTop (𝓝 μ)) →
      SameWedges μ DL → μ = DL) :
    Tendsto laws atTop (𝓝 DL) := by
  have hc := isCompact_closure_of_isTightMeasureSet (S := Set.range laws) htight
  refine hc.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun n => subset_closure (Set.mem_range_self n)) ?_
  intro μ _ hμ
  have hs := hμ.tendsto_subseq
  obtain ⟨W', _, h, hr⟩ := steps μ hs
  exact characterize μ hs (sameWedges h hr)

end KSZ

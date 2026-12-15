import KSZ.Harris
import KSZ.Shift
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Bases

/-!
Continuum limit of the opposite-monotonicity estimate. The two barriers
are fixed, and each may be tested on its own set of spatial locations.
The only distributional input is a finite-dimensional representation by
monotone functions of independent real coordinates. In particular no common
representation as the grids grow is required.
-/

open MeasureTheory Filter Topology TopologicalSpace Set
noncomputable section

namespace KSZ.Continuum

/-- A probability space carrying an order and its proved Harris bound. -/
structure OrderedLaw where
  space : Type
  [meas : MeasurableSpace space]
  [ord : Preorder space]
  law : Measure space
  prob : IsProbabilityMeasure law
  bound : Harris law

attribute [instance] OrderedLaw.meas OrderedLaw.ord OrderedLaw.prob

def one (p : ProbabilityMeasure ℝ) : OrderedLaw where
  space := ℝ
  law := (p : Measure ℝ)
  prob := inferInstance
  bound := harrisReal _

def add (p : ProbabilityMeasure ℝ) (q : OrderedLaw) : OrderedLaw where
  space := ℝ × q.space
  law := (p : Measure ℝ).prod q.law
  prob := inferInstance
  bound := (harrisReal _).prod q.bound

/-- An iterated product of independent real laws. An unused coordinate is
permitted for empty grids and degenerate increments. -/
def independent (p : ProbabilityMeasure ℝ) (ps : List (ProbabilityMeasure ℝ)) : OrderedLaw :=
  ps.foldr add (one p)

abbrev Grid (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Two lists of locations, always using the very same path. -/
def sample (B : Ω → C(ℝ, ℝ)) (x : ℝ) {n : ℕ} (a b : Fin n → ℝ) (ω : Ω) : Grid n :=
  (fun i => B ω (a i) - B ω x, fun i => B ω (b i) - B ω x)

/-- The finite-dimensional hypothesis at x. For Brownian increments the map
g takes partial sums of the outward increments on either side. Repeated or
shared locations cause no problem since the map need not be injective. -/
def FiniteOutward (μ : Measure Ω) (B : Ω → C(ℝ, ℝ)) (x : ℝ) : Prop :=
  ∀ (n : ℕ) (a b : Fin n → ℝ),
    ∃ (p : ProbabilityMeasure ℝ) (ps : List (ProbabilityMeasure ℝ))
      (g : (independent p ps).space → Grid n),
      Measurable g ∧ Monotone g ∧ μ.map (sample B x a b) = (independent p ps).law.map g

/-- Finite-dimensional estimates transported from the product realization.
No independence of the two lists of sampled values is used. -/
theorem onGrid {μ : Measure Ω} {B : Ω → C(ℝ, ℝ)} {x : ℝ}
    (hm : ∀ z, Measurable fun ω => B ω z) (hr : FiniteOutward μ B x)
    {n : ℕ} (a b : Fin n → ℝ) (L U : C(ℝ, ℝ)) (u η : ℝ) :
    let E := {ω | ∀ i, L (a i) - L x - (B ω (a i) - B ω x) ≤ 13 * η}
    let H := {ω | ∀ i, u + (B ω (b i) - B ω x) ≤ U (b i) + 12 * η}
    MeasurableSet E ∧ MeasurableSet H ∧ μ.real (E ∩ H) ≤ μ.real E * μ.real H := by
  let S := {v : Grid n | ∀ i, L (a i) - L x - v.1 i ≤ 13 * η}
  let T := {v : Grid n | ∀ i, u + v.2 i ≤ U (b i) + 12 * η}
  have hS : MeasurableSet S := by
    unfold S
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le
      (measurable_const.sub ((measurable_pi_apply i).comp measurable_fst)) measurable_const
  have hT : MeasurableSet T := by
    unfold T
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le
      (measurable_const.add ((measurable_pi_apply i).comp measurable_snd)) measurable_const
  have hs : Measurable (sample B x a b) :=
    (Measurable.of_eval fun i => (hm (a i)).sub (hm x)).prodMk
      (Measurable.of_eval fun i => (hm (b i)).sub (hm x))
  obtain ⟨p, ps, g, hg, hgmono, heq⟩ := hr n a b
  let P := independent p ps
  have hmap (A : Set (Grid n)) (hA : MeasurableSet A) :
      μ.real (sample B x a b ⁻¹' A) = P.law.real (g ⁻¹' A) := by
    unfold Measure.real
    rw [← Measure.map_apply hs hA, heq, Measure.map_apply hg hA]
  refine ⟨hS.preimage hs, hT.preimage hs, ?_⟩
  change μ.real ((sample B x a b ⁻¹' S) ∩ (sample B x a b ⁻¹' T)) ≤
    μ.real (sample B x a b ⁻¹' S) * μ.real (sample B x a b ⁻¹' T)
  rw [← preimage_inter, hmap _ (hS.inter hT), hmap _ hS, hmap _ hT, preimage_inter]
  apply P.bound.events _ _ (hS.preimage hg) (hT.preimage hg)
  · intro v w hvw hv i
    exact (sub_le_sub_left ((hgmono hvw).1 i) _).trans (hv i)
  · intro v w hvw hw i
    exact (add_le_add le_rfl ((hgmono hvw).2 i)).trans (hw i)

/-- Continuity from above for a pair of decreasing events. -/
theorem decreasing {μ : Measure Ω} [IsFiniteMeasure μ] {E H : ℕ → Set Ω}
    (he : Antitone E) (hh : Antitone H)
    (hb : ∀ n, MeasurableSet (E n) ∧ MeasurableSet (H n) ∧
      μ.real (E n ∩ H n) ≤ μ.real (E n) * μ.real (H n)) :
    MeasurableSet (⋂ n, E n) ∧ MeasurableSet (⋂ n, H n) ∧
    μ.real ((⋂ n, E n) ∩ (⋂ n, H n)) ≤ μ.real (⋂ n, E n) * μ.real (⋂ n, H n) := by
  have lim (A : ℕ → Set Ω) (hA : Antitone A) (hm : ∀ i, MeasurableSet (A i)) :
      Tendsto (fun n => μ.real (A n)) atTop (𝓝 (μ.real (⋂ n, A n))) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
      (tendsto_measure_iInter_atTop (fun n => (hm n).nullMeasurableSet) hA
        ⟨0,measure_ne_top μ _⟩)
  have h₁ (n : ℕ) := (hb n).1
  have h₂ (n : ℕ) := (hb n).2.1
  refine ⟨MeasurableSet.iInter h₁, MeasurableSet.iInter h₂, ?_⟩
  rw [← iInter_inter_distrib]
  apply le_of_tendsto_of_tendsto
    (lim (fun n => E n ∩ H n) (fun _ _ h => inter_subset_inter (he h) (hh h))
      (fun n => (h₁ n).inter (h₂ n))) ((lim E he h₁).mul (lim H hh h₂))
  exact Eventually.of_forall fun n => (hb n).2.2

/-- The barriers may be tested on any two nonempty subsets of the line.
In particular one may take the unit neighborhood of x for A and the whole
comparison interval for J. Neither set has to be a subset of the other. -/
theorem continuumContacts {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : Ω → C(ℝ, ℝ)} {x : ℝ} (hm : ∀ z, Measurable fun ω => B ω z)
    (hr : FiniteOutward μ B x) (A J : Set ℝ) (hA : A.Nonempty) (hJ : J.Nonempty)
    (L U : C(ℝ, ℝ)) (u η : ℝ) :
    let E := {ω | ∀ z ∈ A, L z - L x - (B ω z - B ω x) ≤ 13 * η}
    let H := {ω | ∀ z ∈ J, u + (B ω z - B ω x) ≤ U z + 12 * η}
    MeasurableSet E ∧ MeasurableSet H ∧ μ.real (E ∩ H) ≤ μ.real E * μ.real H := by
  let : Nonempty A := hA.to_subtype
  let : Nonempty J := hJ.to_subtype
  obtain ⟨a,ha⟩ := exists_dense_seq A
  obtain ⟨b,hb⟩ := exists_dense_seq J
  let E (n : ℕ) := {ω | ∀ i : Fin n,
    L (a i) - L x - (B ω (a i) - B ω x) ≤ 13 * η}
  let H (n : ℕ) := {ω | ∀ i : Fin n,
    u + (B ω (b i) - B ω x) ≤ U (b i) + 12 * η}
  have he : Antitone E := by
    intro n m h ω hw i
    exact hw (Fin.castLE h i)
  have hh : Antitone H := by
    intro n m h ω hw i
    exact hw (Fin.castLE h i)
  have eqE : (⋂ n, E n) = {ω | ∀ z ∈ A, L z - L x - (B ω z - B ω x) ≤ 13 * η} := by
    ext ω
    rw [mem_iInter]
    constructor
    · intro h z hz
      have hc : IsClosed {t : A | L t - L x - (B ω t - B ω x) ≤ 13 * η} :=
        isClosed_le (((L.continuous.comp continuous_subtype_val).sub continuous_const).sub
          (((B ω).continuous.comp continuous_subtype_val).sub continuous_const)) continuous_const
      exact ha.induction_on (p := fun t : A => L t - L x - (B ω t - B ω x) ≤ 13 * η)
        ⟨z,hz⟩ hc (fun n => h (n+1) ⟨n,Nat.lt_succ_self n⟩)
    · intro h n i
      exact h (a i) (a i).property
  have eqH : (⋂ n, H n) = {ω | ∀ z ∈ J, u + (B ω z - B ω x) ≤ U z + 12 * η} := by
    ext ω
    rw [mem_iInter]
    constructor
    · intro h z hz
      have hc : IsClosed {t : J | u + (B ω t - B ω x) ≤ U t + 12 * η} :=
        isClosed_le (continuous_const.add
          (((B ω).continuous.comp continuous_subtype_val).sub continuous_const))
          ((U.continuous.comp continuous_subtype_val).add continuous_const)
      exact hb.induction_on (p := fun t : J => u + (B ω t - B ω x) ≤ U t + 12 * η)
        ⟨z,hz⟩ hc (fun n => h (n+1) ⟨n,Nat.lt_succ_self n⟩)
    · intro h n i
      exact h (b i) (b i).property
  have h := decreasing (μ := μ) he hh (fun n =>
    onGrid hm hr (n := n) (fun i => a i) (fun i => b i) L U u η)
  rw [eqE, eqH] at h
  exact h

/-- Restrict the pin calculation to the good-event window D. The short-step
output Y may depend on the input path and on auxiliary randomness. -/
def windowMass {D : Set ℝ} (x y : D) (L U : C(ℝ, ℝ)) (B : Ω → C(ℝ, ℝ))
    (Y : Ω → ℝ → ℝ) (η : ℝ) (ω : Ω) (s : ℝ) : ℝ :=
  Cell.mass (fun z : D => L z) (fun z : D => U z)
    (fun z : D => B ω z) (fun z : D => Y ω z) x y η s

/-- One complete cell estimate. The two contact tests may use different
intervals inside D. The density bound is used only on the independent
vertical shift, and the input increment assumption is finite dimensional. -/
theorem integratedContacts {μ : Measure Ω} [IsProbabilityMeasure μ] {D : Set ℝ}
    (x y : D) {B : Ω → C(ℝ, ℝ)} (Y : Ω → ℝ → ℝ)
    (hm : ∀ z, Measurable fun ω => B ω z) (hr : FiniteOutward μ B x)
    (A J : Set ℝ) (hA : A.Nonempty) (hJ : J.Nonempty) (ha : A ⊆ D) (hj : J ⊆ D)
    (L U : C(ℝ, ℝ)) {η C : ℝ} (hη : 0 ≤ η) (hC : 0 ≤ C)
    (σ : Measure ℝ) [IsProbabilityMeasure σ] (hd : Cell.IntervalBound σ C)
    (hi : ∀ ω, Integrable (windowMass x y L U B Y η ω) σ)
    (ht : Integrable (fun ω => ∫ s, windowMass x y L U B Y η ω s ∂σ) μ) :
    (∫ ω, ∫ s, windowMass x y L U B Y η ω s ∂σ ∂μ) ≤
      μ.real {ω | ∀ z ∈ A, L z - L x - (B ω z - B ω x) ≤ 13 * η} *
      μ.real {ω | ∀ z ∈ J, U y + (B ω z - B ω x) ≤ U z + 12 * η} *
      (169 * C * η^2) := by
  let E := {ω | ∀ z ∈ A, L z - L x - (B ω z - B ω x) ≤ 13 * η}
  let H := {ω | ∀ z ∈ J, U y + (B ω z - B ω x) ≤ U z + 12 * η}
  obtain ⟨he,hh,hbound⟩ := continuumContacts hm hr A J hA hJ L U (U y) η
  have hp : ∀ ω, (∫ s, windowMass x y L U B Y η ω s ∂σ) ≤
      (E ∩ H).indicator (fun _ => 169 * C * η^2) ω := by
    intro ω
    by_cases hw : ω ∈ E ∩ H
    · rw [indicator_of_mem hw]
      exact Cell.shiftBound (fun z : D => L z) (fun z : D => U z)
        (fun z : D => B ω z) (fun z : D => Y ω z) x y hη σ hd (hi ω)
    · rw [indicator_of_notMem hw]
      have hempty (s : ℝ) : Cell.pins (fun z : D => L z) (fun z : D => U z)
          (fun z : D => B ω z) (fun z : D => Y ω z) x y η s = ∅ := by
        apply eq_empty_of_forall_notMem
        intro c hc
        obtain ⟨hl,hu⟩ := (Cell.necessary hc).2.2
        exact hw ⟨fun z hz => hl ⟨z,ha hz⟩, fun z hz => hu ⟨z,hj hz⟩⟩
      simp [windowMass, Cell.mass, hempty]
  have hb := integral_mono ht ((integrable_const _).indicator (he.inter hh)) hp
  rw [integral_indicator_const _ (he.inter hh), smul_eq_mul] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right hbound
    (mul_nonneg (mul_nonneg (by norm_num) hC) (sq_nonneg η)))

end KSZ.Continuum

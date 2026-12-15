import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Lattice
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Filter Topology MeasureTheory
/-!
Finite narrow wedges. The sole analytic hypotheses on each fixed-time
kernel are joint continuity and the upper part of the logarithmic
parabolic envelope. The approximation is uniform on every compact set
of outputs. The last theorem compares the pushforward measures on an
arbitrary countable list of output sites.
-/

noncomputable section
namespace KSZ

/-- A one-sided version of the fixed-time kernel estimate (logbound). -/
def ParabolicUpper (K : ℝ → ℝ → ℝ) : Prop :=
  ∃ h C : ℝ, 0 < h ∧ 0 ≤ C ∧ ∀ x y,
    K x y + (x-y)^2 / h ≤ C * Real.log (2 + |x| + |y|)

/-- On compact output sets, the quadratic penalty absorbs all growth
in the starting position, with an explicit uniform bound. -/
theorem ParabolicUpper.bound {K : ℝ → ℝ → ℝ} (hp : ParabolicUpper K)
    {Y : Set ℝ} (hY : IsCompact Y) :
    ∃ M : ℝ, ∀ x, ∀ y ∈ Y, K x y ≤ M := by
  obtain ⟨h,C,hh,hC,hK⟩ := hp
  obtain ⟨R,hR⟩ := hY.bddAbove_image (continuous_id.abs.continuousOn :
    ContinuousOn (fun x : ℝ => |x|) Y)
  refine ⟨C*(1+2*R) + C^2*h/4, ?_⟩
  intro x y hy
  have hyr : |y| ≤ R := hR (Set.mem_image_of_mem _ hy)
  have hxy : |x| ≤ |x-y| + |y| := by
    simpa using (abs_add_le (x-y) y)
  have hlog : Real.log (2 + |x| + |y|) ≤ 1+2*R+|x-y| := by
    refine (Real.log_le_sub_one_of_pos ?_).trans ?_
    · linarith [abs_nonneg x, abs_nonneg y]
    · linarith
  have hquad : C*|x-y| - C^2*h/4 ≤ (x-y)^2/h := by
    apply (le_div_iff₀ hh).mpr
    have ht := sq_nonneg (2*|x-y|-C*h)
    nlinarith [sq_abs (x-y)]
  linarith [hK x y, mul_le_mul_of_nonneg_left hlog hC]

/-- Continuous kernels have a common tolerance near a fixed source
for all outputs in a compact set. -/
private theorem source_tube {K : ℝ → ℝ → ℝ}
    (hK : Continuous (Function.uncurry K)) {Y : Set ℝ} (hY : IsCompact Y)
    (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, |x-c| < δ → ∀ y ∈ Y, K x y < K c y + ε := by
  let S : Set (ℝ × ℝ) := {z | K z.1 z.2 < K c z.2 + ε}
  have hS : IsOpen S :=
    isOpen_lt hK ((hK.comp (continuous_const.prodMk continuous_snd)).add continuous_const)
  have hs : ({c} : Set ℝ) ×ˢ Y ⊆ S := by
    rintro ⟨x,y⟩ ⟨hx,_⟩
    change x = c at hx
    change K x y < K c y + ε
    subst x
    linarith
  obtain ⟨U,V,hU,_,hc,hy,hsub⟩ := generalized_tube_lemma isCompact_singleton hY hS hs
  obtain ⟨δ,hδ,hd⟩ := Metric.isOpen_iff.mp hU c (hc (Set.mem_singleton c))
  refine ⟨δ,hδ,?_⟩
  intro x hx y hy'
  have hx' : x ∈ Metric.ball c δ := by simpa [Metric.mem_ball, Real.dist_eq] using hx
  exact hsub (show (x,y) ∈ U ×ˢ V from ⟨hd hx',hy hy'⟩)

variable {ι : Type*} {s : Finset ι}

/-- Truncated tents approximating point masses with centers c and heights a. -/
def wedgeTent (hs : s.Nonempty) (c a : ι → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  max (-(n : ℝ)) (s.sup' hs fun i => a i - (n : ℝ) * |x-c i|)

/-- The max-plus transition on bounded inputs. -/
def profileOut (K : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  ⨆ x : ℝ, f x + K x y

/-- The finite narrow-wedge transition. -/
def wedgeOut (K : ℝ → ℝ → ℝ) (hs : s.Nonempty) (c a : ι → ℝ) (y : ℝ) : ℝ :=
  s.sup' hs fun i => a i + K (c i) y

theorem continuous_wedgeTent (hs : s.Nonempty) (c a : ι → ℝ) (n : ℕ) :
    Continuous (wedgeTent hs c a n) := by
  apply Continuous.max continuous_const
  apply Continuous.finset_sup'_apply (f := fun i x =>
    a i - (n : ℝ) * |x - c i|)
  intro i _
  exact continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const).abs)

theorem wedgeTent_bounds (hs : s.Nonempty) (c a : ι → ℝ) (n : ℕ) (x : ℝ) :
    -(n : ℝ) ≤ wedgeTent hs c a n x ∧
    wedgeTent hs c a n x ≤ max (-(n : ℝ)) (s.sup' hs a) := by
  refine ⟨le_max_left _ _,max_le (le_max_left _ _) ?_⟩
  refine ((Finset.sup'_le_iff hs _).mpr ?_).trans (le_max_right _ _)
  intro i hi
  exact (sub_le_self _ (mul_nonneg (Nat.cast_nonneg n) (abs_nonneg _))).trans
    (Finset.le_sup' a hi)

/-- Uniform approximation of all the point scores by a single bounded
continuous profile. No maximizer of the supremum over real starts is
assumed. -/
theorem narrow_wedge_uniform {K : ℝ → ℝ → ℝ}
    (hK : Continuous (Function.uncurry K)) (hp : ParabolicUpper K)
    (hs : s.Nonempty) (c a : ι → ℝ) {Y : Set ℝ} (hY : IsCompact Y) :
    TendstoUniformlyOn (fun n => profileOut K (wedgeTent hs c a n))
      (wedgeOut K hs c a) atTop Y := by
  obtain ⟨M,hM⟩ := hp.bound hY
  let j := hs.choose
  have hj : j ∈ s := hs.choose_spec
  have hcont : Continuous (fun y => a j + K (c j) y) :=
    continuous_const.add (hK.comp (continuous_const.prodMk continuous_id))
  obtain ⟨m,hm⟩ := hY.bddBelow_image hcont.continuousOn
  have low (y : ℝ) (hy : y ∈ Y) : m ≤ wedgeOut K hs c a y :=
    (show m ≤ a j + K (c j) y from hm (Set.mem_image_of_mem _ hy)).trans
      (Finset.le_sup' (fun i => a i + K (c i) y) hj)
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have he : 0 < ε/2 := by linarith
  have hi : ∀ᶠ n : ℕ in atTop, ∀ i ∈ s, ∀ x, ∀ y ∈ Y,
      a i - (n : ℝ) * |x-c i| + K x y ≤ wedgeOut K hs c a y + ε/2 := by
    refine (s.eventually_all).mpr ?_
    intro i his
    obtain ⟨δ,hδ,ht⟩ := source_tube hK hY (c i) he
    filter_upwards [(hnat.atTop_mul_const hδ).eventually (eventually_ge_atTop (a i+M-m))]
      with n hn x y hy
    change a i+M-m ≤ (n : ℝ)*δ at hn
    rcases lt_or_ge |x-c i| δ with h | h
    · have hi' : a i + K (c i) y ≤ wedgeOut K hs c a y :=
        Finset.le_sup' (fun k => a k + K (c k) y) his
      linarith [ht x h y hy, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (abs_nonneg (x-c i))]
    · linarith [hM x y hy, low y hy, mul_le_mul_of_nonneg_left h
        (Nat.cast_nonneg (α := ℝ) n)]
  filter_upwards [hi, hnat.eventually (eventually_ge_atTop (M-m))] with n hi' hn y hy
  change M-m ≤ (n : ℝ) at hn
  have upper (x : ℝ) :
      wedgeTent hs c a n x + K x y ≤ wedgeOut K hs c a y + ε/2 := by
    apply (le_sub_iff_add_le).mp
    refine max_le ?_ ((Finset.sup'_le_iff hs _).mpr ?_)
    · linarith [hM x y hy, low y hy]
    · exact fun i his => (le_sub_iff_add_le).mpr (hi' i his x y hy)
  have hsU : profileOut K (wedgeTent hs c a n) y ≤ wedgeOut K hs c a y + ε/2 :=
    ciSup_le upper
  have hsL : wedgeOut K hs c a y ≤ profileOut K (wedgeTent hs c a n) y := by
    apply (Finset.sup'_le_iff hs _).mpr
    intro i his
    have htent : a i ≤ wedgeTent hs c a n (c i) := by
      apply le_max_of_le_right
      simpa only [sub_self, abs_zero, mul_zero, sub_zero] using
        (Finset.le_sup' (fun k => a k - (n : ℝ) * |c i-c k|) his)
    refine (add_le_add_left htent (K (c i) y)).trans ?_
    refine le_ciSup (f := fun x => wedgeTent hs c a n x + K x y) ?_ (c i)
    refine ⟨wedgeOut K hs c a y + ε/2,?_⟩
    rintro _ ⟨x,rfl⟩
    exact upper x
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

section Laws

variable {Ω Ω' κ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- A test integral on a pushforward passes to the limit under a.s.
convergence. No measurability of the limit needs to be assumed. -/
private theorem test_lim {E : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] [BorelSpace E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : ℕ → Ω → E} {g : Ω → E}
    (hf : ∀ n, AEMeasurable (f n) μ)
    (hlim : ∀ᵐ w ∂μ, Tendsto (fun n => f n w) atTop (𝓝 (g w)))
    (φ : BoundedContinuousFunction E ℝ) :
    Tendsto (fun n => ∫ x, φ x ∂(μ.map (f n))) atTop (𝓝 (∫ x, φ x ∂(μ.map g))) := by
  have hg := aemeasurable_of_tendsto_metrizable_ae atTop hf hlim
  simp_rw [integral_map (hf _) φ.continuous.aestronglyMeasurable,
    integral_map hg φ.continuous.aestronglyMeasurable]
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖φ‖) ?_
    (integrable_const _) ?_ ?_
  · exact fun n => (φ.continuous.measurable.comp_aemeasurable (hf n)).aestronglyMeasurable
  · exact fun n => ae_of_all μ fun w => φ.norm_coe_le_norm (f n w)
  · filter_upwards [hlim] with w hw
    exact (φ.continuous.tendsto (g w)).comp hw

/-- Almost sure approximation at every listed endpoint. -/
private theorem wedge_lim {μ : Measure Ω} {K : Ω → ℝ → ℝ → ℝ}
    (hK : ∀ᵐ w ∂μ, Continuous (Function.uncurry (K w)) ∧ ParabolicUpper (K w))
    (hs : s.Nonempty) (c a : ι → ℝ) (y : κ → ℝ) :
    ∀ᵐ w ∂μ, Tendsto (fun n j => profileOut (K w) (wedgeTent hs c a n) (y j))
      atTop (𝓝 fun j => wedgeOut (K w) hs c a (y j)) := by
  filter_upwards [hK] with w hw
  apply tendsto_pi_nhds.mpr
  intro j
  exact (narrow_wedge_uniform hw.1 hw.2 hs c a
    (isCompact_singleton (x := y j))).tendsto_at (Set.mem_singleton _)

/-- Equality of transition laws on bounded continuous inputs implies
equality for any finite nonempty list of point sources, on an arbitrary
countable list of targets. Take the targets to enumerate the rationals. -/
theorem narrow_wedge_law [Countable κ] {μ : Measure Ω} {ν : Measure Ω'}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {K : Ω → ℝ → ℝ → ℝ} {L : Ω' → ℝ → ℝ → ℝ}
    (hK : ∀ᵐ w ∂μ, Continuous (Function.uncurry (K w)) ∧ ParabolicUpper (K w))
    (hL : ∀ᵐ w ∂ν, Continuous (Function.uncurry (L w)) ∧ ParabolicUpper (L w))
    (hs : s.Nonempty) (c a : ι → ℝ) (y : κ → ℝ)
    (h : ∀ f : ℝ → ℝ, Continuous f → (∃ m M : ℝ, ∀ x, m ≤ f x ∧ f x ≤ M) →
      AEMeasurable (fun w j => profileOut (K w) f (y j)) μ ∧
      AEMeasurable (fun w j => profileOut (L w) f (y j)) ν ∧
      μ.map (fun w j => profileOut (K w) f (y j)) =
        ν.map (fun w j => profileOut (L w) f (y j))) :
    μ.map (fun w j => wedgeOut (K w) hs c a (y j)) =
      ν.map (fun w j => wedgeOut (L w) hs c a (y j)) := by
  let P : ℕ → Ω → κ → ℝ := fun n w j => profileOut (K w) (wedgeTent hs c a n) (y j)
  let Q : ℕ → Ω' → κ → ℝ := fun n w j => profileOut (L w) (wedgeTent hs c a n) (y j)
  let p : Ω → κ → ℝ := fun w j => wedgeOut (K w) hs c a (y j)
  let q : Ω' → κ → ℝ := fun w j => wedgeOut (L w) hs c a (y j)
  have hPQ (n : ℕ) : AEMeasurable (P n) μ ∧ AEMeasurable (Q n) ν ∧
      μ.map (P n) = ν.map (Q n) :=
    h _ (continuous_wedgeTent hs c a n)
      ⟨_,_,wedgeTent_bounds hs c a n⟩
  let A : FiniteMeasure (κ → ℝ) := ⟨μ.map p, inferInstance⟩
  let B : FiniteMeasure (κ → ℝ) := ⟨ν.map q, inferInstance⟩
  suffices heq : A = B from congrArg FiniteMeasure.toMeasure heq
  apply FiniteMeasure.ext_of_forall_integral_eq
  intro φ
  have hp := test_lim (f := P) (g := p) (fun n => (hPQ n).1) (wedge_lim hK hs c a y) φ
  have hq := test_lim (f := Q) (g := q) (fun n => (hPQ n).2.1) (wedge_lim hL hs c a y) φ
  refine tendsto_nhds_unique_of_eventuallyEq hp hq ?_
  filter_upwards with n
  rw [(hPQ n).2.2]

end Laws
end KSZ

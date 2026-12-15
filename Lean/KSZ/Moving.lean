import KSZ.Characterization
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
Passing the lower cut inequality to a weak limit. The grid points
can move with the mesh. No simultaneous coupling of the kernels is
required. A countable collection of open sets detects every failure.
-/
open Filter Topology MeasureTheory
noncomputable section
namespace KSZ

/-- Almost sure inequalities at moving evaluation points are preserved. -/
theorem cut_weak {ν : ℕ → Law} {μ : Law} (hw : Tendsto ν atTop (𝓝 μ))
    {a b c : ℕ → Domain} {x y z : Domain}
    (ha : Tendsto a atTop (𝓝 x)) (hb : Tendsto b atTop (𝓝 y))
    (hc : Tendsto c atTop (𝓝 z))
    (hn : ∀ᶠ n in atTop, ∀ᵐ K ∂(ν n : Measure Kernel),
      K (a n) + K (b n) ≤ K (c n)) :
    ∀ᵐ K ∂(μ : Measure Kernel), K x + K y ≤ K z := by
  let G (m : ℕ) := interior {K : Kernel | ∀ n ≥ m, K (c n) < K (a n) + K (b n)}
  have zero (m : ℕ) : (μ : Measure Kernel) (G m) = 0 := by
    have hg : ∀ᶠ n in atTop, (ν n : Measure Kernel) (G m) = 0 := by
      filter_upwards [hn,eventually_ge_atTop m] with n hs hm
      apply measure_mono_null _ (ae_iff.mp hs)
      intro K hK
      exact not_le.mpr (interior_subset hK n hm)
    have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hw
      (show IsOpen (G m) from isOpen_interior)
    rw [liminf_congr hg, liminf_const] at h
    exact le_antisymm h bot_le
  apply ae_iff.mpr
  apply measure_mono_null _ (measure_iUnion_null zero)
  intro K hK
  have hbad : K z < K x + K y := lt_of_not_ge hK
  let F := (𝓝 K) ×ˢ (atTop : Filter ℕ)
  have h₁ : Tendsto (@Prod.fst Kernel ℕ) F (𝓝 K) := tendsto_fst
  have h₂ : Tendsto (@Prod.snd Kernel ℕ) F atTop := tendsto_snd
  have hv : ∀ᶠ w : Kernel × ℕ in F, w.1 (c w.2) < w.1 (a w.2) + w.1 (b w.2) :=
    (h₁.eval (hc.comp h₂)).eventually_lt
      ((h₁.eval (ha.comp h₂)).add (h₁.eval (hb.comp h₂))) hbad
  obtain ⟨P,hP,Q,hQ,hi⟩ := eventually_prod_iff.mp hv
  obtain ⟨m,hm⟩ := eventually_atTop.mp hQ
  apply Set.mem_iUnion.mpr
  refine ⟨m,mem_interior_iff_mem_nhds.mpr ?_⟩
  exact mem_of_superset hP (fun _ h n hnm => hi h (hm n hnm))

def Times.pt (p : Times) (x y : ℚ) : Domain :=
  ⟨(((p.s:ℝ),(x:ℝ)),((p.t:ℝ),(y:ℝ))),p.lt⟩

instance : Countable Times := by
  apply Function.Injective.countable (f := fun s : Times => (s.s, s.t))
  rintro ⟨s,t,h⟩ ⟨u,v,h'⟩ he
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl,rfl⟩ := he
  rfl

/-- Rounded triples for the elementary lower cut inequality. Each triple
may have its own threshold for feasibility. -/
def GridLower (laws : ℕ → Law) : Prop :=
  ∀ (p q r : Times), p.t = q.s → r.s = p.s → r.t = q.t →
    ∀ x z y : ℚ, ∃ a b c : ℕ → Domain,
      Tendsto a atTop (𝓝 (p.pt x z)) ∧ Tendsto b atTop (𝓝 (q.pt z y)) ∧
      Tendsto c atTop (𝓝 (r.pt x y)) ∧
      ∀ᶠ n in atTop, ∀ᵐ K ∂(laws n : Measure Kernel), K (a n) + K (b n) ≤ K (c n)

theorem GridLower.limit {laws : ℕ → Law} (hl : GridLower laws) {μ : Law}
    {φ : ℕ → ℕ} (hp : StrictMono φ) (hw : Tendsto (laws ∘ φ) atTop (𝓝 μ)) :
    ∀ᵐ K ∂(μ : Measure Kernel), SuperadditiveAtCuts K := by
  unfold SuperadditiveAtCuts
  simp only [ae_all_iff]
  intro p q r he hf hg x z y
  obtain ⟨a,b,c,ha,hb,hc,hk⟩ := hl p q r he hf hg x z y
  have hφ := hp.tendsto_atTop
  exact cut_weak hw (ha.comp hφ) (hb.comp hφ) (hc.comp hφ) (hφ.eventually hk)

end KSZ

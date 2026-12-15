import KSZ.Counting
import KSZ.HybridFlow

/-! Comparison estimates for families with a common upper minimizer. -/
open Filter Topology MeasureTheory
noncomputable section
namespace KSZ

/-- The analytic estimates still needed for one family of cells.
The window size is explicit. In particular, this structure does not
take a correlation bound or an estimate of the expected cell mass. -/
structure MeasuredFamily (m : ℝ) where
  n : ℕ
  count : (n : ℝ) ≤ m^25
  data : Fin n → CellData
  regular : ∀ i, (data i).Regular
  hits : HitCount m data
  small : ∀ i, m^19 * (data i).lower ≤ 1
  width : ∀ i, m^23 * (169*(data i).C*(data i).η^2) ≤ 1

def MeasuredFamily.toCells {m : ℝ} (d : MeasuredFamily m) (hm : 0 ≤ m) : Cells m where
  size := d.n
  count := d.count
  root := d.hits.root
  root_pos := d.hits.root_pos
  overlap := d.hits.overlap
  low i := (d.data i).lower
  high i := (d.data i).upper
  joint i := (d.data i).lower * (d.data i).upper
  cost i := (d.data i).cost
  high_pos i := (d.data i).upper_pos
  small := d.small
  shifted := d.hits.shifted
  opposite _ := le_rfl
  window i := by
    have hl : 0 ≤ (d.data i).lower := integral_nonneg fun _ => measureReal_nonneg
    have h := mul_le_mul_of_nonneg_left ((d.data i).cost_le (d.regular i))
      (pow_nonneg hm 23)
    rw [mul_left_comm] at h
    exact h.trans (mul_le_of_le_one_right (mul_nonneg hl (d.data i).upper_pos) (d.width i))

theorem MeasuredFamily.bound {m : ℝ} (d : MeasuredFamily m) (hm : 1 ≤ m) :
    m^38 * (∑ i, (d.data i).cost) ≤ 3 :=
  (d.toCells (zero_le_one.trans hm)).bound hm

/-- The part of the short-time argument for which the estimate still has
to be supplied: two actual ensembles of contact cells and the remainder
of the comparison (separated tests and discarded exceptional events). -/
structure MeasuredStep (m x y : ℝ) where
  left : MeasuredFamily m
  right : MeasuredFamily m
  rest : ℝ
  negligible : m^38 * rest ≤ 1
  comparison : |x-y| ≤ (∑ i, (left.data i).cost) + (∑ i, (right.data i).cost) + rest

def MeasuredStep.toStep {m x y : ℝ} (s : MeasuredStep m x y) (hm : 0 ≤ m) : Step m x y where
  left := s.left.toCells hm
  right := s.right.toCells hm
  rest := s.rest
  negligible := s.negligible
  comparison := s.comparison

/-- The intermediate expectation at the j-th subdivision point.
The reference law is used first and the candidate fills the remaining time. -/
def smoothedHybrid {W : ProfileLaw} (μ ν : Law) (d : Test W) (σ : ProbabilityMeasure ℝ)
    (m j : ℕ) : ℝ :=
  ∫ s, hybridPair μ ν d (d.t * j / (m:ℝ)^36) s ∂(σ : Measure ℝ)

theorem smoothedHybrid_first {W : ProfileLaw} {μ ν : Law} {d : Test W}
    (h : RegularPair μ d) (σ : ProbabilityMeasure ℝ) (m : ℕ) :
    smoothedHybrid μ ν d σ m 0 = ∫ s, pairing μ d s ∂(σ : Measure ℝ) := by
  simp only [smoothedHybrid,Nat.cast_zero,mul_zero,zero_div,hybridPair_zero h]

theorem smoothedHybrid_last {W : ProfileLaw} {μ ν : Law} {d : Test W}
    (h : RegularPair ν d) (σ : ProbabilityMeasure ℝ) {m : ℕ} (hm : 0 < m) :
    smoothedHybrid μ ν d σ m (m^36) = ∫ s, pairing ν d s ∂(σ : Measure ℝ) := by
  have he : (m:ℝ)^36 ≠ 0 := by positivity
  simp only [smoothedHybrid,Nat.cast_pow,mul_div_cancel_right₀ _ he,hybridPair_end h]

/-- Only comparisons of consecutive, explicitly defined two-kernel
expectations are requested. The subdivision threshold can depend on
the smoothing law. -/
structure LocalComparison {W : ProfileLaw} (μ ν : Law) (d : Test W) : Prop where
  estimates : ∀ ε : ℝ, 0 < ε → ∃ σ : ProbabilityMeasure ℝ,
    (∀ᵐ s ∂(σ : Measure ℝ), |s| ≤ ε) ∧
    ∀ᶠ m : ℕ in atTop, ∀ j < m^36, Nonempty (MeasuredStep m
      (smoothedHybrid μ ν d σ m j) (smoothedHybrid μ ν d σ m (j+1)))

theorem LocalComparison.short {W : ProfileLaw} {μ ν : Law} {d : Test W}
    (h : LocalComparison μ ν d) (hl : RegularPair μ d) (hr : RegularPair ν d) :
    ShortSteps μ ν d := by
  refine ⟨hl,hr,?_⟩
  intro ε hε
  obtain ⟨σ,hs,hm⟩ := h.estimates ε hε
  obtain ⟨M,hM⟩ := eventually_atTop.mp hm
  refine ⟨σ,hs,max M 1,?_⟩
  intro m hm
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hm
  exact ⟨⟨smoothedHybrid μ ν d σ m,smoothedHybrid_first hl σ m,smoothedHybrid_last hr σ h₂,
    fun j hj => (Classical.choice (hM m h₁ j hj)).toStep (Nat.cast_nonneg _)⟩⟩

end KSZ

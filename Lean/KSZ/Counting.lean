import KSZ.CellData

/-!
# Counting an upper contact by moving a minimizer

One random minimizer is used for every unshifted cell. A deterministic
bump sends a good contact to a hit of the enlarged cell. With a twelfth
moment for its change of measure, Hölder's inequality and bounded
geometric overlap give the powers required by the comparison.
-/
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace KSZ

abbrev PairSample := Profile × Profile

namespace CellData
variable (d : CellData)

def upperEvent : Set PairSample :=
  {p | ∀ z ∈ d.J, p.1 (d.y p.1) + (p.2 z - p.2 d.x) ≤ p.1 z + 12*d.η}

def bad : Set PairSample := {p | p.2 (d.y p.1) - p.2 d.x < -d.η}

end CellData

/-- A bump pinned at zero and its change of measure. The density is
tested on Borel sets, before selecting a minimizer or a cell event. -/
structure Bump (P : Measure PairSample) (m : ℝ) (d : CellData) where
  D : Set ℝ
  b : ℝ → ℝ
  large : ∀ U : Profile, b (d.y U) = 15*d.η
  off : ∀ x ∉ D, b x = 0
  move : PairSample → PairSample
  first : ∀ p, (move p).1 = p.1
  second : ∀ p x, (move p).2 x = p.2 x + (b x - b 0)
  density : PairSample → ℝ
  nonneg : 0 ≤ᵐ[P] density
  lp : MemLp density (ENNReal.ofReal 12) P
  norm : (∫ p, (density p) ^ (12:ℝ) ∂P) ^ (1/12:ℝ) ≤ m
  change : ∀ A : Set PairSample, MeasurableSet A →
    P.real (move ⁻¹' A) = ∫ p in A, density p ∂P

variable {n : ℕ} {m : ℝ} {data : Fin n → CellData}

structure HitCount (m : ℝ) {n : ℕ} (data : Fin n → CellData) where
  P : Measure PairSample
  prob : IsProbabilityMeasure P
  pick : PairSample → ℝ
  bump : ∀ i, Bump P m (data i)
  near : ∀ i, (data i).upper = P.real (data i).upperEvent
  osc : ∀ i, m^22 * P.real (data i).bad ≤ 1
  pos : ∀ i, 0 < (data i).η
  center : ∀ i, (data i).x.val ∈ (data i).J
  inside : ∀ i (U : Profile), ((data i).y U).val ∈ (data i).J
  minimum : ∀ i p, pick p ∈ (data i).J ∧ ∀ z ∈ (data i).J,
    p.1 (pick p) - p.2 (pick p) ≤ p.1 z - p.2 z
  meas : ∀ i, MeasurableSet (pick ⁻¹' (bump i).D)
  cover : ∀ z, ∑ i, (bump i).D.indicator (fun _ => (1:ℝ)) z ≤ m

attribute [instance] HitCount.prob

namespace HitCount
variable (h : HitCount m data)

def hit (i : Fin n) : Set PairSample := h.pick ⁻¹' (h.bump i).D
def root (i : Fin n) := (h.P.real (h.hit i)) ^ (1/12:ℝ)

theorem root_pos (i : Fin n) : 0 ≤ h.root i := Real.rpow_nonneg measureReal_nonneg _

theorem overlap : ∑ i, (h.root i)^12 ≤ m := by
  have ht (i : Fin n) : (h.root i)^12 = h.P.real (h.hit i) := by
    unfold root
    rw [← Real.rpow_mul_natCast measureReal_nonneg]
    norm_num
  simp_rw [ht]
  let v := fun i => (h.hit i).indicator (fun _ => (1:ℝ))
  have hi (i : Fin n) : Integrable (v i) h.P :=
    (integrable_const _).indicator (h.meas i)
  have he (i : Fin n) : h.P.real (h.hit i) = ∫ p, v i p ∂h.P :=
    (integral_indicator_one (h.meas i)).symm
  simp_rw [he]
  rw [← integral_finsetSum Finset.univ (fun i _ => hi i)]
  have hb (p : PairSample) : ∑ i, v i p ≤ m := by
    have heq (i : Fin n) : v i p =
        (h.bump i).D.indicator (fun _ => (1:ℝ)) (h.pick p) := by
      unfold v
      by_cases hx : h.pick p ∈ (h.bump i).D
      · rw [indicator_of_mem (show p ∈ h.hit i from hx), indicator_of_mem hx]
      · rw [indicator_of_notMem (show p ∉ h.hit i from hx), indicator_of_notMem hx]
    simp_rw [heq]
    exact h.cover (h.pick p)
  simpa using integral_mono_of_nonneg
    (ae_of_all h.P (fun p => Finset.sum_nonneg (fun i _ =>
      indicator_nonneg (fun _ _ => zero_le_one) _)))
    (integrable_const m) (ae_of_all h.P hb)

theorem forced (i : Fin n) : (data i).upperEvent ⊆
    ((h.bump i).move ⁻¹' h.hit i) ∪ (data i).bad := by
  intro p hp
  by_cases hb : p ∈ (data i).bad
  · exact Or.inr hb
  left
  let d := data i
  let b := h.bump i
  let X := ↥d.J
  let U : X → ℝ := fun z => p.1 z
  let B : X → ℝ := fun z => p.2 z
  let x : X := ⟨d.x.val,h.center i⟩
  let y : X := ⟨(d.y p.1).val,h.inside i _⟩
  let z : X := ⟨h.pick (b.move p),(h.minimum i _).1⟩
  have hh : UpperContact U (U y) d.η (fun a => B a - B x) :=
    fun a => hp a a.property
  refine bumpForcesHit U B (fun a => b.b a) {a | a.val ∈ b.D} x y z
    (h.pos i) (le_of_not_gt hb) hh (b.large p.1) (fun a ha => b.off a ha) (b.b 0) ?_
  intro a
  have hv := (h.minimum i (b.move p)).2 a a.property
  rw [b.first, b.second, b.second] at hv
  exact hv

theorem holder (i : Fin n) :
    h.P.real ((h.bump i).move ⁻¹' h.hit i) ≤ m * (h.root i)^11 := by
  let A := h.hit i
  let f := (h.bump i).density
  let g := A.indicator (fun _ => (1:ℝ))
  have hc : Real.HolderConjugate 12 (12/11) := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hg : 0 ≤ᵐ[h.P] g := ae_of_all _ (fun p => indicator_nonneg
    (fun _ _ => zero_le_one) p)
  have hl := integral_mul_le_Lp_mul_Lq_of_nonneg hc (h.bump i).nonneg hg
    (h.bump i).lp ((memLp_const 1).indicator (h.meas i).nullMeasurableSet)
  have hprod : (fun p => f p * g p) = A.indicator f := by
    funext p
    by_cases hp : p ∈ A <;> simp [g,hp]
  have hgpow : (fun p => (g p) ^ (12/11:ℝ)) = g := by
    funext p
    by_cases hp : p ∈ A <;> simp [g,hp,Real.zero_rpow]
  change (∫ p, f p * g p ∂h.P) ≤ _ at hl
  have ha : MeasurableSet A := h.meas i
  have hint : (∫ p, f p * g p ∂h.P) = ∫ p in A, f p ∂h.P := by
    rw [hprod]
    exact integral_indicator ha
  rw [hint, hgpow] at hl
  have hge : (∫ p, g p ∂h.P) = h.P.real A := integral_indicator_one (h.meas i)
  have hroot : (h.root i)^11 = (h.P.real A) ^ (1/(12/11):ℝ) := by
    unfold root
    rw [← Real.rpow_mul_natCast measureReal_nonneg]
    norm_num [A]
  rw [(h.bump i).change (h.hit i) (h.meas i),hroot]
  rw [hge] at hl
  exact hl.trans (mul_le_mul_of_nonneg_right (h.bump i).norm
    (Real.rpow_nonneg measureReal_nonneg _))

theorem shifted (i : Fin n) :
    m^22 * (data i).upper ≤ m^23 * (h.root i)^11 + 1 := by
  rw [h.near i]
  have h₁ := (measureReal_mono (μ := h.P) (h.forced i) (measure_ne_top _ _)).trans
    (measureReal_union_le _ _)
  have h₂ := mul_le_mul_of_nonneg_left
    (h₁.trans (add_le_add_left (h.holder i) _)) (by positivity : 0 ≤ m^22)
  linarith [h.osc i]

end HitCount
end KSZ

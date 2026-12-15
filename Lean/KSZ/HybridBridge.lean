import KSZ.TransposePins
import KSZ.PairLength
import KSZ.BarrierOrbit

/-!
# Transposing the two outer time intervals

The hybrid is measured by integrating the pins between two independent
barriers at the cut. The candidate evolves the right barrier backwards.
The reference moves the left barrier forwards by detailed balance.
-/

open MeasureTheory Filter
noncomputable section
namespace KSZ
open Bridge Window

variable {W : ProfileLaw} {μ ν : Law} {δ : ℝ}

def ReferenceBalance (W : ProfileLaw) (ν : Law) : Prop :=
  ∀ δ : ℝ, 0 < δ → (∃ r : ℚ, δ = (r:ℝ)) → ∀ t : Trial W ν δ, t.Balance

theorem trial_exists (hw : TwoSided W) (hu : UpperLaw μ)
    (hδ : 0 < δ) (hr : ∃ q : ℚ, δ = (q:ℝ)) : Nonempty (Trial W μ δ) := by
  obtain ⟨q,rfl⟩ := hr
  exact Trial.exists_of_upper hw hu ⟨0,q,by simpa using hδ⟩ rfl

namespace Test
variable (D : Test W)
def duration (m : ℕ) : ℝ := D.t / (m:ℝ)^36
def clock (m j : ℕ) : ℝ := (j:ℝ) * D.duration m

theorem duration_pos {m : ℕ} (hm : 0 < m) : 0 < D.duration m :=
  div_pos D.positive (by positivity)

theorem duration_rat (m : ℕ) : ∃ r : ℚ, D.duration m = (r:ℝ) := by
  obtain ⟨r,hr⟩ := D.rational
  exact ⟨r / (m:ℚ)^36,by simp [duration,hr]⟩

theorem clock_nonneg {m : ℕ} (hm : 0 < m) (j : ℕ) : 0 ≤ D.clock m j :=
  mul_nonneg (Nat.cast_nonneg _) (D.duration_pos hm).le

theorem clock_rat (m j : ℕ) : ∃ r : ℚ, D.clock m j = (r:ℝ) := by
  obtain ⟨r,hr⟩ := D.duration_rat m
  exact ⟨(j:ℚ)*r,by simp [clock,hr]⟩

theorem clock_next (m j : ℕ) :
    D.clock m (j+1) = D.clock m j + D.duration m := by
  simp [clock,add_mul]

theorem clock_end {m : ℕ} (hm : 0 < m) : D.clock m (m^36) = D.t := by
  simp only [clock,duration,Nat.cast_pow]
  exact mul_div_cancel₀ _ (by positivity)

variable (A : BarrierOrbit D.L ν) (B : BarrierOrbit D.V μ)

/-- The reference occupies the first j subintervals, the candidate
the remaining subintervals. Independent copies are used at the cut. -/
def bridge (σ : ProbabilityMeasure ℝ) (m j : ℕ) : ℝ :=
  ∫ s, stationary W (A.law (D.clock m j)) (B.law (D.clock m (m^36-j))) s
    ∂(σ : Measure ℝ)

theorem bridge_first (hw : TwoSided W) (hu : UpperLaw μ) (h : RegularPair μ D)
    (σ : ProbabilityMeasure ℝ) {m : ℕ} (hm : 0 < m) :
    D.bridge A B σ m 0 = ∫ s, pairing μ D s ∂(σ : Measure ℝ) := by
  have h0 : D.clock m 0 = 0 := by simp [clock]
  simp only [bridge,h0,Nat.sub_zero,D.clock_end hm,A.initial]
  obtain ⟨t⟩ := trial_exists hw hu D.positive D.rational
  have ha := B.evolve 0 D.t le_rfl D.positive ⟨0,by simp⟩ D.rational
  rw [B.initial,zero_add] at ha
  obtain ⟨a,ha,hg⟩ := ha
  apply integral_congr_ae
  filter_upwards with s
  exact (t.move hw hu D.positive D.rational a ha hg D.L s).symm.trans (t.pairing h s).symm

theorem bridge_last (hw : TwoSided W) (hv : UpperLaw ν) (h : RegularPair ν D)
    (hb : ReferenceBalance W ν) (σ : ProbabilityMeasure ℝ) {m : ℕ} (hm : 0 < m) :
    D.bridge A B σ m (m^36) = ∫ s, pairing ν D s ∂(σ : Measure ℝ) := by
  have h0 : D.clock m 0 = 0 := by simp [clock]
  simp only [bridge,Nat.sub_self,h0,D.clock_end hm,B.initial]
  obtain ⟨t⟩ := trial_exists hw hv D.positive D.rational
  have ha := A.evolve 0 D.t le_rfl D.positive ⟨0,by simp⟩ D.rational
  rw [A.initial,zero_add] at ha
  obtain ⟨a,ha,hg⟩ := ha
  apply integral_congr_ae
  filter_upwards with s
  refine (Bridge.swap _ _ _ hw s).trans ?_
  refine (t.move hw hv D.positive D.rational a ha hg D.V s).symm.trans ?_
  exact (t.balance_test (hb _ D.positive D.rational t) _ _ s).trans (t.pairing h s).symm

end Test
end KSZ

import KSZ.CycleReading

/-!
# Finite-radius data imply the analytic hypotheses

For each real cycle the input tilt is chosen separately. Expectations
are passed to the limit on the growing windows, with no common
probability space across radii or across slopes.
-/
open MeasureTheory Filter Topology
noncomputable section
namespace KSZ

structure RadiusData (δ r C : ℝ) (A : ℕ → SlopeLaw) : Prop extends Doubling δ r C A where
  mean : ∀ n, ∀ p : ℝ, |p| < r →
    MeanExperiment (growRadius δ n) C (slopeError (growRadius δ n) r C) (A n) p
  two : ∀ n, ∀ p q : ℝ, |p| < r → |q| < r →
    PairExperiment (growRadius δ n) C (slopeError (growRadius δ n) r C) (A n) p q
  three : ∀ n, ∀ p q u : ℝ, |p| < r → |q| < r → |u| < r →
    TripleExperiment (growRadius δ n) C (slopeError (growRadius δ n) r C) (A n) p q u

namespace RadiusData
variable {δ r C ε : ℝ} {A : ℕ → SlopeLaw}

theorem sequence (h : RadiusData δ r C A) (hr : 0 < r) (hC : 0 ≤ C)
    (hε : ∀ n, 2*C^2 * Real.exp (-(3*r^2)*growRadius δ n) ≤ (ε/2) * (1/2:ℝ)^n) :
    SlopeSequence (transformAt δ A) r ε := by
  have he := h.toDoubling.tendsto_error hr
  have he₂ := he.add he
  have he₃ := he₂.add he
  rw [zero_add] at he₂
  rw [zero_add,zero_add] at he₃
  have hi (n : ℕ) : SlopeMoments (A n) :=
    (h.response n).normal.moments (h.toDoubling.positive n) (h.response n).clip
  refine ⟨hr,fun n q _ => ((hi n).first _ q).differentiableOn,
    fun n p _ => ((hi n).second _ p).differentiableOn,
    fun n _ _ hp hq => (h.toDoubling.decay hC hp hq n).trans (hε n),?_,?_,?_⟩
  · intro p q hp hq
    exact ApproxMoment.tendsto (fun n => (h.two n p q hp hq).approx) he₂
  · intro p q u hp hq hu
    exact ApproxMoment.tendsto (fun n => (h.three n p q u hp hq hu).approx) he₃
  · intro p hp
    have hx : Tendsto (fun n => tiltedMean (growRadius δ n) (A n) p)
        atTop (𝓝 ((p:ℂ)^2/4)) :=
      ApproxMoment.tendsto (fun n => (h.mean n p hp).approx) he
    have hh := hx.div_const 2
    rw [show (p:ℂ)^2/4/2 = (p:ℂ)^2/8 by ring] at hh
    apply hh.congr'
    filter_upwards with n
    exact ((h.response n).normal.diagonal (h.toDoubling.positive n) (h.response n).clip p).symm

theorem eventually_sequence {t : ℝ} (ht : 0 < t) (hr : 0 < r) (hC : 0 ≤ C) :
    ∀ᶠ m : ℕ in atTop, ∀ {A : ℕ → SlopeLaw}, RadiusData (t/(m:ℝ)^36) r C A →
      SlopeSequence (transformAt (t/(m:ℝ)^36) A) r (((m:ℝ)^260)⁻¹) := by
  filter_upwards [radius_geometric (K := 2*C^2) ht
    (show 0 < 3*r^2 by positivity) 260] with m hm A h
  exact h.sequence hr hC hm

end RadiusData
end KSZ

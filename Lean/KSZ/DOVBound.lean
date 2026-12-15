import KSZ.BarrierOrbit

/-!
# Unit-box control at all short durations

The external input is the simultaneous parabolic estimate of
Dauvergne, Ortmann and Virág, Corollary 10.7, restricted to initial
time zero. Replacing the Euclidean norm by the sum of absolute
coordinates enlarges the logarithmic factors. The factor u^(1/3)
controls the logarithmic singularity as u decreases to zero.
-/

open MeasureTheory
noncomputable section
namespace KSZ

/-- Deterministic weight in the reference estimate at initial time zero. -/
def dovWeight (u x y : ℝ) : ℝ :=
  let z := |x| + |y| + u + 2
  u ^ (1/3 : ℝ) * Real.log (2*z/u) ^ (4/3 : ℝ) * Real.log z ^ (2/3 : ℝ)

/-- The event quantifies over all durations and both endpoint positions.
It is contained in the event that the random constant exceeds m. -/
def DOVBound (DL : Law) : Prop :=
  ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ m : ℝ, 0 < m →
    (DL : Measure Kernel) {K | ∃ (u : ℝ) (hu : 0 < u) (x y : ℝ),
      m * dovWeight u x y < |timeSlice hu K x y + (x-y)^2/u|} ≤
        ENNReal.ofReal (c * Real.exp (-d * m ^ (3/2 : ℝ)))

/-- The untranslated estimate, uniform over all durations up to t. -/
def OriginBoxes (DL : Law) : Prop :=
  ∀ t : ℝ, 0 < t → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (u : ℝ) (hu : 0 < u), u ≤ t → ∀ a : ℝ, 1 ≤ a →
      (DL : Measure Kernel) {K | ∃ x ∈ Set.Icc (0:ℝ) 1, ∃ y ∈ Set.Icc (0:ℝ) 1,
        C*a < |timeSlice hu K x y + (x-y)^2/u|} ≤
          ENNReal.ofReal (C * Real.exp (-c*a))

namespace DOVBound

/-- Absorb the singular logarithm before raising to the power 4/3. -/
private theorem fourth {u z : ℝ} (hu : 0 < u) (hz : 0 < z) :
    u ^ (1/4 : ℝ) * Real.log (2*z/u) ≤ 4 * (2*z) ^ (1/4 : ℝ) := by
  have hr : 0 < 2*z/u := by positivity
  have hh : Real.log (2*z/u) ≤ 4 * (2*z/u) ^ (1/4 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hr (1/4 : ℝ))
    rw [Real.log_rpow hr] at h
    linarith
  refine (mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hu.le _)).trans_eq ?_
  rw [mul_left_comm, ← Real.mul_rpow hu.le hr.le,
    mul_div_cancel₀ _ hu.ne']

/-- All endpoint positions in the unit square share one bound. -/
theorem weight_le {u x y t : ℝ} (hu : 0 < u) (hut : u ≤ t)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    dovWeight u x y ≤ (4 * (2*(t+4)) ^ (1/4 : ℝ)) ^ (4/3 : ℝ) *
      Real.log (t+4) ^ (2/3 : ℝ) := by
  let z := |x| + |y| + u + 2
  have hz : 1 ≤ z := by unfold z; linarith [abs_nonneg x,abs_nonneg y]
  have ht : 0 < t := hu.trans_le hut
  have hz' : z ≤ t+4 := by
    unfold z
    rw [abs_of_nonneg hx.1, abs_of_nonneg hy.1]
    linarith [hx.2,hy.2]
  have hp : 0 < z := by linarith
  have hr : 1 ≤ 2*z/u := by
    rw [le_div_iff₀ hu]
    unfold z
    linarith [abs_nonneg x,abs_nonneg y]
  have h₁ := Real.log_nonneg hr
  have h₂ := Real.log_nonneg hz
  have h₃ : u ^ (1/4 : ℝ) * Real.log (2*z/u) ≤ 4 * (2*(t+4)) ^ (1/4 : ℝ) :=
    (fourth hu hp).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)) (by norm_num))
  have h₄ := Real.rpow_le_rpow (by positivity) h₃ (by norm_num : (0:ℝ) ≤ 4/3)
  rw [Real.mul_rpow (by positivity) h₁, ← Real.rpow_mul hu.le,
    show (1/4 : ℝ) * (4/3) = 1/3 by norm_num] at h₄
  exact mul_le_mul h₄
    (Real.rpow_le_rpow h₂ (Real.log_le_log hp hz') (by norm_num))
    (Real.rpow_nonneg h₂ _) (by positivity)

theorem origin {DL : Law} (h : DOVBound DL) : OriginBoxes DL := by
  obtain ⟨c,d,hc,hd,hb⟩ := h
  intro t ht
  let B := (4 * (2*(t+4)) ^ (1/4 : ℝ)) ^ (4/3 : ℝ) * Real.log (t+4) ^ (2/3 : ℝ)
  refine ⟨max c B,d,hc.trans_le (le_max_left _ _),hd,?_⟩
  intro u hu hut a ha
  have hpos : 0 < a := by linarith
  refine le_trans (measure_mono ?_) ((hb a hpos).trans ?_)
  · rintro K ⟨x,hx,y,hy,hK⟩
    refine ⟨u,hu,x,y,?_⟩
    rw [mul_comm]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      ((weight_le hu hut hx hy).trans (le_max_right _ B)) hpos.le) hK
  · have hpow : a ≤ a ^ (3/2 : ℝ) := by
      exact (Real.rpow_one a).symm.le.trans
        (Real.rpow_le_rpow_of_exponent_le ha (by norm_num))
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul (le_max_left _ _)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hpow (neg_nonpos.mpr hd.le)))
      (Real.exp_pos _).le (hc.le.trans (le_max_left _ _))

end DOVBound
end KSZ

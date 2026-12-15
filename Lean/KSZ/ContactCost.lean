import KSZ.WindowValue
import KSZ.PaperWindow

/-!
# The contact exponent

The two powers of η in the cell cost come from the shift and the pin.
Separating the density, marginal bounds and count makes it possible to
retain the exponent 7/6 instead of spending all the slack on convergence.
-/
open MeasureTheory Filter Topology Set
noncomputable section
namespace KSZ.Window
variable {W : ProfileLaw} {σ : ProbabilityMeasure ℝ} {μ : Law} {δ : ℝ}
variable (d : Window W σ) (t : Trial W μ δ)

/-- Small gap for the shifted lower profile at some point of the
comparison interval. The two barriers need not be ordered. -/
def contactEvent : Set WindowSample :=
  {p | ∃ x ∈ d.P.J, p.1.2 x - (p.1.1 x + p.2.2) < 10*d.η}

def contactCost := ∫ p, d.contactEvent.indicator (full t) p ∂d.law μ

theorem contact_le {a : ℝ} (h : d.ErrorControl t a) :
    d.contactCost t ≤ (∑ i, (d.data t i).cost) + a := by
  refine le_trans ?_ h.budget_le
  apply integral_mono_of_nonneg _ h.budget_integrable
  · filter_upwards with p
    by_cases hp : p ∈ d.contactEvent
    · rw [indicator_of_mem hp]
      apply h.near
      obtain ⟨x,hx,hl⟩ := hp
      intro hs
      linarith [hs.2 x hx]
    · rw [indicator_of_notMem hp]
      exact add_nonneg (d.total_nonneg t p) (h.loss_pos p)
  · exact ae_of_all _ fun p => indicator_nonneg (fun _ _ => Passes.nonneg) p

theorem sharp_contact_cost {m : ℕ} {A : ℝ} (hm : 1 ≤ (m:ℝ)) (ha : 1 ≤ A)
    (hη : (m:ℝ)^24*d.η^2 ≤ A) (hc : 169*d.c ≤ A)
    (h : d.ErrorControl t (((m:ℝ)^48)⁻¹))
    (hl : ∀ i, (m:ℝ)^20 * (d.data t i).lower ≤ 2*A^3)
    (hu : (∑ i, (d.data t i).upper) ≤ 3 * (m:ℝ)^2 * A^2) :
    (m:ℝ)^42 * d.contactCost t ≤ 7 * A^7 := by
  have hp : 0 < (m:ℝ) := zero_lt_one.trans_le hm
  have ha' : 0 < A := zero_lt_one.trans_le ha
  have hd := d.cpos
  have cell (i : Fin d.P.n) : (m:ℝ)^44 * (d.data t i).cost ≤ 2*A^5 * (d.data t i).upper := by
    have hu' := (d.data t i).upper_pos
    have hwidth : 169*d.c*((m:ℝ)^24*d.η^2) ≤ A*A :=
      mul_le_mul hc hη (by positivity) ha'.le
    calc
      _ ≤ (m:ℝ)^44 * ((d.data t i).lower * (d.data t i).upper * (169*d.c*d.η^2)) :=
        mul_le_mul_of_nonneg_left ((d.data t i).cost_le (d.regular t i)) (by positivity)
      _ = ((m:ℝ)^20 * (d.data t i).lower * (169*d.c*((m:ℝ)^24*d.η^2))) *
          (d.data t i).upper := by ring
      _ ≤ (2*A^3 * (A*A)) * (d.data t i).upper :=
        mul_le_mul_of_nonneg_right (mul_le_mul (hl i) hwidth (by positivity) (by positivity)) hu'
      _ = _ := by ring
  have hsum : (m:ℝ)^42 * (∑ i, (d.data t i).cost) ≤ 6 * A^7 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (m:ℝ)^2)
    calc
      _ = ∑ i, (m:ℝ)^44 * (d.data t i).cost := by rw [← Finset.mul_sum]; ring
      _ ≤ ∑ i, 2*A^5 * (d.data t i).upper := Finset.sum_le_sum fun i _ => cell i
      _ ≤ 2*A^5 * (3 * (m:ℝ)^2 * A^2) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hu (by positivity)
      _ = _ := by ring
  have he : (m:ℝ)^42 * (((m:ℝ)^48)⁻¹) ≤ A^7 := by
    refine le_trans ?_ (one_le_pow₀ ha)
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
    exact pow_le_pow_right₀ hm (by decide)
  have hc' := mul_le_mul_of_nonneg_left (d.contact_le t h) (by positivity : 0 ≤ (m:ℝ)^42)
  rw [mul_add] at hc'
  linarith only [hc',hsum,he]

/-- Absorb a subpolynomial loss into an arbitrary positive exponent slack. -/
theorem exponent_slack (T κ : ℝ) (hT : 0 < T) (hk : 0 < κ) :
    ∀ᶠ m : ℕ in atTop, 7 * ((m:ℝ) ^ (min κ 1))^7 ≤
      (m:ℝ)^42 * (T/(m:ℝ)^36) ^ (7/6-κ:ℝ) := by
  let b : ℝ := 7/6-κ
  let τ := min κ 1
  have hp : 0 < 36*κ-7*τ := by linarith [show τ ≤ κ from min_le_left _ _]
  have ht : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ht' := (tendsto_rpow_atTop hp).comp ht
  filter_upwards [ht.eventually_gt_atTop 0,ht'.eventually_ge_atTop (7 / T^b)] with m hm he
  have h := (div_le_iff₀ (by positivity : 0 < T^b)).mp he
  change _ ≤ (m:ℝ) ^ (36*κ-7*τ) * T^b at h
  calc
    _ ≤ ((m:ℝ) ^ (36*κ-7*τ) * T^b) * ((m:ℝ)^τ)^7 :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by
      change _ = _ * (T/(m:ℝ)^36)^b
      rw [Real.div_rpow hT.le (by positivity),← Real.rpow_natCast_mul hm.le,
        ← Real.rpow_mul_natCast hm.le]
      rw [← Real.rpow_natCast (m:ℝ) 42]
      rw [show (36*κ-7*τ) = ↑(42:ℕ) - (↑(36:ℕ) * b) - τ * ↑(7:ℕ) by
        norm_num; unfold b; ring,Real.rpow_sub hm, Real.rpow_sub hm]
      field_simp

end KSZ.Window

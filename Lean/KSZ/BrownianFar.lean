import KSZ.BrownianFarSup

/-!
# Distant Brownian increments against a quadratic penalty

In the shell a+n ≤ |v−x| < a+n+1, both endpoints lie within radius
a+n+1. A large Brownian difference therefore forces a large deviation
from the center at one endpoint. The resulting cubic exponent pays for
the quadratic threshold in a and a geometric sum in n.
-/
open Filter MeasureTheory Set
noncomputable section
namespace KSZ
namespace BrownianFar

private theorem exponent {a c : ℝ} (ha : 1 ≤ a) (n : ℕ) :
    -((c*(a+(n:ℝ))^2/2)^2)/(4*(a+n+1)) ≤ -(c^2/32)*a^2 + n*(-(c^2/32)) := by
  let t := a + (n:ℝ)
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  have ht : 1 ≤ t := by unfold t; linarith
  have h1 : a^2 + n ≤ t^2 := by
    unfold t
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) hn]
  have h2 : (t+1)*(a^2+n) ≤ 2*t^4 := calc
    _ ≤ (2*t)*t^2 := mul_le_mul (by linarith) h1 (by positivity) (by linarith)
    _ = 2*t^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by decide)) (by norm_num)
  change -((c*t^2/2)^2)/(4*(t+1)) ≤ _
  rw [div_le_iff₀ (by linarith : 0 < 4*(t+1))]
  nlinarith only [mul_le_mul_of_nonneg_left h2 (sq_nonneg c)]

private def shell (x c a : ℝ) (n : ℕ) : Set Profile :=
  {B | ∃ z, |z-x| ≤ a+n+1 ∧ c*(a+(n:ℝ))^2/2 < |B z - B x|}

private theorem cover (x : ℝ) {a c : ℝ} (ha : 1 ≤ a) (hc : 0 < c) :
    {B : Profile | ∃ y ∈ Icc (x-1) (x+1), ∃ v : ℝ,
      a < |v-x| ∧ c*(v-x)^2 < B v - B y} ⊆ ⋃ n, shell x c a n := by
  rintro B ⟨y,hy,v,hv,h⟩
  let n := ⌊|v-x|-a⌋₊
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  have hlo : a + (n:ℝ) ≤ |v-x| := by
    linarith [show (n:ℝ) ≤ |v-x|-a from Nat.floor_le (sub_nonneg.mpr hv.le)]
  have hhi : |v-x| ≤ a+n+1 := by
    linarith [show |v-x|-a < (n:ℝ)+1 from Nat.lt_floor_add_one _]
  have hm : c*(a+(n:ℝ))^2 ≤ c*(v-x)^2 := by
    apply mul_le_mul_of_nonneg_left _ hc.le
    exact (pow_le_pow_left₀ (by linarith) hlo 2).trans_eq (sq_abs _)
  refine mem_iUnion.mpr ⟨n, ?_⟩
  by_cases hv' : c*(a+(n:ℝ))^2/2 < |B v - B x|
  · exact ⟨v,hhi,hv'⟩
  refine ⟨y, abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩, ?_⟩
  linarith [le_abs_self (B v - B x), neg_le_abs (B y - B x)]

/-- Explicit version for every radius at least one. -/
theorem bound {W : ProfileLaw} (hw : TwoSided W) {a c : ℝ} (ha : 1 ≤ a) (hc : 0 < c)
    (x : ℝ) :
    (W : Measure Profile).real {B | ∃ y ∈ Icc (x-1) (x+1), ∃ v : ℝ,
      a < |v-x| ∧ c*(v-x)^2 < B v - B y} ≤
      (8 * (1 - Real.exp (-(c^2/32)))⁻¹) * Real.exp (-(c^2/32)*a^2) := by
  let k := c^2/32
  let q := Real.exp (-k)
  let M := 8 * Real.exp (-k*a^2)
  have hk : 0 < k := by unfold k; positivity
  have hq : 0 ≤ q := (Real.exp_pos _).le
  have hq' : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hk)
  have hm : 0 ≤ M := by unfold M; positivity
  have hn (n : ℕ) : 0 ≤ M*q^n := mul_nonneg hm (pow_nonneg hq n)
  have hs : Summable (fun n : ℕ => M*q^n) := (summable_geometric_of_lt_one hq hq').mul_left _
  have hb (n : ℕ) : (W : Measure Profile) (shell x c a n) ≤ ENNReal.ofReal (M*q^n) := by
    apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (hn n)).mpr
    have hr : 0 < a + n + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hlevel : 0 ≤ c * (a+(n:ℝ))^2/2 := by positivity
    refine (hw.sup_tail x hr hlevel).trans ?_
    unfold M q
    rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (exponent ha n)) (by norm_num)
  have hu := (measure_mono (μ := W.toMeasure) (cover x ha hc)).trans
    ((measure_iUnion_le _).trans (tsum_le_tsum hb))
  rw [← ENNReal.ofReal_tsum_of_nonneg hn hs] at hu
  refine ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
    (tsum_nonneg hn)).mp hu).trans_eq ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq hq']
  unfold M q k
  ring

end BrownianFar

theorem TwoSided.far {W : ProfileLaw} (hw : TwoSided W) {c : ℝ} (hc : 0 < c) :
    ∃ M k : ℝ, 0 < M ∧ 0 < k ∧ ∀ᶠ a : ℝ in atTop, ∀ x : ℝ,
      (W : Measure Profile).real {B | ∃ y ∈ Icc (x-1) (x+1), ∃ v : ℝ,
        a < |v-x| ∧ c*(v-x)^2 < B v - B y} ≤ M * Real.exp (-k*a^2) := by
  have hk : 0 < c^2/32 := by positivity
  have hq := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hk)
  refine ⟨8 * (1 - Real.exp (-(c^2/32)))⁻¹, c^2/32,
    mul_pos (by norm_num) (inv_pos.mpr (sub_pos.mpr hq)), hk, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with a ha
  exact BrownianFar.bound hw ha hc

end KSZ


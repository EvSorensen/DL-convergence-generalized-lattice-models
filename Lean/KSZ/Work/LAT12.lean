import KSZ.VertexSharp
import KSZ.Work.LAT11
import Mathlib.Analysis.PSeries

/-!
# A simultaneous upper envelope from a two-box tail (§4.3)

Index dyadic layers from the top of the time window downward. Give each
scale a geometric weight and each of the four integer box indices its
own summable weight. This avoids counting boxes intersecting an expanding
spatial window and covers the whole moving frame at once.
-/

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace KSZ.Work.LAT12
open KSZ.Model

/-- Unscaled score above the centering plane on a feasible pair. -/
def score (r : Rule) (c : Scales) (ω : Noise) (k i l j : ℤ) : ℝ :=
  height r ω (i,k-i) (l-k).toNat (j-i).toNat -
    (c.mx * ((j-i : ℤ) : ℝ) + c.my * ((l-j-(k-i) : ℤ) : ℝ))

/-- The box widths are full widths. The time and space centers are real. -/
def boxExcess (r : Rule) (c : Scales) (m K L U V M : ℝ) : Set Noise :=
  {ω | ∃ k i l j : ℤ, i ≤ j ∧ k-i ≤ l-j ∧
    m/2 ≤ (l:ℝ)-k ∧ (l:ℝ)-k ≤ 2*m ∧
    |(k:ℝ)-K| ≤ m/2 ∧ |(l:ℝ)-L| ≤ m/2 ∧
    |((i:ℝ)-c.v*k)-U| ≤ m^(2/3:ℝ)/2 ∧ |((j:ℝ)-c.v*l)-V| ≤ m^(2/3:ℝ)/2 ∧
    M < score r c ω k i l j}

/-- The separated-box conclusion of LAT-11 at a single speed. -/
def TwoBox (r : Rule) (c : Scales) (e : Environment) (C b : ℝ) : Prop :=
  ∀ m K L U V a : ℝ, 1 ≤ m → |L-K| ≤ 4*m → 1 ≤ a →
    (e.law : Measure Noise)
      (boxExcess r c m K L U V (C * a * m^(1/3:ℝ) - b * (V-U)^2 / m)) ≤
        ENNReal.ofReal (C * Real.exp (-b*a))

/-- The logarithmic factor in the global estimate. -/
def weight (a h x y : ℝ) := a + max (Real.log (1/h)) 0 + Real.log (2+|x|+|y|)

/-- One event for all endpoints, using each station's own layer. -/
def Good (r : Rule) (c : Scales) (n : ℕ) (T a C b : ℝ) (ω : Noise) : Prop :=
  ∀ k i l j : ℤ, |(k:ℝ) / N n| ≤ T → |(l:ℝ) / N n| ≤ T →
    k < l → i ≤ j → k-i ≤ l-j →
    let h := (l:ℝ) / N n - (k:ℝ) / N n
    let x := vertexSpace c n k i
    let y := vertexSpace c n l j
    grid r c n ω k i l j ≤ C * h^(1/3:ℝ) * weight a h x y - b * (y-x)^2 / h

/-- Only the positive prefactor is allowed to grow with the time window. -/
def Envelope (r : Rule) (c : Scales) (e : Environment) (b : ℝ) : Prop :=
  ∀ T : ℝ, 1 ≤ T → ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (a : ℝ), 1 ≤ a →
    (e.law : Measure Noise) {ω | ¬ Good r c n T a C b ω} ≤
      ENNReal.ofReal (C * Real.exp (-b*a))

/-! ### Simultaneous control over a countable family of boxes -/

abbrev Cell := ℤ × ℤ × ℤ × ℤ

def cost (z : ℤ) := 2 * Real.log (1 + |(z:ℝ)|)

def budget (b a : ℝ) (d : ℕ) (p : Cell) : ℝ :=
  a + ((d:ℝ) + cost p.1 + cost p.2.1 + cost p.2.2.1 + cost p.2.2.2) / b

theorem budget_ge {b a : ℝ} (hb : 0 < b) (d : ℕ) (p : Cell) : a ≤ budget b a d p := by
  have hc (z : ℤ) : 0 ≤ cost z :=
    mul_nonneg (by norm_num) (Real.log_nonneg (le_add_of_nonneg_right (abs_nonneg _)))
  exact le_add_of_nonneg_right (div_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (Nat.cast_nonneg d) (hc _)) (hc _)) (hc _)) (hc _)) hb.le)

/-- Each lattice coordinate contributes a shifted inverse-square series. -/
private theorem cost_summable : Summable (fun z : ℤ => Real.exp (-cost z)) := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2))
  apply Summable.of_nat_of_neg
  on_goal 2 => simp_rw [cost, Int.cast_neg, abs_neg]
  all_goals
    refine h.congr fun n => ?_
    rw [Nat.cast_add, Nat.cast_one, add_comm, Real.exp_neg]
    simp only [cost, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    rw [two_mul, Real.exp_add, Real.exp_log (by positivity), sq]

private def massWeight (q : ℕ × Cell) : ℝ :=
  Real.exp (-((q.1:ℝ) + cost q.2.1 + cost q.2.2.1 + cost q.2.2.2.1 + cost q.2.2.2.2))

private theorem massWeight_summable : Summable massWeight := by
  have hc (z : ℤ) := (Real.exp_pos (-cost z)).le
  have h₂ := cost_summable.mul_of_nonneg cost_summable hc hc
  have h₃ := cost_summable.mul_of_nonneg h₂ hc (fun _ => by positivity)
  have h₄ := cost_summable.mul_of_nonneg h₃ hc (fun _ => by positivity)
  unfold massWeight
  simpa only [neg_add, Real.exp_add, mul_assoc] using
    Real.summable_exp_neg_nat.mul_of_nonneg h₄ (fun _ => by positivity) (fun _ => by positivity)

/-- Sum over all depths and lattice cells, retaining the same exponential rate. -/
theorem sum_budget {C b : ℝ} (hC : 0 < C) (hb : 0 < b) :
    ∃ K : ℝ, 0 < K ∧ ∀ (P : Measure Noise) (a : ℝ) (E : ℕ → Cell → Set Noise),
      (∀ d p, P (E d p) ≤ ENNReal.ofReal (C * Real.exp (-b * budget b a d p))) →
      P (⋃ d, ⋃ p, E d p) ≤ ENNReal.ofReal (K * Real.exp (-b * a)) := by
  have hw (q : ℕ × Cell) : 0 < massWeight q := Real.exp_pos _
  refine ⟨C * ∑' q, massWeight q, mul_pos hC
    (massWeight_summable.tsum_pos (fun q => (hw q).le) 0 (hw 0)), ?_⟩
  intro P a E h
  have he (q : ℕ × Cell) : P (E q.1 q.2) ≤
      ENNReal.ofReal (C * Real.exp (-b * a) * massWeight q) := by
    refine (h q.1 q.2).trans_eq ?_
    rw [massWeight, mul_assoc, ← Real.exp_add, budget, mul_add, neg_mul b (_ / _),
      mul_div_cancel₀ _ hb.ne']
  have hn (q : ℕ × Cell) : 0 ≤ C * Real.exp (-b * a) * massWeight q :=
    mul_nonneg (mul_nonneg hC.le (Real.exp_pos _).le) (hw q).le
  rw [← Set.iUnion_prod' (fun q : ℕ × Cell => E q.1 q.2)]
  refine (measure_iUnion_le _).trans ((tsum_le_tsum he).trans_eq ?_)
  rw [← ENNReal.ofReal_tsum_of_nonneg hn (massWeight_summable.mul_left _), tsum_mul_left,
    mul_right_comm]

/-- Count scales down from the whole time window, truncating at a single layer. -/
def size (N T : ℝ) (d : ℕ) : ℝ := max 1 (2 * T * N / 2^d)

theorem dyadic {N T h : ℝ} (hN : 0 < N) (hT : 1 ≤ T) (hh : 0 < h)
    (hl : 1 ≤ N*h) (hu : h ≤ 2*T) :
    ∃ d : ℕ, let m := size N T d
      1 ≤ m ∧ m ≤ N*h ∧ N*h ≤ 2*m ∧
        (d:ℝ) ≤ (Real.log (4*T) + max (Real.log (1/h)) 0) / Real.log 2 := by
  have hT' : 0 < T := by linarith
  obtain ⟨d,hd,hd'⟩ := exists_nat_pow_near
    (show 1 ≤ 4*T/h from (le_div_iff₀ hh).mpr (by linarith)) (one_lt_two : (1:ℝ) < 2)
  have hp : (0:ℝ) < 2^d := by positivity
  refine ⟨d, le_max_left _ _, max_le hl ?_, ?_, ?_⟩
  · rw [pow_succ] at hd'
    apply (div_le_iff₀ hp).mpr
    linarith only [mul_lt_mul_of_pos_left ((div_lt_iff₀ hh).mp hd') hN]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num : (0:ℝ) ≤ 2))
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hp).mpr
    linarith only [mul_le_mul_of_nonneg_left ((le_div_iff₀ hh).mp hd) hN.le]
  · apply (le_div_iff₀ (Real.log_pos one_lt_two)).mpr
    rw [← Real.log_pow]
    refine (Real.log_le_log hp hd).trans ?_
    rw [show 4*T/h = 4*T*(1/h) by ring, Real.log_mul (by positivity) (by positivity)]
    exact add_le_add_right (le_max_left _ _) _

theorem cost_bound {z A : ℝ} {d : ℕ} (hA : 0 ≤ A) (hz : |z| ≤ A * (2:ℝ)^d) :
    Real.log (1 + |(⌊z⌋:ℝ)|) ≤ Real.log (2 + A) + d * Real.log 2 := by
  have hf : |(⌊z⌋:ℝ)| ≤ A * (2:ℝ)^d + 1 := by
    obtain ⟨hl,hu⟩ := abs_le.mp hz
    exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one z], by linarith [Int.floor_le z]⟩
  rw [← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  linarith only [hf, one_le_pow₀ (one_le_two : (1:ℝ) ≤ 2) (n := d)]

theorem scale_ratio {N T : ℝ} (hN : 0 < N) (hT : 1 ≤ T) (d : ℕ) :
    N / size N T d ≤ (2:ℝ)^d ∧ (N / size N T d)^(2/3:ℝ) ≤ (2:ℝ)^d := by
  have hm : 0 < size N T d := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h : N / size N T d ≤ (2:ℝ)^d := by
    apply (div_le_iff₀ hm).mpr
    rw [mul_comm]
    have hs : 2*T*N / 2^d ≤ size N T d := le_max_right _ _
    exact le_trans (by nlinarith : N ≤ 2*T*N) ((div_le_iff₀ (by positivity)).mp hs)
  exact ⟨h, (Real.rpow_le_rpow (by positivity) h (by norm_num : (0:ℝ) ≤ 2/3)).trans
    (Real.rpow_le_self_of_one_le (one_le_pow₀ one_le_two) (by norm_num))⟩

/-! ### Covering a pair of vertices -/

private def center (m : ℝ) (z : ℤ) : ℝ := ((z:ℝ)+1/2)*m

private theorem covers {m : ℝ} (hm : 0 < m) (x : ℝ) :
    |x - center m ⌊x/m⌋| ≤ m/2 := by
  have ha := (le_div_iff₀ hm).mp (Int.floor_le (x/m))
  have hb := (div_lt_iff₀ hm).mp (Int.lt_floor_add_one (x/m))
  unfold center
  rw [abs_le]
  constructor <;> linarith

private def cell (c : Scales) (m : ℝ) (k i l j : ℤ) : Cell :=
  (⌊(k:ℝ)/m⌋, ⌊(l:ℝ)/m⌋, ⌊((i:ℝ)-c.v*k)/m^(2/3:ℝ)⌋, ⌊((j:ℝ)-c.v*l)/m^(2/3:ℝ)⌋)

private theorem time_index {N m T : ℝ} {d : ℕ} (hN : 0 < N) (hm : 0 < m)
    (hr : N / m ≤ (2:ℝ)^d) {k : ℤ} (hk : |(k:ℝ) / N| ≤ T) :
    |(k:ℝ)/m| ≤ T * (2:ℝ)^d := by
  rw [show (k:ℝ)/m = ((k:ℝ)/N)*(N/m) by field_simp, abs_mul,
    abs_of_pos (div_pos hN hm)]
  exact mul_le_mul hk hr (by positivity) ((abs_nonneg _).trans hk)

private theorem spatial_index {c : Scales} {n d : ℕ} {m : ℝ} (hm : 0 < m)
    (hr : (N n / m)^(2/3:ℝ) ≤ (2:ℝ)^d) (k i : ℤ) :
    |((i:ℝ)-c.v*k)/m^(2/3:ℝ)| ≤ c.β * |vertexSpace c n k i| * (2:ℝ)^d := by
  have hn : 0 < N n := by unfold N; positivity
  have hb := c.hb
  have h : ((i:ℝ)-c.v*k)/m^(2/3:ℝ) =
      c.β * vertexSpace c n k i * (N n / m)^(2/3:ℝ) := by
    rw [Real.div_rpow hn.le hm.le, vertexSpace, space]
    field_simp
  rw [h, abs_mul, abs_mul, abs_of_pos hb, abs_of_pos (Real.rpow_pos_of_pos (div_pos hn hm) _)]
  exact mul_le_mul_of_nonneg_left hr (by positivity)

private theorem log_space {β x y : ℝ} (hb : 0 < β) :
    Real.log (2 + β*|x|) ≤ Real.log (2+β) + Real.log (2+|x|+|y|) := by
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  nlinarith [abs_nonneg x, abs_nonneg y, mul_nonneg hb.le (abs_nonneg y)]

private theorem log_weight {a : ℝ} (ha : 1 ≤ a) (h x y : ℝ) :
    1 ≤ weight a h x y := by
  have hw := Real.log_nonneg (show 1 ≤ 2+|x|+|y| by linarith [abs_nonneg x,abs_nonneg y])
  unfold weight
  linarith [le_max_right (Real.log (1/h)) 0]

-- The four logarithmic costs can be absorbed at once. In particular
-- none of the constants below depends on a spatial cutoff.
private def depthFactor (T : ℝ) := (Real.log (4*T) + 1) / Real.log 2

private def factor (T β b : ℝ) :=
  1 + (9 * depthFactor T + 4 * Real.log (2+T) + 4 * Real.log (2+β) + 4) / b

private theorem factor_pos {T β b : ℝ} (hT : 1 ≤ T) (hβ : 0 < β) (hb : 0 < b) :
    0 < factor T β b := by
  have ht := Real.log_nonneg (show 1 ≤ 4*T by linarith)
  have hu := Real.log_nonneg (show 1 ≤ 2+T by linarith)
  have hv := Real.log_nonneg (show 1 ≤ 2+β by linarith)
  have hl := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  unfold factor depthFactor
  positivity

private theorem absorb {T β b a h x y : ℝ} {d : ℕ} {p : Cell}
    (hT : 1 ≤ T) (hβ : 0 < β) (hb : 0 < b) (ha : 1 ≤ a)
    (hd : (d:ℝ) ≤ (Real.log (4*T) + max (Real.log (1/h)) 0) / Real.log 2)
    (hk : cost p.1 ≤ 2 * (Real.log (2+T) + d * Real.log 2))
    (hl : cost p.2.1 ≤ 2 * (Real.log (2+T) + d * Real.log 2))
    (hi : cost p.2.2.1 ≤ 2 * (Real.log (2+β*|x|) + d * Real.log 2))
    (hj : cost p.2.2.2 ≤ 2 * (Real.log (2+β*|y|) + d * Real.log 2)) :
    budget b a d p ≤ factor T β b * weight a h x y := by
  let W := weight a h x y
  have hW : 1 ≤ W := log_weight ha h x y
  have ht := Real.log_nonneg (show 1 ≤ 4*T by linarith)
  have hu := Real.log_nonneg (show 1 ≤ 2+T by linarith)
  have hv := Real.log_nonneg (show 1 ≤ 2+β by linarith)
  have he := Real.log_nonneg (show 1 ≤ 2+|x|+|y| by linarith [abs_nonneg x,abs_nonneg y])
  have hr := le_max_right (Real.log (1/h)) 0
  have h₁ : a ≤ W := by unfold W weight; linarith
  have h₂ : max (Real.log (1/h)) 0 ≤ W := by unfold W weight; linarith
  have h₃ : Real.log (2+|x|+|y|) ≤ W := by unfold W weight; linarith
  have hD : (d:ℝ) ≤ depthFactor T * W := by
    refine hd.trans ?_
    rw [depthFactor, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (Real.log_nonneg (by norm_num))
    nlinarith only [h₂, mul_le_mul_of_nonneg_left hW ht]
  have hlog : (d:ℝ) * Real.log 2 ≤ d := by
    have hu := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hx := log_space (x := x) (y := y) hβ
  have hy := log_space (x := y) (y := x) hβ
  rw [show 2 + |y| + |x| = 2 + |x| + |y| by ring] at hy
  unfold budget factor
  rw [add_mul, one_mul, div_mul_eq_mul_div]
  refine add_le_add h₁ (div_le_div_of_nonneg_right ?_ hb.le)
  change _ ≤ _ * W
  linarith only [hk,hl,hi,hj,hx,hy,hlog,hD,h₃,
    mul_le_mul_of_nonneg_left hW hu, mul_le_mul_of_nonneg_left hW hv]

private theorem cell_budget {c : Scales} {n d : ℕ} {T h a b : ℝ}
    (hT : 1 ≤ T) (hb : 0 < b) (ha : 1 ≤ a)
    (hd : (d:ℝ) ≤ (Real.log (4*T) + max (Real.log (1/h)) 0) / Real.log 2)
    {k l : ℤ} (hk : |(k:ℝ) / N n| ≤ T) (hl : |(l:ℝ) / N n| ≤ T) (i j : ℤ) :
    budget b a d (cell c (size (N n) T d) k i l j) ≤
      factor T c.β b * weight a h (vertexSpace c n k i) (vertexSpace c n l j) := by
  have hn : 0 < N n := by unfold N; positivity
  have hm : 0 < size (N n) T d := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨hr,hs⟩ := scale_ratio hn hT d
  have hβ := c.hb
  have hT' : 0 ≤ T := by linarith
  exact absorb hT hβ hb ha hd
    (mul_le_mul_of_nonneg_left (cost_bound hT' (time_index hn hm hr hk)) (by norm_num))
    (mul_le_mul_of_nonneg_left (cost_bound hT' (time_index hn hm hr hl)) (by norm_num))
    (mul_le_mul_of_nonneg_left (cost_bound (mul_nonneg hβ.le (abs_nonneg _))
      (spatial_index (c := c) hm hs k i)) (by norm_num))
    (mul_le_mul_of_nonneg_left (cost_bound (mul_nonneg hβ.le (abs_nonneg _))
      (spatial_index (c := c) hm hs l j)) (by norm_num))

/-- Replace a box-center displacement by the true spatial displacement,
losing half the quadratic penalty and one unit of the fluctuation scale. -/
theorem transfer {N m h α β C b A D x y F : ℝ}
    (hN : 0 < N) (hm : 0 < m) (hh : 0 < h) (hle : m ≤ N*h)
    (ha : 0 < α) (hb : 0 < β) (hC : 0 < C) (hc : 0 < b) (hA : 1 ≤ A)
    (hD : |β * N^(2/3:ℝ) * (y-x) - D| ≤ m^(2/3:ℝ))
    (hF : F ≤ C * A * m^(1/3:ℝ) - b * D^2 / m) :
    F / (α * N^(1/3:ℝ)) ≤ ((C+b)/α) * h^(1/3:ℝ) * A -
      (b * β^2 / (2 * α)) * (y-x)^2 / h := by
  have hp (t : ℝ) (ht : 0 < t) : (t^(2/3:ℝ))^2 = t^(1/3:ℝ) * t := by
    rw [← Real.rpow_mul_natCast ht.le, ← Real.rpow_add_one ht.ne']
    congr 1
    norm_num
  let U := β * N^(2/3:ℝ) * (y-x)
  have hU : U^2 / 2 ≤ D^2 + m^(1/3:ℝ) * m := by
    change |U-D| ≤ _ at hD
    have hs := pow_le_pow_left₀ (abs_nonneg _) hD 2
    rw [sq_abs, hp m hm] at hs
    linarith only [hs, sq_nonneg (U - 2*D)]
  have hs : m^(1/3:ℝ) ≤ N^(1/3:ℝ) * h^(1/3:ℝ) := by
    rw [← Real.mul_rpow hN.le hh.le]
    exact Real.rpow_le_rpow hm.le hle (by norm_num)
  have hCA : C*A + b ≤ (C+b)*A := by
    linarith only [mul_le_mul_of_nonneg_left hA hc.le]
  have hA' : 0 < A := zero_lt_one.trans_le hA
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    F ≤ (C*A + b) * m^(1/3:ℝ) - b * U^2 / (2*m) := by
      refine hF.trans ?_
      field_simp
      linarith only [mul_le_mul_of_nonneg_left hU hc.le]
    _ ≤ (C+b)*A * (N^(1/3:ℝ) * h^(1/3:ℝ)) - b * U^2 / (2*(N*h)) := by
      exact sub_le_sub (mul_le_mul hCA hs (by positivity) (by positivity))
        (div_le_div_of_nonneg_left (by positivity [hb]) (by positivity) (by gcongr))
    _ = _ := by
      unfold U
      rw [mul_pow, mul_pow, hp N hN]
      field_simp

/-! ### The simultaneous event -/

private def exception (r : Rule) (c : Scales) (C b m A : ℝ) (p : Cell) : Set Noise :=
  let U := center (m^(2/3:ℝ)) p.2.2.1
  let V := center (m^(2/3:ℝ)) p.2.2.2
  boxExcess r c m (center m p.1) (center m p.2.1) U V
    (C * A * m^(1/3:ℝ) - b * (V-U)^2 / m)

-- Even the pairs of boxes outside the temporal range can be included
-- in the union. They contain no admissible vertex pair.
private theorem exception_le {r : Rule} {c : Scales} {e : Environment} {C b m A : ℝ}
    (ht : TwoBox r c e C b) (hm : 1 ≤ m) (ha : 1 ≤ A) (p : Cell) :
    (e.law : Measure Noise) (exception r c C b m A p) ≤ ENNReal.ofReal (C * Real.exp (-b*A)) := by
  by_cases h : |center m p.2.1 - center m p.1| ≤ 4*m
  · exact ht m _ _ _ _ A hm h ha
  have he : exception r c C b m A p = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro ω ⟨k,i,l,j,_,_,h₁,h₂,hk,hl,_⟩
    obtain ⟨hk₁,hk₂⟩ := abs_le.mp hk
    obtain ⟨hl₁,hl₂⟩ := abs_le.mp hl
    exact h (abs_le.mpr ⟨by linarith, by linarith⟩)
  rw [he,measure_empty]
  exact bot_le

private theorem score_bound {r : Rule} {c : Scales} {n : ℕ} {ω : Noise}
    {C b m A h : ℝ} (hC : 0 < C) (hb : 0 < b) (hm : 1 ≤ m) (hA : 1 ≤ A)
    {k i l j : ℤ} (hf : i ≤ j) (hf' : k-i ≤ l-j) (hh : 0 < h)
    (ht : N n * h = (l:ℝ)-k) (h₁ : m ≤ N n * h) (h₂ : N n * h ≤ 2*m)
    (he : ω ∉ exception r c C b m A (cell c m k i l j)) :
    let x := vertexSpace c n k i
    let y := vertexSpace c n l j
    grid r c n ω k i l j ≤ ((C+b)/c.α) * h^(1/3:ℝ) * A -
      (b * c.β^2 / (2*c.α)) * (y-x)^2 / h := by
  intro x y
  let U := center (m^(2/3:ℝ)) ⌊((i:ℝ)-c.v*k)/m^(2/3:ℝ)⌋
  let V := center (m^(2/3:ℝ)) ⌊((j:ℝ)-c.v*l)/m^(2/3:ℝ)⌋
  have hp := lt_of_lt_of_le zero_lt_one hm
  have hi : |((i:ℝ)-c.v*k)-U| ≤ m^(2/3:ℝ)/2 := covers (by positivity) _
  have hj : |((j:ℝ)-c.v*l)-V| ≤ m^(2/3:ℝ)/2 := covers (by positivity) _
  have hF : score r c ω k i l j ≤ C * A * m^(1/3:ℝ) - b * (V-U)^2 / m := by
    by_contra! hbad
    exact he ⟨k,i,l,j,hf,hf',by linarith,by linarith,
      covers hp _,covers hp _,hi,hj,hbad⟩
  have hn : 0 < N n := by unfold N; positivity
  have hs : 0 < space c n := mul_pos c.hb (by positivity)
  have hD : |c.β * N n^(2/3:ℝ) * (y-x) - (V-U)| ≤ m^(2/3:ℝ) := by
    change |space c n * (vertexSpace c n l j - vertexSpace c n k i) - (V-U)| ≤ _
    rw [vertexSpace,vertexSpace,mul_sub,mul_div_cancel₀ _ hs.ne',mul_div_cancel₀ _ hs.ne']
    obtain ⟨hi₁,hi₂⟩ := abs_le.mp hi
    obtain ⟨hj₁,hj₂⟩ := abs_le.mp hj
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [grid, ite_eq_left ⟨hf,hf'⟩]
  exact transfer hn hp hh h₁ c.ha c.hb hC hb hA hD hF

/-- The global estimate of Lemma `lem:scaled`. The decay rate is common
to all windows. The loss of half the quadratic penalty comes solely from
replacing the box centers by the actual endpoints. -/
theorem global_envelope {r : Rule} {c : Scales} {e : Environment} {C b : ℝ}
    (ht : TwoBox r c e C b) (hC : 0 < C) (hb : 0 < b) :
    ∃ γ : ℝ, 0 < γ ∧ Envelope r c e γ := by
  obtain ⟨K,hK,hsum⟩ := sum_budget hC hb
  have hα := c.ha
  have hβ := c.hb
  let γ := min b (b * c.β^2 / (2*c.α))
  refine ⟨γ, by unfold γ; positivity, ?_⟩
  intro T hT
  let M := max K (((C+b)/c.α) * factor T c.β b)
  refine ⟨M, hK.trans_le (le_max_left _ _), ?_⟩
  intro n a ha
  have hn : 0 < N n := by unfold N; positivity
  let E := fun d p => exception r c C b (size (N n) T d) (budget b a d p) p
  have hE := hsum (e.law : Measure Noise) a E fun d p =>
    exception_le ht (le_max_left _ _) (ha.trans (budget_ge hb d p)) p
  refine le_trans (measure_mono ?_) (hE.trans (ENNReal.ofReal_le_ofReal ?_))
  · intro ω hbad
    by_contra he
    apply hbad
    intro k i l j hk hl hkl hf hf' h x y
    have hh : 0 < h := sub_pos.mpr (div_lt_div_of_pos_right (by exact_mod_cast hkl) hn)
    have heq : N n * h = (l:ℝ)-k := by
      unfold h
      rw [mul_sub,mul_div_cancel₀ _ hn.ne',mul_div_cancel₀ _ hn.ne']
    have hgap : 1 ≤ N n * h := by
      rw [heq]
      exact_mod_cast (show 1 ≤ l-k by omega)
    have hu : h ≤ 2*T := by
      unfold h
      linarith only [(abs_le.mp hk).1,(abs_le.mp hl).2]
    obtain ⟨d,hm,h₁,h₂,hd⟩ := dyadic hn hT hh hgap hu
    let m := size (N n) T d
    let p := cell c m k i l j
    have hgood : ω ∉ E d p := fun hw => he (mem_iUnion.mpr ⟨d,mem_iUnion.mpr ⟨p,hw⟩⟩)
    have hbase := score_bound (r := r) (c := c) (ω := ω) hC hb hm
      (ha.trans (budget_ge hb d p)) hf hf' hh heq h₁ h₂ hgood
    refine hbase.trans (sub_le_sub ?_ ?_)
    · have hcost : budget b a d p ≤ factor T c.β b * weight a h x y :=
        cell_budget hT hb ha hd hk hl i j
      refine (mul_le_mul_of_nonneg_left hcost (by positivity)).trans ?_
      rw [← mul_assoc, mul_right_comm ((C+b)/c.α)]
      have hw : 0 ≤ weight a h x y := zero_le_one.trans (log_weight ha h x y)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hw
    · exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)) hh.le
  · have hγ : γ ≤ b := min_le_left _ _
    exact mul_le_mul (le_max_left _ _)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hγ) (by linarith)))
      (Real.exp_pos _).le (hK.le.trans (le_max_left _ _))

/-- The box hypothesis at the original characteristic, uniformly over the
environment. The centering identity holds at every grid normalization. -/
theorem canonical_boxes (src : IN01.Source) {b : Boundary} {r : Rule} (pc : b.PC r) :
    ∃ C q : ℝ, 0 < C ∧ 0 < q ∧ ∀ e : Environment, TwoBox r (b.pcScales pc) e C q := by
  obtain ⟨J,δ,C,q,_,hd,_,hC,hq,hbox⟩ := LAT11.two_box_around_zero src pc
  refine ⟨C,q,hC,hq,?_⟩
  intro e m K L U V a hm _ ha
  have h := hbox 0 ⟨by linarith,hd.le⟩ e K U L V m a hm ha
  rw [b.velocity_zero] at h
  have htail := ENNReal.ofReal_le_ofReal h
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at htail
  have inside {k i : ℤ} {t u : ℝ} (hk : |(k:ℝ)-t| ≤ m/2)
      (hi : |((i:ℝ)-b.v*k)-u| ≤ m^(2/3:ℝ)/2) :
      LAT10.InBox b.v (t-m/2) (u-m^(2/3:ℝ)/2) m (m^(2/3:ℝ)) k i := by
    obtain ⟨hl,hr⟩ := abs_le.mp hk
    obtain ⟨hu,hv⟩ := abs_le.mp hi
    unfold LAT10.InBox LAT10.movingPos
    simp only [mem_Icc]
    exact ⟨⟨by linarith,by linarith⟩,by constructor <;> linarith⟩
  refine (measure_mono ?_).trans htail
  rintro ω ⟨k,i,l,j,hf,hf',ht,ht',hk,hl,hi,hj,hs⟩
  have hr : i ≤ j ∧ k-i ≤ l-j := ⟨hf,hf'⟩
  refine ⟨k,i,l,j,inside hk hi,inside hl hj,hr,ht,ht',?_⟩
  have hv : 0 < vertical (b.pcScales pc) 0 :=
    mul_pos (b.pcScales pc).ha (Real.rpow_pos_of_pos (by unfold N; positivity) _)
  rw [LAT10.centeredHeight_zero_eq_grid_mul J 0 ω hr,grid,ite_eq_left hr,
    mul_div_cancel₀ _ hv.ne']
  exact hs

/-- The simultaneous global bound for the PC model, using only the
mixed transform in addition to the model data. -/
theorem global_pc (src : IN01.Source) {b : Boundary} {r : Rule} (pc : b.PC r)
    (e : Environment) : ∃ q : ℝ, 0 < q ∧ Envelope r (b.pcScales pc) e q := by
  obtain ⟨_,_,hC,hq,h⟩ := canonical_boxes src pc
  exact global_envelope (h e) hC hq

end KSZ.Work.LAT12

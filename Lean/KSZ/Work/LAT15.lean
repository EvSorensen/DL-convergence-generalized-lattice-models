import KSZ.Work.LAT14
import KSZ.Work.LAT80

/-!
# Modulus for perturbed endpoints (§5)

Follow the first and last branches of a confined tree. At each split a
parabolic deficit controls the child displacements. Changing one endpoint
requires replacing only the terminal connector, since superadditivity
absorbs every sibling. A common intermediate pair gives both directions.
-/

open Filter MeasureTheory Topology
open scoped ENNReal

noncomputable section

open KSZ.Model KSZ.Work.LAT14

namespace KSZ.Work.LAT15

/-- Each halving of the duration multiplies the score scale by `q`. -/
def q : ℝ := (1/2 : ℝ) ^ (1/3 : ℝ)

theorem q_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) _

theorem q_lt : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)

theorem q_cube : q^3 = 1/2 := by
  rw [q, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 1/2),
    show (1/3 : ℝ) * (↑(3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]

theorem contract : 3/5 < q^2 := by
  apply lt_of_pow_lt_pow_left₀ 3 (sq_nonneg _)
  rw [← pow_mul, Nat.mul_comm, pow_mul, q_cube]
  norm_num

/-- Parabolic loss controls the distance to the straight segment at the actual cut fraction. -/
private theorem split_deviation {K A s w t r x y z : ℝ}
    (hK : 0 < K) (hA : 0 < A) (hs : 0 < s) (hw : 0 ≤ w)
    (ht : 0 < t) (hr : 0 < r) (hr' : r < 1) (hts : t ≤ K*s^3)
    (hloss : (z-x)^2/(r*t) + (y-z)^2/((1-r)*t) - (y-x)^2/t ≤ 4*A*w*s) :
    |z - ((1-r)*x + r*y)| ≤ Real.sqrt (4*A*K) * Real.sqrt w * s^2 := by
  rw [KSZ.parabolicLoss x y z ht hr hr'] at hloss
  have hden : t*r*(1-r) ≤ K*s^3 :=
    calc
      _ ≤ t*r := mul_le_of_le_one_right (by positivity) (sub_le_self _ hr.le)
      _ ≤ t := mul_le_of_le_one_right ht.le hr'.le
      _ ≤ _ := hts
  apply abs_le_of_sq_le_sq _ (by positivity)
  have h₁ := sub_pos.mpr hr'
  calc
    _ ≤ 4*A*w*s * (t*r*(1-r)) := (div_le_iff₀ (by positivity)).mp hloss
    _ ≤ 4*A*w*s * (K*s^3) := mul_le_mul_of_nonneg_left hden (by positivity)
    _ = _ := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hw]
      ring

/-- Propagation of the displacement estimate to both children. -/
def Stable (K A B : ℝ) : Prop :=
  ∀ {s w u v x z y F G H : ℝ},
      0 < s → 1 ≤ w → 0 < u → 0 < v → u ≤ 3/5*(u+v) → v ≤ 3/5*(u+v) →
      u+v ≤ K*s^3 → |F + (y-x)^2/(u+v)| ≤ A*w*s → |G + (z-x)^2/u| ≤ A*w*s →
      |H + (y-z)^2/v| ≤ A*w*s → F ≤ G+H+A*w*s → |y-x| ≤ B * Real.sqrt w * s^2 →
      |z-x| ≤ B * Real.sqrt w * (q*s)^2 ∧ |y-z| ≤ B * Real.sqrt w * (q*s)^2

/-- A single displacement constant works at all depths when both child durations are
at most three fifths of their parent's duration. -/
theorem contraction {K A R : ℝ} (hK : 0 < K) (hA : 0 < A) (hR : 1 ≤ R) :
    ∃ B : ℝ, 2*R ≤ B ∧ Stable K A B := by
  let D := Real.sqrt (4*A*K)
  let B := 2*R + D/(q^2 - 3/5)
  have hgap := sub_pos.mpr contract
  have hD : D + 3/5*B ≤ q^2*B := by
    have h : D/(q^2 - 3/5) ≤ B := le_add_of_nonneg_left (by linarith)
    linarith only [(div_le_iff₀ hgap).mp h]
  refine ⟨B, le_add_of_nonneg_right (div_nonneg (Real.sqrt_nonneg _) hgap.le), ?_⟩
  intro s w u v x z y F G H hs hw hu hv hu' hv' ht hf hg hh hcut hd
  have hw₀ : 0 ≤ w := zero_le_one.trans hw
  have huv := add_pos hu hv
  let r := u/(u+v)
  have hr : 0 < r := div_pos hu huv
  have hr' : r ≤ 3/5 := (div_le_iff₀ huv).mpr hu'
  have hu₁ : r * (u+v) = u := div_mul_cancel₀ _ huv.ne'
  have hv₁ : (1-r) * (u+v) = v := by rw [sub_mul, one_mul, hu₁, add_sub_cancel_left]
  have hv₂ : 1-r ≤ 3/5 := (mul_le_mul_iff_left₀ huv).mp (hv₁.symm ▸ hv')
  let m := (1-r)*x + r*y
  have hm : |z-m| ≤ D * Real.sqrt w * s^2 := by
    apply split_deviation hK hA hs hw₀ huv hr (by linarith only [hr']) ht
    rw [hu₁, hv₁]
    linarith only [hcut, (abs_le.mp hf).1, (abs_le.mp hg).2, (abs_le.mp hh).2]
  have child (p : ℝ) (hp : |m-p| ≤ 3/5 * |y-x|) :
      |z-p| ≤ B * Real.sqrt w * (q*s)^2 := by
    calc
      _ ≤ |z-m| + |m-p| := abs_sub_le _ _ _
      _ ≤ D * Real.sqrt w * s^2 + 3/5 * (B * Real.sqrt w * s^2) :=
        add_le_add hm (hp.trans (mul_le_mul_of_nonneg_left hd (by norm_num)))
      _ = (D + 3/5*B) * Real.sqrt w * s^2 := by ring
      _ ≤ q^2*B * Real.sqrt w * s^2 := by gcongr
      _ = _ := by ring
  constructor
  · apply child
    rw [show m-x = r*(y-x) by dsimp [m]; ring, abs_mul, abs_of_pos hr]
    exact mul_le_mul_of_nonneg_right hr' (abs_nonneg _)
  · rw [abs_sub_comm y z]
    apply child
    rw [show m-y = (1-r)*(x-y) by dsimp [m]; ring, abs_mul,
      abs_of_nonneg (by linarith only [hr'] : 0 ≤ 1-r), abs_sub_comm x y]
    exact mul_le_mul_of_nonneg_right hv₂ (abs_nonneg _)

/-- The parabolic correction of a connector has the same order as its sharp error. -/
theorem connector {A B b w s h x y F : ℝ} (hs : 0 < s) (hw : 1 ≤ w)
    (hb : 0 < b) (hh : b*s^3 ≤ h) (hd : |y-x| ≤ B * Real.sqrt w * s^2)
    (hf : |F + (y-x)^2/h| ≤ A*w*s) : |F| ≤ (A + B^2/b)*w*s := by
  have hw₀ : 0 ≤ w := zero_le_one.trans hw
  have hh₀ : 0 < b*s^3 := by positivity
  have hp : (y-x)^2/h ≤ B^2/b*w*s := by
    calc
      _ ≤ (y-x)^2/(b*s^3) := div_le_div_of_nonneg_left (sq_nonneg _) hh₀ hh
      _ ≤ (B * Real.sqrt w * s^2)^2/(b*s^3) :=
        div_le_div_of_nonneg_right (sq_le_sq.mpr (hd.trans (le_abs_self _))) hh₀.le
      _ = _ := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hw₀]
        field_simp
  have hp₀ := div_nonneg (sq_nonneg (y-x)) (hh₀.le.trans hh)
  rw [abs_le]
  constructor <;> linarith only [hp, hp₀, (abs_le.mp hf).1, (abs_le.mp hf).2]

def Near (c : Scales) (n : ℕ) (u : ℝ) (x x' : V) : Prop :=
  |(x.1 : ℝ) / N n - (x'.1 : ℝ) / N n| ≤ u ∧ |pos c n x - pos c n x'| ≤ u

def Regular (r : Rule) (c : Scales) (n : ℕ) (T R ε M u A : ℝ) (ω : Noise) : Prop :=
  ∀ x y, LAT14.Window c n T R x → LAT14.Window c n T R y → ε ≤ gap n x y →
    |value r c n ω x y| ≤ M ∧ ∀ x' y', LAT14.Window c n T R x' → LAT14.Window c n T R y' →
      ε ≤ gap n x' y' → Near c n u x x' → Near c n u y y' →
      |value r c n ω x y - value r c n ω x' y'| ≤ A

def Modulus (r : Rule) (c : Scales) (e : Environment) : Prop :=
  ∀ T R ε : ℝ, 1 ≤ T → 1 ≤ R → 0 < ε → ∀ η : ℝ≥0∞, 0 < η →
    ∃ M C : ℝ, 0 < M ∧ 0 < C ∧ ∀ᶠ j : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      (e.law : Measure Noise) {ω | ¬ Regular r c n T R ε M ((1/4:ℝ)^j)
        (C * ((1+(j:ℝ)) * ((1/2:ℝ)^(1/3:ℝ))^j)) ω} ≤ η

/-- Sharp estimates for all durations at each dyadic scale through depth `J`. -/
def Accurate (r : Rule) (c : Scales) (n : ℕ) (T L b K A : ℝ) (J : ℕ) (ω : Noise) : Prop :=
  ∀ j : ℕ, j ≤ J → ∀ x y, LAT14.Window c n T L x → LAT14.Window c n T L y →
    b*(q^j)^3 ≤ gap n x y → gap n x y ≤ K*(q^j)^3 →
    Reach x y ∧ |value r c n ω x y + (pos c n y - pos c n x)^2 / gap n x y| ≤
      A*(1+(j:ℝ))*q^j

private theorem small_tail {C k : ℝ} (hk : 0 < k) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ a : ℝ, 1 ≤ a ∧ ENNReal.ofReal (C * Real.exp (-k*a)) ≤ η := by
  have he : Tendsto (fun a : ℝ => Real.exp (-(k*a))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.const_mul_atTop hk tendsto_id)
  have h := ENNReal.tendsto_ofReal (he.const_mul C)
  rw [mul_zero, ENNReal.ofReal_zero] at h
  obtain ⟨a, ha, hs⟩ := ((eventually_ge_atTop 1).and (h.eventually_lt_const hη)).exists
  exact ⟨a, ha, by rw [neg_mul]; exact hs.le⟩

/-- On scale `j` the logarithmic cost grows at most linearly in `j`. -/
private theorem duration_log {d h : ℝ} (hd : 0 < d) {j : ℕ} (hlo : d*(q^j)^3 ≤ h) :
    max (Real.log (1/h)) 0 ≤ |Real.log d| + (j:ℝ)*Real.log 2 := by
  have hq := q_pos
  have h₂ : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine max_le ?_ (by positivity)
  have hmin : 0 < d*(q^j)^3 := by positivity
  refine (Real.log_le_log (one_div_pos.mpr (hmin.trans_le hlo))
    (one_div_le_one_div_of_le hmin hlo)).trans ?_
  rw [← pow_mul, Nat.mul_comm, pow_mul, q_cube, one_div, Real.log_inv,
    Real.log_mul hd.ne' (by positivity), Real.log_pow, one_div, Real.log_inv]
  linarith only [neg_le_abs (Real.log d)]

/-- A common prefactor absorbs the logarithm and a remainder at most `q^j`. -/
private theorem duration_cost {C a L d K : ℝ} (hC : 0 < C) (ha : 1 ≤ a) (hL : 1 ≤ L)
    (hd : 0 < d) (hK : 0 < K) :
    ∃ A : ℝ, 0 < A ∧ ∀ (j : ℕ) (h ξ : ℝ), d*(q^j)^3 ≤ h → h ≤ K*(q^j)^3 → ξ ≤ q^j →
      C * h^(1/3:ℝ) * (a + max (Real.log (1/h)) 0 + Real.log (2+L)) + ξ ≤
        A*(1+(j:ℝ))*q^j := by
  let W := a + |Real.log d| + Real.log (2+L) + Real.log 2
  have h₂ : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hL' : 0 ≤ Real.log (2+L) := Real.log_nonneg (by linarith only [hL])
  have hW : 0 < W := by unfold W; positivity
  refine ⟨C * K^(1/3:ℝ) * W + 1, by positivity, ?_⟩
  intro j h ξ hlo hhi hξ
  have hq : 0 < q^j := pow_pos q_pos _
  have hh : 0 < h := lt_of_lt_of_le (by positivity) hlo
  have hpow : h^(1/3:ℝ) ≤ K^(1/3:ℝ)*q^j := by
    refine (Real.rpow_le_rpow hh.le hhi (by norm_num : (0:ℝ) ≤ 1/3)).trans_eq ?_
    rw [Real.mul_rpow hK.le (by positivity)]
    congr 1
    simpa only [one_div, Nat.cast_ofNat] using
      Real.pow_rpow_inv_natCast hq.le (by decide : (3:ℕ) ≠ 0)
  have h₂W : Real.log 2 ≤ W := le_add_of_nonneg_left (by positivity)
  have hlog : a + max (Real.log (1/h)) 0 + Real.log (2+L) ≤ W*(1+(j:ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left h₂W (Nat.cast_nonneg (α := ℝ) j)
    rw [mul_add W, mul_one]
    linarith only [duration_log hd hlo, hmul, h₂,
      show W = a + |Real.log d| + Real.log (2+L) + Real.log 2 from rfl]
  calc
    _ ≤ C * (K^(1/3:ℝ)*q^j) * (W*(1+(j:ℝ))) + (1+(j:ℝ))*q^j :=
      add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hpow hC.le) hlog
        (by positivity) (by positivity))
        (hξ.trans (le_mul_of_one_le_left hq.le (le_add_of_nonneg_right (by positivity))))
    _ = _ := by ring

/-- Apply the compact estimate once at the smallest duration. Only the
lattice threshold depends on the prescribed depth. -/
theorem accurate {b : Boundary} {r : Rule} (src : IN01.Source) (pc : b.PC r)
    (e : Environment) {T L d K : ℝ} (hT : 1 ≤ T) (hL : 1 ≤ L) (hd : 0 < d) (hK : 0 < K)
    {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ A : ℝ, 0 < A ∧ ∀ J : ℕ, ∀ᶠ n in atTop,
      (e.law : Measure Noise) {ω | ¬ Accurate r (b.pcScales pc) n T L d K A J ω} ≤ η := by
  obtain ⟨k, hk, hcomp⟩ := LAT80.compact src pc
  obtain ⟨C, hC, hbound⟩ := hcomp T hT
  obtain ⟨a, ha, htail⟩ := small_tail (C := C) hk hη
  obtain ⟨A, hA, hcost⟩ := duration_cost hC ha hL hd hK
  refine ⟨A, hA, fun J => ?_⟩
  have hq : 0 < q^J := pow_pos q_pos _
  obtain ⟨rem, hrem, hev⟩ := hbound L (d*(q^J)^3) hL (by positivity)
  filter_upwards [hev, hrem.eventually_lt_const hq] with n hn hsmall
  refine (measure_mono ?_).trans ((hn e a ha).trans htail)
  intro ω hbad hsharp
  apply hbad
  intro j hj x y hx hy hlo hhi
  have hqj := pow_le_pow_of_le_one q_pos.le q_lt.le hj
  have hgap := (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hq.le hqj 3) hd.le).trans hlo
  obtain ⟨hr, herr⟩ := hsharp x.1 x.2 y.1 y.2 (abs_le.mp hx.1).1 (abs_le.mp hy.1).2
    hgap hx.2 hy.2
  exact ⟨hr, herr.trans (hcost j _ _ hlo hhi (hsmall.le.trans hqj))⟩

/-- The layer midpoint can shift either half-duration by at most half of one mesh unit. -/
private theorem midpoint_gap {n : ℕ} {x y z : V} (hk : z.1 = (x.1+y.1)/2) :
    gap n x z + gap n z y = gap n x y ∧
    gap n x y - 1/N n ≤ 2*gap n x z ∧ 2*gap n x z ≤ gap n x y := by
  have hn : 0 < N n := by unfold N; positivity
  have hl : x.1 + y.1 - 1 ≤ 2*z.1 := by omega
  have hu : 2*z.1 ≤ x.1 + y.1 := by omega
  have hl' := (Int.cast_le (R := ℝ)).mpr hl
  have hu' := (Int.cast_le (R := ℝ)).mpr hu
  push_cast at hl' hu'
  unfold gap
  refine ⟨by ring, ?_, ?_⟩ <;> field_simp <;> linarith only [hl', hu']

theorem small_near {b : ℝ} (hb : 0 < b) :
    ∀ᶠ J : ℕ in Filter.atTop, (1/4:ℝ)^J ≤ b*(q^J)^3 ∧ (1/4:ℝ)^J ≤ (q^J)^3 := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
  filter_upwards [h.eventually_lt_const hb] with J hJ
  rw [← pow_mul, pow_mul', q_cube, show (1/4:ℝ) = 1/2 * (1/2) by norm_num, mul_pow]
  exact ⟨mul_le_mul_of_nonneg_right hJ.le (by positivity),
    mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))⟩

/-- One mesh unit of slack absorbs every successive floor rounding. -/
def Span (n : ℕ) (b K : ℝ) (j : ℕ) (x y : V) : Prop :=
  3*b*(q^j)^3 - 1/N n ≤ gap n x y ∧ gap n x y ≤ (K-2)*(q^j)^3 + 1/N n

theorem Span.split {n j : ℕ} {b K : ℝ} {x y z : V}
    (h : Span n b K j x y) (hk : z.1 = (x.1+y.1)/2)
    (hm : 1/N n ≤ (b/5)*(q^j)^3) :
    Span n b K (j+1) x z ∧ Span n b K (j+1) z y ∧
    gap n x z ≤ 3/5 * (gap n x z + gap n z y) ∧
    gap n z y ≤ 3/5 * (gap n x z + gap n z y) := by
  obtain ⟨hl, hu⟩ := h
  obtain ⟨hs, hlo, hhi⟩ := midpoint_gap (n := n) hk
  have hn : 0 < 1/N n := by unfold N; positivity
  simp only [Span, pow_succ q j, mul_pow, q_cube]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem Span.bounds {n j : ℕ} {b K : ℝ} {x y : V}
    (h : Span n b K j x y) (hb : 0 < b)
    (hm : 1/N n ≤ b*(q^j)^3) (hm' : 1/N n ≤ (q^j)^3) :
    0 < gap n x y ∧ b*(q^j)^3 ≤ gap n x y ∧ gap n x y ≤ K*(q^j)^3 := by
  obtain ⟨hl, hu⟩ := h
  have hq := q_pos
  have h₀ : 0 < (q^j)^3 := by positivity
  have h₁ := mul_pos hb h₀
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- At the final depth the duration margins absorb a perturbation of one
endpoint, and increasing the displacement constant by one suffices. -/
theorem terminal {r : Rule} {c : Scales} {n J : ℕ} {T L b K A B : ℝ} {ω : Noise}
    (ha : Accurate r c n T L b K A J ω) (hb : 0 < b)
    (h₁ : (1/4:ℝ)^J ≤ b*(q^J)^3) (h₂ : (1/4:ℝ)^J ≤ (q^J)^3)
    (hm : 1/N n ≤ b*(q^J)^3) (hm' : 1/N n ≤ (q^J)^3)
    {x y x' y' : V} (hs : Span n b K J x y)
    (hd : |pos c n y - pos c n x| ≤ B * Real.sqrt (1+(J:ℝ)) * (q^J)^2)
    (hx : LAT14.Window c n T L x') (hy : LAT14.Window c n T L y')
    (ht : |gap n x' y' - gap n x y| ≤ (1/4:ℝ)^J)
    (hp : |(pos c n y' - pos c n x') - (pos c n y - pos c n x)| ≤ (1/4:ℝ)^J) :
    Reach x' y' ∧ |value r c n ω x' y'| ≤ (A + (B+1)^2/b)*(1+(J:ℝ))*q^J := by
  have hl : b*(q^J)^3 ≤ gap n x' y' := by
    linarith only [hm, hs.1, h₁, (abs_le.mp ht).1]
  have hu : gap n x' y' ≤ K*(q^J)^3 := by
    linarith only [hm', hs.2, h₂, (abs_le.mp ht).2]
  obtain ⟨hr,hv⟩ := ha J le_rfl x' y' hx hy hl hu
  have hw : 1 ≤ 1+(J:ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hq : 0 < q^J := pow_pos q_pos _
  refine ⟨hr, connector hq hw hb hl ?_ hv⟩
  have hq' : q^J ≤ Real.sqrt (1+(J:ℝ)) :=
    (pow_le_one₀ q_pos.le q_lt.le).trans (Real.one_le_sqrt.mpr hw)
  have hinc : (1/4:ℝ)^J ≤ Real.sqrt (1+(J:ℝ)) * (q^J)^2 := by
    refine h₂.trans ?_
    rw [pow_succ' (q^J) 2]
    exact mul_le_mul_of_nonneg_right hq' (sq_nonneg _)
  linarith only [hd, hp, hinc, abs_sub_abs_le_abs_sub
    (pos c n y' - pos c n x') (pos c n y - pos c n x)]

/-- The order of limits lets us impose the mesh conditions at every level. -/
def Fine (n : ℕ) (b : ℝ) (J : ℕ) : Prop :=
  ∀ j ≤ J, 1/N n ≤ b/5*(q^j)^3 ∧ 1/N n ≤ b*(q^j)^3 ∧ 1/N n ≤ (q^j)^3

theorem fine {b : ℝ} (hb : 0 < b) (J : ℕ) : ∀ᶠ n in atTop, Fine n b J := by
  have ht : Tendsto N atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have h : Tendsto (fun n => 1/N n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ht
  have hq := q_pos
  filter_upwards [h.eventually_lt_const (show 0 < b/5*(q^J)^3 by positivity),
    h.eventually_lt_const (show 0 < (q^J)^3 by positivity)] with n hn hn' j hj
  have hlo := pow_le_pow_left₀ (pow_pos hq J).le
    (pow_le_pow_of_le_one hq.le q_lt.le hj) 3
  have h1 := hn.le.trans (mul_le_mul_of_nonneg_left hlo (by positivity))
  exact ⟨h1, h1.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)),
    hn'.le.trans hlo⟩

private theorem tree_start {F : V → V → ℝ} {δ : ℝ} {P : V → Prop} {d : ℕ} {x y : V}
    (h : LAT14.Tree F δ P d x y) : P x := by
  cases d <;> rw [LAT14.Tree] at h <;> exact h.1

section
variable {r : Rule} {c : Scales} {n J : ℕ} {T L b K A B δ : ℝ} {ω : Noise}

private theorem estimate (ha : Accurate r c n T L b K A J ω)
    (hm : Fine n b J) (hb : 0 < b) (hA : 0 < A) {i j : ℕ}
    (hji : j ≤ i) (hi : i ≤ J) {x y : V} (hs : Span n b K i x y)
    (hx : LAT14.Window c n T L x) (hy : LAT14.Window c n T L y) :
    0 < gap n x y ∧ gap n x y ≤ K*(q^i)^3 ∧
    |value r c n ω x y + (pos c n y - pos c n x)^2 / gap n x y| ≤
      A*(1+(J:ℝ))*q^j := by
  obtain ⟨_,h₁,h₂⟩ := hm i hi
  obtain ⟨hp,hl,hu⟩ := hs.bounds hb h₁ h₂
  refine ⟨hp,hu,(ha i hi x y hx hy hl hu).2.trans ?_⟩
  have hq := q_pos
  have hpw := pow_le_pow_of_le_one hq.le q_lt.le hji
  gcongr

/-- At one split the exact parabolic deficit contracts displacement even
when the two integer durations differ by one. -/
private theorem children (ha : Accurate r c n T L b K A J ω)
    (hm : Fine n b J) (hb : 0 < b) (hA : 0 < A)
    (hst : Stable K A B) (hδ : δ ≤ A*q^J)
    {j : ℕ} (hj : j+1 ≤ J) {x z y : V} (hs : Span n b K j x y)
    (hx : LAT14.Window c n T L x) (hz : LAT14.Window c n T L z) (hy : LAT14.Window c n T L y)
    (hk : z.1 = (x.1+y.1)/2)
    (hsplit : value r c n ω x y ≤ value r c n ω x z + value r c n ω z y + δ)
    (hd : |pos c n y - pos c n x| ≤ B * Real.sqrt (1+(J:ℝ)) * (q^j)^2) :
    Span n b K (j+1) x z ∧ Span n b K (j+1) z y ∧
      |pos c n z - pos c n x| ≤ B * Real.sqrt (1+(J:ℝ)) * (q^(j+1))^2 ∧
      |pos c n y - pos c n z| ≤ B * Real.sqrt (1+(J:ℝ)) * (q^(j+1))^2 := by
  have hj' : j ≤ J := by omega
  obtain ⟨hl,hr,hu,hv⟩ := hs.split hk (hm j hj').1
  obtain ⟨_,ht,hf⟩ := estimate ha hm hb hA le_rfl hj' hs hx hy
  obtain ⟨hp,_,hg⟩ := estimate ha hm hb hA (Nat.le_succ j) hj hl hx hz
  obtain ⟨hr',_,hh⟩ := estimate ha hm hb hA (Nat.le_succ j) hj hr hz hy
  rw [← (midpoint_gap (n := n) hk).1] at ht hf
  have hw : 1 ≤ 1+(J:ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have he : δ ≤ A*(1+(J:ℝ))*q^j := hδ.trans (mul_le_mul
    (le_mul_of_one_le_right hA.le hw) (pow_le_pow_of_le_one q_pos.le q_lt.le hj')
      (pow_pos q_pos _).le (by positivity))
  refine ⟨hl,hr,?_⟩
  rw [pow_succ' q j]
  exact hst (pow_pos q_pos _) hw hp hr' hu hv ht hf hg hh
    (hsplit.trans (add_le_add_right he _)) hd

/-- Only one branch is charged at each level for a change at one endpoint.
Reachability of the replacement is propagated along that same branch. -/
theorem follow (ha : Accurate r c n T L b K A J ω)
    (hm : Fine n b J) (hb : 0 < b) (hA : 0 < A)
    (hst : Stable K A B) (hδ : δ ≤ A*q^J)
    (h₁ : (1/4:ℝ)^J ≤ b*(q^J)^3) (h₂ : (1/4:ℝ)^J ≤ (q^J)^3)
    (hc : Cuts (value r c n ω) n T δ) {d j : ℕ} (hj : j+d = J)
    {x y : V} (hs : Span n b K j x y)
    (ht : LAT14.Tree (value r c n ω) δ (LAT14.Window c n T L) d x y)
    (hd : |pos c n y - pos c n x| ≤ B * Real.sqrt (1+(J:ℝ)) * (q^j)^2) :
    let E := 2*((A + (B+1)^2/b)*(1+(J:ℝ))*q^J) + d*δ
    (∀ x', LAT14.Window c n T L x' → Near c n ((1/4:ℝ)^J) x x' →
      Reach x' y ∧ value r c n ω x y ≤ value r c n ω x' y + E) ∧
    (∀ y', LAT14.Window c n T L y' → Near c n ((1/4:ℝ)^J) y y' →
      Reach x y' ∧ value r c n ω x y ≤ value r c n ω x y' + E) := by
  induction d generalizing j x y with
  | zero =>
    simp only [Nat.add_zero] at hj
    subst j
    rw [LAT14.Tree] at ht
    obtain ⟨_,hm₁,hm₂⟩ := hm J le_rfl
    have ho := (terminal ha hb h₁ h₂ hm₁ hm₂ hs hd ht.1 ht.2.1
      (by simp) (by simp)).2
    simp only [Nat.cast_zero, zero_mul, add_zero]
    constructor
    · intro x' hx' hn
      obtain ⟨hr,he⟩ := terminal ha hb h₁ h₂ hm₁ hm₂ hs hd hx' ht.2.1
        (by rw [gap, gap, sub_sub_sub_cancel_left]; exact hn.1)
        (by rw [sub_sub_sub_cancel_left]; exact hn.2)
      exact ⟨hr,by linarith only [(abs_le.mp ho).2,(abs_le.mp he).1]⟩
    · intro y' hy' hn
      obtain ⟨hr,he⟩ := terminal ha hb h₁ h₂ hm₁ hm₂ hs hd ht.1 hy'
        (by rw [gap, gap, sub_sub_sub_cancel_right, abs_sub_comm]; exact hn.1)
        (by rw [sub_sub_sub_cancel_right, abs_sub_comm]; exact hn.2)
      exact ⟨hr,by linarith only [(abs_le.mp ho).2,(abs_le.mp he).1]⟩
  | succ d ih =>
    rw [LAT14.Tree] at ht
    obtain ⟨hx,hy,z,hk,hxz,hzy,_,hcut,hl,hr⟩ := ht
    obtain ⟨sl,sr,dl,dr⟩ := children ha hm hb hA hst hδ (by omega : j+1 ≤ J)
      hs hx (tree_start hr) hy hk hcut hd
    have hj' : j+1+d = J := by omega
    simp only [Nat.cast_succ]
    constructor
    · intro x' hx' hn
      obtain ⟨h',hl'⟩ := (ih hj' sl hl dl).1 x' hx' hn
      exact ⟨⟨h'.1.trans hzy.1,h'.2.trans hzy.2⟩,
        by linarith only [hcut,hl',hc.super x' z y h' hzy]⟩
    · intro y' hy' hn
      obtain ⟨h',hr'⟩ := (ih hj' sr hr dr).2 y' hy' hn
      exact ⟨⟨hxz.1.trans h'.1,hxz.2.trans h'.2⟩,
        by linarith only [hcut,hr',hc.super x z y' hxz h']⟩

end

/-- Start the induction at the root. The root score bound uses depth zero
and is independent of the final depth. -/
theorem compare {r : Rule} {c : Scales} {T R ε L A : ℝ} (hT : 1 ≤ T)
    (hR : 1 ≤ R) (hε : 0 < ε) (hL : R ≤ L) (hA : 0 < A) :
    ∃ M D : ℝ, 0 < M ∧ 0 < D ∧ ∀ᶠ J : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ δ : ℝ, 0 ≤ δ → (J:ℝ)*δ ≤ 1 → δ ≤ A*q^J → ∀ ω : Noise,
      Confined r c n T R (ε/2) L δ ω →
      Accurate r c n T L (ε/8) (2*T+2) A J ω →
      ∀ x y, LAT14.Window c n T R x → LAT14.Window c n T R y → ε/2 ≤ gap n x y →
        |value r c n ω x y| ≤ M ∧
        ∀ x' y', LAT14.Window c n T R x' → LAT14.Window c n T R y' →
          Near c n ((1/4:ℝ)^J) x x' → Near c n ((1/4:ℝ)^J) y y' →
          value r c n ω x y ≤ value r c n ω x' y + D * ((1+(J:ℝ)) * q^J) ∧
          value r c n ω x y ≤ value r c n ω x y' + D * ((1+(J:ℝ)) * q^J) := by
  let b := ε/8
  let K := 2*T+2
  have hb : 0 < b := by unfold b; positivity
  have hK : 0 < K := by unfold K; positivity
  obtain ⟨B,hB,hst⟩ := contraction hK hA hR
  have hB₀ : 0 < B := by linarith
  let M := A+B^2/b
  let D := 2*(A+(B+1)^2/b)+A
  refine ⟨M,D,by unfold M; positivity,by unfold D; positivity,?_⟩
  filter_upwards [small_near hb] with J hu
  filter_upwards [fine hb J] with n hm
  intro δ _ hJ hδ ω hc ha x y hx hy hg
  have enlarge {v : V} (hv : LAT14.Window c n T R v) : LAT14.Window c n T L v :=
    ⟨hv.1,hv.2.trans hL⟩
  have hgap : gap n x y ≤ 2*T := by
    unfold gap
    linarith only [(abs_le.mp hx.1).1, (abs_le.mp hy.1).2]
  have hmesh : 0 ≤ 1/N n := by unfold N; positivity
  have hs : Span n b K 0 x y := by
    simp only [Span, pow_zero, one_pow, mul_one, b, K]
    constructor <;> linarith only [hg,hε,hgap,hmesh]
  have hp : |pos c n y - pos c n x| ≤ B :=
    (abs_sub _ _).trans (by linarith only [hx.2,hy.2,hB])
  constructor
  · have hlo : b*1^3 ≤ gap n x y := by unfold b; linarith only [hg,hε]
    have he := (ha 0 (Nat.zero_le J) x y (enlarge hx) (enlarge hy)
      (by simpa using hlo) (by simp only [pow_zero, one_pow, mul_one]; linarith only [hgap])).2
    simp only [Nat.cast_zero, add_zero, pow_zero, mul_one] at he
    have hu' := connector (A := A) (B := B) (w := 1) zero_lt_one le_rfl hb hlo
      (by simpa using hp) (by simpa using he)
    simpa [M] using hu'
  · obtain ⟨_,ht,_⟩ := hc.2 x y hx hy hg
    have hw : 1 ≤ Real.sqrt (1+(J:ℝ)) :=
      Real.one_le_sqrt.mpr (le_add_of_nonneg_right (Nat.cast_nonneg _))
    have hd : |pos c n y - pos c n x| ≤ B * Real.sqrt (1+(J:ℝ)) * (q^0)^2 := by
      rw [pow_zero,one_pow,mul_one]
      exact hp.trans (le_mul_of_one_le_right hB₀.le hw)
    obtain ⟨hl,hr⟩ := follow ha hm hb hA hst hδ hu.1 hu.2 hc.1 (Nat.zero_add J)
      hs (ht J hJ) hd
    have hcst : 2*((A+(B+1)^2/b)*(1+(J:ℝ))*q^J) + J*δ ≤ D*((1+(J:ℝ))*q^J) := by
      unfold D
      linarith only [mul_le_mul_of_nonneg_left hδ (Nat.cast_nonneg J),
        mul_pos hA (pow_pos q_pos J)]
    intro x' y' hx' hy' hn hn'
    exact ⟨(hl x' (enlarge hx') hn).2.trans (add_le_add_right hcst _),
      (hr y' (enlarge hy') hn').2.trans (add_le_add_right hcst _)⟩

/-- Compare both pairs with the same intermediate pair. Its duration
is at least half the original minimum once the depth is large enough. -/
theorem deterministic {r : Rule} {c : Scales} {T R ε L A : ℝ} (hT : 1 ≤ T)
    (hR : 1 ≤ R) (hε : 0 < ε) (hL : R ≤ L) (hA : 0 < A) :
    ∃ M C : ℝ, 0 < M ∧ 0 < C ∧ ∀ᶠ J : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ δ : ℝ, 0 ≤ δ → (J:ℝ)*δ ≤ 1 → δ ≤ A*q^J → ∀ ω : Noise,
      Confined r c n T R (ε/2) L δ ω →
      Accurate r c n T L (ε/8) (2*T+2) A J ω →
      Regular r c n T R ε M ((1/4:ℝ)^J) (C * ((1+(J:ℝ)) * q^J)) ω := by
  obtain ⟨M,D,hM,hD,hgood⟩ := compare (r := r) (c := c) hT hR hε hL hA
  refine ⟨M, D+D, hM, add_pos hD hD, ?_⟩
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1/4) (by norm_num)
  filter_upwards [hgood, ht.eventually_lt_const (half_pos hε)] with J hJ hu
  filter_upwards [hJ] with n hn δ hδ hcost hsmall ω hc ha
  have step := hn δ hδ hcost hsmall ω hc ha
  have hrev {x y : V} (h : Near c n ((1/4:ℝ)^J) x y) :
      Near c n ((1/4:ℝ)^J) y x :=
    ⟨(abs_sub_comm _ _).trans_le h.1, (abs_sub_comm _ _).trans_le h.2⟩
  intro x y hx hy hg
  obtain ⟨hbound,hxy⟩ := step x y hx hy ((half_le_self hε.le).trans hg)
  refine ⟨hbound, ?_⟩
  intro x' y' hx' hy' hg' hxx' hyy'
  have hgmid : ε/2 ≤ gap n x' y := by
    unfold gap at hg ⊢
    linarith only [hg, hu, (abs_le.mp hxx'.1).1]
  have hleft := (hxy x' y' hx' hy' hxx' hyy').1
  have hright := ((step x' y' hx' hy' ((half_le_self hε.le).trans hg')).2
    x y hx hy (hrev hxx') (hrev hyy')).2
  obtain ⟨hm₁,hm₂⟩ := (step x' y hx' hy hgmid).2 x y' hx hy' (hrev hxx') hyy'
  exact abs_le.mpr ⟨by linarith only [hright, hm₁], by linarith only [hleft, hm₂]⟩

/-- For each fixed depth the cut error tends to zero with the mesh.
Confinement and accuracy each use half of the exceptional probability. -/
theorem modulus (src : IN01.Source) {b : Boundary} {r : Rule} (pc : b.PC r)
    (e : Environment) : Modulus r (b.pcScales pc) e := by
  intro T R ε hT hR hε η hη
  have hhalf := ENNReal.half_pos hη.ne'
  obtain ⟨δ, hδ, hlim, _, D, k, _, hk, hwindow⟩ :=
    confinement_pc src pc e hT hR (half_pos hε)
  obtain ⟨a, ha, htail⟩ := small_tail (C := D) hk hhalf
  obtain ⟨L, hL, hconf⟩ := hwindow a ha
  obtain ⟨A, hA, hacc⟩ := accurate src pc e hT (hR.trans hL)
    (show 0 < ε/8 by positivity) (show 0 < 2*T+2 by positivity) hhalf
  obtain ⟨M, C, hM, hC, hdet⟩ :=
    deterministic (r := r) (c := b.pcScales pc) hT hR hε hL hA
  refine ⟨M, C, hM, hC, ?_⟩
  filter_upwards [hdet] with J hJ
  have hdepth := hlim.const_mul (J:ℝ)
  rw [mul_zero] at hdepth
  filter_upwards [hJ, hconf, hacc J, hdepth.eventually_lt_const zero_lt_one,
    hlim.eventually_lt_const (mul_pos hA (pow_pos q_pos J))] with n hn hc hu h1 h2
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans
    ((add_le_add (hc.trans htail) hu).trans_eq (ENNReal.add_halves η)))
  intro ω hbad
  by_cases hw : Confined r (b.pcScales pc) n T R (ε/2) L (δ n) ω
  · exact Or.inr fun hx => hbad (hn (δ n) (hδ n) h1.le h2.le ω hw hx)
  · exact Or.inl hw

end KSZ.Work.LAT15

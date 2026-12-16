import KSZ.Work.LAT11
import KSZ.Work.LAT12
import KSZ.GridCut
import KSZ.Composition

/-!
# Compact confinement of recursive midpoint witnesses (§5)

A split attaining the best two-leg score exists on every feasible cut.
To control one station, charge only the cuts on its ancestral branch.
This gives a linear error in the depth, while the sum over all leaves
has the usual exponential factor. The global upper envelope and a
single lower estimate on the root box suffice for confinement.
-/

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace KSZ.Work.LAT14
open KSZ.Model KSZ.Work.LAT12

abbrev V := ℤ × ℤ

def Reach (x y : V) : Prop := x.2 ≤ y.2 ∧ x.1-x.2 ≤ y.1-y.2

def value (r : Rule) (c : Scales) (n : ℕ) (ω : Noise) (x y : V) : ℝ :=
  grid r c n ω x.1 x.2 y.1 y.2

def InTime (n : ℕ) (T : ℝ) (x : V) : Prop := |(x.1:ℝ) / N n| ≤ T

structure Cuts (F : V → V → ℝ) (n : ℕ) (T δ : ℝ) : Prop where
  super : ∀ x z y, Reach x z → Reach z y → F x z + F z y ≤ F x y
  split : ∀ x y, InTime n T x → InTime n T y → Reach x y →
    ∀ k : ℤ, x.1 ≤ k → k ≤ y.1 → ∃ z : V,
      z.1 = k ∧ Reach x z ∧ Reach z y ∧ F x y ≤ F x z + F z y + δ

/-- Uniform loss for a cut anywhere in the time window. -/
def windowError (c : Scales) (γ T : ℝ) (n : ℕ) : ℝ :=
  cutError c γ n ⌊2*T*N n⌋₊

theorem windowError_le (c : Scales) {γ T : ℝ} (hγ : 0 < γ) (hT : 1 ≤ T) (n : ℕ) :
    windowError c γ T n ≤ ((1 + Real.log (2*T + 1) / Real.log 2) / γ / c.α) *
      (Real.log (2 + N n) / (N n)^(1/3:ℝ)) := by
  have hn : 0 < N n := by unfold N; positivity
  have ht : 0 < T := by linarith
  have hlog : Real.log ((⌊2*T*N n⌋₊:ℝ)+1) ≤
      (1 + Real.log (2*T+1) / Real.log 2) * Real.log (2+N n) := by
    have hu : (⌊2*T*N n⌋₊:ℝ)+1 ≤ (2*T+1)*(2+N n) := by
      linarith [Nat.floor_le (by positivity : 0 ≤ 2*T*N n)]
    refine (Real.log_le_log (by positivity) hu).trans ?_
    rw [Real.log_mul (by positivity) (by positivity), add_mul, one_mul, add_comm]
    apply add_le_add_right
    rw [div_mul_eq_mul_div, le_div_iff₀ (Real.log_pos one_lt_two)]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) (by linarith))
      (Real.log_nonneg (by linarith))
  have hv : 0 < vertical c n := mul_pos c.ha (Real.rpow_pos_of_pos hn _)
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hlog hγ.le) hv.le).trans_eq ?_
  simp only [vertical, div_eq_mul_inv, mul_inv]
  ring

/-- The superadditive comparison survives arbitrary affine centering and positive
normalization, so the scales need not be the canonical PC scales. -/
private theorem value_super {b : Boundary} {r : Rule} (pc : b.PC r) (c : Scales)
    (n : ℕ) {ω : Noise} (hg : Gradients b r ω) (hm : Marks b r ω) :
    ∀ x z y, Reach x z → Reach z y →
      value r c n ω x z + value r c n ω z y ≤ value r c n ω x y := by
  rintro ⟨k,i⟩ ⟨l,j⟩ ⟨m,d⟩ h₁ h₂
  simp only [Reach] at h₁ h₂
  have h₃ : i ≤ d ∧ k-i ≤ m-d := by omega
  have hs := height_super pc hg hm (i,k-i) (l-k).toNat (j-i).toNat
    (m-l).toNat (d-j).toNat (by omega) (by omega)
  have hq : arrive (i,k-i) (l-k).toNat (j-i).toNat = (j,l-j) := by
    ext <;> simp only [arrive] <;> omega
  rw [hq, show (l-k).toNat + (m-l).toNat = (m-k).toNat by omega,
      show (j-i).toNat + (d-j).toNat = (d-i).toNat by omega] at hs
  simp only [value, grid, ite_eq_left h₁, ite_eq_left h₂, ite_eq_left h₃]
  rw [← add_div]
  have hd : 0 < vertical c n := mul_pos c.ha (Real.rpow_pos_of_pos (by unfold N; positivity) _)
  apply div_le_div_of_nonneg_right _ hd.le
  push_cast
  linarith

theorem grid_cuts {b : Boundary} {r : Rule} (pc : b.PC r) (c : Scales)
    (e : Environment) {T : ℝ} (hT : 1 ≤ T) :
    ∃ δ : ℕ → ℝ, (∀ n, 0 ≤ δ n) ∧ Tendsto δ atTop (𝓝 0) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, δ n ≤ C * (Real.log (2 + N n) / (N n)^(1/3:ℝ))) ∧
      ∀ n : ℕ, ∀ᵐ ω ∂(e.law : Measure Noise), Cuts (value r c n ω) n T (δ n) := by
  obtain ⟨γ,hγ⟩ := pc.rate
  have hN (n : ℕ) : 0 < N n := by unfold N; positivity
  have hv (n : ℕ) : 0 < vertical c n := mul_pos c.ha (Real.rpow_pos_of_pos (hN n) _)
  refine ⟨windowError c γ T, fun n =>
    div_nonneg (div_nonneg (Real.log_nonneg (by simp)) hγ.pos.le) (hv n).le, ?_, ?_, ?_⟩
  · apply cutError_lim c hγ.pos (fun n => ⌊2*T*N n⌋₊) (2*T)
    filter_upwards with n
    exact Nat.floor_le (mul_nonneg (by linarith) (hN n).le)
  · refine ⟨_, ?_, windowError_le c hγ.pos hT⟩
    exact div_pos (div_pos (add_pos_of_pos_of_nonneg zero_lt_one
      (div_nonneg (Real.log_nonneg (by linarith)) (Real.log_pos one_lt_two).le)) hγ.pos) c.ha
  intro n
  filter_upwards [valid_of_PC b r e pc, marks_ae b r e pc] with ω hg hm
  refine ⟨value_super pc c n hg hm, ?_⟩
  intro x y hx hy hxy k hxk hky
  obtain ⟨j,h₁,h₂,hu⟩ := grid_upper_pointwise pc hγ hg hm c n x.1 x.2 k y.1 y.2
    ⟨hxk,hky⟩ hxy
  have ht : (k-x.1).toNat ≤ ⌊2*T*N n⌋₊ := by
    apply Nat.le_floor
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr hxk), Int.cast_sub]
    have hl := (le_div_iff₀ (hN n)).mp (abs_le.mp hx).1
    have hr := (div_le_iff₀ (hN n)).mp (abs_le.mp hy).2
    linarith [show (k:ℝ) ≤ y.1 by exact_mod_cast hky]
  refine ⟨(k,j),rfl,h₁,h₂,hu.trans (add_le_add le_rfl ?_)⟩
  apply div_le_div_of_nonneg_right _ (hv n).le
  apply div_le_div_of_nonneg_right _ hγ.pos.le
  exact Real.log_le_log (by positivity) (add_le_add (Nat.cast_le.mpr ht) le_rfl)

/-! ### Exact maximizers and branchwise losses -/

/-- The selected station attains the best two-leg score at its layer. -/
def Best (F : V → V → ℝ) (x z y : V) : Prop :=
  ∀ w : V, w.1 = z.1 → Reach x w → Reach w y → F x w + F w y ≤ F x z + F z y

private theorem best_split {F : V → V → ℝ} {n : ℕ} {T δ : ℝ} (cut : Cuts F n T δ)
    {x y : V} (hx : InTime n T x) (hy : InTime n T y) (hf : Reach x y)
    (k : ℤ) (hk : x.1 ≤ k) (hk' : k ≤ y.1) :
    ∃ z : V, z.1 = k ∧ Reach x z ∧ Reach z y ∧ Best F x z y ∧
      F x y ≤ F x z + F z y + δ := by
  classical
  obtain ⟨u, hu, hxu, huy, hs⟩ := cut.split x y hx hy hf k hk hk'
  let S := (Finset.Icc x.2 y.2).filter (fun j => Reach x (k,j) ∧ Reach (k,j) y)
  have mem (w : V) (hw : w.1 = k) (hxw : Reach x w) (hwy : Reach w y) : w.2 ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hxw.1, hwy.1⟩, by
      rw [← hw]
      exact ⟨hxw, hwy⟩⟩
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image S (fun j => F x (k,j) + F (k,j) y)
    ⟨u.2, mem u hu hxu huy⟩
  obtain ⟨hxj, hjy⟩ := (Finset.mem_filter.mp hj).2
  have hb : Best F x (k,j) y := by
    intro w hw hxw hwy
    change w.1 = k at hw
    simpa only [← hw, Prod.mk.eta] using hmax w.2 (mem w hw hxw hwy)
  exact ⟨(k,j), rfl, hxj, hjy, hb, hs.trans (add_le_add_left (hb u hu hxu huy) δ)⟩

/-- A common selection of rounded midpoint witnesses, with both endpoints
of every segment satisfying the prescribed confinement predicate. -/
def Tree (F : V → V → ℝ) (δ : ℝ) (P : V → Prop) : ℕ → V → V → Prop
  | 0, x, y => P x ∧ P y ∧ Reach x y
  | d+1, x, y => P x ∧ P y ∧ ∃ z : V,
      z.1 = (x.1+y.1) / 2 ∧ Reach x z ∧ Reach z y ∧ Best F x z y ∧
      F x y ≤ F x z + F z y + δ ∧ Tree F δ P d x z ∧ Tree F δ P d z y

private theorem trans_reach {x z y : V} (hx : Reach x z) (hy : Reach z y) : Reach x y :=
  ⟨hx.1.trans hy.1, hx.2.trans hy.2⟩

private theorem time_between {n : ℕ} {T : ℝ} {x z y : V}
    (hx : InTime n T x) (hy : InTime n T y) (hxz : Reach x z) (hzy : Reach z y) :
    InTime n T z := by
  have hn : 0 ≤ N n := by unfold N; positivity
  have hxz' : x.1 ≤ z.1 := by unfold Reach at hxz; omega
  have hzy' : z.1 ≤ y.1 := by unfold Reach at hzy; omega
  exact abs_le.mpr ⟨(abs_le.mp hx).1.trans
    (div_le_div_of_nonneg_right (by exact_mod_cast hxz') hn),
    (div_le_div_of_nonneg_right (by exact_mod_cast hzy') hn).trans (abs_le.mp hy).2⟩

/-- To group through a station in one child, fold its sibling into the adjacent
leg by superadditivity. Only the splits along the branch to that station
contribute to the loss. -/
theorem tree {F : V → V → ℝ} {n : ℕ} {T δ : ℝ} (cut : Cuts F n T δ) (hδ : 0 ≤ δ)
    {x y : V} (hx : InTime n T x) (hy : InTime n T y) (hf : Reach x y)
    (J : ℕ) {P : V → Prop} (px : P x) (py : P y)
    (hP : ∀ z : V, Reach x z → Reach z y → F x y ≤ F x z + F z y + (J:ℝ) * δ → P z) :
    Tree F δ P J x y := by
  induction J generalizing x y with
  | zero => exact ⟨px, py, hf⟩
  | succ J ih =>
    obtain ⟨z, he, hxz, hzy, hb, hs⟩ := best_split cut hx hy hf ((x.1+y.1)/2)
      (by unfold Reach at hf; omega) (by unfold Reach at hf; omega)
    have hz := time_between hx hy hxz hzy
    have pz : P z := hP z hxz hzy (by
      rw [Nat.cast_succ, add_mul, one_mul]
      linarith only [hs, mul_nonneg (Nat.cast_nonneg J) hδ])
    refine ⟨px, py, z, he, hxz, hzy, hb, hs, ih hx hz hxz px pz ?_, ih hz hy hzy pz py ?_⟩
    · intro w hxw hwz hw
      apply hP w hxw (trans_reach hwz hzy)
      rw [Nat.cast_succ, add_mul, one_mul]
      linarith only [hs, hw, cut.super w z y hwz hzy]
    · intro w hzw hwy hw
      apply hP w (trans_reach hxz hzw) hwy
      rw [Nat.cast_succ, add_mul, one_mul]
      linarith only [hs, hw, cut.super x z w hxz hzw]

/-- Record the sum of leaf scores for a single confined tree. -/
def Total (F : V → V → ℝ) (δ : ℝ) (P : V → Prop) : ℕ → V → V → ℝ → Prop
  | 0, x, y, s => P x ∧ P y ∧ Reach x y ∧ s = F x y
  | d+1, x, y, s => P x ∧ P y ∧ ∃ (z : V) (l r : ℝ),
      z.1 = (x.1+y.1) / 2 ∧ Reach x z ∧ Reach z y ∧ Best F x z y ∧ F x y ≤ F x z + F z y + δ ∧
      Total F δ P d x z l ∧ Total F δ P d z y r ∧ s = l+r

/-- Each of the 2^J − 1 internal nodes contributes at most one cut error. -/
theorem Tree.total {F : V → V → ℝ} {δ : ℝ} {P : V → Prop} {J : ℕ} {x y : V}
    (t : Tree F δ P J x y) :
    ∃ s : ℝ, Total F δ P J x y s ∧ F x y ≤ s + ((2:ℝ)^J - 1) * δ := by
  induction J generalizing x y with
  | zero =>
    obtain ⟨px, py, hf⟩ := t
    exact ⟨F x y, ⟨px, py, hf, rfl⟩, by simp⟩
  | succ J ih =>
    obtain ⟨px, py, z, he, hxz, hzy, hb, hs, tl, tr⟩ := t
    obtain ⟨l, hl, h₁⟩ := ih tl
    obtain ⟨r, hr, h₂⟩ := ih tr
    refine ⟨l+r, ⟨px, py, z, l, r, he, hxz, hzy, hb, hs, hl, hr, rfl⟩, ?_⟩
    rw [pow_succ]
    linarith only [hs, h₁, h₂]

/-! ### A two-leg parabolic estimate -/

/-- The factor on the positive logarithm is uniform even at short durations. -/
private theorem short_log {u : ℝ} (hu : 0 < u) :
    u^(1/3:ℝ) * max (Real.log (1/u)) 0 ≤ 3 := by
  have hr : 0 < 1/u := by positivity
  have he : max (Real.log (1/u)) 0 ≤ 3 * (1/u)^(1/3:ℝ) := by
    refine max_le ?_ (by positivity)
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hr (1/3:ℝ))
    rw [Real.log_rpow hr] at h
    linarith only [h]
  refine (mul_le_mul_of_nonneg_left he (Real.rpow_nonneg hu.le _)).trans_eq ?_
  rw [mul_left_comm, ← Real.mul_rpow hu.le hr.le, mul_div_cancel₀ _ hu.ne',
    Real.one_rpow, mul_one]

/-- Every intermediate station whose two-piece upper bound reaches the
root lower bound minus one stays in a common compact interval. -/
theorem confine {T R a C b B : ℝ} (hT : 1 ≤ T) (hR : 1 ≤ R) (ha : 1 ≤ a)
    (hC : 0 < C) (hb : 0 < b) :
    ∃ L : ℝ, R ≤ L ∧ ∀ x y z u v : ℝ, |x| ≤ R → |y| ≤ R →
      0 < u → u ≤ 2*T → 0 < v → v ≤ 2*T →
      -B - 1 ≤ (C * u^(1/3:ℝ) * weight a u x z - b * (z-x)^2/u) +
        (C * v^(1/3:ℝ) * weight a v z y - b * (y-z)^2/v) → |z| ≤ L := by
  have hT' : 0 < T := zero_lt_one.trans_le hT
  have hR' : 0 < R := zero_lt_one.trans_le hR
  let M := (2*T)^(1/3:ℝ)
  let c := b / (2*T)
  let D := C*M
  let A := C * (M * (a + Real.log (1+R)) + 3) + c * R^2
  have hc : 0 < c := by unfold c; positivity
  have hD : 0 ≤ 2*D := by unfold D M; positivity
  have leg (x z u : ℝ) (hx : |x| ≤ R) (hu : 0 < u) (hut : u ≤ 2*T) :
      C * u^(1/3:ℝ) * weight a u x z - b * (z-x)^2/u ≤
        A + D * Real.log (2+|z|) - c/2 * z^2 := by
    have hlog : Real.log (2+|x|+|z|) ≤ Real.log (1+R) + Real.log (2+|z|) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      apply Real.log_le_log (by positivity)
      linarith only [hx, hR', mul_nonneg hR'.le (abs_nonneg z)]
    have hmain : u^(1/3:ℝ) * (a + Real.log (2+|x|+|z|)) ≤
        M * (a + (Real.log (1+R) + Real.log (2+|z|))) := by
      refine mul_le_mul (Real.rpow_le_rpow hu.le hut (by norm_num))
        (add_le_add_right hlog _) ?_ (by unfold M; positivity)
      exact add_nonneg (zero_le_one.trans ha)
        (Real.log_nonneg (by linarith [abs_nonneg x, abs_nonneg z]))
    have hsq : z^2/2 - R^2 ≤ (z-x)^2 := by
      have hx2 := pow_le_pow_left₀ (abs_nonneg _) hx 2
      rw [sq_abs] at hx2
      linarith only [hx2, sq_nonneg (z - 2*x)]
    have hpen : c * (z^2/2 - R^2) ≤ b * (z-x)^2/u := by
      refine (mul_le_mul_of_nonneg_left hsq hc.le).trans ?_
      unfold c
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left (by positivity) hu hut
    unfold A D weight
    linarith only [mul_le_mul_of_nonneg_left hmain hC.le,
      mul_le_mul_of_nonneg_left (short_log hu) hC.le, hpen]
  refine ⟨max R (1 + (2*A + 2*D + (2*D)^2 / (2*c) - (-B-1)) / (c/2)),
    le_max_left _ _, ?_⟩
  intro x y z u v hx hy hu hut hv hvt h
  refine le_max_of_le_right (KSZ.station_bound hc hD (h.trans ?_))
  have hs := add_le_add (leg x z u hx hu hut) (leg y z v hy hv hvt)
  rw [show weight a v y z = weight a v z y by
    unfold weight
    rw [add_right_comm (2:ℝ) |y| |z|], sub_sq_comm z y] at hs
  exact hs.trans_eq (by ring)

/-! ### The root score only needs the lower half of a single box -/

/-- The part of the one-box bound needed here. Both centers are zero.
The two widths are W m and W m^(2/3). -/
def LowerBox (r : Rule) (c : Scales) (e : Environment) : Prop :=
  ∀ W ε : ℝ, 0 < ε → ε < W → ∃ A b : ℝ, 0 < A ∧ 0 < b ∧
    ∀ m a : ℝ, 1 ≤ m → 1 ≤ a →
      (e.law : Measure Noise) {ω | ∃ x y : V, Reach x y ∧
        |(x.1:ℝ)| ≤ W*m/2 ∧ |(y.1:ℝ)| ≤ W*m/2 ∧
        |(x.2:ℝ)-c.v*x.1| ≤ W*m^(2/3:ℝ)/2 ∧ |(y.2:ℝ)-c.v*y.1| ≤ W*m^(2/3:ℝ)/2 ∧
        ε*m ≤ (y.1:ℝ) - x.1 ∧ score r c ω x.1 x.2 y.1 y.2 < -(A*a*m^(1/3:ℝ))} ≤
          ENNReal.ofReal (A * Real.exp (-b*a))

def pos (c : Scales) (n : ℕ) (x : V) := vertexSpace c n x.1 x.2

def Window (c : Scales) (n : ℕ) (T R : ℝ) (x : V) : Prop :=
  InTime n T x ∧ |pos c n x| ≤ R

def gap (n : ℕ) (x y : V) := (y.1:ℝ)/N n - (x.1:ℝ)/N n

def Roots (r : Rule) (c : Scales) (n : ℕ) (T R ε B : ℝ) (ω : Noise) : Prop :=
  ∀ x y, Window c n T R x → Window c n T R y → ε ≤ gap n x y →
    Reach x y → -B ≤ value r c n ω x y

private theorem window_box {c : Scales} {n : ℕ} {T R W : ℝ} {x : V}
    (hx : Window c n T R x) (ht : 2*T ≤ W) (hs : 2*R*c.β ≤ W) :
    |(x.1:ℝ)| ≤ W*N n/2 ∧ |(x.2:ℝ)-c.v*x.1| ≤ W*N n^(2/3:ℝ)/2 := by
  have hn : 0 < N n := by unfold N; positivity
  have hp : 0 < space c n := mul_pos c.hb (by positivity)
  obtain ⟨hl,hr⟩ := hx
  rw [InTime,abs_div,abs_of_pos hn] at hl
  rw [pos,vertexSpace,abs_div,abs_of_pos hp] at hr
  have ha := (div_le_iff₀ hp).mp hr
  unfold space at ha
  constructor
  · linarith only [(div_le_iff₀ hn).mp hl, mul_le_mul_of_nonneg_right ht hn.le]
  · linarith only [ha,mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ N n^(2/3:ℝ))]

theorem root_lower {r : Rule} {c : Scales} {e : Environment} (h : LowerBox r c e)
    (T R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ A b : ℝ, 0 < A ∧ 0 < b ∧ ∀ (n : ℕ) (a : ℝ), 1 ≤ a →
      (e.law : Measure Noise) {ω | ¬ Roots r c n T R ε (A*a/c.α) ω} ≤
        ENNReal.ofReal (A * Real.exp (-b*a)) := by
  let W := max (max (2*T) (2*R*c.β)) (ε+1)
  have ht : 2*T ≤ W := (le_max_left _ _).trans (le_max_left _ _)
  have hs : 2*R*c.β ≤ W := (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨A,b,hA,hb,hbox⟩ := h W ε hε (lt_of_lt_of_le (by linarith : ε < ε+1) (le_max_right _ _))
  refine ⟨A,b,hA,hb,?_⟩
  intro n a ha
  have hn : 1 ≤ N n := by unfold N; simp
  have hn' := zero_lt_one.trans_le hn
  refine le_trans (measure_mono ?_) (hbox (N n) a hn ha)
  intro ω hbad
  change ¬ Roots r c n T R ε (A*a/c.α) ω at hbad
  unfold Roots at hbad
  push Not at hbad
  obtain ⟨x,y,hx,hy,hg,hf,hw⟩ := hbad
  obtain ⟨hx₁,hx₂⟩ := window_box hx ht hs
  obtain ⟨hy₁,hy₂⟩ := window_box hy ht hs
  refine ⟨x,y,hf,hx₁,hy₁,hx₂,hy₂,?_,?_⟩
  · rw [gap,← sub_div] at hg
    exact (le_div_iff₀ hn').mp hg
  · unfold Reach at hf
    rw [value,grid,ite_eq_left hf] at hw
    have hv : 0 < vertical c n := mul_pos c.ha (by positivity)
    refine ((div_lt_iff₀ hv).mp hw).trans_eq ?_
    have hα := c.ha
    unfold vertical
    field_simp

/-- Feasibility on the root window is deterministic and eventually uniform. -/
theorem reachable (c : Scales) (T R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x y, Window c n T R x → Window c n T R y → ε ≤ gap n x y → Reach x y := by
  filter_upwards [feasible_window c hε R] with n hn x y hx hy hg
  have hN : 0 < N n := by unfold N; positivity
  have hs : 0 < space c n := mul_pos c.hb (by positivity)
  have ht (x : V) : |(x.1:ℝ) - N n * ((x.1:ℝ)/N n)| ≤ 1 := by
    rw [mul_div_cancel₀ _ hN.ne', sub_self, abs_zero]
    norm_num
  have hp (x : V) : |(x.2:ℝ) - station c n x.1 (pos c n x)| ≤ 1 := by
    rw [pos,vertexSpace,station,mul_div_cancel₀ _ hs.ne',add_sub_cancel,sub_self,abs_zero]
    norm_num
  exact (hn _ _ _ _ hg hx.2 hy.2 _ _ _ _ (ht x) (ht y) (hp x) (hp y)).2

/-! ### Simultaneous confinement -/

/-- A single event for every admissible depth and all pairs of endpoints.
The last clause also confines any station with two-leg deficit at most one. -/
def Confined (r : Rule) (c : Scales) (n : ℕ) (T R ε L δ : ℝ) (ω : Noise) : Prop :=
  let F := value r c n ω
  Cuts F n T δ ∧
  ∀ x y, Window c n T R x → Window c n T R y → ε ≤ gap n x y →
    Reach x y ∧
    (∀ J : ℕ, (J:ℝ) * δ ≤ 1 → Tree F δ (Window c n T L) J x y) ∧
    ∀ z, Reach x z → Reach z y → F x y ≤ F x z + F z y + 1 → Window c n T L z

/-- Retain the through-station comparison explicitly at every interior
node of the same tree. This also applies when the depth varies with n. -/
theorem Confined.grouped {r : Rule} {c : Scales} {n : ℕ} {ω : Noise}
    {T R ε L δ : ℝ} (hc : Confined r c n T R ε L δ ω) (hδ : 0 ≤ δ)
    {x y : V} (hx : Window c n T R x) (hy : Window c n T R y) (hd : ε ≤ gap n x y)
    (J : ℕ) (hJ : (J:ℝ) * δ ≤ 1) :
    let F := value r c n ω
    Tree F δ (fun z => Window c n T L z ∧
      (z = x ∨ z = y ∨ F x y ≤ F x z + F z y + (J:ℝ) * δ)) J x y := by
  intro F
  obtain ⟨hf,ht,hw⟩ := hc.2 x y hx hy hd
  have hz := ht 0 (by simp)
  refine tree hc.1 hδ hx.1 hy.1 hf J ⟨hz.1,Or.inl rfl⟩
    ⟨hz.2.1,Or.inr (Or.inl rfl)⟩ ?_
  intro z hxz hzy hs
  exact ⟨hw z hxz hzy (hs.trans (add_le_add le_rfl hJ)),Or.inr (Or.inr hs)⟩

private theorem gap_le {n : ℕ} {T : ℝ} {x y : V}
    (hx : InTime n T x) (hy : InTime n T y) : gap n x y ≤ 2*T := by
  unfold gap
  linarith only [(abs_le.mp hx).1, (abs_le.mp hy).2]

private theorem layer_lt {x y : V} (h : Reach x y) (hne : x ≠ y) : x.1 < y.1 := by
  by_contra hb
  unfold Reach at h
  exact hne (Prod.ext (by omega) (by omega))

private theorem gap_pos {n : ℕ} {x y : V} (ht : x.1 < y.1) :
    0 < gap n x y := by
  have hn : 0 < N n := by unfold N; positivity
  exact sub_pos.mpr (div_lt_div_of_pos_right (by exact_mod_cast ht) hn)

private theorem all_depths {r : Rule} {c : Scales} {T R ε a C b B : ℝ}
    (hT : 1 ≤ T) (hR : 1 ≤ R) (hε : 0 < ε) (ha : 1 ≤ a)
    (hC : 0 < C) (hb : 0 < b) :
    ∃ L : ℝ, R ≤ L ∧ ∀ᶠ n in atTop, ∀ δ : ℝ, 0 ≤ δ → ∀ ω : Noise,
      Cuts (value r c n ω) n T δ → Good r c n T a C b ω →
      Roots r c n T R ε B ω → Confined r c n T R ε L δ ω := by
  obtain ⟨L,hL,hz⟩ := confine (B := B) hT hR ha hC hb
  refine ⟨L,hL,?_⟩
  filter_upwards [reachable c T R hε] with n hn δ hδ ω hcut hg hr
  refine ⟨hcut,?_⟩
  intro x y hx hy hd
  have hxy := hn x y hx hy hd
  have hlow := hr x y hx hy hd hxy
  have px : Window c n T L x := ⟨hx.1,hx.2.trans hL⟩
  have py : Window c n T L y := ⟨hy.1,hy.2.trans hL⟩
  have clamp (z : V) (hxz : Reach x z) (hzy : Reach z y)
      (hs : value r c n ω x y ≤ value r c n ω x z + value r c n ω z y + 1) :
      Window c n T L z := by
    by_cases h₁ : x = z
    · exact h₁ ▸ px
    by_cases h₂ : z = y
    · exact h₂.symm ▸ py
    have ht := time_between hx.1 hy.1 hxz hzy
    have hxl := layer_lt hxz h₁
    have hyl := layer_lt hzy h₂
    refine ⟨ht,hz _ _ _ _ _ hx.2 hy.2 (gap_pos hxl) (gap_le hx.1 ht)
      (gap_pos hyl) (gap_le ht hy.1) ?_⟩
    refine le_trans ?_ (add_le_add
      (hg _ _ _ _ hx.1 ht hxl hxz.1 hxz.2) (hg _ _ _ _ ht hy.1 hyl hzy.1 hzy.2))
    unfold value at hs hlow
    linarith only [hs,hlow]
  refine ⟨hxy,?_,clamp⟩
  intro J hJ
  apply tree hcut hδ hx.1 hy.1 hxy J px py
  intro z hxz hzy hs
  exact clamp z hxz hzy (hs.trans (add_le_add le_rfl hJ))

/-- The window, tail and error estimates for later endpoint perturbations.
The radius L and the probability bound are chosen before the depth. -/
def Control (r : Rule) (c : Scales) (e : Environment) (T R ε : ℝ) (δ : ℕ → ℝ) : Prop :=
  (∀ n, 0 ≤ δ n) ∧ Tendsto δ atTop (𝓝 0) ∧
  (∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, δ n ≤ K * (Real.log (2 + N n) / (N n)^(1/3:ℝ))) ∧
  ∃ D q : ℝ, 0 < D ∧ 0 < q ∧ ∀ a : ℝ, 1 ≤ a → ∃ L : ℝ, R ≤ L ∧ ∀ᶠ n in atTop,
    (e.law : Measure Noise) {ω | ¬ Confined r c n T R ε L (δ n) ω} ≤
      ENNReal.ofReal (D * Real.exp (-q*a))

private theorem combine {A B b c a : ℝ} (hA : 0 < A) (hB : 0 < B) (ha : 1 ≤ a) :
    ENNReal.ofReal (A * Real.exp (-b*a)) + ENNReal.ofReal (B * Real.exp (-c*a)) ≤
      ENNReal.ofReal ((A+B) * Real.exp (-(min b c)*a)) := by
  have ha' : 0 ≤ a := by linarith
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
  apply ENNReal.ofReal_le_ofReal
  exact add_le_add
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) ha')) hA.le)
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) ha')) hB.le)

/-- Compact containment in the actual lattice probability space. No sharp
parabolic approximation is needed for either the roots or the cut stations. -/
theorem confinement {b : Boundary} {r : Rule} {c : Scales} {e : Environment}
    (pc : b.PC r) (hl : LowerBox r c e) {M d : ℝ} (hu : TwoBox r c e M d)
    (hM : 0 < M) (hd : 0 < d) {T R ε : ℝ} (hT : 1 ≤ T) (hR : 1 ≤ R) (hε : 0 < ε) :
    ∃ δ, Control r c e T R ε δ := by
  obtain ⟨δ,hδ,htend,hrate,hcuts⟩ := grid_cuts pc c e hT
  obtain ⟨g,hg,hglob⟩ := global_envelope hu hM hd
  obtain ⟨C,hC,hup⟩ := hglob T hT
  obtain ⟨A,q,hA,hq,hlo⟩ := root_lower hl T R hε
  refine ⟨δ,hδ,htend,hrate,C+A,min g q,add_pos hC hA,lt_min hg hq,?_⟩
  intro a ha
  obtain ⟨L,hL,hjoint⟩ :=
    all_depths (r := r) (c := c) (B := A*a/c.α) hT hR hε ha hC hg
  refine ⟨L,hL,?_⟩
  filter_upwards [hjoint] with n hn
  refine le_trans (measure_mono_ae ?_) ((measure_union_le _ _).trans
    ((add_le_add (hup n a ha) (hlo n a ha)).trans (combine hC hA ha)))
  filter_upwards [hcuts n] with ω hw
  intro hbad
  by_cases hg' : Good r c n T a C g ω
  · exact Or.inr fun hr => hbad (hn _ (hδ n) ω hw hg' hr)
  · exact Or.inl hg'

/-- For each fixed depth the same exceptional bound and compact radius
work eventually. The leaf-sum error also vanishes. -/
theorem Control.at_depth {r : Rule} {c : Scales} {e : Environment}
    {T R ε : ℝ} {δ : ℕ → ℝ} (hc : Control r c e T R ε δ) :
    ∃ D q : ℝ, 0 < D ∧ 0 < q ∧ ∀ a : ℝ, 1 ≤ a → ∃ L : ℝ, R ≤ L ∧ ∀ J : ℕ,
      Tendsto (fun n => ((2:ℝ)^J - 1) * δ n) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, (e.law : Measure Noise)
        {ω | ∃ x y, Window c n T R x ∧ Window c n T R y ∧ ε ≤ gap n x y ∧
          ¬ ∃ s, Total (value r c n ω) (δ n) (Window c n T L) J x y s ∧
            value r c n ω x y ≤ s + ((2:ℝ)^J - 1) * δ n} ≤
          ENNReal.ofReal (D * Real.exp (-q*a)) := by
  obtain ⟨_,ht,_,D,q,hD,hq,hp⟩ := hc
  refine ⟨D,q,hD,hq,fun a ha => ?_⟩
  obtain ⟨L,hL,hb⟩ := hp a ha
  refine ⟨L,hL,fun J => ⟨by simpa using ht.const_mul ((2:ℝ)^J - 1),?_⟩⟩
  have hJ : Tendsto (fun n => (J:ℝ) * δ n) atTop (𝓝 0) := by
    simpa using ht.const_mul (J:ℝ)
  filter_upwards [hb,hJ.eventually_le_const zero_lt_one] with n hn hJn
  refine (measure_mono ?_).trans hn
  rintro ω ⟨x,y,hx,hy,hg,hno⟩ hgood
  exact hno ((hgood.2 x y hx hy hg).2.1 J hJn).total

/-! ### Discharging the box estimates at the original characteristic -/

private theorem at_zero {b : Boundary} {r : Rule} (pc : b.PC r) (J : TiltWindow b r)
    (ω : Noise) (k i l j : ℤ) :
    LAT10.centeredHeight J 0 ω k i l j = LAT12.score r (b.pcScales pc) ω k i l j := by
  have hμ : tiltMoment b.μ 1 0 = (b.pcScales pc).mx := by
    simp only [tiltMoment, expTilt_zero, pow_one]
    rfl
  have hν : tiltMoment b.ν 1 0 = (b.pcScales pc).my := by
    simp only [tiltMoment, expTilt_zero, pow_one]
    rfl
  simp only [LAT10.centeredHeight,LAT12.score,TiltWindow.plane,neg_zero,hμ,hν]
  ring

private theorem to_box {v K U m w : ℝ} {k i : ℤ}
    (hk : |(k:ℝ)-K| ≤ m/2) (hi : |((i:ℝ)-v*k)-U| ≤ w/2) :
    LAT10.InBox v (K - m/2) (U - w/2) m w k i := by
  obtain ⟨hl,hr⟩ := abs_le.mp hk
  obtain ⟨hu,hv⟩ := abs_le.mp hi
  unfold LAT10.InBox LAT10.movingPos
  simp only [mem_Icc]
  exact ⟨⟨by linarith, by linarith⟩,by constructor <;> linarith⟩

private theorem event_le {μ : Measure Noise} [IsFiniteMeasure μ] {S E : Set Noise} {A : ℝ}
    (h : μ.real E ≤ A) (hs : S ⊆ E) : μ S ≤ ENNReal.ofReal A := by
  refine (measure_mono hs).trans ?_
  simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ E)] using
    ENNReal.ofReal_le_ofReal h

/-- LAT-11 at tilt zero, with the original canonical centering on both axes. -/
theorem separated_boxes (src : IN01.Source) {b : Boundary} {r : Rule} (pc : b.PC r) :
    ∃ C q : ℝ, 0 < C ∧ 0 < q ∧ ∀ e : Environment, TwoBox r (b.pcScales pc) e C q := by
  obtain ⟨J,δ,C,q,_,hd,_,hC,hq,hbox⟩ := LAT11.two_box_around_zero src pc
  refine ⟨C,q,hC,hq,?_⟩
  intro e m K L U V a hm _ ha
  have h := hbox 0 ⟨by linarith,hd.le⟩ e K U L V m a hm ha
  rw [b.velocity_zero] at h
  apply event_le h
  rintro ω ⟨k,i,l,j,hf,hf',ht,ht',hk,hl,hi,hj,hs⟩
  refine ⟨k,i,l,j,to_box hk hi,to_box hl hj,⟨hf,hf'⟩,ht,ht',?_⟩
  rw [at_zero pc]
  exact hs

/-- One centered box at tilt zero covers all roots in a fixed window. -/
theorem lower_box (src : IN01.Source) {b : Boundary} {r : Rule} (pc : b.PC r)
    (e : Environment) : LowerBox r (b.pcScales pc) e := by
  intro W ε hε hW
  obtain ⟨J,δ,A,q,_,hd,_,hA,hq,hbox⟩ :=
    LAT11.box_around_zero src pc hε (hε.trans hW)
  refine ⟨A,q,hA,hq,?_⟩
  intro m a hm ha
  have h := hbox 0 ⟨by linarith,hd.le⟩ e (0-W*m/2) (0-W*m^(2/3:ℝ)/2) m a hm ha
  rw [b.velocity_zero] at h
  apply event_le h
  rintro ω ⟨x,y,hf,hx,hy,hx',hy',hg,hs⟩
  refine ⟨x.1,x.2,y.1,y.2,to_box (by simpa using hx) (by rw [sub_zero]; exact hx'),
    to_box (by simpa using hy) (by rw [sub_zero]; exact hy'),hf,hg,?_⟩
  rw [at_zero pc]
  refine lt_of_lt_of_le ?_ (neg_le_abs _)
  linarith only [hs]

/-- The global envelope from the separated-box estimate at zero tilt. -/
theorem envelope_pc (src : IN01.Source) {b : Boundary} {r : Rule} (pc : b.PC r)
    (e : Environment) : ∃ γ : ℝ, 0 < γ ∧ Envelope r (b.pcScales pc) e γ := by
  obtain ⟨_,_,hC,hq,hs⟩ := separated_boxes src pc
  exact global_envelope (hs e) hC hq

/-- Compact confinement for the original lattice, using only the permitted
stationary source in addition to PC. -/
theorem confinement_pc (src : IN01.Source) {b : Boundary} {r : Rule} (pc : b.PC r)
    (e : Environment) {T R ε : ℝ} (hT : 1 ≤ T) (hR : 1 ≤ R) (hε : 0 < ε) :
    ∃ δ, Control r (b.pcScales pc) e T R ε δ := by
  obtain ⟨_,_,hC,hq,hs⟩ := separated_boxes src pc
  exact confinement pc (lower_box src pc e) (hs e) hC hq hT hR hε

end KSZ.Work.LAT14

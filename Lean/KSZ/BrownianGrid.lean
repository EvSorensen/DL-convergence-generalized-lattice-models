import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Continuous paths from bounds on neighboring increments

Project a nonnegative time to the grid of size 32⁻ⁿ immediately to its left.
If all adjacent increments are eventually bounded by 2⁻ⁿ on every compact
interval, these step functions converge locally uniformly to a continuous path.
-/

open Filter Topology MeasureTheory
open scoped NNReal
noncomputable section
namespace KSZ.BrownianGrid

abbrev Path := ℝ≥0 → ℝ

def K (n : ℕ) : ℕ := 32^n
def radius (n : ℕ) : ℝ := (1/2:ℝ)^n

def idx (n : ℕ) (x : ℝ≥0) : ℕ := ⌊(x:ℝ) * K n⌋₊
def time (n k : ℕ) : ℝ≥0 := ⟨(k:ℝ)/K n, by positivity⟩
def sample (n : ℕ) (x : ℝ≥0) (w : Path) := w (time n (idx n x))

def Good (w : Path) : Prop :=
  ∀ m : ℕ, ∀ᶠ n in atTop, ∀ k < m * K n,
    |w (time n (k+1)) - w (time n k)| ≤ radius n


theorem Kpos (n : ℕ) : 0 < (K n : ℝ) := by unfold K; positivity
theorem rpos (n : ℕ) : 0 < radius n := by unfold radius; positivity
theorem radius_lim : Tendsto radius atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)

private theorem idx_le (n : ℕ) (x : ℝ≥0) : (idx n x:ℝ) ≤ x * (K n:ℝ) :=
  Nat.floor_le (by positivity)

private theorem idx_lt (n : ℕ) (x : ℝ≥0) : (x:ℝ) * K n < (idx n x:ℝ) + 1 :=
  Nat.lt_floor_add_one _

theorem mesh (n : ℕ) (x : ℝ≥0) : |(x:ℝ) - time n (idx n x)| ≤ 1 / (K n:ℝ) := by
  change |(x:ℝ) - (idx n x:ℝ)/K n| ≤ _
  rw [abs_le]
  have hk := Kpos n
  constructor <;> field_simp <;> linarith [idx_le n x, idx_lt n x]

theorem mesh_step (n k : ℕ) : |(time n (k+1):ℝ) - time n k| ≤ 1/(K n:ℝ) := by
  change |((k+1 : ℕ):ℝ)/K n - (k:ℝ)/K n| ≤ _
  rw [← sub_div, Nat.cast_add, Nat.cast_one, add_sub_cancel_left, abs_of_nonneg (by positivity)]

private theorem idx_bounded {x : ℝ≥0} {m : ℕ} (hx : (x:ℝ) < m) (n : ℕ) :
    idx n x < m * K n := by
  apply Nat.cast_lt (α := ℝ) |>.mp
  rw [Nat.cast_mul]
  exact (idx_le n x).trans_lt (mul_lt_mul_of_pos_right hx (Kpos n))

private theorem step_eq (n k : ℕ) : time (n+1) (k*32) = time n k := by
  apply NNReal.eq
  change ((k*32:ℕ):ℝ) / (K (n+1):ℝ) = (k:ℝ) / K n
  simp only [K, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
  field_simp

private theorem refine_index (n : ℕ) (x : ℝ≥0) :
    idx n x * 32 ≤ idx (n+1) x ∧ idx (n+1) x ≤ idx n x * 32 + 32 := by
  have hK : (K (n+1):ℝ) = (K n:ℝ)*32 := by simp [K, pow_succ]
  have hlo := idx_le (n+1) x
  have hhi := idx_lt (n+1) x
  rw [hK] at hlo hhi
  constructor
  · apply Nat.lt_succ_iff.mp
    apply Nat.cast_lt (α := ℝ) |>.mp
    push_cast
    linarith [idx_le n x]
  · apply Nat.cast_le (α := ℝ) |>.mp
    push_cast
    linarith [idx_lt n x]

private theorem chain {f : ℕ → ℝ} {M i j : ℕ} {r : ℝ}
    (h : ∀ k < M, |f (k+1) - f k| ≤ r) (hij : i ≤ j) (hj : j ≤ M) :
    dist (f i) (f j) ≤ ((j:ℝ)-i)*r := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    have hstep : dist (f j) (f (j+1)) ≤ r := by
      rw [dist_comm, Real.dist_eq]
      exact h j hj
    refine (dist_triangle _ (f j) _).trans ?_
    rw [Nat.cast_succ]
    linarith [ih (by omega)]

variable {w : Path} {m n : ℕ} {x y : ℝ≥0}

def GridBound (w : Path) (m n : ℕ) : Prop :=
  ∀ k < m * K n, |w (time n (k+1)) - w (time n k)| ≤ radius n

private theorem successive (hg : GridBound w m (n+1)) (hx : (x:ℝ) < m) :
    dist (sample n x w) (sample (n+1) x w) ≤ 16 * radius n := by
  obtain ⟨hlo, hhi⟩ := refine_index n x
  have hh := chain (f := fun k => w (time (n+1) k)) hg hlo (idx_bounded hx _).le
  rw [step_eq] at hh
  refine hh.trans ?_
  have he : (idx (n+1) x:ℝ) - (idx n x * 32:ℕ) ≤ 32 := by
    have h := Nat.cast_le (α := ℝ) |>.mpr hhi
    push_cast at h ⊢
    linarith
  have h := mul_le_mul_of_nonneg_right he (rpos (n+1)).le
  refine h.trans ?_
  unfold radius
  rw [pow_succ]
  exact le_of_eq (by ring)

def limit (w : Path) (x : ℝ≥0) : ℝ := limUnder atTop (fun n => sample n x w)

private theorem local_limit (hg : ∀ j ≥ n, GridBound w m j) (hx : (x:ℝ) < m) :
    Tendsto (fun j => sample j x w) atTop (𝓝 (limit w x)) ∧
    dist (sample n x w) (limit w x) ≤ 32 * radius n := by
  let f := fun j => sample (j+n) x w
  have hh (j : ℕ) : dist (f j) (f (j+1)) ≤ 16 * radius n * (1/2:ℝ)^j := by
    dsimp only [f]
    rw [show j+1+n = j+n+1 by omega]
    refine (successive (hg _ (by omega)) hx).trans ?_
    unfold radius
    rw [pow_add]
    exact le_of_eq (by ring)
  have hlim : Tendsto (fun j => sample j x w) atTop (𝓝 (limit w x)) := by
    apply tendsto_nhds_limUnder
    apply cauchySeq_tendsto_of_complete
    rw [← cauchySeq_shift n]
    exact cauchySeq_of_le_geometric _ _ (by norm_num) hh
  have hlim' : Tendsto f atTop (𝓝 (limit w x)) := (tendsto_add_atTop_iff_nat n).mpr hlim
  refine ⟨hlim, ?_⟩
  have he := dist_le_of_le_geometric_of_tendsto _ _ (by norm_num) hh hlim' 0
  simp only [f, zero_add, pow_zero] at he
  exact he.trans (le_of_eq (by ring))

theorem sample_lim (hg : Good w) (x : ℝ≥0) :
    Tendsto (fun n => sample n x w) atTop (𝓝 (limit w x)) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (x:ℝ)
  obtain ⟨n, hn⟩ := eventually_atTop.mp (hg m)
  exact (local_limit (m := m) (n := n) (w := w) hn hm).1

private theorem nearby_aux (hg : GridBound w m n) (hy : (y:ℝ) < m) (hle : idx n x ≤ idx n y)
    (hd : dist x y < 1/(K n:ℝ)) : dist (sample n x w) (sample n y w) ≤ radius n := by
  rw [NNReal.dist_eq, abs_lt, ← neg_div] at hd
  have hdiff := (div_lt_iff₀ (Kpos n)).mp hd.1
  have hlt : idx n y < idx n x + 2 := by
    apply Nat.cast_lt (α := ℝ) |>.mp
    push_cast
    linarith [idx_le n y, idx_lt n x]
  have hsub : (idx n y:ℝ) - idx n x ≤ 1 := by
    have he : idx n y ≤ idx n x + 1 := by omega
    have h := Nat.cast_le (α := ℝ) |>.mpr he
    push_cast at h
    linarith
  exact (chain (f := fun k => w (time n k)) hg hle (idx_bounded hy _).le).trans
    ((mul_le_mul_of_nonneg_right hsub (rpos n).le).trans (le_of_eq (one_mul _)))

theorem continuous_limit (hg : Good w) : Continuous (limit w) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨m, hm⟩ := exists_nat_gt (x:ℝ)
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  have hsmall : Tendsto (fun n => 65 * radius n) atTop (𝓝 0) := by
    simpa using radius_lim.const_mul (65:ℝ)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hg m)
  obtain ⟨n, hn, he⟩ := ((eventually_ge_atTop N).and (hsmall.eventually_lt_const hε)).exists
  have ht : ∀ j ≥ n, GridBound w m j := fun j hj => hN j (hn.trans hj)
  refine ⟨min ((m:ℝ)-x) (1/(K n:ℝ)), lt_min (sub_pos.mpr hm) (one_div_pos.mpr (Kpos n)), ?_⟩
  intro y hy
  obtain ⟨hy', hd⟩ := lt_min_iff.mp hy
  have hym : (y:ℝ) < m := by
    rw [NNReal.dist_eq] at hy'
    linarith [(abs_lt.mp hy').2]
  have hxy : dist (sample n y w) (sample n x w) ≤ radius n := by
    rcases le_total (idx n y) (idx n x) with h | h
    · exact nearby_aux (ht n le_rfl) hm h hd
    · rw [dist_comm]
      exact nearby_aux (ht n le_rfl) hym h (by rwa [dist_comm])
  have hu := (local_limit ht hym).2
  rw [dist_comm] at hu
  refine lt_of_le_of_lt (dist_triangle _ (sample n y w) _) ?_
  linarith [(local_limit ht hm).2, dist_triangle (sample n y w) (sample n x w) (limit w x)]

open Classical in
def path (w : Path) (x : ℝ≥0) : ℝ := if Good w then limit w x else 0

theorem path_continuous (w : Path) : Continuous (path w) := by
  by_cases hw : Good w
  · unfold path
    simp only [ite_eq_left hw]
    exact continuous_limit hw
  · unfold path
    simp only [ite_eq_right hw]
    exact continuous_const

theorem measurable_good : MeasurableSet {w | Good w} := by
  simp only [Good, eventually_atTop, Set.ofPred_forall, Set.ofPred_exists]
  refine MeasurableSet.iInter fun m => MeasurableSet.iUnion fun n =>
    MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => ?_
  have h₁ : Measurable (fun w : Path => w (time j (k+1))) := measurable_pi_apply _
  have h₂ : Measurable (fun w : Path => w (time j k)) := measurable_pi_apply _
  exact measurableSet_le (continuous_abs.measurable.comp (h₁.sub h₂)) measurable_const

theorem measurable_path (x : ℝ≥0) : Measurable (fun w => path w x) := by
  classical
  let Z := fun n (w : Path) => if Good w then sample n x w else 0
  have hm (n) : Measurable (Z n) :=
    Measurable.ite measurable_good (measurable_pi_apply _) measurable_const
  apply measurable_of_tendsto_metrizable hm
  apply tendsto_pi_nhds.mpr
  intro w
  by_cases hw : Good w
  · simpa only [Z, path, ite_eq_left hw] using sample_lim hw x
  · simp only [Z, path, ite_eq_right hw]
    exact tendsto_const_nhds

end KSZ.BrownianGrid

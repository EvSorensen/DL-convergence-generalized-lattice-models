import KSZ.BrownianGrid
import KSZ.Tightness

/-!
# Tightness of continuous profiles from fourth moments

On each window, impose bounds on consecutive mesh increments at every
level past a deterministic threshold. The fourth-moment estimate makes
their total failure probability summable. Chaining gives a simultaneous
modulus for the paths passing these tests. Pinning at zero supplies
the pointwise bounds for compactness.
-/
open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace KSZ.Model.Stationary
open KSZ.BrownianGrid

namespace WalkTight

/-- Shift the mesh of the nonnegative half-line to start at `-m`. -/
def site (m n k : ℕ) : ℝ := (time n k : ℝ) - m
def index (m n : ℕ) (x : ℝ) := idx n (x + m).toNNReal
def point (m n : ℕ) (x : ℝ) := site m n (index m n x)

def passes (m n : ℕ) : Set Profile :=
  {f | ∀ k < 2*m*K n, |f (site m n (k+1)) - f (site m n k)| ≤ radius n}

variable {m n : ℕ} {x y : ℝ} {f : Profile}

private lemma projected (n : ℕ) (hx : |x| < m) :
    dist (point m n x) x ≤ 1 / (K n : ℝ) := by
  have h := mesh n (x + m).toNNReal
  rw [Real.coe_toNNReal _ (by linarith [(abs_lt.mp hx).1])] at h
  rw [dist_comm, Real.dist_eq]
  simpa only [point, site, index, sub_sub_eq_add_sub] using h

private lemma bounded (n : ℕ) (hx : |x| < m) : index m n x < 2*m*K n := by
  apply (Nat.cast_lt (α := ℝ)).mp
  push_cast
  exact (Nat.floor_le (by positivity : 0 ≤ ((x + m).toNNReal : ℝ) * K n)).trans_lt
    (mul_lt_mul_of_pos_right (by rw [Real.coe_toNNReal _ (by linarith [(abs_lt.mp hx).1])]
                                 linarith [(abs_lt.mp hx).2]) (Kpos n))

private lemma mesh_bound (h : f ∈ passes m n) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ 2*m*K n) :
    dist (f (site m n i)) (f (site m n j)) ≤ ((j:ℝ)-i)*radius n := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    have hstep : dist (f (site m n j)) (f (site m n (j+1))) ≤ radius n := by
      rw [dist_comm, Real.dist_eq]
      exact h j hj
    refine (dist_triangle _ (f (site m n j)) _).trans ?_
    rw [Nat.cast_succ]
    linarith [ih (by omega)]

private lemma mesh_dist (h : f ∈ passes m n) {i j : ℕ}
    (hi : i ≤ 2*m*K n) (hj : j ≤ 2*m*K n) :
    dist (f (site m n i)) (f (site m n j)) ≤
      dist (site m n i) (site m n j) * (K n : ℝ) * radius n := by
  have hk := Kpos n
  have he : dist (site m n i) (site m n j) * (K n : ℝ) = |(i : ℝ)-j| := by
    rw [Real.dist_eq, site, site, sub_sub_sub_cancel_right]
    change |(i:ℝ)/K n - (j:ℝ)/K n| * (K n:ℝ) = _
    rw [← sub_div, abs_div, abs_of_pos hk, div_mul_cancel₀ _ hk.ne']
  rw [he]
  rcases le_total i j with hij | hij
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hij))]
    exact mesh_bound h hij hj
  · rw [dist_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hij))]
    exact mesh_bound h hij hi

private lemma successive (h : f ∈ passes m (n+1)) (hx : |x| < m) :
    dist (f (point m n x)) (f (point m (n+1) x)) ≤ 17 * radius n := by
  have hk : (K (n+1) : ℝ) = (K n : ℝ) * 32 := by simp [K, pow_succ]
  have he : point m n x = site m (n+1) (index m n x * 32) := by
    change ((index m n x : ℝ) / (K n : ℝ)) - m =
      ((index m n x * 32 : ℕ) : ℝ) / (K (n+1) : ℝ) - m
    rw [hk, Nat.cast_mul, Nat.cast_ofNat]
    field_simp
  have hi : index m n x * 32 ≤ 2*m*K (n+1) := by
    rw [show K (n+1) = K n * 32 by simp [K, pow_succ], ← mul_assoc]
    exact Nat.mul_le_mul_right 32 (bounded n hx).le
  have hd := mesh_dist h hi (bounded (n+1) hx).le
  rw [← he] at hd
  have hdist : dist (point m n x) (point m (n+1) x) ≤
      1 / (K n : ℝ) + 1 / (K (n+1) : ℝ) :=
    (dist_triangle _ x _).trans (add_le_add (projected n hx)
      (by rw [dist_comm]; exact projected (n+1) hx))
  refine hd.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hdist (Kpos (n+1)).le) (rpos (n+1)).le).trans ?_)
  have hp := Kpos n
  have hq := rpos n
  rw [hk, show radius (n+1) = radius n * (1/2) by simp [radius, pow_succ]]
  field_simp
  norm_num

private lemma approximate (h : ∀ j ≥ n, f ∈ passes m j) (hx : |x| < m) :
    dist (f (point m n x)) (f x) ≤ 34 * radius n := by
  let g (j : ℕ) := f (point m (j+n) x)
  have hd (j : ℕ) : dist (g j) (g (j+1)) ≤ 17 * radius n * (1/2:ℝ)^j := by
    dsimp only [g]
    rw [show j+1+n = j+n+1 by omega]
    refine (successive (h _ (by omega)) hx).trans ?_
    unfold radius
    rw [pow_add]
    exact le_of_eq (by ring)
  have ht : Tendsto (fun j => point m j x) atTop (𝓝 x) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ => dist_nonneg) (fun j => projected j hx) ?_
    simp only [K, Nat.cast_pow, Nat.cast_ofNat, one_div, ← inv_pow]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hl : Tendsto g atTop (𝓝 (f x)) :=
    (tendsto_add_atTop_iff_nat n).mpr ((f.continuous.tendsto x).comp ht)
  have he := dist_le_of_le_geometric_of_tendsto _ _ (by norm_num) hd hl 0
  simp only [g, zero_add, pow_zero] at he
  exact he.trans (le_of_eq (by ring))

/-- A bound at any admissible level, valid throughout the open window. -/
theorem modulus (h : ∀ j ≥ n, f ∈ passes m j) (hx : |x| < m) (hy : |y| < m) :
    dist (f x) (f y) ≤ (70 + dist x y * (K n : ℝ)) * radius n := by
  have hh : dist (point m n x) (point m n y) ≤ 1 / (K n : ℝ) + dist x y + 1 / (K n : ℝ) :=
    (dist_triangle4 _ x y _).trans (add_le_add (add_le_add (projected _ hx) le_rfl)
      (by rw [dist_comm]; exact projected _ hy))
  have hk := Kpos n
  have hh' : dist (f (point m n x)) (f (point m n y)) ≤
      (2 + dist x y * (K n : ℝ)) * radius n := by
    refine (mesh_dist (h n le_rfl) (bounded n hx).le (bounded n hy).le).trans ?_
    refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hh hk.le).trans ?_) (rpos n).le
    field_simp
    exact le_of_eq (by ring)
  have hy' := approximate h hy
  have hx' := approximate h hx
  rw [dist_comm] at hx'
  refine (dist_triangle4 _ (f (point m n x)) (f (point m n y)) _).trans ?_
  linarith

def windows (m N : ℕ) : Set Profile := ⋂ j, passes m (j+N)

private lemma tail {N : ℕ} (hf : f ∈ windows m N) (hn : N ≤ n) : f ∈ passes m n := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm]
  exact Set.mem_iInter.mp hf j

def good (N : ℕ → ℕ) : Set Profile := {f | f 0 = 0} ∩ ⋂ m, windows m (N m)

theorem compact (N : ℕ → ℕ) : IsCompact (closure (good N)) := by
  have equi : Equicontinuous (fun f : good N => (f.val : ℝ → ℝ)) := by
    intro x
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_gt |x|
    have hsmall : Tendsto (fun n => 71 * radius n) atTop (𝓝 0) := by
      simpa using radius_lim.const_mul (71:ℝ)
    obtain ⟨n, hn, he⟩ := ((eventually_ge_atTop (N m)).and
      (hsmall.eventually_lt_const hε)).exists
    refine ⟨min (m - |x|) (1 / (K n : ℝ)), lt_min (sub_pos.mpr hm)
      (one_div_pos.mpr (Kpos n)), ?_⟩
    intro y hy f
    obtain ⟨hy',hd⟩ := lt_min_iff.mp hy
    have hym : |y| < m := by
      rw [Real.dist_eq] at hy'
      linarith [abs_sub_abs_le_abs_sub y x]
    rw [dist_comm] at hd
    have hh := Set.mem_iInter.mp f.property.2 m
    refine (modulus (n := n) (fun j hj => tail hh (hn.trans hj)) hm hym).trans_lt ?_
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (rpos n).le) he
    linarith [(lt_div_iff₀ (Kpos n)).mp hd]
  let _ : T2Space (UniformOnFun ℝ ℝ {D | IsCompact D}) :=
    UniformOnFun.t2Space_of_covering (Set.eq_univ_iff_forall.mpr fun x =>
      Set.mem_sUnion_of_mem (Set.mem_singleton x) isCompact_singleton)
  apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
    (F := fun f : Profile => (f : ℝ → ℝ)) (𝔖 := {D | IsCompact D})
    (fun _ hD => hD)
    ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
  · exact fun D _ => equi.equicontinuousOn D
  · intro D _ x _
    obtain ⟨m, hm⟩ := exists_nat_gt |x|
    let M := (70 + dist x 0 * (K (N m) : ℝ)) * radius (N m)
    refine ⟨Set.Icc (-M) M, isCompact_Icc, ?_⟩
    intro f hf
    have hh := Set.mem_iInter.mp hf.2 m
    have hb := modulus (n := N m) (fun _ hj => tail hh hj) hm
      (show |(0:ℝ)| < m by simpa using (abs_nonneg _).trans_lt hm)
    rw [show f 0 = 0 from hf.1, Real.dist_eq, sub_zero] at hb
    exact abs_le.mp hb

variable {C : ℝ} {X : ℕ → ProfileLaw}

def Fourth (X : ℕ → ProfileLaw) (C : ℝ) : Prop :=
  ∀ (i : ℕ) (x y : ℝ), Integrable (fun f : Profile => (f x - f y)^4) (X i : Measure Profile) ∧
    (∫ f : Profile, (f x - f y)^4 ∂(X i : Measure Profile)) ≤ C * |x-y|^2

private lemma edge (hC : 0 < C) (h : Fourth X C) (i : ℕ) (hd : |x-y| ≤ 1 / (K n : ℝ)) :
    (X i : Measure Profile).real {f | radius n < |f x - f y|} ≤ C * radius n / K n := by
  have hε := rpos n
  have hk := Kpos n
  have hinc : {f : Profile | radius n < |f x - f y|} ⊆
      {f : Profile | radius n ^ 4 ≤ (f x - f y)^4} := by
    intro f hf
    change radius n ^ 4 ≤ (f x - f y)^4
    change radius n < |f x - f y| at hf
    simpa only [Even.pow_abs (by decide : Even 4)] using
      pow_le_pow_left₀ hε.le (le_of_lt hf) 4
  refine (measureReal_mono (μ := (X i : Measure Profile)) hinc).trans ?_
  apply (mul_le_mul_iff_right₀ (pow_pos hε 4)).mp
  obtain ⟨hi, he⟩ := h i x y
  refine (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => by positivity) hi _).trans ?_
  refine he.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hd 2) hC.le).trans ?_)
  have hscale : radius n ^ 5 * (K n : ℝ) = 1 := by
    simp only [radius, K, Nat.cast_pow, Nat.cast_ofNat]
    rw [← pow_mul, mul_comm n, pow_mul, ← mul_pow]
    norm_num
  refine le_of_eq ?_
  field_simp
  linear_combination -hscale

private lemma level (hC : 0 < C) (h : Fourth X C) (i m n : ℕ) :
    (X i : Measure Profile).real (passes m n)ᶜ ≤ 2 * (m:ℝ) * C * radius n := by
  let E := fun k => {f : Profile | radius n < |f (site m n (k+1)) - f (site m n k)|}
  have hs : (passes m n)ᶜ ⊆ ⋃ k ∈ Finset.range (2*m*K n), E k := by
    intro f hf
    by_contra hbad
    exact hf fun k hk => le_of_not_gt fun hfail =>
      hbad (Set.mem_biUnion (Finset.mem_range.mpr hk) (show f ∈ E k from hfail))
  have hb (k) : (X i : Measure Profile).real (E k) ≤ C * radius n / K n := by
    apply edge hC h
    rw [site, site, sub_sub_sub_cancel_right]
    exact mesh_step n k
  refine (measureReal_mono hs (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ E).trans ?_)
  refine (Finset.sum_le_sum fun k _ => hb k).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
  have hk := Kpos n
  field_simp
  exact le_of_eq (by ring)

/-- Choose the first required mesh level uniformly in the path law. -/
theorem uniform (hC : 0 < C) (h : Fourth X C) (m : ℕ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ N, ∀ i, (X i : Measure Profile) (windows m N)ᶜ ≤ ε := by
  let A := 2 * (m:ℝ) * C
  have ha : 0 ≤ A := by unfold A; positivity
  have ht : Tendsto (fun N => ENNReal.ofReal (A * radius N * (1-1/2)⁻¹)) atTop (𝓝 0) := by
    have hh : Tendsto (fun N => A * radius N * (1-1/2)⁻¹) atTop (𝓝 0) := by
      simpa using (radius_lim.const_mul A).mul_const ((1-(1:ℝ)/2)⁻¹)
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hh
  obtain ⟨N, hN⟩ := (ht.eventually_lt_const hε).exists
  refine ⟨N, fun i => ?_⟩
  let a := A * radius N
  have hn (j : ℕ) : 0 ≤ a * radius j := mul_nonneg (mul_nonneg ha (rpos N).le) (rpos j).le
  have hs : Summable (fun j => a * radius j) :=
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left a
  have hb (j : ℕ) : (X i : Measure Profile) (passes m (j+N))ᶜ ≤ ENNReal.ofReal (a * radius j) := by
    apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (hn j)).mpr
    refine (level hC h i m (j+N)).trans_eq ?_
    unfold a A radius
    rw [pow_add]
    ring
  rw [windows, Set.compl_iInter]
  refine (measure_iUnion_le _).trans ((tsum_le_tsum hb).trans ?_)
  rw [← ENNReal.ofReal_tsum_of_nonneg hn hs]
  simp only [radius, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)]
  exact hN.le

end WalkTight

open WalkTight

/-- Uniform fourth moments at the Brownian scale and a common pin imply
tightness in the topology of uniform convergence on compact intervals. -/
theorem profileTight {X : ℕ → ProfileLaw}
    (hzero : ∀ n, ∀ᵐ f ∂(X n : Measure Profile), f 0 = 0)
    (hm : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (x y : ℝ),
      Integrable (fun f : Profile => (f x - f y)^4) (X n : Measure Profile) ∧
      (∫ f : Profile, (f x - f y)^4 ∂(X n : Measure Profile)) ≤ C * |x-y|^2) :
    IsTightMeasureSet (Set.range fun n => (X n : Measure Profile)) := by
  obtain ⟨C, hC, h⟩ := hm
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨p, hp, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ℕ
  choose N hN using fun m => WalkTight.uniform hC h m (hp m)
  refine ⟨_, WalkTight.compact N, ?_⟩
  rintro _ ⟨i, rfl⟩
  refine (measure_mono (Set.compl_subset_compl.mpr subset_closure)).trans ?_
  rw [WalkTight.good, Set.compl_inter, Set.compl_iInter]
  refine (measure_union_le _ _).trans ?_
  rw [show (X i : Measure Profile) {f : Profile | f 0 = 0}ᶜ = 0 from hzero i, zero_add]
  exact (measure_iUnion_le _).trans ((tsum_le_tsum fun m => hN m i).trans hsum.le)

end KSZ.Model.Stationary


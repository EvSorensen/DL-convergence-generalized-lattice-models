import KSZ.Work.IN03
import KSZ.Work.REF09
import KSZ.Round

/-!
# Connecting the KSZ exponential lattice to the Dauvergne–Virág rotated lattice

This module implements REF-04 (`ksz.tex` §§1.2 and 6.1, lines 1280–1298):

* Part A: The lattice equivalence `rot : Site ≃ EvenSite` sending `(i, j) ↦ (i - j, i + j)`
  with explicit parity proofs before integer division, causal order equivalence, exact DV
  mesh scaling `scale (n + 1) (mesh n p) = site (rot p)`, identification with KSZ moving
  coordinates at `v = 1/2, β = 1`, and uniform mesh approximation and eventual admissibility
  on compact subsets of `Domain` (`s < t`), including floor and adjacent interpolation sites.
* Part B: Coupling `weights : Noise → Weights` on `Environment.iidUniform.law` with
  pushforward `IN03.law`, almost-sure simultaneous nonnegativity of marks on `Site`, exact
  raw score equality `distance = height`, and centered/rescaled score equality `rescaled = grid`
  (and `interp`) at matched mesh sites with centering `2(l - k)` and divisor `2 N^(1/3)`.
* Part C: Explicit endpoint-convention identities (source inclusion, terminal omission,
  zero-step case, and 180-degree rotated/reversed endpoint exchange), deterministic
  polynomial-cardinality site windows covering compact interior sets and their interpolation
  neighbors, exponential union bound via `Exponential.exp_Ioi`, and uniform `o_P(N^(1/3))`
  control of all endpoint discrepancies on compact subsets of `Domain`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
noncomputable section

namespace KSZ.Work.REF04

open KSZ KSZ.Model KSZ.Model.Exponential KSZ.Work.IN03

/-! ### Part A. Lattice, parity, causal order, and mesh -/

private lemma npos (n : ℕ) : 0 < N n := by
  unfold N
  positivity

private lemma one_le_N (n : ℕ) : (1 : ℝ) ≤ N n := by
  unfold N
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma N_eq_succ (n : ℕ) : ((n + 1 : ℕ) : ℝ) = N n := by
  simp [N]

private lemma N_tendsto_atTop : Tendsto N atTop atTop :=
  tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop

private lemma expScales_v : (boundary.pcScales pc).v = 1 / 2 :=
  parameters.2.2.1

private lemma expScales_α : (boundary.pcScales pc).α = 2 :=
  parameters.2.2.2.1

private lemma expScales_β : (boundary.pcScales pc).β = 1 :=
  parameters.2.2.2.2.1

private lemma expScales_space (n : ℕ) :
    space (boundary.pcScales pc) n = (N n) ^ (2 / 3 : ℝ) := by
  simp [space, expScales_β]

/-- On `EvenSite`, `u.2 - u.1` is also even. -/
theorem even_sub_of_evenSite (u : EvenSite) : Even (u.val.2 - u.val.1) := by
  rcases u.property with ⟨k, hk⟩
  refine ⟨k - u.val.1, ?_⟩
  omega

/-- Parity divisibility for the sum coordinate of an `EvenSite` (including negative integers). -/
theorem two_mul_ediv_add_of_evenSite (u : EvenSite) :
    2 * ((u.val.1 + u.val.2) / 2) = u.val.1 + u.val.2 := by
  rcases u.property with ⟨k, hk⟩
  have hdvd : (2 : ℤ) ∣ u.val.1 + u.val.2 := ⟨k, by omega⟩
  exact Int.mul_ediv_cancel' hdvd

/-- Parity divisibility for the difference coordinate of an `EvenSite` (including negative integers). -/
theorem two_mul_ediv_sub_of_evenSite (u : EvenSite) :
    2 * ((u.val.2 - u.val.1) / 2) = u.val.2 - u.val.1 := by
  rcases even_sub_of_evenSite u with ⟨k, hk⟩
  have hdvd : (2 : ℤ) ∣ u.val.2 - u.val.1 := ⟨k, by omega⟩
  exact Int.mul_ediv_cancel' hdvd

/-- The rotation equivalence `(i, j) ↦ (i - j, i + j)` between KSZ sites and DV even sites. -/
def rot : Site ≃ EvenSite where
  toFun p := ⟨(p.1 - p.2, p.1 + p.2), ⟨p.1, by ring⟩⟩
  invFun u := ((u.val.1 + u.val.2) / 2, (u.val.2 - u.val.1) / 2)
  left_inv p := by
    ext <;> dsimp <;> omega
  right_inv u := by
    apply Subtype.ext
    have hadd := two_mul_ediv_add_of_evenSite u
    have hsub := two_mul_ediv_sub_of_evenSite u
    ext <;> dsimp <;> omega

theorem rot_apply (p : Site) : (rot p).val = (p.1 - p.2, p.1 + p.2) := rfl

theorem rot_symm_apply (u : EvenSite) :
    rot.symm u = ((u.val.1 + u.val.2) / 2, (u.val.2 - u.val.1) / 2) := rfl

/-- DV causal order on rotated sites coincides with coordinatewise order on `Site = ℤ × ℤ`. -/
theorem causal_rot_iff (p q : Site) :
    Causal (site (rot p)) (site (rot q)) ↔ p ≤ q := by
  simp only [Causal, site, rot_apply, Prod.le_def, abs_le]
  constructor
  · rintro ⟨h₁, h₂⟩
    have hp1 : (p.1 : ℝ) ≤ q.1 := by push_cast at h₂; linarith
    have hp2 : (p.2 : ℝ) ≤ q.2 := by push_cast at h₁; linarith
    exact ⟨by exact_mod_cast hp1, by exact_mod_cast hp2⟩
  · rintro ⟨h₁, h₂⟩
    have hp1 : (p.1 : ℝ) ≤ q.1 := by exact_mod_cast h₁
    have hp2 : (p.2 : ℝ) ≤ q.2 := by exact_mod_cast h₂
    constructor <;> push_cast <;> linarith

/-- Site corresponding to KSZ layer `k` and station `i`. -/
def siteOf (k i : ℤ) : Site := (i, k - i)

theorem siteOf_layer_station (p : Site) : siteOf (p.1 + p.2) p.1 = p := by
  ext <;> simp [siteOf]

theorem siteOf_le_iff (k i l j : ℤ) :
    siteOf k i ≤ siteOf l j ↔ i ≤ j ∧ k - i ≤ l - j := Iff.rfl

/-- DV rescaled mesh point `( (i - j) / (2 N^(2/3)), (i + j) / N )` in space-first order. -/
def mesh (n : ℕ) (p : Site) : Point :=
  (((p.1 - p.2 : ℤ) : ℝ) / (2 * N n ^ (2 / 3 : ℝ)), ((p.1 + p.2 : ℤ) : ℝ) / N n)

/-- Scaling a mesh point by `n + 1` recovers the exact rotated site. -/
theorem scale_mesh (n : ℕ) (p : Site) :
    scale (n + 1) (mesh n p) = site (rot p) := by
  have hNpos : 0 < N n := npos n
  have hN : N n ≠ 0 := hNpos.ne'
  have hpow : (2 * (N n) ^ (2 / 3 : ℝ)) ≠ 0 := by positivity
  simp only [scale, mesh, site, rot_apply, N_eq_succ]
  ext
  · exact mul_div_cancel₀ _ hpow
  · exact mul_div_cancel₀ _ hN

/-- Swapping `(space, time)` to `(time, space)` identifies `mesh` with KSZ moving coordinates. -/
theorem swap_mesh_eq (n : ℕ) (p : Site) :
    Prod.swap (mesh n p) =
      (((p.1 + p.2 : ℤ) : ℝ) / N n,
        ((p.1 : ℝ) - (boundary.pcScales pc).v * ((p.1 + p.2 : ℤ) : ℝ)) /
          space (boundary.pcScales pc) n) := by
  simp only [Prod.swap, mesh, expScales_v, expScales_space]
  ext
  · rfl
  · push_cast
    ring

theorem swap_mesh_siteOf (n : ℕ) (k i : ℤ) :
    Prod.swap (mesh n (siteOf k i)) =
      ((k : ℝ) / N n,
        ((i : ℝ) - (boundary.pcScales pc).v * (k : ℝ)) /
          space (boundary.pcScales pc) n) := by
  have h := swap_mesh_eq n (siteOf k i)
  have hadd : (siteOf k i).1 + (siteOf k i).2 = k := by simp [siteOf]
  rw [hadd] at h
  exact h

/-- Canonical floor-rounded site: round the time layer first, then the station on that layer. -/
def roundSite (n : ℕ) (t x : ℝ) : Site :=
  siteOf (rk n t) (ri (boundary.pcScales pc) n t x)

/-- Interpolation vertex site: offset layer by `dk` (`0` or `1`), then offset the station
computed on that layer by `di` (`0` or `1`). -/
def interpSite (n : ℕ) (t x : ℝ) (dk di : Bool) : Site :=
  let k := rk n t + if dk then 1 else 0
  let i := ⌊station (boundary.pcScales pc) n k x⌋ + if di then 1 else 0
  siteOf k i

theorem interpSite_false_false (n : ℕ) (t x : ℝ) :
    interpSite n t x false false = roundSite n t x := by
  simp [interpSite, roundSite, ri]

theorem swap_mesh_roundSite (n : ℕ) (t x : ℝ) :
    Prod.swap (mesh n (roundSite n t x)) = loc (boundary.pcScales pc) n t x := by
  simpa [roundSite, loc] using swap_mesh_siteOf n (rk n t) (ri (boundary.pcScales pc) n t x)

theorem mesh_roundSite_tendsto (t x : ℝ) :
    Tendsto (fun n => mesh n (roundSite n t x)) atTop (𝓝 (x, t)) := by
  have h := (continuous_swap.tendsto (t, x)).comp (loc_lim (boundary.pcScales pc) t x)
  refine h.congr fun n => ?_
  simp [Function.comp_apply, ← swap_mesh_roundSite]

private lemma floor_add_bool_error (z : ℝ) (d : Bool) :
    |(((⌊z⌋ + if d then 1 else 0 : ℤ) : ℝ) - z)| ≤ 1 := by
  cases d <;> rw [abs_le] <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Int.cast_add,
    Int.cast_one] <;> constructor <;> linarith [Int.floor_le z, Int.lt_floor_add_one z]

/-- Every interpolation vertex (floor or adjacent neighbor) stays within `1` of the target
layer and within `1` of the moving station on that layer. -/
theorem interpSite_close (n : ℕ) (t x : ℝ) (dk di : Bool) :
    let k := rk n t + if dk then 1 else 0
    let i := ⌊station (boundary.pcScales pc) n k x⌋ + if di then 1 else 0
    |(k : ℝ) - N n * t| ≤ 1 ∧
      |(i : ℝ) - station (boundary.pcScales pc) n k x| ≤ 1 :=
  ⟨floor_add_bool_error (N n * t) dk, floor_add_bool_error _ di⟩

/-- Elementary uniform coordinate error bounds `1 / N^(2/3)` in space and `1 / N` in time
for any layer/station rounding within `1` of the moving targets. -/
theorem mesh_coord_error (n : ℕ) (t x : ℝ) (k i : ℤ)
    (hk : |(k : ℝ) - N n * t| ≤ 1)
    (hi : |(i : ℝ) - station (boundary.pcScales pc) n k x| ≤ 1) :
    |(mesh n (siteOf k i)).1 - x| ≤ 1 / (N n) ^ (2 / 3 : ℝ) ∧
      |(mesh n (siteOf k i)).2 - t| ≤ 1 / N n := by
  have hN : 0 < N n := npos n
  have hpow : 0 < (N n) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hN _
  have hswap := swap_mesh_siteOf n k i
  have h1 : (mesh n (siteOf k i)).1 =
      ((i : ℝ) - (boundary.pcScales pc).v * (k : ℝ)) / (N n) ^ (2 / 3 : ℝ) := by
    have := congrArg Prod.snd hswap
    simpa [Prod.swap, expScales_space] using this
  have h2 : (mesh n (siteOf k i)).2 = (k : ℝ) / N n := by
    have := congrArg Prod.fst hswap
    simpa [Prod.swap] using this
  constructor
  · have hdiff : (mesh n (siteOf k i)).1 - x =
        ((i : ℝ) - station (boundary.pcScales pc) n k x) / (N n) ^ (2 / 3 : ℝ) := by
      rw [h1, station, expScales_space]
      field_simp [hpow.ne']
      ring
    rw [hdiff, abs_div, abs_of_pos hpow]
    exact div_le_div_of_nonneg_right hi hpow.le
  · have hdiff : (mesh n (siteOf k i)).2 - t = ((k : ℝ) - N n * t) / N n := by
      rw [h2]
      field_simp [hN.ne']
    rw [hdiff, abs_div, abs_of_pos hN]
    exact div_le_div_of_nonneg_right hk hN.le

private lemma dist_mesh_le (n : ℕ) (t x : ℝ) (k i : ℤ)
    (hk : |(k : ℝ) - N n * t| ≤ 1)
    (hi : |(i : ℝ) - station (boundary.pcScales pc) n k x| ≤ 1) :
    dist (mesh n (siteOf k i)) (x, t) ≤ 1 / (N n) ^ (2 / 3 : ℝ) := by
  have ⟨hx, ht⟩ := mesh_coord_error n t x k i hk hi
  have hN : 0 < N n := npos n
  have hpow : 0 < (N n) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hN _
  have hpow_le : (N n) ^ (2 / 3 : ℝ) ≤ N n := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (one_le_N n) (show (2 / 3 : ℝ) ≤ 1 by norm_num)
  have hinv : 1 / N n ≤ 1 / (N n) ^ (2 / 3 : ℝ) :=
    one_div_le_one_div_of_le hpow hpow_le
  have hdx : dist (mesh n (siteOf k i)).1 x ≤ 1 / (N n) ^ (2 / 3 : ℝ) := by
    simpa [Real.dist_eq] using hx
  have hdt : dist (mesh n (siteOf k i)).2 t ≤ 1 / N n := by
    simpa [Real.dist_eq] using ht
  rw [Prod.dist_eq]
  exact max_le hdx (hdt.trans hinv)

private lemma inv_N_rpow_two_thirds_tendsto :
    Tendsto (fun n => 1 / (N n) ^ (2 / 3 : ℝ)) atTop (𝓝 0) := by
  have h : Tendsto (fun n => (N n) ^ (2 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (show (0 : ℝ) < 2 / 3 by norm_num)).comp N_tendsto_atTop
  exact (tendsto_inv_atTop_zero.comp h).congr fun n => by simp [one_div]

/-- Every compact subset of `Domain` (`s < t`) has a uniform positive time gap and
uniform coordinate bound. -/
theorem compact_domain_bounds {K : Set Domain} (hK : IsCompact K) :
    ∃ b R : ℝ, 0 < b ∧ 0 ≤ R ∧ ∀ d ∈ K,
      b ≤ d.val.2.1 - d.val.1.1 ∧
      |d.val.1.1| ≤ R ∧ |d.val.1.2| ≤ R ∧ |d.val.2.1| ≤ R ∧ |d.val.2.2| ≤ R := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, 0, zero_lt_one, le_rfl, by simp⟩
  have hgap_cont : Continuous (fun d : Domain => d.val.2.1 - d.val.1.1) := by fun_prop
  obtain ⟨d₀, hd₀, hmin⟩ := hK.exists_isMinOn hne hgap_cont.continuousOn
  have hrad_cont : Continuous (fun d : Domain =>
      max (max |d.val.1.1| |d.val.1.2|) (max |d.val.2.1| |d.val.2.2|)) := by fun_prop
  obtain ⟨d₁, _, hmax⟩ := hK.exists_isMaxOn hne hrad_cont.continuousOn
  refine ⟨d₀.val.2.1 - d₀.val.1.1,
    max (max |d₁.val.1.1| |d₁.val.1.2|) (max |d₁.val.2.1| |d₁.val.2.2|),
    sub_pos.mpr d₀.property,
    le_trans (abs_nonneg _) (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro d hd
  have hbd := hmax hd
  refine ⟨hmin hd,
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hbd,
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hbd,
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hbd,
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hbd⟩

/-- Uniformly on any compact subset of `Domain`, all floor and adjacent interpolation
endpoint pairs are eventually feasible, strictly ordered in layer and scaled time, causally
ordered in DV coordinates, and have distinct mesh points. -/
theorem feasible_on_compact {K : Set Domain} (hK : IsCompact K) :
    ∀ᶠ n in atTop, ∀ d ∈ K, ∀ k l i j : ℤ,
      |(k : ℝ) - N n * d.val.1.1| ≤ 1 →
      |(l : ℝ) - N n * d.val.2.1| ≤ 1 →
      |(i : ℝ) - station (boundary.pcScales pc) n k d.val.1.2| ≤ 1 →
      |(j : ℝ) - station (boundary.pcScales pc) n l d.val.2.2| ≤ 1 →
      k < l ∧ siteOf k i ≤ siteOf l j ∧
        Causal (site (rot (siteOf k i))) (site (rot (siteOf l j))) ∧
        (mesh n (siteOf k i)).2 < (mesh n (siteOf l j)).2 ∧
        mesh n (siteOf k i) ≠ mesh n (siteOf l j) := by
  obtain ⟨b, R, hb, _, hbound⟩ := compact_domain_bounds hK
  filter_upwards [feasible_window (boundary.pcScales pc) hb R] with n hn d hd k l i j hk hl hi hj
  obtain ⟨hgap, _, hx, _, hy⟩ := hbound d hd
  obtain ⟨hkl, hij, hki⟩ := hn d.val.1.1 d.val.2.1 d.val.1.2 d.val.2.2 hgap hx hy k l i j hk hl hi hj
  have hle : siteOf k i ≤ siteOf l j := ⟨hij, hki⟩
  have hlt : (mesh n (siteOf k i)).2 < (mesh n (siteOf l j)).2 := by
    simp only [mesh, siteOf, add_sub_cancel]
    have hkl' : (k : ℝ) < (l : ℝ) := by exact_mod_cast hkl
    exact div_lt_div_of_pos_right hkl' (npos n)
  have hne : mesh n (siteOf k i) ≠ mesh n (siteOf l j) := fun heq => hlt.ne (congrArg Prod.snd heq)
  exact ⟨hkl, hle, (causal_rot_iff _ _).mpr hle, hlt, hne⟩

/-- Uniform convergence of both mesh endpoints on any compact subset of `Domain`,
simultaneously over all floor and adjacent interpolation vertex choices. -/
theorem mesh_uniform_on_compact {K : Set Domain} (_hK : IsCompact K) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ d ∈ K, ∀ k l i j : ℤ,
      |(k : ℝ) - N n * d.val.1.1| ≤ 1 →
      |(l : ℝ) - N n * d.val.2.1| ≤ 1 →
      |(i : ℝ) - station (boundary.pcScales pc) n k d.val.1.2| ≤ 1 →
      |(j : ℝ) - station (boundary.pcScales pc) n l d.val.2.2| ≤ 1 →
      dist (mesh n (siteOf k i)) (d.val.1.2, d.val.1.1) < ε ∧
        dist (mesh n (siteOf l j)) (d.val.2.2, d.val.2.1) < ε := by
  intro ε hε
  filter_upwards [inv_N_rpow_two_thirds_tendsto.eventually (gt_mem_nhds hε)] with
    n hn d _ k l i j hk hl hi hj
  exact ⟨(dist_mesh_le n d.val.1.1 d.val.1.2 k i hk hi).trans_lt hn,
    (dist_mesh_le n d.val.2.1 d.val.2.2 l j hl hj).trans_lt hn⟩

/-- Uniform convergence of the pair of mesh approximations (including floor and all
adjacent interpolation choices) on any subset `K : Set Domain`. -/
theorem tendstoUniformlyOn_mesh_interpSite (K : Set Domain) (dk₁ di₁ dk₂ di₂ : Bool) :
    TendstoUniformlyOn
      (fun n (d : Domain) =>
        (mesh n (interpSite n d.val.1.1 d.val.1.2 dk₁ di₁),
          mesh n (interpSite n d.val.2.1 d.val.2.2 dk₂ di₂)))
      (fun d : Domain => ((d.val.1.2, d.val.1.1), (d.val.2.2, d.val.2.1)))
      atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [inv_N_rpow_two_thirds_tendsto.eventually (gt_mem_nhds hε)] with n hn d _
  have h1 := interpSite_close n d.val.1.1 d.val.1.2 dk₁ di₁
  have h2 := interpSite_close n d.val.2.1 d.val.2.2 dk₂ di₂
  rw [Prod.dist_eq, dist_comm, dist_comm (d.val.2.2, d.val.2.1)]
  exact max_lt ((dist_mesh_le n d.val.1.1 d.val.1.2 _ _ h1.1 h1.2).trans_lt hn)
    ((dist_mesh_le n d.val.2.1 d.val.2.2 _ _ h2.1 h2.2).trans_lt hn)

theorem tendstoUniformlyOn_mesh_roundSite (K : Set Domain) :
    TendstoUniformlyOn
      (fun n (d : Domain) =>
        (mesh n (roundSite n d.val.1.1 d.val.1.2),
          mesh n (roundSite n d.val.2.1 d.val.2.2)))
      (fun d : Domain => ((d.val.1.2, d.val.1.1), (d.val.2.2, d.val.2.1)))
      atTop K := by
  simpa only [interpSite_false_false] using
    tendstoUniformlyOn_mesh_interpSite K false false false false

/-! ### Part B. Coupling the weights and exact score correspondence -/

/-- Rotated rate-one exponential weights built from the same KSZ uniform noise sample `ω`. -/
def weights (ω : Noise) : Weights :=
  fun u => mark (ω (rot.symm u))

theorem weights_rot (ω : Noise) (p : Site) : weights ω (rot p) = mark (ω p) := by
  simp [weights]

theorem weights_measurable : Measurable weights :=
  measurable_pi_iff.mpr fun u => mark_meas.comp (measurable_pi_apply (rot.symm u))

/-- Pushing `Environment.iidUniform.law` through `weights` gives `IN03.law`. -/
theorem weights_measurePreserving :
    MeasurePreserving weights (Environment.iidUniform.law : Measure Noise) IN03.law := by
  refine ⟨weights_measurable, ?_⟩
  have hind : iIndepFun (fun u : EvenSite => fun ω : Noise => mark (ω (rot.symm u)))
      (Environment.iidUniform.law : Measure Noise) :=
    (bulk_independent Environment.iidUniform).precomp rot.symm.injective
  have hmeas : ∀ u : EvenSite, Measurable (fun ω : Noise => mark (ω (rot.symm u))) :=
    fun u => mark_meas.comp (measurable_pi_apply (rot.symm u))
  have hmap := (iIndepFun_iff_map_fun_eq_infinitePi_map hmeas).mp hind
  calc
    Measure.map weights (Environment.iidUniform.law : Measure Noise)
        = Measure.infinitePi (fun u : EvenSite =>
            Measure.map (fun ω : Noise => mark (ω (rot.symm u)))
              (Environment.iidUniform.law : Measure Noise)) := hmap
    _ = Measure.infinitePi (fun _ : EvenSite => expMeasure 1) := by
          congr 1
          funext u
          exact bulk_law Environment.iidUniform (rot.symm u)
    _ = IN03.law := rfl

/-- Almost surely under `Environment.iidUniform.law`, every lattice mark is nonnegative. -/
theorem ae_mark_nonneg :
    ∀ᵐ ω ∂(Environment.iidUniform.law : Measure Noise), ∀ p : Site, 0 ≤ mark (ω p) := by
  rw [ae_all_iff]
  intro p
  have hmem : ∀ᵐ ω ∂(Environment.iidUniform.law : Measure Noise), ω p ∈ Ioo (0 : ℝ) 1 := by
    rw [ae_iff]
    have hpre : {ω : Noise | ¬ ω p ∈ Ioo (0 : ℝ) 1} = (fun ω : Noise => ω p) ⁻¹' (Ioo (0 : ℝ) 1)ᶜ :=
      rfl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply p) measurableSet_Ioo.compl,
      Environment.iidUniform.uniform p,
      Measure.restrict_apply measurableSet_Ioo.compl, compl_inter_self, measure_empty]
  filter_upwards [hmem] with ω hω using mark_nonneg hω

/-- Source-omitting, terminal-charging KSZ height between sites `p` and `q`. -/
def rawHeight (ω : Noise) (p q : Site) : ℝ :=
  height rule ω p ((q.1 - p.1) + (q.2 - p.2)).toNat (q.1 - p.1).toNat

theorem rawHeight_self (ω : Noise) (p : Site) : rawHeight ω p p = 0 := by
  simp [rawHeight, height]

private lemma rawHeight_step_target (ω : Noise) {p q : Site} (hpq : p ≤ q) (hne : p ≠ q) :
    rawHeight ω p q =
      (if p.1 = q.1 then rawHeight ω p (q.1, q.2 - 1)
       else if p.2 = q.2 then rawHeight ω p (q.1 - 1, q.2)
       else max (rawHeight ω p (q.1 - 1, q.2)) (rawHeight ω p (q.1, q.2 - 1))) +
      mark (ω q) := by
  have hp1 : p.1 ≤ q.1 := hpq.1
  have hp2 : p.2 ≤ q.2 := hpq.2
  have hm_pos : 0 < ((q.1 - p.1) + (q.2 - p.2)).toNat := by
    have : 0 < (q.1 - p.1) + (q.2 - p.2) := by
      rcases lt_or_eq_of_le hp1 with h1 | h1
      · linarith
      · rcases lt_or_eq_of_le hp2 with h2 | h2
        · linarith
        · exact (hne (Prod.ext h1 h2)).elim
    omega
  set m := ((q.1 - p.1) + (q.2 - p.2)).toNat - 1 with hm_def
  set i := (q.1 - p.1).toNat with hi_def
  have hmsucc : ((q.1 - p.1) + (q.2 - p.2)).toNat = m + 1 := by omega
  have hsite : (p.1 + (i : ℤ), p.2 + ((m + 1 : ℕ) : ℤ) - (i : ℤ)) = q := by
    ext <;> dsimp [i] <;> omega
  have hstep : rawHeight ω p q =
      (if i = 0 then height rule ω p m 0
       else if i = m + 1 then height rule ω p m m
       else max (height rule ω p m (i - 1)) (height rule ω p m i)) + mark (ω q) := by
    unfold rawHeight
    rw [hmsucc, ← hi_def, Exponential.step, hsite]
  rw [hstep]
  congr 1
  by_cases h1 : p.1 = q.1
  · have hi0 : i = 0 := by omega
    rw [ite_eq_left h1, ite_eq_left hi0]
    unfold rawHeight
    congr 1 <;> omega
  · have hi0 : i ≠ 0 := by omega
    rw [ite_eq_right h1, ite_eq_right hi0]
    by_cases h2 : p.2 = q.2
    · have him : i = m + 1 := by omega
      rw [ite_eq_left h2, ite_eq_left him]
      unfold rawHeight
      congr 1 <;> omega
    · have him : i ≠ m + 1 := by omega
      rw [ite_eq_right h2, ite_eq_right him]
      congr 1
      · unfold rawHeight; congr 1 <;> omega
      · unfold rawHeight; congr 1; omega

private lemma rawHeight_le_distance (ω : Noise) (p : Site) :
    ∀ (m : ℕ) (q : Site), p ≤ q → ((q.1 - p.1) + (q.2 - p.2)).toNat = m →
      (rawHeight ω p q : EReal) ≤ distance (weights ω) (site (rot p)) (site (rot q)) := by
  intro m
  induction m with
  | zero =>
    intro q hpq hm
    have hpeq : p = q := by
      ext <;> have := hpq.1 <;> have := hpq.2 <;> omega
    subst hpeq
    rw [rawHeight_self, distance_self, EReal.coe_zero]
  | succ m ih =>
    intro q hpq hm
    have hne : p ≠ q := by
      intro h; subst h; simp at hm
    have step_le : ∀ q' : Site, p ≤ q' → q' ≤ q → q' ≠ q →
        ((q'.1 - p.1) + (q'.2 - p.2)).toNat = m →
        ((rawHeight ω p q' + mark (ω q) : ℝ) : EReal) ≤
          distance (weights ω) (site (rot p)) (site (rot q)) := by
      intro q' hpq' hq'q hq'ne hm'
      have hc : Causal (site (rot q')) (site (rot q)) := (causal_rot_iff q' q).mpr hq'q
      have hne' : site (rot q') ≠ site (rot q) := fun h => hq'ne (rot.injective (site_injective h))
      have h1 : (mark (ω q) : EReal) ≤ distance (weights ω) (site (rot q')) (site (rot q)) := by
        have hch := Chain.snoc (Chain.nil (X := weights ω) (p := site (rot q'))) hc hne'
        rw [zero_add, arrival_site, weights_rot] at hch
        exact hch.le
      rw [EReal.coe_add]
      exact (add_le_add (ih q' hpq' hm') h1).trans (reverse_triangle _ _ _ _)
    rw [rawHeight_step_target ω hpq hne]
    have hp1 := hpq.1; have hp2 := hpq.2
    split_ifs with h1 h2
    · exact step_le (q.1, q.2 - 1) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        (by intro h; have := congrArg Prod.snd h; dsimp at this; omega) (by omega)
    · exact step_le (q.1 - 1, q.2) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        (by intro h; have := congrArg Prod.fst h; dsimp at this; omega) (by omega)
    · rcases le_total (rawHeight ω p (q.1 - 1, q.2)) (rawHeight ω p (q.1, q.2 - 1)) with hle | hle
      · rw [max_eq_right hle]
        exact step_le (q.1, q.2 - 1) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
          (by intro h; have := congrArg Prod.snd h; dsimp at this; omega) (by omega)
      · rw [max_eq_left hle]
        exact step_le (q.1 - 1, q.2) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
          (by intro h; have := congrArg Prod.fst h; dsimp at this; omega) (by omega)

private lemma rawHeight_exists_pred (ω : Noise) {p s q : Site} (hps : p ≤ s) (hsq : s ≤ q)
    (hne : s ≠ q) :
    ∃ q' : Site, s ≤ q' ∧ q' ≤ q ∧
      ((q'.1 - s.1) + (q'.2 - s.2)).toNat < ((q.1 - s.1) + (q.2 - s.2)).toNat ∧
      rawHeight ω p q' + mark (ω q) ≤ rawHeight ω p q := by
  have hpq : p ≤ q := hps.trans hsq
  have hpne : p ≠ q := by
    intro h; subst h; exact hne (le_antisymm hsq hps)
  have hstep := rawHeight_step_target ω hpq hpne
  have hs1 := hsq.1; have hs2 := hsq.2; have hp1 := hps.1; have hp2 := hps.2
  by_cases h1 : p.1 = q.1
  · have hs1' : s.1 = q.1 := by omega
    have hs2' : s.2 < q.2 := by
      rcases lt_or_eq_of_le hs2 with h | h
      · exact h
      · exact (hne (Prod.ext hs1' h)).elim
    refine ⟨(q.1, q.2 - 1), ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega, ?_⟩
    rw [hstep, ite_eq_left h1]
  · by_cases h2 : p.2 = q.2
    · have hs2' : s.2 = q.2 := by omega
      have hs1' : s.1 < q.1 := by
        rcases lt_or_eq_of_le hs1 with h | h
        · exact h
        · exact (hne (Prod.ext h hs2')).elim
      refine ⟨(q.1 - 1, q.2), ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega, ?_⟩
      rw [hstep, ite_eq_right h1, ite_eq_left h2]
    · by_cases hlt1 : s.1 < q.1
      · refine ⟨(q.1 - 1, q.2), ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega, ?_⟩
        rw [hstep, ite_eq_right h1, ite_eq_right h2]
        exact add_le_add (le_max_left _ _) le_rfl
      · have hs1' : s.1 = q.1 := by omega
        have hlt2 : s.2 < q.2 := by
          rcases lt_or_eq_of_le hs2 with h | h
          · exact h
          · exact (hne (Prod.ext hs1' h)).elim
        refine ⟨(q.1, q.2 - 1), ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega, ?_⟩
        rw [hstep, ite_eq_right h1, ite_eq_right h2]
        exact add_le_add (le_max_right _ _) le_rfl

private lemma rawHeight_mono (ω : Noise) (hnn : ∀ r : Site, 0 ≤ mark (ω r)) {p : Site} :
    ∀ (d : ℕ) (s q : Site), p ≤ s → s ≤ q → ((q.1 - s.1) + (q.2 - s.2)).toNat ≤ d →
      rawHeight ω p s ≤ rawHeight ω p q := by
  intro d
  induction d with
  | zero =>
    intro s q _ hsq hd
    have hseq : s = q := by
      ext <;> have := hsq.1 <;> have := hsq.2 <;> omega
    subst hseq
    exact le_rfl
  | succ d ih =>
    intro s q hps hsq hd
    by_cases hne : s = q
    · subst hne; exact le_rfl
    · obtain ⟨q', hsq', _, hlt, hstep⟩ := rawHeight_exists_pred ω hps hsq hne
      have hih := ih s q' hps hsq' (by omega)
      linarith [hnn q]

private lemma rawHeight_mono_step (ω : Noise) (hnn : ∀ r : Site, 0 ≤ mark (ω r))
    {p s q : Site} (hps : p ≤ s) (hsq : s ≤ q) (hne : s ≠ q) :
    rawHeight ω p s + mark (ω q) ≤ rawHeight ω p q := by
  obtain ⟨q', hsq', _, _, hstep⟩ := rawHeight_exists_pred ω hps hsq hne
  have hmono := rawHeight_mono ω hnn ((q'.1 - s.1) + (q'.2 - s.2)).toNat s q' hps hsq' le_rfl
  linarith

private lemma chain_le_rawHeight (ω : Noise) (hnn : ∀ r : Site, 0 ≤ mark (ω r))
    {p : Site} {r : Point} {a : ℝ} (hc : Chain (weights ω) (site (rot p)) r a) :
    ∃ s : Site, p ≤ s ∧ Causal (site (rot s)) r ∧ a ≤ rawHeight ω p s := by
  induction hc with
  | nil =>
    exact ⟨p, le_rfl, Causal.refl _, by rw [rawHeight_self]⟩
  | @snoc u r a c hur hne ih =>
    obtain ⟨s, hps, hsu, ha⟩ := ih
    by_cases hr : ∃ w : EvenSite, site w = r
    · obtain ⟨w, rfl⟩ := hr
      set q : Site := rot.symm w
      have hq : rot q = w := rot.apply_symm_apply w
      rw [← hq] at hur hne ⊢
      have hsq_causal : Causal (site (rot s)) (site (rot q)) := hsu.trans hur
      have hsq : s ≤ q := (causal_rot_iff s q).mp hsq_causal
      have hsne : s ≠ q := by
        intro heq
        rw [heq] at hsu
        have ht1 : (site (rot q)).2 ≤ u.2 := hsu.time
        have ht2 : u.2 < (site (rot q)).2 := hur.lt hne
        linarith
      refine ⟨q, hps.trans hsq, Causal.refl _, ?_⟩
      rw [arrival_site, weights_rot]
      exact (add_le_add ha le_rfl).trans (rawHeight_mono_step ω hnn hps hsq hsne)
    · refine ⟨s, hps, hsu.trans hur, ?_⟩
      rw [arrival, dite_eq_right hr, add_zero]
      exact ha

/-- Exact deterministic equality between DV `distance` and source-omitting KSZ `height`
on every feasible lattice pair under nonnegative marks. -/
theorem distance_eq_height (ω : Noise) (hnn : ∀ p : Site, 0 ≤ mark (ω p))
    (p q : Site) (hpq : p ≤ q) :
    distance (weights ω) (site (rot p)) (site (rot q)) =
      (height rule ω p ((q.1 - p.1) + (q.2 - p.2)).toNat (q.1 - p.1).toNat : EReal) := by
  change distance (weights ω) (site (rot p)) (site (rot q)) = (rawHeight ω p q : EReal)
  refine le_antisymm ?_ (rawHeight_le_distance ω p _ q hpq rfl)
  obtain ⟨a, hc, hdist⟩ := attained (weights ω) ((causal_rot_iff p q).mpr hpq)
  rw [hdist]
  obtain ⟨s, hps, hsq_c, ha⟩ := chain_le_rawHeight ω hnn hc
  have hsq : s ≤ q := (causal_rot_iff s q).mp hsq_c
  have hmono := rawHeight_mono ω hnn ((q.1 - s.1) + (q.2 - s.2)).toNat s q hps hsq le_rfl
  exact EReal.coe_le_coe (ha.trans hmono)

/-- Deterministic equality between `IN03.rescaled (n + 1)` at matched mesh points and
`Model.grid` under nonnegative marks, matching centering `2(l - k)` and divisor `2 N^(1/3)`. -/
theorem rescaled_eq_grid_of_nonneg (ω : Noise) (hnn : ∀ r : Site, 0 ≤ mark (ω r))
    (n : ℕ) (p q : Site) (hpq : p ≤ q) :
    rescaled (n + 1) (weights ω) (mesh n p) (mesh n q) =
      (grid rule (boundary.pcScales pc) n ω (p.1 + p.2) p.1 (q.1 + q.2) q.1 : EReal) := by
  have hfeas : p.1 ≤ q.1 ∧ (p.1 + p.2) - p.1 ≤ (q.1 + q.2) - q.1 :=
    ⟨hpq.1, by simp [hpq.2]⟩
  have hdist : distance (weights ω) (scale (n + 1) (mesh n p)) (scale (n + 1) (mesh n q)) =
      (rawHeight ω p q : EReal) := by
    rw [scale_mesh, scale_mesh]
    exact distance_eq_height ω hnn p q hpq
  rw [rescaled_eq hdist, grid_of_feasible n ω (p.1 + p.2) p.1 (q.1 + q.2) q.1 hfeas]
  congr 1
  have hN : 0 < N n := npos n
  have hN13 : 0 < (N n) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hN _
  have hNprod : (N n) ^ (2 / 3 : ℝ) * (N n) ^ (1 / 3 : ℝ) = N n := by
    rw [← Real.rpow_add hN]
    norm_num
  have hsite : (p.1, (p.1 + p.2) - p.1) = p := by ext <;> simp
  have hl : (q.1 + q.2) - (p.1 + p.2) = (q.1 - p.1) + (q.2 - p.2) := by ring
  have hheight : height rule ω (p.1, (p.1 + p.2) - p.1) ((q.1 + q.2) - (p.1 + p.2)).toNat
      (q.1 - p.1).toNat = rawHeight ω p q := by
    rw [hsite, hl]; rfl
  rw [hheight, N_eq_succ]
  simp only [mesh]
  have hsub : ((q.1 + q.2 : ℤ) : ℝ) / N n - ((p.1 + p.2 : ℤ) : ℝ) / N n =
      (((q.1 + q.2) - (p.1 + p.2) : ℤ) : ℝ) / N n := by
    push_cast; ring
  rw [hsub]
  have hcenter : (N n) ^ (2 / 3 : ℝ) * ((((q.1 + q.2) - (p.1 + p.2) : ℤ) : ℝ) / N n) =
      (2 * (((q.1 + q.2) - (p.1 + p.2) : ℤ) : ℝ)) / (2 * (N n) ^ (1 / 3 : ℝ)) := by
    field_simp [hN.ne', hN13.ne']
    calc
      (N n) ^ (2 / 3 : ℝ) * (((q.1 + q.2) - (p.1 + p.2) : ℤ) : ℝ) * (N n) ^ (1 / 3 : ℝ)
          = (((q.1 + q.2) - (p.1 + p.2) : ℤ) : ℝ) * ((N n) ^ (2 / 3 : ℝ) * (N n) ^ (1 / 3 : ℝ)) := by
            ring
      _ = (((q.1 + q.2) - (p.1 + p.2) : ℤ) : ℝ) * N n := by rw [hNprod]
  rw [hcenter, sub_div]

/-- Simultaneous almost-sure equality of `IN03.rescaled (n + 1)` and `Model.grid` across
all scales and feasible lattice pairs on `Environment.iidUniform.law`. -/
theorem ae_rescaled_eq_grid :
    ∀ᵐ ω ∂(Environment.iidUniform.law : Measure Noise), ∀ (n : ℕ) (p q : Site), p ≤ q →
      rescaled (n + 1) (weights ω) (mesh n p) (mesh n q) =
        (grid rule (boundary.pcScales pc) n ω (p.1 + p.2) p.1 (q.1 + q.2) q.1 : EReal) := by
  filter_upwards [ae_mark_nonneg] with ω hnn n p q hpq
  exact rescaled_eq_grid_of_nonneg ω hnn n p q hpq

/-- Simultaneous almost-sure identification of `IN03.rescaled (n + 1)` with `Model.interp`
evaluated at the swapped `(time, space)` mesh points. -/
theorem ae_rescaled_eq_interp :
    ∀ᵐ ω ∂(Environment.iidUniform.law : Measure Noise), ∀ (n : ℕ) (p q : Site), p ≤ q →
      rescaled (n + 1) (weights ω) (mesh n p) (mesh n q) =
        (interp rule (boundary.pcScales pc) n ω
          (mesh n p).2 (mesh n p).1 (mesh n q).2 (mesh n q).1 : EReal) := by
  filter_upwards [ae_rescaled_eq_grid] with ω hω n p q hpq
  rw [hω n p q hpq]
  have hp := swap_mesh_eq n p
  have hq := swap_mesh_eq n q
  have hp1 : (mesh n p).1 =
      ((p.1 : ℝ) - (boundary.pcScales pc).v * ((p.1 + p.2 : ℤ) : ℝ)) /
        space (boundary.pcScales pc) n := by
    simpa [Prod.swap] using congrArg Prod.snd hp
  have hp2 : (mesh n p).2 = ((p.1 + p.2 : ℤ) : ℝ) / N n := by
    simpa [Prod.swap] using congrArg Prod.fst hp
  have hq1 : (mesh n q).1 =
      ((q.1 : ℝ) - (boundary.pcScales pc).v * ((q.1 + q.2 : ℤ) : ℝ)) /
        space (boundary.pcScales pc) n := by
    simpa [Prod.swap] using congrArg Prod.snd hq
  have hq2 : (mesh n q).2 = ((q.1 + q.2 : ℤ) : ℝ) / N n := by
    simpa [Prod.swap] using congrArg Prod.fst hq
  rw [hp1, hp2, hq1, hq2, at_grid]

/-! ### Part C. Endpoint conventions, compact-window covering, and uniform tail control -/

/-- 180-degree rotation of a lattice site. -/
def revSite (p : Site) : Site := (-p.1, -p.2)

/-- 180-degree rotation of the lattice noise field. -/
def revNoise (ω : Noise) : Noise := fun p => ω (revSite p)

theorem revNoise_measurable : Measurable revNoise :=
  measurable_pi_iff.mpr fun p => measurable_pi_apply (revSite p)

/-- The 180-degree lattice rotation `revNoise` preserves `Environment.iidUniform.law`. -/
theorem revNoise_measurePreserving :
    MeasurePreserving revNoise (Environment.iidUniform.law : Measure Noise)
      (Environment.iidUniform.law : Measure Noise) := by
  have hinj : Function.Injective revSite := fun p q h => by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    dsimp [revSite] at h1 h2
    ext <;> omega
  refine ⟨revNoise_measurable, ?_⟩
  have hind : iIndepFun (fun p : Site => fun ω : Noise => ω (revSite p))
      (Environment.iidUniform.law : Measure Noise) :=
    Environment.iidUniform.independent.precomp hinj
  have hmeas : ∀ p : Site, Measurable (fun ω : Noise => ω (revSite p)) :=
    fun p => measurable_pi_apply (revSite p)
  have hmap := (iIndepFun_iff_map_fun_eq_infinitePi_map hmeas).mp hind
  calc
    Measure.map revNoise (Environment.iidUniform.law : Measure Noise)
        = Measure.infinitePi (fun p : Site =>
            Measure.map (fun ω : Noise => ω (revSite p))
              (Environment.iidUniform.law : Measure Noise)) := hmap
    _ = Measure.infinitePi (fun _ : Site => Boundary.uniform) := by
          congr 1
          funext p
          exact Environment.iidUniform.uniform (revSite p)
    _ = (Environment.iidUniform.law : Measure Noise) := rfl

/-- Both-endpoints-included exponential LPP recursion: starts with `mark (ω p)` at step `0`
and adds `mark (ω u)` at each positive step. -/
def heightBoth (ω : Noise) (p : Site) : ℕ → ℕ → ℝ
  | 0, _ => mark (ω p)
  | n + 1, i =>
    (if i = 0 then heightBoth ω p n 0
     else if i = n + 1 then heightBoth ω p n n
     else max (heightBoth ω p n (i - 1)) (heightBoth ω p n i)) +
    mark (ω (p.1 + i, p.2 + ((n + 1 : ℕ) : ℤ) - i))

/-- Inductively, charging the source vertex shifts the exponential LPP recursion by `mark (ω p)`. -/
theorem heightBoth_eq_height_add (ω : Noise) (p : Site) (n i : ℕ) :
    heightBoth ω p n i = height rule ω p n i + mark (ω p) := by
  induction n generalizing i with
  | zero =>
    simp [heightBoth, height]
  | succ n ih =>
    rw [heightBoth, Exponential.step]
    split_ifs
    · rw [ih 0]; ring
    · rw [ih n]; ring
    · rw [ih (i - 1), ih i, max_add_add_right]; ring

/-- Both-endpoints-included height between `p` and `q`, evaluated from the `heightBoth` recursion. -/
def bothHeight (ω : Noise) (p q : Site) : ℝ :=
  heightBoth ω p ((q.1 - p.1) + (q.2 - p.2)).toNat (q.1 - p.1).toNat

/-- Both-endpoints-omitted height: equals the predecessor maximum in `Exponential.step`
(never evaluating the terminal weight `ω q`) on nontrivial feasible pairs `p ≤ q, p ≠ q`,
and vanishes on zero-step or infeasible pairs. -/
def interiorHeight (ω : Noise) (p q : Site) : ℝ :=
  if p ≤ q ∧ p ≠ q then
    if p.1 = q.1 then rawHeight ω p (q.1, q.2 - 1)
    else if p.2 = q.2 then rawHeight ω p (q.1 - 1, q.2)
    else max (rawHeight ω p (q.1 - 1, q.2)) (rawHeight ω p (q.1, q.2 - 1))
  else 0

/-- Source-charging, terminal-omitting height obtained by 180-degree rotation with exchanged
endpoints. -/
def revHeight (ω : Noise) (p q : Site) : ℝ :=
  rawHeight (revNoise ω) (revSite q) (revSite p)

theorem bothHeight_self (ω : Noise) (p : Site) : bothHeight ω p p = mark (ω p) := by
  simp [bothHeight, heightBoth]

theorem interiorHeight_self (ω : Noise) (p : Site) : interiorHeight ω p p = 0 := by
  simp [interiorHeight]

theorem interiorHeight_of_not_le (ω : Noise) {p q : Site} (h : ¬ p ≤ q) :
    interiorHeight ω p q = 0 := by
  simp [interiorHeight, h]

theorem revHeight_self (ω : Noise) (p : Site) : revHeight ω p p = 0 := by
  simp [revHeight, rawHeight_self]

/-- Adding the omitted source weight shifts the height by exactly `mark (ω p)` (for all pairs,
including `p = q`). -/
theorem bothHeight_sub_rawHeight (ω : Noise) (p q : Site) :
    bothHeight ω p q - rawHeight ω p q = mark (ω p) := by
  unfold bothHeight rawHeight
  rw [heightBoth_eq_height_add]
  ring

/-- On every nontrivial feasible pair, `interiorHeight` equals the predecessor maximum in
`Exponential.step`, confirming independence of the terminal weight `ω q`. -/
theorem interiorHeight_eq_prevMax (ω : Noise) {p q : Site} (hpq : p ≤ q) (hne : p ≠ q) :
    interiorHeight ω p q =
      if p.1 = q.1 then rawHeight ω p (q.1, q.2 - 1)
      else if p.2 = q.2 then rawHeight ω p (q.1 - 1, q.2)
      else max (rawHeight ω p (q.1 - 1, q.2)) (rawHeight ω p (q.1, q.2 - 1)) := by
  simp [interiorHeight, hpq, hne]

/-- Omitting the terminal weight on a nontrivial feasible path shifts the height by exactly
`mark (ω q)`. -/
theorem rawHeight_sub_interiorHeight (ω : Noise) {p q : Site} (hpq : p ≤ q) (hne : p ≠ q) :
    rawHeight ω p q - interiorHeight ω p q = mark (ω q) := by
  rw [rawHeight_step_target ω hpq hne, interiorHeight_eq_prevMax ω hpq hne]
  ring

/-- Target-side recursion for the both-endpoints-included height `bothHeight`. -/
theorem bothHeight_step_target (ω : Noise) {p q : Site} (hpq : p ≤ q) (hne : p ≠ q) :
    bothHeight ω p q =
      (if p.1 = q.1 then bothHeight ω p (q.1, q.2 - 1)
       else if p.2 = q.2 then bothHeight ω p (q.1 - 1, q.2)
       else max (bothHeight ω p (q.1 - 1, q.2)) (bothHeight ω p (q.1, q.2 - 1))) +
      mark (ω q) := by
  have hadd (r : Site) : bothHeight ω p r = rawHeight ω p r + mark (ω p) := by
    unfold bothHeight rawHeight
    exact heightBoth_eq_height_add ω p _ _
  rw [hadd, rawHeight_step_target ω hpq hne]
  split_ifs
  · rw [hadd]; ring
  · rw [hadd]; ring
  · rw [hadd, hadd, max_add_add_right]
    ring

private lemma bothHeight_step_source (ω : Noise) :
    ∀ (m : ℕ) (p q : Site), p ≤ q → p ≠ q → ((q.1 - p.1) + (q.2 - p.2)).toNat = m →
      bothHeight ω p q =
        mark (ω p) +
        (if p.1 = q.1 then bothHeight ω (p.1, p.2 + 1) q
         else if p.2 = q.2 then bothHeight ω (p.1 + 1, p.2) q
         else max (bothHeight ω (p.1 + 1, p.2) q) (bothHeight ω (p.1, p.2 + 1) q)) := by
  intro m
  induction m with
  | zero =>
    intro p q hpq hne hm
    exfalso
    exact hne (by ext <;> have := hpq.1 <;> have := hpq.2 <;> omega)
  | succ m ih =>
    intro p q hpq hne hm
    have hp1 := hpq.1; have hp2 := hpq.2
    rw [bothHeight_step_target ω hpq hne]
    by_cases h1 : p.1 = q.1
    · rw [ite_eq_left h1, ite_eq_left h1]
      by_cases hstep : p.2 + 1 = q.2
      · have hq' : (q.1, q.2 - 1) = p := by ext <;> dsimp <;> omega
        have hp' : (p.1, p.2 + 1) = q := by ext <;> dsimp <;> omega
        rw [hq', hp', bothHeight_self, bothHeight_self]
      · have hne' : p ≠ (q.1, q.2 - 1) := by
          intro h; have := congrArg Prod.snd h; dsimp at this; omega
        have hih := ih p (q.1, q.2 - 1) ⟨by omega, by omega⟩ hne' (by omega)
        rw [ite_eq_left h1] at hih
        have hne'' : (p.1, p.2 + 1) ≠ q := by
          intro h; have := congrArg Prod.snd h; dsimp at this; omega
        have htg := bothHeight_step_target ω (p := (p.1, p.2 + 1)) (q := q)
          ⟨by omega, by omega⟩ hne''
        rw [ite_eq_left h1] at htg
        linarith
    · rw [ite_eq_right h1, ite_eq_right h1]
      by_cases h2 : p.2 = q.2
      · rw [ite_eq_left h2, ite_eq_left h2]
        by_cases hstep : p.1 + 1 = q.1
        · have hq' : (q.1 - 1, q.2) = p := by ext <;> dsimp <;> omega
          have hp' : (p.1 + 1, p.2) = q := by ext <;> dsimp <;> omega
          rw [hq', hp', bothHeight_self, bothHeight_self]
        · have hne' : p ≠ (q.1 - 1, q.2) := by
            intro h; have := congrArg Prod.fst h; dsimp at this; omega
          have hih := ih p (q.1 - 1, q.2) ⟨by omega, by omega⟩ hne' (by omega)
          rw [ite_eq_right (by dsimp; omega), ite_eq_left h2] at hih
          have hne'' : (p.1 + 1, p.2) ≠ q := by
            intro h; have := congrArg Prod.fst h; dsimp at this; omega
          have htg := bothHeight_step_target ω (p := (p.1 + 1, p.2)) (q := q)
            ⟨by omega, by omega⟩ hne''
          rw [ite_eq_right (by dsimp; omega), ite_eq_left h2] at htg
          linarith
      · rw [ite_eq_right h2, ite_eq_right h2]
        have hlt1 : p.1 < q.1 := by omega
        have hlt2 : p.2 < q.2 := by omega
        have hneL : p ≠ (q.1 - 1, q.2) := by
          intro h; have := congrArg Prod.snd h; dsimp at this; omega
        have hneD : p ≠ (q.1, q.2 - 1) := by
          intro h; have := congrArg Prod.fst h; dsimp at this; omega
        have hihL := ih p (q.1 - 1, q.2) ⟨by omega, by omega⟩ hneL (by omega)
        have hihD := ih p (q.1, q.2 - 1) ⟨by omega, by omega⟩ hneD (by omega)
        have hneR : (p.1 + 1, p.2) ≠ q := by
          intro h; have := congrArg Prod.snd h; dsimp at this; omega
        have hneU : (p.1, p.2 + 1) ≠ q := by
          intro h; have := congrArg Prod.fst h; dsimp at this; omega
        have htgR := bothHeight_step_target ω (p := (p.1 + 1, p.2)) (q := q)
          ⟨by omega, by omega⟩ hneR
        have htgU := bothHeight_step_target ω (p := (p.1, p.2 + 1)) (q := q)
          ⟨by omega, by omega⟩ hneU
        by_cases hw : p.1 + 1 = q.1
        · by_cases hh : p.2 + 1 = q.2
          · have h1L : (q.1 - 1, q.2) = (p.1, p.2 + 1) := by ext <;> dsimp <;> omega
            have h1D : (q.1, q.2 - 1) = (p.1 + 1, p.2) := by ext <;> dsimp <;> omega
            rw [ite_eq_left (by dsimp; omega)] at hihL
            rw [ite_eq_right (by dsimp; omega), ite_eq_left (by dsimp; omega)] at hihD
            rw [ite_eq_left (by dsimp; omega)] at htgR
            rw [ite_eq_right (by dsimp; omega), ite_eq_left (by dsimp; omega)] at htgU
            rw [h1L] at hihL htgU ⊢
            rw [h1D] at hihD htgR ⊢
            rw [hihL, hihD, htgR, htgU, bothHeight_self, bothHeight_self]
            simp only [← max_add_add_left, ← max_add_add_right, add_assoc]
            ac_rfl
          · rw [ite_eq_left (by dsimp; omega)] at hihL
            rw [ite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; omega)] at hihD
            rw [ite_eq_left (by dsimp; omega)] at htgR
            rw [ite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; omega)] at htgU
            rw [hihL, hihD, htgR, htgU]
            simp only [← max_add_add_left, ← max_add_add_right, add_assoc]
            ac_rfl
        · by_cases hh : p.2 + 1 = q.2
          · rw [ite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; omega)] at hihL
            rw [ite_eq_right (by dsimp; omega), ite_eq_left (by dsimp; omega)] at hihD
            rw [ite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; omega)] at htgR
            rw [ite_eq_right (by dsimp; omega), ite_eq_left (by dsimp; omega)] at htgU
            rw [hihL, hihD, htgR, htgU]
            simp only [← max_add_add_left, ← max_add_add_right, add_assoc]
            ac_rfl
          · rw [ite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; omega)] at hihL
            rw [ite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; omega)] at hihD
            rw [ite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; omega)] at htgR
            rw [ite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; omega)] at htgU
            rw [hihL, hihD, htgR, htgU]
            simp only [← max_add_add_left, ← max_add_add_right, add_assoc]
            ac_rfl

private lemma bothHeight_rev_aux (ω : Noise) :
    ∀ (m : ℕ) (p q : Site), p ≤ q → ((q.1 - p.1) + (q.2 - p.2)).toNat = m →
      bothHeight (revNoise ω) (revSite q) (revSite p) = bothHeight ω p q := by
  intro m
  induction m with
  | zero =>
    intro p q hpq hm
    have hpeq : p = q := by
      ext <;> have := hpq.1 <;> have := hpq.2 <;> omega
    subst hpeq
    simp [bothHeight_self, revNoise, revSite]
  | succ m ih =>
    intro p q hpq hm
    have hp1 := hpq.1; have hp2 := hpq.2
    have hne : p ≠ q := by intro h; subst h; simp at hm
    have hrle : revSite q ≤ revSite p := ⟨by dsimp [revSite]; omega, by dsimp [revSite]; omega⟩
    have hrne : revSite q ≠ revSite p := by
      intro h
      apply hne
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      dsimp [revSite] at h1 h2
      ext <;> omega
    rw [bothHeight_step_target (revNoise ω) hrle hrne, bothHeight_step_source ω (m + 1) p q hpq hne hm]
    have hmark : mark (revNoise ω (revSite p)) = mark (ω p) := by simp [revNoise, revSite]
    rw [hmark, add_comm (mark (ω p))]
    congr 1
    by_cases h1 : p.1 = q.1
    · have hr1 : (revSite q).1 = (revSite p).1 := by dsimp [revSite]; omega
      rw [ite_eq_left hr1, ite_eq_left h1]
      have hsite : ((revSite p).1, (revSite p).2 - 1) = revSite (p.1, p.2 + 1) :=
        Prod.ext rfl (by dsimp [revSite]; omega)
      rw [hsite]
      exact ih (p.1, p.2 + 1) q ⟨by omega, by omega⟩ (by omega)
    · have hr1 : (revSite q).1 ≠ (revSite p).1 := by dsimp [revSite]; omega
      rw [ite_eq_right hr1, ite_eq_right h1]
      by_cases h2 : p.2 = q.2
      · have hr2 : (revSite q).2 = (revSite p).2 := by dsimp [revSite]; omega
        rw [ite_eq_left hr2, ite_eq_left h2]
        have hsite : ((revSite p).1 - 1, (revSite p).2) = revSite (p.1 + 1, p.2) :=
          Prod.ext (by dsimp [revSite]; omega) rfl
        rw [hsite]
        exact ih (p.1 + 1, p.2) q ⟨by omega, by omega⟩ (by omega)
      · have hr2 : (revSite q).2 ≠ (revSite p).2 := by dsimp [revSite]; omega
        rw [ite_eq_right hr2, ite_eq_right h2]
        have hsiteR : ((revSite p).1 - 1, (revSite p).2) = revSite (p.1 + 1, p.2) :=
          Prod.ext (by dsimp [revSite]; omega) rfl
        have hsiteU : ((revSite p).1, (revSite p).2 - 1) = revSite (p.1, p.2 + 1) :=
          Prod.ext rfl (by dsimp [revSite]; omega)
        rw [hsiteR, hsiteU,
          ih (p.1 + 1, p.2) q ⟨by omega, by omega⟩ (by omega),
          ih (p.1, p.2 + 1) q ⟨by omega, by omega⟩ (by omega)]

/-- The both-endpoints-included height is exact invariant under 180-degree rotation. -/
theorem bothHeight_rev (ω : Noise) {p q : Site} (hpq : p ≤ q) :
    bothHeight (revNoise ω) (revSite q) (revSite p) = bothHeight ω p q :=
  bothHeight_rev_aux ω _ p q hpq rfl

/-- Exact endpoint-exchange identity for the 180-degree rotated (reversed) convention:
on every feasible pair `p ≤ q` (including `p = q`), the difference is `mark (ω p) - mark (ω q)`. -/
theorem revHeight_sub_rawHeight (ω : Noise) {p q : Site} (hpq : p ≤ q) :
    revHeight ω p q - rawHeight ω p q = mark (ω p) - mark (ω q) := by
  have h := bothHeight_rev ω hpq
  have h1 : bothHeight ω p q = rawHeight ω p q + mark (ω p) := by
    linarith [bothHeight_sub_rawHeight ω p q]
  have h2 : bothHeight (revNoise ω) (revSite q) (revSite p) =
      revHeight ω p q + mark (revNoise ω (revSite q)) := by
    unfold revHeight
    linarith [bothHeight_sub_rawHeight (revNoise ω) (revSite q) (revSite p)]
  have hq : mark (revNoise ω (revSite q)) = mark (ω q) := by simp [revNoise, revSite]
  linarith

/-- Under nonnegative endpoint marks, the reversed-convention discrepancy is bounded by the
larger of the two endpoint weights. -/
theorem abs_revHeight_sub_rawHeight_le (ω : Noise) {p q : Site} (hpq : p ≤ q)
    (hp : 0 ≤ mark (ω p)) (hq : 0 ≤ mark (ω q)) :
    |revHeight ω p q - rawHeight ω p q| ≤ max (mark (ω p)) (mark (ω q)) := by
  rw [revHeight_sub_rawHeight ω hpq, abs_le]
  constructor
  · linarith [le_max_right (mark (ω p)) (mark (ω q))]
  · linarith [le_max_left (mark (ω p)) (mark (ω q))]

/-- Exact rescaled `Model.grid` identity under 180-degree rotation with exchanged endpoints. -/
theorem grid_rev_sub_grid (n : ℕ) (ω : Noise) {p q : Site} (hpq : p ≤ q) :
    grid rule (boundary.pcScales pc) n (revNoise ω)
        (-(q.1 + q.2)) (-q.1) (-(p.1 + p.2)) (-p.1) -
      grid rule (boundary.pcScales pc) n ω (p.1 + p.2) p.1 (q.1 + q.2) q.1 =
      (mark (ω p) - mark (ω q)) / (2 * (N n) ^ (1 / 3 : ℝ)) := by
  have hfeas : p.1 ≤ q.1 ∧ (p.1 + p.2) - p.1 ≤ (q.1 + q.2) - q.1 :=
    ⟨hpq.1, by simp [hpq.2]⟩
  have hfeas_rev : -q.1 ≤ -p.1 ∧ -(q.1 + q.2) - (-q.1) ≤ -(p.1 + p.2) - (-p.1) := by
    constructor <;> have := hpq.1 <;> have := hpq.2 <;> omega
  rw [grid_of_feasible n (revNoise ω) (-(q.1 + q.2)) (-q.1) (-(p.1 + p.2)) (-p.1) hfeas_rev,
    grid_of_feasible n ω (p.1 + p.2) p.1 (q.1 + q.2) q.1 hfeas]
  have hp_site : (p.1, (p.1 + p.2) - p.1) = p := by ext <;> simp
  have hq_site : (-q.1, -(q.1 + q.2) - (-q.1)) = revSite q :=
    Prod.ext rfl (by dsimp [revSite]; omega)
  have h1 : height rule ω (p.1, (p.1 + p.2) - p.1) ((q.1 + q.2) - (p.1 + p.2)).toNat
      (q.1 - p.1).toNat = rawHeight ω p q := by
    rw [hp_site]; unfold rawHeight; congr 1; ring_nf
  have h2 : height rule (revNoise ω) (-q.1, -(q.1 + q.2) - (-q.1))
      (-(p.1 + p.2) - -(q.1 + q.2)).toNat (-p.1 - -q.1).toNat = revHeight ω p q := by
    rw [hq_site]; unfold revHeight rawHeight revSite; congr 1; ring_nf
  rw [h1, h2, ← sub_div]
  congr 1
  have hlin : (-(p.1 + p.2) - -(q.1 + q.2) : ℤ) = (q.1 + q.2) - (p.1 + p.2) := by ring
  rw [hlin]
  linarith [revHeight_sub_rawHeight ω hpq]

theorem abs_grid_rev_sub_grid_le (n : ℕ) (ω : Noise) {p q : Site} (hpq : p ≤ q)
    (hp : 0 ≤ mark (ω p)) (hq : 0 ≤ mark (ω q)) :
    |grid rule (boundary.pcScales pc) n (revNoise ω)
        (-(q.1 + q.2)) (-q.1) (-(p.1 + p.2)) (-p.1) -
      grid rule (boundary.pcScales pc) n ω (p.1 + p.2) p.1 (q.1 + q.2) q.1| ≤
      max (mark (ω p)) (mark (ω q)) / (2 * (N n) ^ (1 / 3 : ℝ)) := by
  have hden : 0 < 2 * (N n) ^ (1 / 3 : ℝ) := by
    have := npos n; positivity
  rw [grid_rev_sub_grid n ω hpq, abs_div, abs_of_pos hden]
  apply div_le_div_of_nonneg_right _ hden.le
  rw [abs_le]
  constructor
  · linarith [le_max_right (mark (ω p)) (mark (ω q))]
  · linarith [le_max_left (mark (ω p)) (mark (ω q))]

/-- Symmetric integer box `[-M, M] × [-M, M]` in `Site`. -/
def siteBox (M : ℕ) : Finset Site :=
  Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ)

/-- Deterministic finite site window covering all floor and adjacent interpolation endpoints
for macroeconomic coordinates in `[-R, R] × [-R, R]` at scale `n`. -/
def windowSites (R : ℝ) (n : ℕ) : Finset Site :=
  siteBox (Nat.ceil (2 + 2 * max R 0) * (n + 1))

theorem mem_windowSites {R : ℝ} {n : ℕ} {t x : ℝ} (ht : |t| ≤ R) (hx : |x| ≤ R)
    {k i : ℤ} (hk : |(k : ℝ) - N n * t| ≤ 1)
    (hi : |(i : ℝ) - station (boundary.pcScales pc) n k x| ≤ 1) :
    siteOf k i ∈ windowSites R n := by
  set R' : ℝ := max R 0
  have hR' : 0 ≤ R' := le_max_right R 0
  have ht' : |t| ≤ R' := ht.trans (le_max_left R 0)
  have hx' : |x| ≤ R' := hx.trans (le_max_left R 0)
  have hN : 0 < N n := npos n
  have h1N : (1 : ℝ) ≤ N n := one_le_N n
  have hpow_le : (N n) ^ (2 / 3 : ℝ) ≤ N n := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le h1N (show (2 / 3 : ℝ) ≤ 1 by norm_num)
  have hpow_pos : 0 < (N n) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hN _
  have hk_abs : |(k : ℝ)| ≤ 1 + R' * N n := by
    have htri := abs_add_le ((k : ℝ) - N n * t) (N n * t)
    rw [sub_add_cancel, abs_mul, abs_of_pos hN] at htri
    have hmul : N n * |t| ≤ N n * R' := mul_le_mul_of_nonneg_left ht' hN.le
    linarith
  have hst_bound : (1 / 2 : ℝ) * |(k : ℝ)| + (N n) ^ (2 / 3 : ℝ) * |x| ≤
      1 / 2 + (3 / 2) * R' * N n := by
    have hmul1 : (N n) ^ (2 / 3 : ℝ) * |x| ≤ N n * R' :=
      (mul_le_mul_of_nonneg_left hx' hpow_pos.le).trans (mul_le_mul_of_nonneg_right hpow_le hR')
    linarith
  set M : ℕ := Nat.ceil (2 + 2 * R') * (n + 1)
  have hM : 3 / 2 + (3 / 2) * R' * N n ≤ (M : ℝ) := by
    have hceil : 2 + 2 * R' ≤ (Nat.ceil (2 + 2 * R') : ℝ) := Nat.le_ceil _
    have hMcast : (M : ℝ) = (Nat.ceil (2 + 2 * R') : ℝ) * N n := by
      simp [M, N]
    rw [hMcast]
    have hmul : (2 + 2 * R') * N n ≤ (Nat.ceil (2 + 2 * R') : ℝ) * N n :=
      mul_le_mul_of_nonneg_right hceil hN.le
    have hRn : 0 ≤ R' * N n := mul_nonneg hR' hN.le
    linarith
  have hi_abs : |(i : ℝ)| ≤ (M : ℝ) := by
    have htri := abs_add_le ((i : ℝ) - station (boundary.pcScales pc) n k x)
      (station (boundary.pcScales pc) n k x)
    rw [sub_add_cancel] at htri
    have hst : |station (boundary.pcScales pc) n k x| ≤
        (1 / 2 : ℝ) * |(k : ℝ)| + (N n) ^ (2 / 3 : ℝ) * |x| := by
      rw [station, expScales_v, expScales_space]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 1 / 2 by norm_num), abs_of_pos hpow_pos]
    linarith
  have hki_abs : |((k - i : ℤ) : ℝ)| ≤ (M : ℝ) := by
    have heq : ((k - i : ℤ) : ℝ) =
        ((1 / 2 : ℝ) * (k : ℝ) - (N n) ^ (2 / 3 : ℝ) * x) -
          ((i : ℝ) - station (boundary.pcScales pc) n k x) := by
      rw [station, expScales_v, expScales_space]
      push_cast; ring
    rw [heq]
    have htri := abs_sub ((1 / 2 : ℝ) * (k : ℝ) - (N n) ^ (2 / 3 : ℝ) * x)
      ((i : ℝ) - station (boundary.pcScales pc) n k x)
    have hsub := abs_sub ((1 / 2 : ℝ) * (k : ℝ)) ((N n) ^ (2 / 3 : ℝ) * x)
    rw [abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 1 / 2 by norm_num), abs_of_pos hpow_pos] at hsub
    linarith
  have hi_bounds := abs_le.mp hi_abs
  have hki_bounds := abs_le.mp hki_abs
  simp only [windowSites, siteBox, siteOf, Finset.mem_product, Finset.mem_Icc]
  exact ⟨⟨by exact_mod_cast hi_bounds.1, by exact_mod_cast hi_bounds.2⟩,
    ⟨by exact_mod_cast hki_bounds.1, by exact_mod_cast hki_bounds.2⟩⟩

theorem revSite_mem_windowSites {R : ℝ} {n : ℕ} {p : Site} (hp : p ∈ windowSites R n) :
    revSite p ∈ windowSites R n := by
  simp only [windowSites, siteBox, revSite, Finset.mem_product, Finset.mem_Icc] at hp ⊢
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-- Explicit quadratic cardinality bound `|windowSites R n| ≤ C * (N n)^2`. -/
theorem card_windowSites_le (R : ℝ) (n : ℕ) :
    ((windowSites R n).card : ℝ) ≤
      ((2 * (Nat.ceil (2 + 2 * max R 0) : ℝ) + 1) ^ 2) * (N n) ^ 2 := by
  set B : ℕ := Nat.ceil (2 + 2 * max R 0)
  set M : ℕ := B * (n + 1)
  have hIcc : (Finset.Icc (-(M : ℤ)) (M : ℤ)).card = 2 * M + 1 := by
    rw [Int.card_Icc]
    omega
  have hcard : (windowSites R n).card = (2 * M + 1) ^ 2 := by
    rw [windowSites, siteBox, Finset.card_product, hIcc, sq]
  rw [hcard]
  have hlin : ((2 * M + 1 : ℕ) : ℝ) ≤ (2 * (B : ℝ) + 1) * N n := by
    have hMcast : (M : ℝ) = (B : ℝ) * N n := by simp [M, N]
    have h1N : (1 : ℝ) ≤ N n := one_le_N n
    push_cast
    rw [hMcast]
    nlinarith
  have hnonneg : 0 ≤ (2 * (B : ℝ) + 1) * N n := by
    have := npos n; positivity
  have hsq := sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) (2 * M + 1)]) hlin
  simpa [mul_pow] using hsq

/-- Deterministic polynomial-size site family covering all floor and neighboring interpolation
endpoint sites over any compact subset of `Domain`. -/
theorem compact_window_covering {K : Set Domain} (hK : IsCompact K) :
    ∃ (A : ℕ → Finset Site) (C : ℝ) (d : ℕ), 0 < C ∧
      (∀ n, ((A n).card : ℝ) ≤ C * (N n) ^ d) ∧
      (∀ n, ∀ d' ∈ K, ∀ k l i j : ℤ,
        |(k : ℝ) - N n * d'.val.1.1| ≤ 1 →
        |(l : ℝ) - N n * d'.val.2.1| ≤ 1 →
        |(i : ℝ) - station (boundary.pcScales pc) n k d'.val.1.2| ≤ 1 →
        |(j : ℝ) - station (boundary.pcScales pc) n l d'.val.2.2| ≤ 1 →
        siteOf k i ∈ A n ∧ siteOf l j ∈ A n) := by
  obtain ⟨_, R, _, _, hbound⟩ := compact_domain_bounds hK
  refine ⟨windowSites R, (2 * (Nat.ceil (2 + 2 * max R 0) : ℝ) + 1) ^ 2, 2, by positivity,
    fun n => card_windowSites_le R n, ?_⟩
  intro n d' hd' k l i j hk hl hi hj
  obtain ⟨_, hs, hx, ht, hy⟩ := hbound d' hd'
  exact ⟨mem_windowSites hs hx hk hi, mem_windowSites ht hy hl hj⟩

/-- Union bound using `Exponential.exp_Ioi` for the maximum mark over any finite set of sites. -/
theorem endpoint_tail_le (A : Finset Site) {t : ℝ} (ht : 0 ≤ t) :
    (Environment.iidUniform.law : Measure Noise) {ω | ∃ p ∈ A, t < mark (ω p)} ≤
      (A.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-t)) := by
  have hunion : {ω : Noise | ∃ p ∈ A, t < mark (ω p)} =
      ⋃ p ∈ A, {ω : Noise | t < mark (ω p)} := by
    ext ω; simp
  rw [hunion]
  refine (measure_biUnion_finset_le A _).trans ?_
  have hsingle : ∀ p : Site,
      (Environment.iidUniform.law : Measure Noise) {ω : Noise | t < mark (ω p)} =
        ENNReal.ofReal (Real.exp (-t)) := by
    intro p
    have hmeas : Measurable (fun ω : Noise => mark (ω p)) :=
      mark_meas.comp (measurable_pi_apply p)
    change (Environment.iidUniform.law : Measure Noise)
      ((fun ω : Noise => mark (ω p)) ⁻¹' Ioi t) = _
    rw [← Measure.map_apply hmeas measurableSet_Ioi,
      bulk_law Environment.iidUniform p, exp_Ioi one_pos t, max_eq_left ht, one_mul]
  simp [hsingle]

/-- For any deterministic polynomial-cardinality family `A n` and any `ε > 0`, the probability
that some site in `A n` has mark exceeding `ε * N^(1/3)` tends to `0`. -/
theorem endpoint_tail (A : ℕ → Finset Site) (C : ℝ) (d : ℕ) (hC : 0 < C)
    (hcard : ∀ᶠ n in atTop, ((A n).card : ℝ) ≤ C * (N n) ^ d)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => (Environment.iidUniform.law : Measure Noise)
      {ω | ∃ p ∈ A n, ε * (N n) ^ (1 / 3 : ℝ) < mark (ω p)}) atTop (𝓝 0) := by
  let upper : ℕ → ℝ := fun n => C * (N n) ^ d * Real.exp (-(ε * (N n) ^ (1 / 3 : ℝ)))
  have hupper_lim : Tendsto upper atTop (𝓝 0) := by
    have hx : Tendsto (fun n => ε * (N n) ^ (1 / 3 : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop hε
        ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).comp N_tendsto_atTop)
    have hcore := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (3 * d)).comp hx
    have hmul := hcore.const_mul (C / ε ^ (3 * d))
    rw [mul_zero] at hmul
    refine hmul.congr fun n => ?_
    have hN : 0 < N n := npos n
    have hpow : ((N n) ^ (1 / 3 : ℝ)) ^ (3 * d) = (N n) ^ d := by
      rw [← Real.rpow_natCast ((N n) ^ (1 / 3 : ℝ)), ← Real.rpow_mul hN.le]
      have hexp : (1 / 3 : ℝ) * ((3 * d : ℕ) : ℝ) = (d : ℝ) := by push_cast; ring
      rw [hexp, Real.rpow_natCast]
    have hεpow : ε ^ (3 * d) ≠ 0 := pow_ne_zero _ hε.ne'
    dsimp only [Function.comp_apply, upper]
    rw [mul_pow, hpow]
    field_simp [hεpow]
  have henn_lim : Tendsto (fun n => ENNReal.ofReal (upper n)) atTop (𝓝 0) := by
    change Tendsto (ENNReal.ofReal ∘ upper) atTop (𝓝 0)
    simpa only [ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp hupper_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds henn_lim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hcard] with n hn
  have ht : 0 ≤ ε * (N n) ^ (1 / 3 : ℝ) := by
    have := npos n; positivity
  refine (endpoint_tail_le (A n) ht).trans ?_
  have hcast : ((A n).card : ℝ≥0∞) = ENNReal.ofReal ((A n).card : ℝ) :=
    (ENNReal.ofReal_natCast (A n).card).symm
  rw [hcast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le)

/-- Uniform `o_P(N^(1/3))` control over any compact subset `K ⊆ Domain` and all floor and
adjacent interpolation vertex choices for all three endpoint-convention discrepancies:
adding the omitted source weight, omitting the terminal weight, and exchanging endpoints
under 180-degree rotation. -/
theorem compact_endpoint_discrepancy_tendsto_zero {K : Set Domain} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (Environment.iidUniform.law : Measure Noise)
      {ω | ∃ d ∈ K, ∃ k l i j : ℤ,
        |(k : ℝ) - N n * d.val.1.1| ≤ 1 ∧
        |(l : ℝ) - N n * d.val.2.1| ≤ 1 ∧
        |(i : ℝ) - station (boundary.pcScales pc) n k d.val.1.2| ≤ 1 ∧
        |(j : ℝ) - station (boundary.pcScales pc) n l d.val.2.2| ≤ 1 ∧
        (ε * (N n) ^ (1 / 3 : ℝ) <
            |bothHeight ω (siteOf k i) (siteOf l j) - rawHeight ω (siteOf k i) (siteOf l j)| ∨
          ε * (N n) ^ (1 / 3 : ℝ) <
            |rawHeight ω (siteOf k i) (siteOf l j) - interiorHeight ω (siteOf k i) (siteOf l j)| ∨
          ε * (N n) ^ (1 / 3 : ℝ) <
            |revHeight ω (siteOf k i) (siteOf l j) - rawHeight ω (siteOf k i) (siteOf l j)|)})
      atTop (𝓝 0) := by
  obtain ⟨A, C, d, hC, hcard, hcov⟩ := compact_window_covering hK
  have htail := endpoint_tail A C d hC (Eventually.of_forall hcard) ε hε
  have hnull : (Environment.iidUniform.law : Measure Noise)
      {ω : Noise | ¬ ∀ r : Site, 0 ≤ mark (ω r)} = 0 := ae_iff.mp ae_mark_nonneg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [feasible_on_compact hK] with n hfeas
  have hsub : {ω : Noise | ∃ d' ∈ K, ∃ k l i j : ℤ,
      |(k : ℝ) - N n * d'.val.1.1| ≤ 1 ∧
      |(l : ℝ) - N n * d'.val.2.1| ≤ 1 ∧
      |(i : ℝ) - station (boundary.pcScales pc) n k d'.val.1.2| ≤ 1 ∧
      |(j : ℝ) - station (boundary.pcScales pc) n l d'.val.2.2| ≤ 1 ∧
      (ε * (N n) ^ (1 / 3 : ℝ) <
          |bothHeight ω (siteOf k i) (siteOf l j) - rawHeight ω (siteOf k i) (siteOf l j)| ∨
        ε * (N n) ^ (1 / 3 : ℝ) <
          |rawHeight ω (siteOf k i) (siteOf l j) - interiorHeight ω (siteOf k i) (siteOf l j)| ∨
        ε * (N n) ^ (1 / 3 : ℝ) <
          |revHeight ω (siteOf k i) (siteOf l j) - rawHeight ω (siteOf k i) (siteOf l j)|)} ⊆
      {ω : Noise | ¬ ∀ r : Site, 0 ≤ mark (ω r)} ∪
      {ω : Noise | ∃ p ∈ A n, ε * (N n) ^ (1 / 3 : ℝ) < mark (ω p)} := by
    intro ω hω
    by_cases hnn : ∀ r : Site, 0 ≤ mark (ω r)
    · right
      obtain ⟨d', hd', k, l, i, j, hk, hl, hi, hj, hdisc⟩ := hω
      obtain ⟨hkl, hpq, _, _, _⟩ := hfeas d' hd' k l i j hk hl hi hj
      obtain ⟨hpA, hqA⟩ := hcov n d' hd' k l i j hk hl hi hj
      have hne : siteOf k i ≠ siteOf l j := by
        intro heq
        have h1 := congrArg Prod.fst heq
        have h2 := congrArg Prod.snd heq
        simp only [siteOf] at h1 h2
        omega
      rcases hdisc with h1 | h2 | h3
      · rw [bothHeight_sub_rawHeight, abs_of_nonneg (hnn _)] at h1
        exact ⟨siteOf k i, hpA, h1⟩
      · rw [rawHeight_sub_interiorHeight ω hpq hne, abs_of_nonneg (hnn _)] at h2
        exact ⟨siteOf l j, hqA, h2⟩
      · have hle := h3.trans_le (abs_revHeight_sub_rawHeight_le ω hpq (hnn _) (hnn _))
        rcases lt_max_iff.mp hle with hp | hq
        · exact ⟨siteOf k i, hpA, hp⟩
        · exact ⟨siteOf l j, hqA, hq⟩
    · left
      exact hnn
  calc
    (Environment.iidUniform.law : Measure Noise) _
        ≤ (Environment.iidUniform.law : Measure Noise)
            ({ω : Noise | ¬ ∀ r : Site, 0 ≤ mark (ω r)} ∪
              {ω : Noise | ∃ p ∈ A n, ε * (N n) ^ (1 / 3 : ℝ) < mark (ω p)}) :=
          measure_mono hsub
    _ ≤ (Environment.iidUniform.law : Measure Noise) {ω : Noise | ¬ ∀ r : Site, 0 ≤ mark (ω r)} +
          (Environment.iidUniform.law : Measure Noise)
            {ω : Noise | ∃ p ∈ A n, ε * (N n) ^ (1 / 3 : ℝ) < mark (ω p)} :=
          measure_union_le _ _
    _ = (Environment.iidUniform.law : Measure Noise)
          {ω : Noise | ∃ p ∈ A n, ε * (N n) ^ (1 / 3 : ℝ) < mark (ω p)} := by
          rw [hnull, zero_add]

/-- Uniform convergence in probability to `0` of the rescaled `Model.grid` discrepancy under
180-degree rotation with exchanged endpoints, over any compact subset `K ⊆ Domain` and all
floor and neighboring interpolation vertices. -/
theorem compact_grid_rev_discrepancy_tendsto_zero {K : Set Domain} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (Environment.iidUniform.law : Measure Noise)
      {ω | ∃ d ∈ K, ∃ k l i j : ℤ,
        |(k : ℝ) - N n * d.val.1.1| ≤ 1 ∧
        |(l : ℝ) - N n * d.val.2.1| ≤ 1 ∧
        |(i : ℝ) - station (boundary.pcScales pc) n k d.val.1.2| ≤ 1 ∧
        |(j : ℝ) - station (boundary.pcScales pc) n l d.val.2.2| ≤ 1 ∧
        ε < |grid rule (boundary.pcScales pc) n (revNoise ω) (-l) (-j) (-k) (-i) -
              grid rule (boundary.pcScales pc) n ω k i l j|})
      atTop (𝓝 0) := by
  obtain ⟨A, C, d, hC, hcard, hcov⟩ := compact_window_covering hK
  have htail := endpoint_tail A C d hC (Eventually.of_forall hcard) (2 * ε) (by linarith)
  have hnull : (Environment.iidUniform.law : Measure Noise)
      {ω : Noise | ¬ ∀ r : Site, 0 ≤ mark (ω r)} = 0 := ae_iff.mp ae_mark_nonneg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [feasible_on_compact hK] with n hfeas
  have hsub : {ω : Noise | ∃ d' ∈ K, ∃ k l i j : ℤ,
      |(k : ℝ) - N n * d'.val.1.1| ≤ 1 ∧
      |(l : ℝ) - N n * d'.val.2.1| ≤ 1 ∧
      |(i : ℝ) - station (boundary.pcScales pc) n k d'.val.1.2| ≤ 1 ∧
      |(j : ℝ) - station (boundary.pcScales pc) n l d'.val.2.2| ≤ 1 ∧
      ε < |grid rule (boundary.pcScales pc) n (revNoise ω) (-l) (-j) (-k) (-i) -
            grid rule (boundary.pcScales pc) n ω k i l j|} ⊆
      {ω : Noise | ¬ ∀ r : Site, 0 ≤ mark (ω r)} ∪
      {ω : Noise | ∃ p ∈ A n, 2 * ε * (N n) ^ (1 / 3 : ℝ) < mark (ω p)} := by
    intro ω hω
    by_cases hnn : ∀ r : Site, 0 ≤ mark (ω r)
    · right
      obtain ⟨d', hd', k, l, i, j, hk, hl, hi, hj, hdisc⟩ := hω
      obtain ⟨_, hpq, _, _, _⟩ := hfeas d' hd' k l i j hk hl hi hj
      obtain ⟨hpA, hqA⟩ := hcov n d' hd' k l i j hk hl hi hj
      have hden : 0 < 2 * (N n) ^ (1 / 3 : ℝ) := by
        have := npos n; positivity
      have hbd := abs_grid_rev_sub_grid_le n ω hpq (hnn _) (hnn _)
      have hsum1 : (siteOf k i).1 + (siteOf k i).2 = k := by simp [siteOf]
      have hsum2 : (siteOf l j).1 + (siteOf l j).2 = l := by simp [siteOf]
      have hf1 : (siteOf k i).1 = i := rfl
      have hf2 : (siteOf l j).1 = j := rfl
      rw [hsum1, hsum2, hf1, hf2] at hbd
      have hlt : ε * (2 * (N n) ^ (1 / 3 : ℝ)) <
          max (mark (ω (siteOf k i))) (mark (ω (siteOf l j))) :=
        (lt_div_iff₀ hden).mp (hdisc.trans_le hbd)
      have hlt' : 2 * ε * (N n) ^ (1 / 3 : ℝ) <
          max (mark (ω (siteOf k i))) (mark (ω (siteOf l j))) := by
        linarith
      rcases lt_max_iff.mp hlt' with hp | hq
      · exact ⟨siteOf k i, hpA, hp⟩
      · exact ⟨siteOf l j, hqA, hq⟩
    · left
      exact hnn
  calc
    (Environment.iidUniform.law : Measure Noise) _
        ≤ (Environment.iidUniform.law : Measure Noise)
            ({ω : Noise | ¬ ∀ r : Site, 0 ≤ mark (ω r)} ∪
              {ω : Noise | ∃ p ∈ A n, 2 * ε * (N n) ^ (1 / 3 : ℝ) < mark (ω p)}) :=
          measure_mono hsub
    _ ≤ (Environment.iidUniform.law : Measure Noise) {ω : Noise | ¬ ∀ r : Site, 0 ≤ mark (ω r)} +
          (Environment.iidUniform.law : Measure Noise)
            {ω : Noise | ∃ p ∈ A n, 2 * ε * (N n) ^ (1 / 3 : ℝ) < mark (ω p)} :=
          measure_union_le _ _
    _ = (Environment.iidUniform.law : Measure Noise)
          {ω : Noise | ∃ p ∈ A n, 2 * ε * (N n) ^ (1 / 3 : ℝ) < mark (ω p)} := by
          rw [hnull, zero_add]

private lemma rawHeight_meas (p q : Site) : Measurable (fun ω : Noise => rawHeight ω p q) :=
  height_meas rule p _ _

private lemma bothHeight_meas (p q : Site) : Measurable (fun ω : Noise => bothHeight ω p q) := by
  have heq : (fun ω : Noise => bothHeight ω p q) =
      fun ω : Noise => rawHeight ω p q + mark (ω p) := by
    funext ω
    linarith [bothHeight_sub_rawHeight ω p q]
  rw [heq]
  exact (rawHeight_meas p q).add (mark_meas.comp (measurable_pi_apply p))

private lemma interiorHeight_meas (p q : Site) :
    Measurable (fun ω : Noise => interiorHeight ω p q) := by
  unfold interiorHeight
  by_cases h : p ≤ q ∧ p ≠ q
  · simp only [ite_eq_left h]
    by_cases h1 : p.1 = q.1
    · simp only [ite_eq_left h1]
      exact rawHeight_meas p (q.1, q.2 - 1)
    · simp only [ite_eq_right h1]
      by_cases h2 : p.2 = q.2
      · simp only [ite_eq_left h2]
        exact rawHeight_meas p (q.1 - 1, q.2)
      · simp only [ite_eq_right h2]
        exact (rawHeight_meas p (q.1 - 1, q.2)).max (rawHeight_meas p (q.1, q.2 - 1))
  · simp only [ite_eq_right h]
    exact measurable_const

private lemma revHeight_meas (p q : Site) : Measurable (fun ω : Noise => revHeight ω p q) :=
  (rawHeight_meas (revSite q) (revSite p)).comp revNoise_measurable

/-- Measurability of the compact-window endpoint discrepancy event (since the continuous
parameter `d ∈ K` constrains only the countable integer indices `(k, l, i, j)`). -/
theorem compact_endpoint_discrepancy_measurable (K : Set Domain) (n : ℕ) (ε : ℝ) :
    MeasurableSet
      {ω : Noise | ∃ d ∈ K, ∃ k l i j : ℤ,
        |(k : ℝ) - N n * d.val.1.1| ≤ 1 ∧
        |(l : ℝ) - N n * d.val.2.1| ≤ 1 ∧
        |(i : ℝ) - station (boundary.pcScales pc) n k d.val.1.2| ≤ 1 ∧
        |(j : ℝ) - station (boundary.pcScales pc) n l d.val.2.2| ≤ 1 ∧
        (ε * (N n) ^ (1 / 3 : ℝ) <
            |bothHeight ω (siteOf k i) (siteOf l j) - rawHeight ω (siteOf k i) (siteOf l j)| ∨
          ε * (N n) ^ (1 / 3 : ℝ) <
            |rawHeight ω (siteOf k i) (siteOf l j) - interiorHeight ω (siteOf k i) (siteOf l j)| ∨
          ε * (N n) ^ (1 / 3 : ℝ) <
            |revHeight ω (siteOf k i) (siteOf l j) - rawHeight ω (siteOf k i) (siteOf l j)|)} := by
  have heq : {ω : Noise | ∃ d ∈ K, ∃ k l i j : ℤ,
        |(k : ℝ) - N n * d.val.1.1| ≤ 1 ∧
        |(l : ℝ) - N n * d.val.2.1| ≤ 1 ∧
        |(i : ℝ) - station (boundary.pcScales pc) n k d.val.1.2| ≤ 1 ∧
        |(j : ℝ) - station (boundary.pcScales pc) n l d.val.2.2| ≤ 1 ∧
        (ε * (N n) ^ (1 / 3 : ℝ) <
            |bothHeight ω (siteOf k i) (siteOf l j) - rawHeight ω (siteOf k i) (siteOf l j)| ∨
          ε * (N n) ^ (1 / 3 : ℝ) <
            |rawHeight ω (siteOf k i) (siteOf l j) - interiorHeight ω (siteOf k i) (siteOf l j)| ∨
          ε * (N n) ^ (1 / 3 : ℝ) <
            |revHeight ω (siteOf k i) (siteOf l j) - rawHeight ω (siteOf k i) (siteOf l j)|)} =
      ⋃ k : ℤ, ⋃ l : ℤ, ⋃ i : ℤ, ⋃ j : ℤ,
        ⋃ (_ : ∃ d ∈ K,
          |(k : ℝ) - N n * d.val.1.1| ≤ 1 ∧
          |(l : ℝ) - N n * d.val.2.1| ≤ 1 ∧
          |(i : ℝ) - station (boundary.pcScales pc) n k d.val.1.2| ≤ 1 ∧
          |(j : ℝ) - station (boundary.pcScales pc) n l d.val.2.2| ≤ 1),
          {ω : Noise |
            ε * (N n) ^ (1 / 3 : ℝ) <
              |bothHeight ω (siteOf k i) (siteOf l j) - rawHeight ω (siteOf k i) (siteOf l j)| ∨
            ε * (N n) ^ (1 / 3 : ℝ) <
              |rawHeight ω (siteOf k i) (siteOf l j) - interiorHeight ω (siteOf k i) (siteOf l j)| ∨
            ε * (N n) ^ (1 / 3 : ℝ) <
              |revHeight ω (siteOf k i) (siteOf l j) - rawHeight ω (siteOf k i) (siteOf l j)|} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨d, hd, k, l, i, j, hk, hl, hi, hj, hdisc⟩
      exact ⟨k, l, i, j, ⟨d, hd, hk, hl, hi, hj⟩, hdisc⟩
    · rintro ⟨k, l, i, j, ⟨d, hd, hk, hl, hi, hj⟩, hdisc⟩
      exact ⟨d, hd, k, l, i, j, hk, hl, hi, hj, hdisc⟩
  rw [heq]
  refine MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun l =>
    MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
      MeasurableSet.iUnion fun _ => ?_
  have hm1 : Measurable (fun ω : Noise =>
      |bothHeight ω (siteOf k i) (siteOf l j) - rawHeight ω (siteOf k i) (siteOf l j)|) :=
    continuous_abs.measurable.comp ((bothHeight_meas _ _).sub (rawHeight_meas _ _))
  have hm2 : Measurable (fun ω : Noise =>
      |rawHeight ω (siteOf k i) (siteOf l j) - interiorHeight ω (siteOf k i) (siteOf l j)|) :=
    continuous_abs.measurable.comp ((rawHeight_meas _ _).sub (interiorHeight_meas _ _))
  have hm3 : Measurable (fun ω : Noise =>
      |revHeight ω (siteOf k i) (siteOf l j) - rawHeight ω (siteOf k i) (siteOf l j)|) :=
    continuous_abs.measurable.comp ((revHeight_meas _ _).sub (rawHeight_meas _ _))
  exact (measurableSet_lt measurable_const hm1).union
    ((measurableSet_lt measurable_const hm2).union (measurableSet_lt measurable_const hm3))

/-- Measurability of the compact-window rescaled-grid 180-degree reversal discrepancy event. -/
theorem compact_grid_rev_discrepancy_measurable (K : Set Domain) (n : ℕ) (ε : ℝ) :
    MeasurableSet
      {ω : Noise | ∃ d ∈ K, ∃ k l i j : ℤ,
        |(k : ℝ) - N n * d.val.1.1| ≤ 1 ∧
        |(l : ℝ) - N n * d.val.2.1| ≤ 1 ∧
        |(i : ℝ) - station (boundary.pcScales pc) n k d.val.1.2| ≤ 1 ∧
        |(j : ℝ) - station (boundary.pcScales pc) n l d.val.2.2| ≤ 1 ∧
        ε < |grid rule (boundary.pcScales pc) n (revNoise ω) (-l) (-j) (-k) (-i) -
              grid rule (boundary.pcScales pc) n ω k i l j|} := by
  have heq : {ω : Noise | ∃ d ∈ K, ∃ k l i j : ℤ,
        |(k : ℝ) - N n * d.val.1.1| ≤ 1 ∧
        |(l : ℝ) - N n * d.val.2.1| ≤ 1 ∧
        |(i : ℝ) - station (boundary.pcScales pc) n k d.val.1.2| ≤ 1 ∧
        |(j : ℝ) - station (boundary.pcScales pc) n l d.val.2.2| ≤ 1 ∧
        ε < |grid rule (boundary.pcScales pc) n (revNoise ω) (-l) (-j) (-k) (-i) -
              grid rule (boundary.pcScales pc) n ω k i l j|} =
      ⋃ k : ℤ, ⋃ l : ℤ, ⋃ i : ℤ, ⋃ j : ℤ,
        ⋃ (_ : ∃ d ∈ K,
          |(k : ℝ) - N n * d.val.1.1| ≤ 1 ∧
          |(l : ℝ) - N n * d.val.2.1| ≤ 1 ∧
          |(i : ℝ) - station (boundary.pcScales pc) n k d.val.1.2| ≤ 1 ∧
          |(j : ℝ) - station (boundary.pcScales pc) n l d.val.2.2| ≤ 1),
          {ω : Noise |
            ε < |grid rule (boundary.pcScales pc) n (revNoise ω) (-l) (-j) (-k) (-i) -
                  grid rule (boundary.pcScales pc) n ω k i l j|} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨d, hd, k, l, i, j, hk, hl, hi, hj, hdisc⟩
      exact ⟨k, l, i, j, ⟨d, hd, hk, hl, hi, hj⟩, hdisc⟩
    · rintro ⟨k, l, i, j, ⟨d, hd, hk, hl, hi, hj⟩, hdisc⟩
      exact ⟨d, hd, k, l, i, j, hk, hl, hi, hj, hdisc⟩
  rw [heq]
  refine MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun l =>
    MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
      MeasurableSet.iUnion fun _ => ?_
  have hm : Measurable (fun ω : Noise =>
      |grid rule (boundary.pcScales pc) n (revNoise ω) (-l) (-j) (-k) (-i) -
        grid rule (boundary.pcScales pc) n ω k i l j|) :=
    continuous_abs.measurable.comp
      (((grid_meas rule (boundary.pcScales pc) n (-l) (-j) (-k) (-i)).comp revNoise_measurable).sub
        (grid_meas rule (boundary.pcScales pc) n k i l j))
  exact measurableSet_lt measurable_const hm

private lemma lin_neg (f : ℤ → ℝ) (z : ℝ) :
    lin f (-z) = lin (fun k => f (-k)) z := by
  set m : ℤ := ⌊z⌋ with hm_def
  by_cases hz : (m : ℝ) = z
  · rw [← hz, ← Int.cast_neg, lin_at, lin_at]
  · have hlt : (m : ℝ) < z := lt_of_le_of_ne (Int.floor_le z) hz
    have hgt : z < (m : ℝ) + 1 := Int.lt_floor_add_one z
    have hfl : ⌊-z⌋ = -m - 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    unfold lin
    rw [← hm_def, hfl]
    have h2 : (-m - 1 : ℤ) + 1 = -m := by omega
    have h1 : (-m - 1 : ℤ) = -(m + 1) := by omega
    rw [h2, h1]
    push_cast
    ring

private lemma lin_comm (f : ℤ → ℤ → ℝ) (x y : ℝ) :
    lin (fun k => lin (fun l => f k l) y) x =
      lin (fun l => lin (fun k => f k l) x) y := by
  unfold lin
  ring

private lemma lin_sub (f g : ℤ → ℝ) (x : ℝ) :
    lin (fun k => f k - g k) x = lin f x - lin g x := by
  unfold lin
  ring

private lemma lin_abs_le {f : ℤ → ℝ} {x M : ℝ}
    (h : ∀ k : ℤ, |(k : ℝ) - x| ≤ 1 → |f k| ≤ M) : |lin f x| ≤ M := by
  have hl := Int.floor_le x
  have hu := Int.lt_floor_add_one x
  obtain ⟨a, b⟩ := abs_le.mp (h ⌊x⌋ (by rw [abs_le]; constructor <;> linarith))
  obtain ⟨c, d⟩ := abs_le.mp (h (⌊x⌋ + 1) (by push_cast; rw [abs_le]; constructor <;> linarith))
  have hp : 0 ≤ x - (⌊x⌋ : ℝ) := sub_nonneg.mpr hl
  have hn : 0 ≤ 1 - (x - (⌊x⌋ : ℝ)) := by linarith
  unfold lin
  apply abs_le.mpr
  constructor
  · linarith only [mul_le_mul_of_nonneg_left a hn, mul_le_mul_of_nonneg_left c hp]
  · linarith only [mul_le_mul_of_nonneg_left b hn, mul_le_mul_of_nonneg_left d hp]

private lemma station_neg (c : Scales) (n : ℕ) (k : ℤ) (x : ℝ) :
    station c n (-k) (-x) = -station c n k x := by
  unfold station
  push_cast
  ring

/-- Exact barycentric alignment of `Model.interp` under 180-degree rotation `(s,x;t,y) ↦ (-t,-y;-s,-x)`:
the rotated interpolant uses the exact same 4-fold linear interpolation weights as the original
interpolant, evaluated on the rotated grid entries `(-l, -j, -k, -i)`. -/
theorem interp_rev_eq (r : Rule) (c : Scales) (n : ℕ) (ω : Noise) (s x t y : ℝ) :
    interp r c n (revNoise ω) (-t) (-y) (-s) (-x) =
      lin (fun k => lin (fun l =>
        lin (fun i => lin (fun j => grid r c n (revNoise ω) (-l) (-j) (-k) (-i))
          (station c n l y)) (station c n k x)) (N n * t)) (N n * s) := by
  unfold interp
  rw [mul_neg, mul_neg, lin_neg]
  have step1 : ∀ l : ℤ,
      lin (fun k' => lin (fun i' => lin (fun j' => grid r c n (revNoise ω) (-l) i' k' j')
        (station c n k' (-x))) (station c n (-l) (-y))) (-(N n * s)) =
      lin (fun k => lin (fun i => lin (fun j => grid r c n (revNoise ω) (-l) (-j) (-k) (-i))
        (station c n l y)) (station c n k x)) (N n * s) := by
    intro l
    rw [lin_neg]
    congr 1
    funext k
    rw [station_neg c n l y, station_neg c n k x, lin_neg]
    have step2 : ∀ j : ℤ,
        lin (fun j' => grid r c n (revNoise ω) (-l) (-j) (-k) j') (-(station c n k x)) =
        lin (fun i => grid r c n (revNoise ω) (-l) (-j) (-k) (-i)) (station c n k x) := by
      intro j
      exact lin_neg _ (station c n k x)
    simp_rw [step2]
    exact lin_comm (fun j i => grid r c n (revNoise ω) (-l) (-j) (-k) (-i))
      (station c n l y) (station c n k x)
  simp_rw [step1]
  exact lin_comm (fun l k =>
    lin (fun i => lin (fun j => grid r c n (revNoise ω) (-l) (-j) (-k) (-i))
      (station c n l y)) (station c n k x)) (N n * t) (N n * s)

/-- Exact difference of the 180-degree rotated interpolant and the original interpolant expressed
as the 4-fold linear interpolant of the grid endpoint discrepancies. -/
theorem interp_rev_sub_interp (r : Rule) (c : Scales) (n : ℕ) (ω : Noise) (s x t y : ℝ) :
    interp r c n (revNoise ω) (-t) (-y) (-s) (-x) - interp r c n ω s x t y =
      lin (fun k => lin (fun l =>
        lin (fun i => lin (fun j =>
          grid r c n (revNoise ω) (-l) (-j) (-k) (-i) - grid r c n ω k i l j)
          (station c n l y)) (station c n k x)) (N n * t)) (N n * s) := by
  rw [interp_rev_eq, interp, ← lin_sub]
  congr 1; funext k
  rw [← lin_sub]
  congr 1; funext l
  rw [← lin_sub]
  congr 1; funext i
  rw [← lin_sub]

/-- Pointwise bound on the 180-degree rotated interpolant discrepancy by the maximal grid
discrepancy over the 16 neighboring interpolation vertices. -/
theorem abs_interp_rev_sub_interp_le (r : Rule) (c : Scales) (n : ℕ) (ω : Noise)
    (s x t y M : ℝ)
    (h : ∀ k l i j : ℤ,
      |(k : ℝ) - N n * s| ≤ 1 →
      |(l : ℝ) - N n * t| ≤ 1 →
      |(i : ℝ) - station c n k x| ≤ 1 →
      |(j : ℝ) - station c n l y| ≤ 1 →
      |grid r c n (revNoise ω) (-l) (-j) (-k) (-i) - grid r c n ω k i l j| ≤ M) :
    |interp r c n (revNoise ω) (-t) (-y) (-s) (-x) - interp r c n ω s x t y| ≤ M := by
  rw [interp_rev_sub_interp]
  exact lin_abs_le fun k hk => lin_abs_le fun l hl =>
    lin_abs_le fun i hi => lin_abs_le fun j hj => h k l i j hk hl hi hj

/-- Measurability of the compact-set interpolant 180-degree reversal discrepancy event
(reduced to a countable dense subset of `K` by continuity of `Model.interp`). -/
theorem compact_interp_rev_discrepancy_measurable (K : Set Domain) (n : ℕ) (ε : ℝ) :
    MeasurableSet
      {ω : Noise | ∃ d ∈ K,
        ε < |interp rule (boundary.pcScales pc) n (revNoise ω)
              (-d.val.2.1) (-d.val.2.2) (-d.val.1.1) (-d.val.1.2) -
            interp rule (boundary.pcScales pc) n ω
              d.val.1.1 d.val.1.2 d.val.2.1 d.val.2.2|} := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense (↥K)
  let flip : Domain → Domain := fun d =>
    ⟨((-d.val.2.1, -d.val.2.2), (-d.val.1.1, -d.val.1.2)),
      neg_lt_neg (show d.val.1.1 < d.val.2.1 from d.property)⟩
  have hflip_cont : Continuous flip := by
    unfold flip
    fun_prop
  let diff : Noise → Domain → ℝ := fun ω d =>
    |field rule (boundary.pcScales pc) n (revNoise ω) (flip d) -
      field rule (boundary.pcScales pc) n ω d|
  have heq : {ω : Noise | ∃ d ∈ K,
        ε < |interp rule (boundary.pcScales pc) n (revNoise ω)
              (-d.val.2.1) (-d.val.2.2) (-d.val.1.1) (-d.val.1.2) -
            interp rule (boundary.pcScales pc) n ω
              d.val.1.1 d.val.1.2 d.val.2.1 d.val.2.2|} =
      ⋃ x ∈ D, {ω : Noise | ε < diff ω x.val} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨d, hdK, hlt⟩
      have hg_cont : Continuous (fun x : ↥K => diff ω x.val) :=
        ((((field rule (boundary.pcScales pc) n (revNoise ω)).continuous.comp hflip_cont).sub
          (field rule (boundary.pcScales pc) n ω).continuous).abs).comp continuous_subtype_val
      have hopen : IsOpen {x : ↥K | ε < diff ω x.val} := isOpen_lt continuous_const hg_cont
      have hne : ({x : ↥K | ε < diff ω x.val}).Nonempty := ⟨⟨d, hdK⟩, hlt⟩
      obtain ⟨x, hxopen, hxD⟩ := hD_dense.inter_open_nonempty _ hopen hne
      exact ⟨x, hxD, hxopen⟩
    · rintro ⟨x, _, hlt⟩
      exact ⟨x.val, x.property, hlt⟩
  rw [heq]
  refine MeasurableSet.biUnion hD_count fun x _ => ?_
  have h1 : Measurable (fun ω : Noise =>
      field rule (boundary.pcScales pc) n (revNoise ω) (flip x.val)) :=
    ((ContinuousMap.measurable_iff_eval.mp (field_meas rule (boundary.pcScales pc) n))
      (flip x.val)).comp revNoise_measurable
  have h2 : Measurable (fun ω : Noise => field rule (boundary.pcScales pc) n ω x.val) :=
    (ContinuousMap.measurable_iff_eval.mp (field_meas rule (boundary.pcScales pc) n)) x.val
  exact measurableSet_lt measurable_const (continuous_abs.measurable.comp (h1.sub h2))

/-- Uniform convergence in probability to `0` of the 180-degree rotated `Model.interp` field
discrepancy over any compact subset `K ⊆ Domain` (bridging `REF-04` directly to `REF-07`). -/
theorem compact_interp_rev_discrepancy_tendsto_zero {K : Set Domain} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (Environment.iidUniform.law : Measure Noise)
      {ω | ∃ d ∈ K,
        ε < |interp rule (boundary.pcScales pc) n (revNoise ω)
              (-d.val.2.1) (-d.val.2.2) (-d.val.1.1) (-d.val.1.2) -
            interp rule (boundary.pcScales pc) n ω
              d.val.1.1 d.val.1.2 d.val.2.1 d.val.2.2|})
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (compact_grid_rev_discrepancy_tendsto_zero hK hε)
    (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun n => ?_)
  apply measure_mono
  rintro ω ⟨d, hd, hlt⟩
  by_contra hnot
  have hle := abs_interp_rev_sub_interp_le rule (boundary.pcScales pc) n ω
    d.val.1.1 d.val.1.2 d.val.2.1 d.val.2.2 ε
    (fun k l i j hk hl hi hj => le_of_not_gt fun hgt =>
      hnot ⟨d, hd, k, l, i, j, hk, hl, hi, hj, hgt⟩)
  linarith

end KSZ.Work.REF04

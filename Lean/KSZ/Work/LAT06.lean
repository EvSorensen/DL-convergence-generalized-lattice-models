import KSZ.Work.LAT01
import KSZ.Work.LAT04
import KSZ.Work.LAT05

/-!
# Single-source upper domination and crude lower bound (§4.1)

This file establishes the first two estimates in the proof of Proposition `prop:point`
(`ksz.tex:723-746`):

1. **Upper characteristic moment via stationary domination** (`point_upper_moment`,
   `point_upper_moment_tilt`, `point_upper_moment_subinterval`): coupling the source-omitting
   feasible point score `height r ω src (i + j) i` with the stationary walk pinned at `src`
   (`LAT01.quadrant`) in the same uniforms via `Stationary.stationary_height` and applying
   `LAT04.stationary_moment_quadrant` yields
   `‖(G(src, src + (i, j)) - f(i, j))_+‖_p ≤ C p n^(1/3)` for all `n = i + j ≥ 1`, all
   directions `i / n` in the closed velocity range `[v_{J.hi}, v_{J.lo}]`, and every finite
   real `p ≥ 1`.

2. **Crude lower estimate in every direction** (`deterministic_path_lower`,
   `point_lower_excess_exp_tail`, `point_lower_moment_crude`, `point_lower_moment_crude_zero`):
   using only `J : TiltWindow b r` (and NO `IN01.Source`), a single deterministic east-then-north
   feasible path visiting `i + j` pairwise distinct sites (omitting `src`) together with
   `west_le` / `south_le`, `J.pc.edgeExp`, and independence of site uniforms yields the uniform
   exponential tail `Pr((f(i, j) - G)_+ > C₀ n + t) ≤ exp(-c t)` and hence
   `‖(f(i, j) - G(src, src + (i, j)))_+‖_p ≤ C (n + p)` for ALL `i, j : ℕ` (including both axes
   and the apex `i = j = 0`) and every finite real `p ≥ 1`.
-/

open Set MeasureTheory ProbabilityTheory KSZ.Model
open scoped ENNReal

noncomputable section

namespace KSZ.Work.LAT06

private theorem uniform_prob : IsProbabilityMeasure Boundary.uniform where
  measure_univ := by
    rw [Boundary.uniform, Measure.restrict_apply_univ, Real.volume_Ioo]
    simp

attribute [local instance] uniform_prob

private theorem diff_prob (b : Boundary) : IsProbabilityMeasure b.diffLaw :=
  Stationary.diff_probability b

/-! ## Section 1: Single-source axis identities and deterministic feasible path -/

/-- At the apex `(0, 0)`, the source-omitting point height is `0`. -/
theorem height_apex (r : Rule) (ω : Noise) (src : Site) :
    height r ω src 0 0 = 0 := rfl

/-- Along the bottom axis `(i, 0)`, the source-omitting point height is the exact sum of the `i`
horizontal edge marks east of `src`. -/
theorem height_bottom_axis (r : Rule) (ω : Noise) (src : Site) (i : ℕ) :
    height r ω src i i = ∑ m : Fin i, r.a (ω (src.1 + (m.val + 1 : ℕ), src.2)) := by
  induction i with
  | zero => simp [height]
  | succ i ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [height, Fin.val_castSucc, Fin.val_last, Nat.succ_ne_zero, ↓reduceIte]
    rw [← ih]
    congr 3
    exact Prod.ext rfl (by dsimp; omega)

/-- Along the left axis `(0, j)`, the source-omitting point height is the exact sum of the `j`
vertical edge marks north of `src`. -/
theorem height_left_axis (r : Rule) (ω : Noise) (src : Site) (j : ℕ) :
    height r ω src j 0 = ∑ l : Fin j, r.b (ω (src.1, src.2 + (l.val + 1 : ℕ))) := by
  induction j with
  | zero => simp [height]
  | succ j ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [height, Fin.val_castSucc, Fin.val_last, ↓reduceIte]
    rw [← ih]
    congr 3
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)

/-- The `i + j` sites visited by the deterministic east-then-north feasible path from `src` to
`src + (i, j)`: first `i` east steps `(src.1 + m + 1, src.2)`, then `j` north steps
`(src.1 + i, src.2 + l + 1)`. -/
def eastNorthSite (src : Site) (i : ℕ) {j : ℕ} (k : Fin (i + j)) : Site :=
  if k.val < i then (src.1 + (k.val + 1 : ℕ), src.2)
  else (src.1 + i, src.2 + (k.val - i + 1 : ℕ))

theorem eastNorthSite_injective (src : Site) (i j : ℕ) :
    Function.Injective (eastNorthSite src i (j := j)) := by
  intro k₁ k₂ h
  unfold eastNorthSite at h
  split_ifs at h with h₁ h₂ h₂
  · apply Fin.ext
    have hfst := congrArg Prod.fst h
    dsimp at hfst
    omega
  · exfalso
    have hsnd := congrArg Prod.snd h
    dsimp at hsnd
    omega
  · exfalso
    have hsnd := congrArg Prod.snd h
    dsimp at hsnd
    omega
  · apply Fin.ext
    have hsnd := congrArg Prod.snd h
    dsimp at hsnd
    omega

theorem eastNorthSite_ne_source (src : Site) (i j : ℕ) (k : Fin (i + j)) :
    eastNorthSite src i k ≠ src := by
  unfold eastNorthSite
  split_ifs with h
  · intro heq
    have hfst := congrArg Prod.fst heq
    dsimp at hfst
    omega
  · intro heq
    have hsnd := congrArg Prod.snd heq
    dsimp at hsnd
    omega

/-- Deterministic east-then-north lower bound for the source-omitting point height on every
reachable pair `(i, j)` (including both axes and the apex `i = j = 0`). -/
theorem deterministic_path_lower {b : Boundary} {r : Rule} {ω : Noise}
    (hg : Gradients b r ω) (hm : Marks b r ω) (src : Site) (i j : ℕ) :
    (∑ m : Fin i, r.a (ω (src.1 + (m.val + 1 : ℕ), src.2))) +
        (∑ l : Fin j, r.b (ω (src.1 + i, src.2 + (l.val + 1 : ℕ)))) ≤
      height r ω src (i + j) i := by
  induction j with
  | zero =>
    simp [height_bottom_axis]
  | succ j ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hstep := south_le hg hm src (i + j) i (by omega)
    have hsite : arrive src (i + j + 1) i = (src.1 + i, src.2 + (j + 1 : ℕ)) := by
      ext
      · simp only [arrive]
      · simp only [arrive]; omega
    rw [hsite] at hstep
    rw [show i + (j + 1) = i + j + 1 by omega]
    linarith

/-! ## Section 2: Stationary domination and upper characteristic moment -/

/-- Pointwise a.s. domination of the source-omitting point height from `src` by the stationary
quadrant walk pinned at `src` in the same uniforms (`Stationary.stationary_height`). -/
theorem point_le_quadrant_ae {b : Boundary} {r : Rule} (pc : b.PC r) {s : ℝ}
    (hs : b.TiltDomain s) (e : Environment) (src : Site) (i j : ℕ) :
    ∀ᵐ q ∂((Stationary.iid ℤ (b.tilt hs).diffLaw).prod (e.law : Measure Noise)),
      height r q.2 src (i + j) i ≤ LAT01.quadrant r src.1 src.2 q i j := by
  have hpc_s : (b.tilt hs).PC r := pc.tilt hs
  obtain ⟨γ, hγ⟩ := hpc_s.rate
  have hdiff : IsProbabilityMeasure (b.tilt hs).diffLaw := diff_prob (b.tilt hs)
  have hgrad : ∀ᵐ q ∂((Stationary.iid ℤ (b.tilt hs).diffLaw).prod (e.law : Measure Noise)),
      Gradients (b.tilt hs) r q.2 :=
    Measure.quasiMeasurePreserving_snd.ae (valid_of_PC (b.tilt hs) r e hpc_s)
  have hmarks : ∀ᵐ q ∂((Stationary.iid ℤ (b.tilt hs).diffLaw).prod (e.law : Measure Noise)),
      Marks (b.tilt hs) r q.2 :=
    Measure.quasiMeasurePreserving_snd.ae (marks_ae (b.tilt hs) r e hpc_s)
  have hvl : ∀ᵐ q ∂((Stationary.iid ℤ (b.tilt hs).diffLaw).prod (e.law : Measure Noise)),
      Stationary.ValidLayer (b.tilt hs) r q :=
    Stationary.valid_layer e hpc_s
  filter_upwards [hgrad, hmarks, hvl] with q hq_grad hq_marks hq_vl
  have hdom := (Stationary.stationary_height hpc_s hγ hq_grad hq_marks hq_vl
    (src.1 + src.2) (i + j) (src.1 + i)).1 src.1 (Finset.mem_Icc.mpr (by omega))
  dsimp only at hdom
  have hsite : (src.1, src.1 + src.2 - src.1) = src := by
    ext
    · rfl
    · dsimp; omega
  have hidx : (src.1 + (i : ℤ) - src.1).toNat = i := by omega
  rw [hsite, hidx] at hdom
  unfold LAT01.quadrant
  linarith

/-- Upper characteristic `L^p` moment bound for `(height - J.plane s)_+` along the characteristic
band `|i - v_s n| ≤ 2`, uniform over `s ∈ [J.lo, J.hi]`, all environments `e`, all sources `src`,
and all finite real `p ≥ 1`. -/
theorem point_upper_moment_tilt (srcIn : IN01.Source) {b : Boundary} {r : Rule}
    (J : TiltWindow b r) :
    ∃ C > 0,
      ∀ (s : ℝ), s ∈ Icc J.lo J.hi →
      ∀ (e : Environment) (src : Site) (i j : ℕ), 1 ≤ i + j →
        |(i : ℝ) - b.velocity s * ((i : ℝ) + (j : ℝ))| ≤ 2 →
        ∀ p : ℝ, 1 ≤ p →
          let posExcess := fun ω : Noise =>
            max (height r ω src (i + j) i - J.plane s (i : ℝ) (j : ℝ)) 0
          MemLp posExcess (ENNReal.ofReal p) (e.law : Measure Noise) ∧
          eLpNorm posExcess (ENNReal.ofReal p) (e.law : Measure Noise) ≤
            ENNReal.ofReal (C * p * ((i : ℝ) + (j : ℝ)) ^ (1 / 3 : ℝ)) ∧
          Integrable (fun ω => |posExcess ω| ^ p) (e.law : Measure Noise) ∧
          (∫ ω, |posExcess ω| ^ p ∂(e.law : Measure Noise)) ^ (1 / p) ≤
            C * p * ((i : ℝ) + (j : ℝ)) ^ (1 / 3 : ℝ) := by
  obtain ⟨C, hC, hstat⟩ := LAT04.stationary_moment_quadrant srcIn J.pc J.ordered J.inside
  refine ⟨C, hC, fun s hs_mem e src i j hij hchar p hp => ?_⟩
  intro posExcess
  have hs : b.TiltDomain s := J.inside s hs_mem
  have hdiff : IsProbabilityMeasure (b.tilt hs).diffLaw := diff_prob (b.tilt hs)
  let P : Measure (Stationary.Layer × Noise) :=
    (Stationary.iid ℤ (b.tilt hs).diffLaw).prod (e.law : Measure Noise)
  have hpl : J.plane s (i : ℝ) (j : ℝ) = LAT04.stationaryPlane b s i j := by
    rw [J.plane_eq_cgf hs, LAT04.stationaryPlane_eq_cgf b hs]
  have hmeas_pos : Measurable posExcess :=
    ((height_meas r src (i + j) i).sub measurable_const).max measurable_const
  have hmp_snd : MeasurePreserving Prod.snd P (e.law : Measure Noise) :=
    measurePreserving_snd
  have hdom_ae : ∀ᵐ q ∂P,
      ‖(posExcess ∘ Prod.snd) q‖ ≤
        ‖LAT01.quadrant r src.1 src.2 q i j - LAT04.stationaryPlane b s i j‖ := by
    filter_upwards [point_le_quadrant_ae J.pc hs e src i j] with q hq
    rw [Function.comp_apply, Real.norm_eq_abs, Real.norm_eq_abs]
    have hnn : 0 ≤ posExcess q.2 := le_max_right _ _
    rw [abs_of_nonneg hnn]
    dsimp [posExcess]
    rw [hpl]
    exact max_le ((sub_le_sub_right hq _).trans (le_abs_self _)) (abs_nonneg _)
  have hbound : eLpNorm posExcess (ENNReal.ofReal p) (e.law : Measure Noise) ≤
      ENNReal.ofReal (C * p * ((i : ℝ) + (j : ℝ)) ^ (1 / 3 : ℝ)) := by
    rw [← eLpNorm_comp_measurePreserving hmeas_pos.aestronglyMeasurable hmp_snd]
    exact (eLpNorm_mono_ae (hmeas_pos.comp measurable_snd).aestronglyMeasurable hdom_ae).trans
      (hstat s hs hs_mem e src.1 src.2 i j hij hchar p hp).2.1
  have hn_pos : 0 < (i : ℝ) + (j : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hij)
  exact LAT04.integrable_rpow_and_norm_le_of_eLpNorm_le hmeas_pos.aestronglyMeasurable hp
    (by positivity) hbound

/-- **Upper half of Proposition `prop:point` (`eq:point`)**: for any source `src`, any `i, j : ℕ`
with `n = i + j ≥ 1` and direction `i / n` in the closed velocity range `[v_{J.hi}, v_{J.lo}]`,
and every finite real `p ≥ 1`,
`‖(G(src, src + (i, j)) - f(i, j))_+‖_p ≤ C p n^(1/3)`. -/
theorem point_upper_moment (srcIn : IN01.Source) {b : Boundary} {r : Rule}
    (J : TiltWindow b r) :
    ∃ C > 0,
      ∀ (e : Environment) (src : Site) (i j : ℕ), 1 ≤ i + j →
        (i : ℝ) / ((i : ℝ) + (j : ℝ)) ∈ Icc (b.velocity J.hi) (b.velocity J.lo) →
        ∀ p : ℝ, 1 ≤ p →
          let posExcess := fun ω : Noise =>
            max (height r ω src (i + j) i - J.shape (i : ℝ) (j : ℝ)) 0
          MemLp posExcess (ENNReal.ofReal p) (e.law : Measure Noise) ∧
          eLpNorm posExcess (ENNReal.ofReal p) (e.law : Measure Noise) ≤
            ENNReal.ofReal (C * p * ((i : ℝ) + (j : ℝ)) ^ (1 / 3 : ℝ)) ∧
          Integrable (fun ω => |posExcess ω| ^ p) (e.law : Measure Noise) ∧
          (∫ ω, |posExcess ω| ^ p ∂(e.law : Measure Noise)) ^ (1 / p) ≤
            C * p * ((i : ℝ) + (j : ℝ)) ^ (1 / 3 : ℝ) := by
  obtain ⟨C, hC, htilt⟩ := point_upper_moment_tilt srcIn J
  refine ⟨C, hC, fun e src i j hij hdir p hp => ?_⟩
  intro posExcess
  let nR : ℝ := (i : ℝ) + (j : ℝ)
  have hnR_pos : 0 < nR := by dsimp [nR]; exact_mod_cast (Nat.zero_lt_of_lt hij)
  let s : ℝ := J.tilt ((i : ℝ) / nR)
  have hs_mem : s ∈ Icc J.lo J.hi := J.tilt_mem ((i : ℝ) / nR)
  have hvel : b.velocity s = (i : ℝ) / nR := by
    dsimp [s]
    rw [J.velocity_tilt, Set.projIcc_of_mem _ hdir]
  have hchar : |(i : ℝ) - b.velocity s * nR| ≤ 2 := by
    rw [hvel, div_mul_cancel₀ _ hnR_pos.ne', sub_self, abs_zero]
    norm_num
  have hshape_eq : J.shape (i : ℝ) (j : ℝ) = J.plane s (i : ℝ) (j : ℝ) := rfl
  simpa only [posExcess, hshape_eq] using htilt s hs_mem e src i j hij hchar p hp

/-- Specialization of `point_upper_moment` to `src = (0, 0)` and any closed subinterval `K`
contained in the interior of the velocity range `(v_{J.hi}, v_{J.lo})`, matching the statement of
Proposition `prop:point` (`ksz.tex:724-728`). -/
theorem point_upper_moment_subinterval (srcIn : IN01.Source) {b : Boundary} {r : Rule}
    (J : TiltWindow b r) {K : Set ℝ} (hK : K ⊆ Ioo (b.velocity J.hi) (b.velocity J.lo)) :
    ∃ C > 0,
      ∀ (e : Environment) (i j : ℕ), 1 ≤ i + j →
        (i : ℝ) / ((i : ℝ) + (j : ℝ)) ∈ K →
        ∀ p : ℝ, 1 ≤ p →
          let posExcess := fun ω : Noise =>
            max (height r ω (0, 0) (i + j) i - J.shape (i : ℝ) (j : ℝ)) 0
          MemLp posExcess (ENNReal.ofReal p) (e.law : Measure Noise) ∧
          eLpNorm posExcess (ENNReal.ofReal p) (e.law : Measure Noise) ≤
            ENNReal.ofReal (C * p * ((i : ℝ) + (j : ℝ)) ^ (1 / 3 : ℝ)) ∧
          Integrable (fun ω => |posExcess ω| ^ p) (e.law : Measure Noise) ∧
          (∫ ω, |posExcess ω| ^ p ∂(e.law : Measure Noise)) ^ (1 / p) ≤
            C * p * ((i : ℝ) + (j : ℝ)) ^ (1 / 3 : ℝ) := by
  obtain ⟨C, hC, hmain⟩ := point_upper_moment srcIn J
  exact ⟨C, hC, fun e i j hij hdir p hp =>
    hmain e (0, 0) i j hij (Ioo_subset_Icc_self (hK hdir)) p hp⟩

/-! ## Section 3: Crude lower exponential tail and `L^p` bound in all directions (no `IN01.Source`) -/

private theorem environment_law_eq_iid (e : Environment) :
    (e.law : Measure Noise) = Stationary.iid Site Boundary.uniform := by
  have hq := e.independent.map_fun_eq_infinitePi_map (fun p => measurable_pi_apply p)
  have hid : (fun ω : Noise => fun p => ω p) = id := rfl
  rw [hid, Measure.map_id] at hq
  simp_rw [e.uniform] at hq
  exact hq

private theorem eastNorth_measurePreserving (e : Environment) (src : Site) (i j : ℕ) :
    MeasurePreserving (fun ω : Noise => fun k : Fin (i + j) => ω (eastNorthSite src i k))
      (e.law : Measure Noise) (Measure.pi fun _ : Fin (i + j) => Boundary.uniform) := by
  rw [environment_law_eq_iid e]
  have hmp : MeasurePreserving
      (fun ω : Noise => fun k : Fin (i + j) => ω (eastNorthSite src i k))
      (Stationary.iid Site Boundary.uniform) (Stationary.iid (Fin (i + j)) Boundary.uniform) :=
    ⟨Measurable.of_eval fun _ => measurable_pi_apply _,
      Measure.map_infinitePi_infinitePi_of_inj (P := fun _ => Boundary.uniform)
        (eastNorthSite_injective src i j)⟩
  simpa only [Stationary.iid, Measure.infinitePi_eq_pi] using hmp

private theorem eastNorth_abs_sum_ge_neg_path (r : Rule) (ω : Noise) (src : Site) (i j : ℕ) :
    -((∑ m : Fin i, r.a (ω (src.1 + (m.val + 1 : ℕ), src.2))) +
        (∑ l : Fin j, r.b (ω (src.1 + i, src.2 + (l.val + 1 : ℕ))))) ≤
      ∑ k : Fin (i + j), (|r.a (ω (eastNorthSite src i k))| + |r.b (ω (eastNorthSite src i k))|) := by
  let cost : Fin (i + j) → ℝ := fun k =>
    |r.a (ω (eastNorthSite src i k))| + |r.b (ω (eastNorthSite src i k))|
  rw [Fin.sum_univ_add]
  have h1 : -(∑ m : Fin i, r.a (ω (src.1 + (m.val + 1 : ℕ), src.2))) ≤
      ∑ m : Fin i, cost (Fin.castAdd j m) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun m _ => ?_
    have hsite : eastNorthSite src i (Fin.castAdd j m) = (src.1 + (m.val + 1 : ℕ), src.2) := by
      unfold eastNorthSite
      simp [m.isLt]
    dsimp [cost]
    rw [hsite]
    push_cast
    linarith [neg_le_abs (r.a (ω (src.1 + ((m.val : ℤ) + 1), src.2))),
      abs_nonneg (r.b (ω (src.1 + ((m.val : ℤ) + 1), src.2)))]
  have h2 : -(∑ l : Fin j, r.b (ω (src.1 + i, src.2 + (l.val + 1 : ℕ)))) ≤
      ∑ l : Fin j, cost (Fin.natAdd i l) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun l _ => ?_
    have hsite : eastNorthSite src i (Fin.natAdd i l) = (src.1 + i, src.2 + (l.val + 1 : ℕ)) := by
      unfold eastNorthSite
      have hnot : ¬(i + l.val < i) := by omega
      simp [Fin.val_natAdd, hnot]
    dsimp [cost]
    rw [hsite]
    push_cast
    linarith [neg_le_abs (r.b (ω (src.1 + (i : ℤ), src.2 + ((l.val : ℤ) + 1)))),
      abs_nonneg (r.a (ω (src.1 + (i : ℤ), src.2 + ((l.val : ℤ) + 1))))]
  linarith

private theorem markov_exp_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {c M t : ℝ} (hc : 0 < c)
    (hint : Integrable (fun ω => Real.exp (c * X ω)) P)
    (hmgf : (∫ ω, Real.exp (c * X ω) ∂P) ≤ M) :
    P.real {ω | t < X ω} ≤ M * Real.exp (-c * t) := by
  have hsub : {ω | t < X ω} ⊆ {ω | Real.exp (c * t) ≤ Real.exp (c * X ω)} := fun ω hω =>
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hω) hc.le)
  have hmeas_le : P.real {ω | t < X ω} ≤ P.real {ω | Real.exp (c * t) ≤ Real.exp (c * X ω)} :=
    measureReal_mono hsub (measure_ne_top P _)
  have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun _ => (Real.exp_pos _).le)
    hint (Real.exp (c * t))
  have hdiv : P.real {ω | Real.exp (c * t) ≤ Real.exp (c * X ω)} ≤ M / Real.exp (c * t) := by
    rw [le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact hmk.trans hmgf
  refine hmeas_le.trans (hdiv.trans_eq ?_)
  rw [div_eq_mul_inv, ← Real.exp_neg, neg_mul]

/-- Uniform exponential tail for the lower excess `R = (f(i, j) - G(src, src + (i, j)))_+` in ALL
directions (including both axes and the apex `i = j = 0`), using only `J : TiltWindow b r` and no
`IN01.Source`. -/
theorem point_lower_excess_exp_tail {b : Boundary} {r : Rule} (J : TiltWindow b r) :
    ∃ C₀ ≥ (0 : ℝ), ∃ c > 0,
      ∀ (e : Environment) (src : Site) (i j : ℕ) (t : ℝ), 0 ≤ t →
        (e.law : Measure Noise).real
            {ω | C₀ * ((i : ℝ) + (j : ℝ)) + t <
              max (J.shape (i : ℝ) (j : ℝ) - height r ω src (i + j) i) 0} ≤
          Real.exp (-c * t) := by
  -- Linear upper bound on `J.shape i j ≤ Mf * (i + j)` via `J.shape_min` at `J.lo`.
  have hlo_mem : J.lo ∈ Icc J.lo J.hi := ⟨le_rfl, J.ordered⟩
  have hlo_dom : b.TiltDomain J.lo := J.inside J.lo hlo_mem
  let Mf : ℝ := max |deriv (cgf id (b.μ : Measure ℝ)) J.lo|
    |deriv (cgf id (b.ν : Measure ℝ)) (-J.lo)|
  have hMf_nn : 0 ≤ Mf := (abs_nonneg _).trans (le_max_left _ _)
  have hshape_le (i j : ℕ) : J.shape (i : ℝ) (j : ℝ) ≤ Mf * ((i : ℝ) + (j : ℝ)) := by
    have hmin := (J.shape_min (Nat.cast_nonneg i) (Nat.cast_nonneg j)).2
      ⟨J.lo, hlo_mem, rfl⟩
    dsimp only at hmin
    rw [J.plane_eq_cgf hlo_dom] at hmin
    have h1 : (i : ℝ) * deriv (cgf id (b.μ : Measure ℝ)) J.lo ≤ (i : ℝ) * Mf :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (le_max_left _ _)) (Nat.cast_nonneg i)
    have h2 : (j : ℝ) * deriv (cgf id (b.ν : Measure ℝ)) (-J.lo) ≤ (j : ℝ) * Mf :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (le_max_right _ _)) (Nat.cast_nonneg j)
    linarith
  -- Common exponential moment for `|r.a u| + |r.b u|` from `J.pc.edgeExp`.
  obtain ⟨c, hc_pos, hedge_int⟩ := J.pc.edgeExp
  let Me : ℝ := ∫ u, Real.exp (c * (|r.a u| + |r.b u|)) ∂Boundary.uniform
  have hMe_ge1 : 1 ≤ Me := by
    have hae1 : ∀ᵐ u ∂Boundary.uniform, (1 : ℝ) ≤ Real.exp (c * (|r.a u| + |r.b u|)) :=
      ae_of_all _ fun u => Real.one_le_exp (mul_nonneg hc_pos.le (add_nonneg (abs_nonneg _) (abs_nonneg _)))
    simpa [Me, integral_const, probReal_univ] using
      integral_mono_ae (integrable_const (1 : ℝ)) hedge_int hae1
  have hMe_pos : 0 < Me := zero_lt_one.trans_le hMe_ge1
  let Ke : ℝ := Real.log Me
  have hKe_nn : 0 ≤ Ke := Real.log_nonneg hMe_ge1
  let C₀ : ℝ := Mf + Ke / c
  have hC₀_nn : 0 ≤ C₀ := add_nonneg hMf_nn (div_nonneg hKe_nn hc_pos.le)
  refine ⟨C₀, hC₀_nn, c, hc_pos, fun e src i j t ht => ?_⟩
  let nR : ℝ := (i : ℝ) + (j : ℝ)
  let Y : Noise → ℝ := fun ω =>
    ∑ k : Fin (i + j), (|r.a (ω (eastNorthSite src i k))| + |r.b (ω (eastNorthSite src i k))|)
  have hmeas_cost : Measurable (fun u : ℝ => |r.a u| + |r.b u|) :=
    (continuous_abs.measurable.comp r.ha).add (continuous_abs.measurable.comp r.hb)
  -- Product MGF of `Y` along the `i + j` independent distinct sites.
  have hmp := eastNorth_measurePreserving e src i j
  let g : (Fin (i + j) → ℝ) → ℝ := fun x =>
    ∏ k : Fin (i + j), Real.exp (c * (|r.a (x k)| + |r.b (x k)|))
  have hg_meas : Measurable g :=
    Finset.measurable_prod _ fun k _ =>
      Real.measurable_exp.comp (measurable_const.mul (hmeas_cost.comp (measurable_pi_apply k)))
  have hg_int_eq : (∫ x, g x ∂Measure.pi fun _ : Fin (i + j) => Boundary.uniform) =
      Me ^ (i + j) := by
    simpa [g, Me, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      MeasureTheory.integral_fintype_prod_eq_prod
        (μ := fun _ : Fin (i + j) => Boundary.uniform)
        (f := fun (_ : Fin (i + j)) (u : ℝ) => Real.exp (c * (|r.a u| + |r.b u|)))
  have hg_int : Integrable g (Measure.pi fun _ : Fin (i + j) => Boundary.uniform) := by
    by_contra hni
    have h0 := integral_undef hni
    rw [hg_int_eq] at h0
    exact (pow_pos hMe_pos (i + j)).ne' h0
  have hcomp_exp : (fun ω : Noise => Real.exp (c * Y ω)) =
      g ∘ (fun ω : Noise => fun k : Fin (i + j) => ω (eastNorthSite src i k)) := by
    funext ω
    simp only [Function.comp_apply, g, Y, Finset.mul_sum, Real.exp_sum]
  have hY_int : Integrable (fun ω => Real.exp (c * Y ω)) (e.law : Measure Noise) := by
    rw [hcomp_exp]
    exact hmp.integrable_comp_of_integrable hg_int
  have hY_mgf : (∫ ω, Real.exp (c * Y ω) ∂(e.law : Measure Noise)) ≤ Real.exp (Ke * nR) := by
    have hint_eq : (∫ ω, Real.exp (c * Y ω) ∂(e.law : Measure Noise)) = Me ^ (i + j) := by
      rw [hcomp_exp]
      calc
        (∫ ω, g (fun k : Fin (i + j) => ω (eastNorthSite src i k)) ∂(e.law : Measure Noise))
          = ∫ x, g x ∂Measure.map
              (fun ω : Noise => fun k : Fin (i + j) => ω (eastNorthSite src i k))
              (e.law : Measure Noise) :=
            (integral_map hmp.measurable.aemeasurable hg_meas.aestronglyMeasurable).symm
        _ = Me ^ (i + j) := by rw [hmp.map_eq, hg_int_eq]
    rw [hint_eq]
    have hMe_eq : Me = Real.exp Ke := (Real.exp_log hMe_pos).symm
    rw [hMe_eq, ← Real.exp_nat_mul]
    exact le_of_eq (congrArg Real.exp (by dsimp [nR]; push_cast; ring))
  -- Compare events a.e. using `deterministic_path_lower` and `eastNorth_abs_sum_ge_neg_path`.
  have hae_sub : ∀ᵐ ω ∂(e.law : Measure Noise),
      ω ∈ {ω | C₀ * nR + t < max (J.shape (i : ℝ) (j : ℝ) - height r ω src (i + j) i) 0} →
      ω ∈ {ω | (Ke / c) * nR + t < Y ω} := by
    filter_upwards [valid_of_PC b r e J.pc, marks_ae b r e J.pc] with ω hg hm hω
    have hY_nn : 0 ≤ Y ω := Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
    have hpath := deterministic_path_lower hg hm src i j
    have habs := eastNorth_abs_sum_ge_neg_path r ω src i j
    have hsh := hshape_le i j
    have hR_le : max (J.shape (i : ℝ) (j : ℝ) - height r ω src (i + j) i) 0 ≤ Mf * nR + Y ω := by
      apply max_le _ (add_nonneg (mul_nonneg hMf_nn (by dsimp [nR]; positivity)) hY_nn)
      dsimp [nR, Y] at *
      linarith
    have hgt : C₀ * nR + t < max (J.shape (i : ℝ) (j : ℝ) - height r ω src (i + j) i) 0 := hω
    dsimp [C₀] at hgt
    change (Ke / c) * nR + t < Y ω
    linarith
  have hmeas_cmp :
      (e.law : Measure Noise).real
          {ω | C₀ * nR + t < max (J.shape (i : ℝ) (j : ℝ) - height r ω src (i + j) i) 0} ≤
        (e.law : Measure Noise).real {ω | (Ke / c) * nR + t < Y ω} := by
    rw [measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae_sub)
  have hmk := markov_exp_tail (P := (e.law : Measure Noise)) hc_pos hY_int hY_mgf
    (t := (Ke / c) * nR + t)
  refine hmeas_cmp.trans (hmk.trans_eq ?_)
  rw [← Real.exp_add]
  congr 1
  field_simp [hc_pos.ne']
  ring

/-- **Crude lower `L^p` estimate in ALL directions (`ksz.tex:740-745`)**: for any `J : TiltWindow b r`
(and NO `IN01.Source`), every `e : Environment`, every source `src : Site`, EVERY `i, j : ℕ`
(including both axes and the apex `i = j = 0`), and every finite real `p ≥ 1`,
`‖(f(i, j) - G(src, src + (i, j)))_+‖_p ≤ C (n + p)`. -/
theorem point_lower_moment_crude {b : Boundary} {r : Rule} (J : TiltWindow b r) :
    ∃ C > 0,
      ∀ (e : Environment) (src : Site) (i j : ℕ) (p : ℝ), 1 ≤ p →
        let negExcess := fun ω : Noise =>
          max (J.shape (i : ℝ) (j : ℝ) - height r ω src (i + j) i) 0
        MemLp negExcess (ENNReal.ofReal p) (e.law : Measure Noise) ∧
        eLpNorm negExcess (ENNReal.ofReal p) (e.law : Measure Noise) ≤
          ENNReal.ofReal (C * ((i : ℝ) + (j : ℝ) + p)) ∧
        Integrable (fun ω => |negExcess ω| ^ p) (e.law : Measure Noise) ∧
        (∫ ω, |negExcess ω| ^ p ∂(e.law : Measure Noise)) ^ (1 / p) ≤
          C * ((i : ℝ) + (j : ℝ) + p) := by
  obtain ⟨C₀, hC₀_nn, c, hc_pos, htail⟩ := point_lower_excess_exp_tail J
  let C : ℝ := max C₀ (2 / c)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨C, hC_pos, fun e src i j p hp => ?_⟩
  intro negExcess
  let nR : ℝ := (i : ℝ) + (j : ℝ)
  have hnR_nn : 0 ≤ nR := by dsimp [nR]; positivity
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hp_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp
  have hmeas_R : Measurable negExcess :=
    (measurable_const.sub (height_meas r src (i + j) i)).max measurable_const
  let X : Noise → ℝ := fun ω => max (negExcess ω - C₀ * nR) 0
  have hmeas_X : Measurable X := (hmeas_R.sub measurable_const).max measurable_const
  have hX_tail : ∀ t : ℝ, 0 ≤ t →
      (e.law : Measure Noise).real {ω | t < X ω} ≤ 1 * Real.exp (-c * t / 1) := by
    intro t ht
    have hset : {ω | t < X ω} = {ω | C₀ * nR + t < negExcess ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq, X, lt_max_iff]
      constructor
      · intro h
        linarith [h.resolve_right (not_lt.mpr ht)]
      · intro h
        exact Or.inl (by linarith)
    rw [hset, one_mul, div_one]
    exact htail e src i j t ht
  have hX_lp := LAT04.memLp_and_eLpNorm_le_of_exp_tail hmeas_X
    (ae_of_all _ fun _ => le_max_right _ _) le_rfl hc_pos one_pos hX_tail hp
  have hconst_lp : eLpNorm (fun _ : Noise => C₀ * nR) (ENNReal.ofReal p) (e.law : Measure Noise) =
      ENNReal.ofReal (C₀ * nR) := by
    rw [eLpNorm_const (C₀ * nR) hp0 (IsProbabilityMeasure.ne_zero _),
      measure_univ, ENNReal.one_rpow, mul_one, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (mul_nonneg hC₀_nn hnR_nn)]
  have hdom : ∀ᵐ ω ∂(e.law : Measure Noise),
      ‖negExcess ω‖ ≤ ((fun _ : Noise => C₀ * nR) + X) ω := by
    refine ae_of_all _ fun ω => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    change negExcess ω ≤ C₀ * nR + max (negExcess ω - C₀ * nR) 0
    linarith [le_max_left (negExcess ω - C₀ * nR) 0]
  have hbound : eLpNorm negExcess (ENNReal.ofReal p) (e.law : Measure Noise) ≤
      ENNReal.ofReal (C * (nR + p)) := by
    have h1 := eLpNorm_mono_ae_real (p := ENNReal.ofReal p) hmeas_R.aestronglyMeasurable hdom
    have h2 : eLpNorm ((fun _ : Noise => C₀ * nR) + X) (ENNReal.ofReal p) (e.law : Measure Noise) ≤
        eLpNorm (fun _ : Noise => C₀ * nR) (ENNReal.ofReal p) (e.law : Measure Noise) +
          eLpNorm X (ENNReal.ofReal p) (e.law : Measure Noise) :=
      eLpNorm_add_le hp_enn
    have h3 : ENNReal.ofReal (C₀ * nR) + ENNReal.ofReal (2 * 1 / c * p * 1) ≤
        ENNReal.ofReal (C * (nR + p)) := by
      rw [← ENNReal.ofReal_add (mul_nonneg hC₀_nn hnR_nn) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hC₀_le : C₀ ≤ C := le_max_left _ _
      have h2c_le : 2 / c ≤ C := le_max_right _ _
      have hterm1 : C₀ * nR ≤ C * nR := mul_le_mul_of_nonneg_right hC₀_le hnR_nn
      have hterm2 : 2 * 1 / c * p * 1 ≤ C * p := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_right h2c_le hp_pos.le
      linarith
    exact (h1.trans h2).trans ((add_le_add hconst_lp.le hX_lp.2.1).trans h3)
  exact LAT04.integrable_rpow_and_norm_le_of_eLpNorm_le hmeas_R.aestronglyMeasurable hp
    (by positivity) hbound

/-- Specialization of `point_lower_moment_crude` to the origin `src = (0, 0)`, giving the bound
`r_p(z) ≤ C (n + p)` for `R(z) = (f(z) - G(0, z))_+` in every direction (`ksz.tex:740-742`). -/
theorem point_lower_moment_crude_zero {b : Boundary} {r : Rule} (J : TiltWindow b r) :
    ∃ C > 0,
      ∀ (e : Environment) (i j : ℕ) (p : ℝ), 1 ≤ p →
        let negExcess := fun ω : Noise =>
          max (J.shape (i : ℝ) (j : ℝ) - height r ω (0, 0) (i + j) i) 0
        MemLp negExcess (ENNReal.ofReal p) (e.law : Measure Noise) ∧
        eLpNorm negExcess (ENNReal.ofReal p) (e.law : Measure Noise) ≤
          ENNReal.ofReal (C * ((i : ℝ) + (j : ℝ) + p)) ∧
        Integrable (fun ω => |negExcess ω| ^ p) (e.law : Measure Noise) ∧
        (∫ ω, |negExcess ω| ^ p ∂(e.law : Measure Noise)) ^ (1 / p) ≤
          C * ((i : ℝ) + (j : ℝ) + p) := by
  obtain ⟨C, hC, hmain⟩ := point_lower_moment_crude J
  exact ⟨C, hC, fun e i j p hp => hmain e (0, 0) i j p hp⟩

end KSZ.Work.LAT06

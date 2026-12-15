import KSZ.Work.LAT04
import KSZ.Work.LAT06
import KSZ.Work.LAT07

/-!
# Stopped recursion and interior point estimate (§4.1, `LAT-08`)

Closes the late-cut restart recursion (`ksz.tex:783-803`, eq. `(point)`) throughout any closed set
`K` contained in the open velocity range `(b.velocity J.hi, b.velocity J.lo)` for general
`J : TiltWindow b r` and `IN01.Source`.

Proof route (documented in `docs/proof-routes/LAT-08.md`):
1. **Minkowski allowance reduction (`excess_allowance_step`)**: subtract the deterministic allowance
   `D * p * n^(1/3)` with `D = C / (1 - q^(1/3))` and take positive parts
   `e_p(z) = max (r_p(z) - D * p * (z.1 + z.2)^(1/3)) 0`. Minkowski in `L^p(μ)` reduces the
   nonlinear restart inequality `r_p(z) ≤ C p n^(1/3) + (E[r_p(W)^p])^(1/p)` to the linear
   subharmonic inequality `e_p(z)^p ≤ E[e_p(W)^p]`.
2. **Deterministic geometric size shrinkage (`sizeAt`, `stopTime`)**: along the transition sizes
   `n_{k+1} = n_k - ⌊lam * n_k⌋₊`, the sizes strictly decrease and satisfy
   `n_j ≤ q^(j - k) * n_k` with `q = 1 - lam / 2 < 1` before reaching bounded size `< n₀`.
3. **Finite-sum stopped recursion and first-exit bound**: propagate surviving mass `surv k` and
   first-exit mass `exitMass k` across the finitely supported layer sets `layerSet n_k` using the
   marginal kernels `LAT07.nextSiteKernel J lam e`. Tracking the defect between `surv k` and the
   no-big-jump mass `good k` with transition thresholds `θ_{j,k} = c₂ (n_j / n_k)^(1/6)` proves
   the first-exit union bound `P_exit(j) ≤ ∑_{k < j} P_bigJump(j, k)` without constructing an
   infinite product path space. Each transition is bounded by `C exp(-c √(n_j n_k))` via
   `LAT07.restart`'s uniform landing tail, summing to `C' exp(-c' n_j)`.
4. **Disjoint `p`-th moment exit costs**: apply `LAT06.point_lower_moment_crude_zero` at bounded
   size and outside `K₁`, sum the disjoint `p`-th moment costs BEFORE taking the `p`-th root,
   combine with `LAT06.point_upper_moment_subinterval` for the opposite sign, and extend to
   arbitrary sources via translation invariance (`point_moment`, `point_moment_from`).
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal Classical
open KSZ.Model

noncomputable section

namespace KSZ.Work.LAT08

private local instance : IsProbabilityMeasure Boundary.uniform where
  measure_univ := by
    rw [Boundary.uniform, Measure.restrict_apply_univ, Real.volume_Ioo]
    simp

/-! ## Section 1: Minkowski excess-allowance reduction -/

private theorem eLpNorm_eq_ofReal_integral_rpow_of_support {μ : Measure (ℕ × ℕ)}
    [IsProbabilityMeasure μ] {S : Finset (ℕ × ℕ)} (hsupp : μ (S : Set (ℕ × ℕ))ᶜ = 0)
    {f : ℕ × ℕ → ℝ} (hnn : ∀ w, 0 ≤ f w) {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm f (ENNReal.ofReal p) μ = ENNReal.ofReal ((∫ w, (f w) ^ p ∂μ) ^ (1 / p)) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have haeS : ∀ᵐ w ∂μ, w ∈ (S : Set (ℕ × ℕ)) := by
    have := compl_mem_ae_iff.mpr hsupp; rwa [compl_compl] at this
  have hint : Integrable (fun w => (f w) ^ p) μ := by
    by_cases hSne : S.Nonempty
    · let M : ℝ := Finset.sup' S hSne (fun w => |(f w) ^ p|)
      refine Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable M ?_
      filter_upwards [haeS] with w hw
      rw [Real.norm_eq_abs]
      exact Finset.le_sup' (f := fun w => |(f w) ^ p|) hw
    · rw [Finset.not_nonempty_iff_eq_empty] at hSne
      subst hSne
      have h0 : μ Set.univ = 0 := by simp at hsupp
      have h1 : μ Set.univ = 1 := measure_univ
      exact absurd (h0.symm.trans h1) zero_ne_one
  rw [eLpNorm_eq_eLpNorm' hp0 hp_top Measurable.of_discrete.aestronglyMeasurable,
    eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp_pos.le]
  have hl : (∫⁻ w, ‖f w‖ₑ ^ p ∂μ) = ENNReal.ofReal (∫ w, (f w) ^ p ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun w => Real.rpow_nonneg (hnn w) p)]
    refine lintegral_congr fun w => ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnn w),
      ENNReal.ofReal_rpow_of_nonneg (hnn w) hp_pos.le]
  rw [hl, ENNReal.ofReal_rpow_of_nonneg
    (integral_nonneg fun w => Real.rpow_nonneg (hnn w) p) (by positivity)]

/-- **Minkowski allowance reduction**: subtracting the deterministic allowance `D p n^(1/3)` with
`D (1 - q^(1/3)) ≥ C` from a nonlinear restart inequality `r(z) ≤ C p n^(1/3) + (E[r(W)^p])^(1/p)`
with `m ≤ q n` yields the linear subharmonic inequality
`(r(z) - D p n^(1/3))_+^p ≤ E[(r(W) - D p m^(1/3))_+^p]` for every finite real `p ≥ 1`. -/
theorem excess_allowance_step {μ : Measure (ℕ × ℕ)} [IsProbabilityMeasure μ]
    {S : Finset (ℕ × ℕ)} (hsupp : μ (S : Set (ℕ × ℕ))ᶜ = 0)
    {n m : ℕ} (hlayer : ∀ w ∈ S, w.1 + w.2 = m)
    {r : ℕ × ℕ → ℝ} (hr_nn : ∀ w, 0 ≤ r w)
    {C D q p : ℝ} (_hC : 0 ≤ C) (hD : 0 ≤ D) (hq_nn : 0 ≤ q) (hp : 1 ≤ p)
    (hm_le : (m : ℝ) ≤ q * (n : ℝ))
    (hallow : C + D * q ^ (1 / 3 : ℝ) ≤ D)
    {z : ℕ × ℕ} (hz : z.1 + z.2 = n)
    (hrec : r z ≤ C * p * (n : ℝ) ^ (1 / 3 : ℝ) + (∫ w, (r w) ^ p ∂μ) ^ (1 / p)) :
    let e : ℕ × ℕ → ℝ := fun w => max (r w - D * p * ((w.1 + w.2 : ℕ) : ℝ) ^ (1 / 3 : ℝ)) 0
    (e z) ^ p ≤ ∫ w, (e w) ^ p ∂μ := by
  intro e
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hp_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  let A : ℝ := D * p * (m : ℝ) ^ (1 / 3 : ℝ)
  have hA_nn : 0 ≤ A := by dsimp [A]; positivity
  have haeS : ∀ᵐ w ∂μ, w ∈ (S : Set (ℕ × ℕ)) := by
    have := compl_mem_ae_iff.mpr hsupp; rwa [compl_compl] at this
  have hdom : ∀ᵐ w ∂μ, ‖r w‖ ≤ (e + fun _ : ℕ × ℕ => A) w := by
    filter_upwards [haeS] with w hw
    rw [Real.norm_of_nonneg (hr_nn w)]
    change r w ≤ max (r w - D * p * ((w.1 + w.2 : ℕ) : ℝ) ^ (1 / 3 : ℝ)) 0 + A
    rw [hlayer w hw]
    dsimp [A]
    linarith [le_max_left (r w - D * p * (m : ℝ) ^ (1 / 3 : ℝ)) 0]
  have hmink : (∫ w, (r w) ^ p ∂μ) ^ (1 / p) ≤ (∫ w, (e w) ^ p ∂μ) ^ (1 / p) + A := by
    have h1 := eLpNorm_mono_ae_real (p := ENNReal.ofReal p)
      Measurable.of_discrete.aestronglyMeasurable hdom
    have h2 : eLpNorm (e + fun _ => A) (ENNReal.ofReal p) μ ≤
        eLpNorm e (ENNReal.ofReal p) μ + eLpNorm (fun _ : ℕ × ℕ => A) (ENNReal.ofReal p) μ :=
      eLpNorm_add_le hp_enn
    have hconst : eLpNorm (fun _ : ℕ × ℕ => A) (ENNReal.ofReal p) μ = ENNReal.ofReal A := by
      rw [eLpNorm_const A hp0 (IsProbabilityMeasure.ne_zero μ), measure_univ, ENNReal.one_rpow,
        mul_one, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hA_nn]
    have h3 := h1.trans (h2.trans_eq (congrArg (eLpNorm e (ENNReal.ofReal p) μ + ·) hconst))
    rw [eLpNorm_eq_ofReal_integral_rpow_of_support hsupp hr_nn hp,
      eLpNorm_eq_ofReal_integral_rpow_of_support hsupp (fun _ => le_max_right _ _) hp,
      ← ENNReal.ofReal_add (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (le_max_right _ _) p) _) hA_nn]
      at h3
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg
      (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (le_max_right _ _) p) _) hA_nn)).mp h3
  have hm13 : (m : ℝ) ^ (1 / 3 : ℝ) ≤ q ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := by
    calc
      (m : ℝ) ^ (1 / 3 : ℝ) ≤ (q * (n : ℝ)) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg m) hm_le (by norm_num)
      _ = q ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) :=
        Real.mul_rpow hq_nn (Nat.cast_nonneg n)
  have hbudget : C * p * (n : ℝ) ^ (1 / 3 : ℝ) + A ≤ D * p * (n : ℝ) ^ (1 / 3 : ℝ) := by
    have h1 : A ≤ D * q ^ (1 / 3 : ℝ) * p * (n : ℝ) ^ (1 / 3 : ℝ) := by
      calc
        A = D * p * (m : ℝ) ^ (1 / 3 : ℝ) := rfl
        _ ≤ D * p * (q ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hm13 (by positivity)
        _ = D * q ^ (1 / 3 : ℝ) * p * (n : ℝ) ^ (1 / 3 : ℝ) := by ring
    have h2 : (C + D * q ^ (1 / 3 : ℝ)) * (p * (n : ℝ) ^ (1 / 3 : ℝ)) ≤
        D * (p * (n : ℝ) ^ (1 / 3 : ℝ)) :=
      mul_le_mul_of_nonneg_right hallow (by positivity)
    linarith
  have hez_le : e z ≤ (∫ w, (e w) ^ p ∂μ) ^ (1 / p) := by
    dsimp [e]
    rw [hz]
    exact max_le (by linarith)
      (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (le_max_right _ _) p) _)
  have hpow := Real.rpow_le_rpow (le_max_right _ _) hez_le hp_pos.le
  rw [← Real.rpow_mul (integral_nonneg fun _ => Real.rpow_nonneg (le_max_right _ _) p),
    one_div_mul_cancel hp_pos.ne', Real.rpow_one] at hpow
  exact hpow

/-! ## Section 2: Deterministic size sequence and geometric shrinkage -/

/-- One late-cut size step `n ↦ n - ⌊lam * n⌋₊`. -/
def stepSize (lam : ℝ) (n : ℕ) : ℕ := n - Nat.floor (lam * (n : ℝ))

/-- Deterministic size sequence `n_k` along the late-cut recursion starting from `n`. -/
def sizeAt (lam : ℝ) (n : ℕ) : ℕ → ℕ
  | 0 => n
  | k + 1 => stepSize lam (sizeAt lam n k)

private theorem sizeAt_step_lt {lam : ℝ} {n₀ : ℕ}
    (hstep : ∀ m, n₀ ≤ m → 1 ≤ Nat.floor (lam * (m : ℝ)))
    {n k : ℕ} (hge : n₀ ≤ sizeAt lam n k) :
    sizeAt lam n (k + 1) < sizeAt lam n k := by
  have hh := hstep (sizeAt lam n k) hge
  have hm_pos : 0 < sizeAt lam n k := by
    have : 1 ≤ sizeAt lam n k := by
      by_cases h0 : sizeAt lam n k = 0
      · rw [h0, Nat.cast_zero, mul_zero, Nat.floor_zero] at hh; omega
      · omega
    omega
  simp only [sizeAt, stepSize]
  omega

private theorem exists_sizeAt_lt {lam : ℝ} {n₀ : ℕ}
    (hstep : ∀ m, n₀ ≤ m → 1 ≤ Nat.floor (lam * (m : ℝ))) (n : ℕ) :
    ∃ k : ℕ, sizeAt lam n k < n₀ := by
  by_contra hall
  push Not at hall
  have hle : ∀ k : ℕ, sizeAt lam n k + k ≤ n := by
    intro k
    induction k with
    | zero => simp [sizeAt]
    | succ k ih =>
      have hlt := sizeAt_step_lt hstep (hall k)
      omega
  have := hle (n + 1)
  omega

/-- Deterministic bounded-size stopping step `T = min {k | n_k < n₀}`. -/
private def stopTime (lam : ℝ) (n₀ n : ℕ)
    (hstep : ∀ m, n₀ ≤ m → 1 ≤ Nat.floor (lam * (m : ℝ))) : ℕ :=
  Nat.find (exists_sizeAt_lt hstep n)

private theorem sizeAt_ge_of_lt_stopTime {lam : ℝ} {n₀ n : ℕ}
    (hstep : ∀ m, n₀ ≤ m → 1 ≤ Nat.floor (lam * (m : ℝ)))
    {k : ℕ} (hk : k < stopTime lam n₀ n hstep) :
    n₀ ≤ sizeAt lam n k := by
  have hnot := Nat.find_min (exists_sizeAt_lt hstep n) hk
  omega

private theorem sizeAt_stopTime_lt {lam : ℝ} {n₀ n : ℕ}
    (hstep : ∀ m, n₀ ≤ m → 1 ≤ Nat.floor (lam * (m : ℝ))) :
    sizeAt lam n (stopTime lam n₀ n hstep) < n₀ :=
  Nat.find_spec (exists_sizeAt_lt hstep n)

private theorem sizeAt_strictAnti {lam : ℝ} {n₀ n : ℕ}
    (hstep : ∀ m, n₀ ≤ m → 1 ≤ Nat.floor (lam * (m : ℝ)))
    {k₁ k₂ : ℕ} (h12 : k₁ < k₂) (h2 : k₂ ≤ stopTime lam n₀ n hstep) :
    sizeAt lam n k₂ < sizeAt lam n k₁ := by
  induction k₂ with
  | zero => omega
  | succ k₂ ih =>
    have hlt := sizeAt_step_lt hstep (sizeAt_ge_of_lt_stopTime (n := n) (k := k₂) hstep (by omega))
    by_cases heq : k₁ = k₂
    · subst heq; exact hlt
    · exact hlt.trans (ih (by omega) (by omega))

private theorem sizeAt_geom_le {lam q : ℝ} {n₀ n : ℕ}
    (hstep : ∀ m, n₀ ≤ m → 1 ≤ Nat.floor (lam * (m : ℝ)))
    (hq_nn : 0 ≤ q)
    (hshrink : ∀ m, n₀ ≤ m → (stepSize lam m : ℝ) ≤ q * (m : ℝ))
    {k j : ℕ} (hkj : k ≤ j) (hj : j ≤ stopTime lam n₀ n hstep) :
    (sizeAt lam n j : ℝ) ≤ q ^ (j - k) * (sizeAt lam n k : ℝ) := by
  induction j with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; simp
  | succ j ih =>
    by_cases hkj' : k = j + 1
    · subst hkj'; simp
    · have hle : k ≤ j := by omega
      have hge := sizeAt_ge_of_lt_stopTime hstep (by omega : j < stopTime lam n₀ n hstep)
      have h1 : (sizeAt lam n (j + 1) : ℝ) ≤ q * (sizeAt lam n j : ℝ) := hshrink _ hge
      have h2 := ih hle (by omega)
      have hsub : j + 1 - k = (j - k) + 1 := by omega
      rw [hsub, pow_succ]
      calc
        (sizeAt lam n (j + 1) : ℝ) ≤ q * (sizeAt lam n j : ℝ) := h1
        _ ≤ q * (q ^ (j - k) * (sizeAt lam n k : ℝ)) := mul_le_mul_of_nonneg_left h2 hq_nn
        _ = q ^ (j - k) * q * (sizeAt lam n k : ℝ) := by ring

private theorem sizeAt_pos_of_le_stopTime {lam : ℝ} {n₀ n : ℕ}
    (hstep : ∀ m, n₀ ≤ m → 1 ≤ Nat.floor (lam * (m : ℝ)))
    (hpos_step : ∀ m, n₀ ≤ m → 1 ≤ stepSize lam m)
    (hn : 1 ≤ n) {k : ℕ} (hk : k ≤ stopTime lam n₀ n hstep) :
    1 ≤ sizeAt lam n k := by
  cases k with
  | zero => exact hn
  | succ k => exact hpos_step _ (sizeAt_ge_of_lt_stopTime hstep (by omega))

/-! ## Section 3: Finite-sum stopped Markov chain and first-exit probability bound -/

/-- All reachable sites on layer `m`: `{(k, m - k) | 0 ≤ k ≤ m}`. -/
private def layerSet (m : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (m + 1)).image (fun k : ℕ => (k, m - k))

private theorem mem_layerSet_iff (m : ℕ) (w : ℕ × ℕ) :
    w ∈ layerSet m ↔ w.1 + w.2 = m := by
  simp only [layerSet, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩; omega
  · intro h; refine ⟨w.1, by omega, Prod.ext rfl (by dsimp; omega)⟩

/-- Surviving mass distribution at step `k` of the stopped chain inside `K₁`. -/
private def survMass (K₁ : Set ℝ) (W : (ℕ × ℕ) → (ℕ × ℕ) → ℝ) (sz : ℕ → ℕ) (z₀ : ℕ × ℕ) :
    ℕ → (ℕ × ℕ) → ℝ
  | 0, w => if w = z₀ ∧ (z₀.1 : ℝ) / (sz 0 : ℝ) ∈ K₁ then 1 else 0
  | k + 1, w =>
    if w ∈ layerSet (sz (k + 1)) ∧ (w.1 : ℝ) / (sz (k + 1) : ℝ) ∈ K₁ then
      ∑ z ∈ layerSet (sz k), survMass K₁ W sz z₀ k z * W z w
    else 0

/-- First-exit mass distribution upon leaving `K₁` at step `k`. -/
private def exitMass (K₁ : Set ℝ) (W : (ℕ × ℕ) → (ℕ × ℕ) → ℝ) (sz : ℕ → ℕ) (z₀ : ℕ × ℕ) :
    ℕ → (ℕ × ℕ) → ℝ
  | 0, _ => 0
  | k + 1, w =>
    if w ∈ layerSet (sz (k + 1)) ∧ (w.1 : ℝ) / (sz (k + 1) : ℝ) ∉ K₁ then
      ∑ z ∈ layerSet (sz k), survMass K₁ W sz z₀ k z * W z w
    else 0

/-- Good surviving mass: mass that stays in `K₁` and makes no direction jump exceeding `θ r` at any
transition `r < k`. -/
private def goodMass (K₁ : Set ℝ) (W : (ℕ × ℕ) → (ℕ × ℕ) → ℝ) (sz : ℕ → ℕ) (z₀ : ℕ × ℕ)
    (θ : ℕ → ℝ) : ℕ → (ℕ × ℕ) → ℝ
  | 0, w => survMass K₁ W sz z₀ 0 w
  | k + 1, w =>
    if w ∈ layerSet (sz (k + 1)) ∧ (w.1 : ℝ) / (sz (k + 1) : ℝ) ∈ K₁ then
      ∑ z ∈ layerSet (sz k),
        if |(w.1 : ℝ) / (sz (k + 1) : ℝ) - (z.1 : ℝ) / (sz k : ℝ)| ≤ θ k then
          goodMass K₁ W sz z₀ θ k z * W z w
        else 0
    else 0

private theorem survMass_nonneg {K₁ : Set ℝ} {W : (ℕ × ℕ) → (ℕ × ℕ) → ℝ}
    (hW : ∀ z w, 0 ≤ W z w) (sz : ℕ → ℕ) (z₀ : ℕ × ℕ) (k : ℕ) (w : ℕ × ℕ) :
    0 ≤ survMass K₁ W sz z₀ k w := by
  induction k generalizing w with
  | zero => simp only [survMass]; split_ifs <;> norm_num
  | succ k ih =>
    simp only [survMass]
    split_ifs
    · exact Finset.sum_nonneg fun z _ => mul_nonneg (ih z) (hW z w)
    · exact le_rfl

private theorem exitMass_nonneg {K₁ : Set ℝ} {W : (ℕ × ℕ) → (ℕ × ℕ) → ℝ}
    (hW : ∀ z w, 0 ≤ W z w) (sz : ℕ → ℕ) (z₀ : ℕ × ℕ) (k : ℕ) (w : ℕ × ℕ) :
    0 ≤ exitMass K₁ W sz z₀ k w := by
  cases k with
  | zero => exact le_rfl
  | succ k =>
    simp only [exitMass]
    split_ifs
    · exact Finset.sum_nonneg fun z _ => mul_nonneg (survMass_nonneg hW sz z₀ k z) (hW z w)
    · exact le_rfl

private theorem survMass_mem_K₁ {K₁ : Set ℝ} {W : (ℕ × ℕ) → (ℕ × ℕ) → ℝ} (sz : ℕ → ℕ)
    {z₀ : ℕ × ℕ} (hz₀ : z₀ ∈ layerSet (sz 0)) {k : ℕ} {w : ℕ × ℕ}
    (hne : survMass K₁ W sz z₀ k w ≠ 0) :
    w ∈ layerSet (sz k) ∧ (w.1 : ℝ) / (sz k : ℝ) ∈ K₁ := by
  cases k with
  | zero =>
    simp only [survMass] at hne
    by_cases h : w = z₀ ∧ (z₀.1 : ℝ) / (sz 0 : ℝ) ∈ K₁
    · exact ⟨h.1 ▸ hz₀, h.1 ▸ h.2⟩
    · rw [ite_eq_right h] at hne; exact (hne rfl).elim
  | succ k =>
    simp only [survMass] at hne
    by_cases h : w ∈ layerSet (sz (k + 1)) ∧ (w.1 : ℝ) / (sz (k + 1) : ℝ) ∈ K₁
    · exact h
    · rw [ite_eq_right h] at hne; exact (hne rfl).elim

private theorem sum_survMass_le_one {K₁ : Set ℝ} {W : (ℕ × ℕ) → (ℕ × ℕ) → ℝ}
    (hW : ∀ z w, 0 ≤ W z w) (sz : ℕ → ℕ) {z₀ : ℕ × ℕ} (hz₀ : z₀ ∈ layerSet (sz 0)) {T : ℕ}
    (hnorm : ∀ k < T, ∀ z ∈ layerSet (sz k), (z.1 : ℝ) / (sz k : ℝ) ∈ K₁ →
      ∑ w ∈ layerSet (sz (k + 1)), W z w ≤ 1)
    {k : ℕ} (hk : k ≤ T) :
    ∑ z ∈ layerSet (sz k), survMass K₁ W sz z₀ k z ≤ 1 := by
  induction k with
  | zero =>
    rw [Finset.sum_eq_single z₀]
    · simp only [survMass]; split_ifs <;> norm_num
    · intro w _ hw; simp only [survMass]; rw [ite_eq_right fun h => hw h.1]
    · intro h; exact (h hz₀).elim
  | succ k ih =>
    have hstep : ∑ w ∈ layerSet (sz (k + 1)), survMass K₁ W sz z₀ (k + 1) w ≤
        ∑ w ∈ layerSet (sz (k + 1)), ∑ z ∈ layerSet (sz k), survMass K₁ W sz z₀ k z * W z w := by
      refine Finset.sum_le_sum fun w hw => ?_
      simp only [survMass]
      split_ifs
      · exact le_rfl
      · exact Finset.sum_nonneg fun z _ => mul_nonneg (survMass_nonneg hW sz z₀ k z) (hW z w)
    refine hstep.trans ?_
    rw [Finset.sum_comm]
    have hinner : ∑ z ∈ layerSet (sz k), ∑ w ∈ layerSet (sz (k + 1)), survMass K₁ W sz z₀ k z * W z w ≤
        ∑ z ∈ layerSet (sz k), survMass K₁ W sz z₀ k z := by
      refine Finset.sum_le_sum fun z hz => ?_
      rw [← Finset.mul_sum]
      by_cases h0 : survMass K₁ W sz z₀ k z = 0
      · rw [h0, zero_mul]
      · have hzK := (survMass_mem_K₁ sz hz₀ h0).2
        exact mul_le_of_le_one_right (survMass_nonneg hW sz z₀ k z) (hnorm k (by omega) z hz hzK)
    exact hinner.trans (ih (by omega))

/-- Linear subharmonic telescoping along the finite stopped chain up to step `j ≤ T`. -/
private theorem subharmonic_stopped_sum {K₁ : Set ℝ} {W : (ℕ × ℕ) → (ℕ × ℕ) → ℝ}
    (hW : ∀ z w, 0 ≤ W z w) (sz : ℕ → ℕ) {z₀ : ℕ × ℕ} (hz₀ : z₀ ∈ layerSet (sz 0))
    (hz₀_K : (z₀.1 : ℝ) / (sz 0 : ℝ) ∈ K₁) {T : ℕ}
    {Φ : (ℕ × ℕ) → ℝ}
    (hsub : ∀ k < T, ∀ z ∈ layerSet (sz k), (z.1 : ℝ) / (sz k : ℝ) ∈ K₁ →
      Φ z ≤ ∑ w ∈ layerSet (sz (k + 1)), W z w * Φ w)
    {j : ℕ} (hj : j ≤ T) :
    Φ z₀ ≤ (∑ l ∈ Finset.Icc 1 j, ∑ w ∈ layerSet (sz l), exitMass K₁ W sz z₀ l w * Φ w) +
      ∑ w ∈ layerSet (sz j), survMass K₁ W sz z₀ j w * Φ w := by
  induction j with
  | zero =>
    simp only [Finset.Icc_eq_empty (by omega : ¬(1 ≤ 0)), Finset.sum_empty, zero_add]
    rw [Finset.sum_eq_single z₀]
    · simp only [survMass, true_and]; rw [ite_eq_left hz₀_K, one_mul]
    · intro w _ hw; simp only [survMass]; rw [ite_eq_right fun h => hw h.1, zero_mul]
    · intro h; exact (h hz₀).elim
  | succ j ih =>
    have hstep : ∑ z ∈ layerSet (sz j), survMass K₁ W sz z₀ j z * Φ z ≤
        (∑ w ∈ layerSet (sz (j + 1)), exitMass K₁ W sz z₀ (j + 1) w * Φ w) +
        (∑ w ∈ layerSet (sz (j + 1)), survMass K₁ W sz z₀ (j + 1) w * Φ w) := by
      have h1 : ∑ z ∈ layerSet (sz j), survMass K₁ W sz z₀ j z * Φ z ≤
          ∑ z ∈ layerSet (sz j), survMass K₁ W sz z₀ j z *
            (∑ w ∈ layerSet (sz (j + 1)), W z w * Φ w) := by
        refine Finset.sum_le_sum fun z hz => ?_
        by_cases h0 : survMass K₁ W sz z₀ j z = 0
        · rw [h0, zero_mul, zero_mul]
        · have hzK := (survMass_mem_K₁ sz hz₀ h0).2
          exact mul_le_mul_of_nonneg_left (hsub j (by omega) z hz hzK)
            (survMass_nonneg hW sz z₀ j z)
      refine h1.trans_eq ?_
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w hw => ?_
      have hpart : exitMass K₁ W sz z₀ (j + 1) w + survMass K₁ W sz z₀ (j + 1) w =
          ∑ z ∈ layerSet (sz j), survMass K₁ W sz z₀ j z * W z w := by
        simp only [exitMass, survMass]
        by_cases hwK : (w.1 : ℝ) / (sz (j + 1) : ℝ) ∈ K₁
        · rw [ite_eq_right (fun h => h.2 hwK), ite_eq_left ⟨hw, hwK⟩, zero_add]
        · rw [ite_eq_left ⟨hw, hwK⟩, ite_eq_right (fun h => hwK h.2), add_zero]
      rw [← add_mul, hpart, Finset.sum_mul]
      refine Finset.sum_congr rfl fun z _ => by ring
    have hIcc : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
      ext l; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    have hih := ih (by omega)
    linarith

private theorem goodMass_bounds {K₁ : Set ℝ} {W : (ℕ × ℕ) → (ℕ × ℕ) → ℝ}
    (hW : ∀ z w, 0 ≤ W z w) (sz : ℕ → ℕ) (z₀ : ℕ × ℕ)
    (θ : ℕ → ℝ) (k : ℕ) (w : ℕ × ℕ) :
    0 ≤ goodMass K₁ W sz z₀ θ k w ∧ goodMass K₁ W sz z₀ θ k w ≤ survMass K₁ W sz z₀ k w := by
  induction k generalizing w with
  | zero => exact ⟨survMass_nonneg hW sz z₀ 0 w, le_rfl⟩
  | succ k ih =>
    simp only [goodMass, survMass]
    split_ifs
    · constructor
      · refine Finset.sum_nonneg fun z _ => ?_
        split_ifs
        · exact mul_nonneg (ih z).1 (hW z w)
        · exact le_rfl
      · refine Finset.sum_le_sum fun z _ => ?_
        split_ifs
        · exact mul_le_mul_of_nonneg_right (ih z).2 (hW z w)
        · exact mul_nonneg (survMass_nonneg hW sz z₀ k z) (hW z w)
    · exact ⟨le_rfl, le_rfl⟩

private theorem goodMass_dist_le {K₁ : Set ℝ} {W : (ℕ × ℕ) → (ℕ × ℕ) → ℝ}
    (hW : ∀ z w, 0 ≤ W z w) (sz : ℕ → ℕ) (z₀ : ℕ × ℕ) (θ : ℕ → ℝ) (k : ℕ) (w : ℕ × ℕ)
    (hpos : 0 < goodMass K₁ W sz z₀ θ k w) :
    |(w.1 : ℝ) / (sz k : ℝ) - (z₀.1 : ℝ) / (sz 0 : ℝ)| ≤ ∑ r ∈ Finset.range k, θ r := by
  induction k generalizing w with
  | zero =>
    simp only [goodMass, survMass] at hpos
    by_cases h : w = z₀ ∧ (z₀.1 : ℝ) / (sz 0 : ℝ) ∈ K₁
    · rw [h.1, sub_self, abs_zero]; simp
    · rw [ite_eq_right h] at hpos; linarith
  | succ k ih =>
    simp only [goodMass] at hpos
    by_cases hw : w ∈ layerSet (sz (k + 1)) ∧ (w.1 : ℝ) / (sz (k + 1) : ℝ) ∈ K₁
    · rw [ite_eq_left hw] at hpos
      have hex : ∃ z ∈ layerSet (sz k),
          |(w.1 : ℝ) / (sz (k + 1) : ℝ) - (z.1 : ℝ) / (sz k : ℝ)| ≤ θ k ∧
          0 < goodMass K₁ W sz z₀ θ k z := by
        by_contra hall
        push Not at hall
        have hsum0 : (∑ z ∈ layerSet (sz k),
            if |(w.1 : ℝ) / (sz (k + 1) : ℝ) - (z.1 : ℝ) / (sz k : ℝ)| ≤ θ k then
              goodMass K₁ W sz z₀ θ k z * W z w
            else 0) = 0 := by
          refine Finset.sum_eq_zero fun z hz => ?_
          split_ifs with hle
          · have hgz0 : goodMass K₁ W sz z₀ θ k z = 0 :=
              le_antisymm (hall z hz hle) (goodMass_bounds hW sz z₀ θ k z).1
            rw [hgz0, zero_mul]
          · rfl
        linarith
      rcases hex with ⟨z, _, hstep, hgz⟩
      rw [Finset.sum_range_succ]
      have htri := abs_sub_le ((w.1 : ℝ) / (sz (k + 1) : ℝ)) ((z.1 : ℝ) / (sz k : ℝ))
        ((z₀.1 : ℝ) / (sz 0 : ℝ))
      linarith [ih z hgz]
    · rw [ite_eq_right hw] at hpos; linarith

/-- Defect between `survMass k` and `goodMass k` is bounded by the sum of one-step big-jump
probabilities `∑ r < k, bigJump r`. -/
private theorem sum_surv_sub_good_le {K₁ : Set ℝ} {W : (ℕ × ℕ) → (ℕ × ℕ) → ℝ}
    (hW : ∀ z w, 0 ≤ W z w) (sz : ℕ → ℕ) {z₀ : ℕ × ℕ} (hz₀ : z₀ ∈ layerSet (sz 0)) {T : ℕ}
    (hnorm : ∀ k < T, ∀ z ∈ layerSet (sz k), (z.1 : ℝ) / (sz k : ℝ) ∈ K₁ →
      ∑ w ∈ layerSet (sz (k + 1)), W z w ≤ 1)
    (θ : ℕ → ℝ) {k : ℕ} (hk : k ≤ T) :
    ∑ z ∈ layerSet (sz k), (survMass K₁ W sz z₀ k z - goodMass K₁ W sz z₀ θ k z) ≤
      ∑ r ∈ Finset.range k, ∑ z ∈ layerSet (sz r), survMass K₁ W sz z₀ r z *
        (∑ w ∈ layerSet (sz (r + 1)),
          if θ r < |(w.1 : ℝ) / (sz (r + 1) : ℝ) - (z.1 : ℝ) / (sz r : ℝ)| then W z w else 0) := by
  induction k with
  | zero => simp [goodMass]
  | succ k ih =>
    have hpt (w : ℕ × ℕ) :
        survMass K₁ W sz z₀ (k + 1) w - goodMass K₁ W sz z₀ θ (k + 1) w ≤
          (∑ z ∈ layerSet (sz k), (survMass K₁ W sz z₀ k z - goodMass K₁ W sz z₀ θ k z) * W z w) +
          (∑ z ∈ layerSet (sz k),
            if θ k < |(w.1 : ℝ) / (sz (k + 1) : ℝ) - (z.1 : ℝ) / (sz k : ℝ)| then
              survMass K₁ W sz z₀ k z * W z w
            else 0) := by
      simp only [survMass, goodMass]
      split_ifs with hw
      · rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun z _ => ?_
        by_cases hle : |(w.1 : ℝ) / (sz (k + 1) : ℝ) - (z.1 : ℝ) / (sz k : ℝ)| ≤ θ k
        · rw [ite_eq_left hle, ite_eq_right (not_lt.mpr hle)]; ring_nf; exact le_rfl
        · have hlt : θ k < |(w.1 : ℝ) / (sz (k + 1) : ℝ) - (z.1 : ℝ) / (sz k : ℝ)| := lt_of_not_ge hle
          rw [ite_eq_right hle, ite_eq_left hlt, sub_zero]
          have hnn : 0 ≤ (survMass K₁ W sz z₀ k z - goodMass K₁ W sz z₀ θ k z) * W z w :=
            mul_nonneg (sub_nonneg.mpr (goodMass_bounds hW sz z₀ θ k z).2) (hW z w)
          linarith
      · rw [sub_self]
        refine add_nonneg ?_ ?_
        · exact Finset.sum_nonneg fun z _ =>
            mul_nonneg (sub_nonneg.mpr (goodMass_bounds hW sz z₀ θ k z).2) (hW z w)
        · refine Finset.sum_nonneg fun z _ => ?_
          split_ifs
          · exact mul_nonneg (survMass_nonneg hW sz z₀ k z) (hW z w)
          · exact le_rfl
    have hsum := Finset.sum_le_sum fun w (_ : w ∈ layerSet (sz (k + 1))) => hpt w
    rw [Finset.sum_add_distrib, Finset.sum_comm] at hsum
    have hterm1 : (∑ z ∈ layerSet (sz k), ∑ w ∈ layerSet (sz (k + 1)),
          (survMass K₁ W sz z₀ k z - goodMass K₁ W sz z₀ θ k z) * W z w) ≤
        ∑ z ∈ layerSet (sz k), (survMass K₁ W sz z₀ k z - goodMass K₁ W sz z₀ θ k z) := by
      refine Finset.sum_le_sum fun z hz => ?_
      rw [← Finset.mul_sum]
      by_cases h0 : survMass K₁ W sz z₀ k z = 0
      · have hg0 : goodMass K₁ W sz z₀ θ k z = 0 := by
          have hb := goodMass_bounds (K₁ := K₁) hW sz z₀ θ k z; linarith
        rw [h0, hg0, sub_self, zero_mul]
      · have hzK := (survMass_mem_K₁ sz hz₀ h0).2
        exact mul_le_of_le_one_right (sub_nonneg.mpr (goodMass_bounds hW sz z₀ θ k z).2)
          (hnorm k (by omega) z hz hzK)
    have hterm2 : (∑ w ∈ layerSet (sz (k + 1)), ∑ z ∈ layerSet (sz k),
          if θ k < |(w.1 : ℝ) / (sz (k + 1) : ℝ) - (z.1 : ℝ) / (sz k : ℝ)| then
            survMass K₁ W sz z₀ k z * W z w
          else 0) =
        ∑ z ∈ layerSet (sz k), survMass K₁ W sz z₀ k z *
          (∑ w ∈ layerSet (sz (k + 1)),
            if θ k < |(w.1 : ℝ) / (sz (k + 1) : ℝ) - (z.1 : ℝ) / (sz k : ℝ)| then W z w else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      split_ifs <;> ring
    rw [Finset.sum_range_succ]
    linarith [ih (by omega)]

/-- **First-exit union bound**: if `z₀` is at distance `≥ d` from `K₁ᶜ` and `∑_{r < j} θ r < d`,
then the total probability of first exit at step `j` (`1 ≤ j ≤ T`) is at most the sum of the
`j` single-step big-jump probabilities `∑_{r < j} P_bigJump(r)`. -/
private theorem sum_exitMass_le_bigJump {K₁ : Set ℝ} {W : (ℕ × ℕ) → (ℕ × ℕ) → ℝ}
    (hW : ∀ z w, 0 ≤ W z w) (sz : ℕ → ℕ) {z₀ : ℕ × ℕ} (hz₀ : z₀ ∈ layerSet (sz 0)) {T : ℕ}
    (hnorm : ∀ k < T, ∀ z ∈ layerSet (sz k), (z.1 : ℝ) / (sz k : ℝ) ∈ K₁ →
      ∑ w ∈ layerSet (sz (k + 1)), W z w ≤ 1)
    {d : ℝ} (hsep : ∀ y : ℝ, y ∉ K₁ → d ≤ |y - (z₀.1 : ℝ) / (sz 0 : ℝ)|)
    {j : ℕ} (hj1 : 1 ≤ j) (hjT : j ≤ T)
    (θ : ℕ → ℝ) (hθ_sum : ∑ r ∈ Finset.range j, θ r < d) :
    ∑ w ∈ layerSet (sz j), exitMass K₁ W sz z₀ j w ≤
      ∑ r ∈ Finset.range j, ∑ z ∈ layerSet (sz r), survMass K₁ W sz z₀ r z *
        (∑ w ∈ layerSet (sz (r + 1)),
          if θ r < |(w.1 : ℝ) / (sz (r + 1) : ℝ) - (z.1 : ℝ) / (sz r : ℝ)| then W z w else 0) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have hpt (w : ℕ × ℕ) (hw : w ∈ layerSet (sz (k + 1))) :
      exitMass K₁ W sz z₀ (k + 1) w ≤
        (∑ z ∈ layerSet (sz k), (survMass K₁ W sz z₀ k z - goodMass K₁ W sz z₀ θ k z) * W z w) +
        (∑ z ∈ layerSet (sz k),
          if θ k < |(w.1 : ℝ) / (sz (k + 1) : ℝ) - (z.1 : ℝ) / (sz k : ℝ)| then
            survMass K₁ W sz z₀ k z * W z w
          else 0) := by
    simp only [exitMass]
    split_ifs with hw_out
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun z _ => ?_
      by_cases hbig : θ k < |(w.1 : ℝ) / (sz (k + 1) : ℝ) - (z.1 : ℝ) / (sz k : ℝ)|
      · rw [ite_eq_left hbig]
        have hg_nn : 0 ≤ goodMass K₁ W sz z₀ θ k z * W z w :=
          mul_nonneg (goodMass_bounds hW sz z₀ θ k z).1 (hW z w)
        have hdiff_nn : 0 ≤ (survMass K₁ W sz z₀ k z - goodMass K₁ W sz z₀ θ k z) * W z w :=
          mul_nonneg (sub_nonneg.mpr (goodMass_bounds hW sz z₀ θ k z).2) (hW z w)
        linarith
      · rw [ite_eq_right hbig, add_zero]
        have hg0 : goodMass K₁ W sz z₀ θ k z = 0 := by
          by_contra hne
          have hpos : 0 < goodMass K₁ W sz z₀ θ k z :=
            lt_of_le_of_ne (goodMass_bounds hW sz z₀ θ k z).1 (Ne.symm hne)
          have hdist := goodMass_dist_le hW sz z₀ θ k z hpos
          have htri := abs_sub_le ((w.1 : ℝ) / (sz (k + 1) : ℝ)) ((z.1 : ℝ) / (sz k : ℝ))
            ((z₀.1 : ℝ) / (sz 0 : ℝ))
          have hsep_w := hsep _ hw_out.2
          rw [Finset.sum_range_succ] at hθ_sum
          linarith [not_lt.mp hbig]
        rw [hg0, sub_zero]
    · refine add_nonneg ?_ ?_
      · exact Finset.sum_nonneg fun z _ =>
          mul_nonneg (sub_nonneg.mpr (goodMass_bounds hW sz z₀ θ k z).2) (hW z w)
      · refine Finset.sum_nonneg fun z _ => ?_
        split_ifs
        · exact mul_nonneg (survMass_nonneg hW sz z₀ k z) (hW z w)
        · exact le_rfl
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, Finset.sum_comm] at hsum
  have hterm1 : (∑ z ∈ layerSet (sz k), ∑ w ∈ layerSet (sz (k + 1)),
        (survMass K₁ W sz z₀ k z - goodMass K₁ W sz z₀ θ k z) * W z w) ≤
      ∑ z ∈ layerSet (sz k), (survMass K₁ W sz z₀ k z - goodMass K₁ W sz z₀ θ k z) := by
    refine Finset.sum_le_sum fun z hz => ?_
    rw [← Finset.mul_sum]
    by_cases h0 : survMass K₁ W sz z₀ k z = 0
    · have hg0 : goodMass K₁ W sz z₀ θ k z = 0 := by
        have hb := goodMass_bounds (K₁ := K₁) hW sz z₀ θ k z; linarith
      rw [h0, hg0, sub_self, zero_mul]
    · have hzK := (survMass_mem_K₁ sz hz₀ h0).2
      exact mul_le_of_le_one_right (sub_nonneg.mpr (goodMass_bounds hW sz z₀ θ k z).2)
        (hnorm k (by omega) z hz hzK)
  have hterm2 : (∑ w ∈ layerSet (sz (k + 1)), ∑ z ∈ layerSet (sz k),
        if θ k < |(w.1 : ℝ) / (sz (k + 1) : ℝ) - (z.1 : ℝ) / (sz k : ℝ)| then
          survMass K₁ W sz z₀ k z * W z w
        else 0) =
      ∑ z ∈ layerSet (sz k), survMass K₁ W sz z₀ k z *
        (∑ w ∈ layerSet (sz (k + 1)),
          if θ k < |(w.1 : ℝ) / (sz (k + 1) : ℝ) - (z.1 : ℝ) / (sz k : ℝ)| then W z w else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs <;> ring
  rw [Finset.sum_range_succ]
  linarith [sum_surv_sub_good_le hW sz hz₀ hnorm θ (by omega : k ≤ T)]

/-! ## Section 4: Geometric summation helpers and main interior point moment theorems -/

private theorem geom_sum_exp_le {α : ℝ} (hα : 0 < α) (N : ℕ) :
    ∑ r ∈ Finset.range N, Real.exp (-α * (r : ℝ)) ≤ 1 / (1 - Real.exp (-α)) := by
  let x : ℝ := Real.exp (-α)
  have hx_pos : 0 < x := Real.exp_pos _
  have hx_lt1 : x < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)
  have hpow (r : ℕ) : Real.exp (-α * (r : ℝ)) = x ^ r := by
    dsimp [x]; rw [← Real.exp_nat_mul]; congr 1; ring
  simp_rw [hpow]
  rw [geom_sum_eq hx_lt1.ne]
  have hnum : 1 - x ^ N ≤ 1 := by linarith [pow_nonneg hx_pos.le N]
  have hden : 0 < 1 - x := sub_pos.mpr hx_lt1
  have heq : (x ^ N - 1) / (x - 1) = (1 - x ^ N) / (1 - x) := by
    have : x - 1 = -(1 - x) := by ring
    have : x ^ N - 1 = -(1 - x ^ N) := by ring
    rw [‹x ^ N - 1 = _›, ‹x - 1 = _›, neg_div_neg_eq]
  rw [heq]
  exact div_le_div_of_nonneg_right hnum hden.le

private theorem bernoulli_ge {x : ℝ} (hx : 0 ≤ x) (r : ℕ) :
    1 + (r : ℝ) * x ≤ (1 + x) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) r) (sq_nonneg x)]

private theorem poly_exp_absorb {β n p : ℝ} (hβ : 0 < β) (hn : 0 ≤ n) (hp : 1 ≤ p) :
    (n + p) ^ p * Real.exp (-β * n) ≤ (max 1 (2 / β) * p) ^ p * Real.exp (-(β / 2) * n) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  let M : ℝ := max 1 (2 / β)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM2 : 2 / β ≤ M := le_max_right _ _
  have hlin : n + p ≤ (M * p) * (1 + (β / 2) * (n / p)) := by
    have hMβ : 1 ≤ M * (β / 2) := by
      have := mul_le_mul_of_nonneg_right hM2 (half_pos hβ).le
      have hc : (2 / β) * (β / 2) = 1 := by field_simp [hβ.ne']
      linarith
    have h1 : p ≤ M * p := le_mul_of_one_le_left hp_pos.le hM1
    have h2 : n ≤ M * (β / 2) * n := le_mul_of_one_le_left hn hMβ
    have heq : (M * p) * (1 + (β / 2) * (n / p)) = M * p + M * (β / 2) * n := by
      field_simp [hp_pos.ne']
    linarith
  have hexp1 : (1 + (β / 2) * (n / p)) ^ p ≤ Real.exp ((β / 2) * n) := by
    have h1 : 1 + (β / 2) * (n / p) ≤ Real.exp ((β / 2) * (n / p)) := by
      linarith [Real.add_one_le_exp ((β / 2) * (n / p))]
    have h2 := Real.rpow_le_rpow (by positivity) h1 hp_pos.le
    refine h2.trans_eq ?_
    rw [← Real.exp_mul]
    congr 1; field_simp [hp_pos.ne']
  have hpow : (n + p) ^ p ≤ (M * p) ^ p * Real.exp ((β / 2) * n) := by
    calc
      (n + p) ^ p ≤ ((M * p) * (1 + (β / 2) * (n / p))) ^ p :=
        Real.rpow_le_rpow (by positivity) hlin hp_pos.le
      _ = (M * p) ^ p * (1 + (β / 2) * (n / p)) ^ p :=
        Real.mul_rpow (by positivity) (by positivity)
      _ ≤ (M * p) ^ p * Real.exp ((β / 2) * n) :=
        mul_le_mul_of_nonneg_left hexp1 (by positivity)
  calc
    (n + p) ^ p * Real.exp (-β * n)
      ≤ ((M * p) ^ p * Real.exp ((β / 2) * n)) * Real.exp (-β * n) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = (M * p) ^ p * (Real.exp ((β / 2) * n) * Real.exp (-β * n)) := by ring
    _ = (M * p) ^ p * Real.exp (-(β / 2) * n) := by
        rw [← Real.exp_add]; congr 2; ring

private theorem sum_layerSet_eq_integral_nextSiteKernel {b : Boundary} {r : Rule}
    (J : TiltWindow b r) (lam : ℝ) (e : Environment) {z : ℕ × ℕ}
    (hact : let h := Nat.floor (lam * ((z.1 + z.2 : ℕ) : ℝ)); 1 ≤ h ∧ h ≤ z.1 ∧ h ≤ z.2)
    (f : ℕ × ℕ → ℝ) :
    let m : ℕ := stepSize lam (z.1 + z.2)
    ∑ w ∈ layerSet m, (LAT07.nextSiteKernel J lam e z).real {w} * f w =
      ∫ w, f w ∂LAT07.nextSiteKernel J lam e z := by
  intro m
  let h : ℕ := Nat.floor (lam * ((z.1 + z.2 : ℕ) : ℝ))
  let S : Finset (ℕ × ℕ) := (Finset.Icc (z.1 - h) z.1).image (fun k : ℕ => (k, m - k))
  have hS_sub : S ⊆ layerSet m := by
    intro w hw
    rw [mem_layerSet_iff]
    simp only [S, Finset.mem_image, Finset.mem_Icc] at hw
    rcases hw with ⟨k, hk, rfl⟩
    dsimp [m, stepSize, h] at *
    omega
  have hsupp := LAT07.nextSiteKernel_support J lam e hact
  have hsum_eq : ∑ w ∈ layerSet m, (LAT07.nextSiteKernel J lam e z).real {w} * f w =
      ∑ w ∈ S, (LAT07.nextSiteKernel J lam e z).real {w} * f w := by
    symm
    refine Finset.sum_subset hS_sub fun w _ hwS => ?_
    have h0 : LAT07.nextSiteKernel J lam e z {w} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.mpr hwS) hsupp
    rw [measureReal_def, h0, ENNReal.toReal_zero, zero_mul]
  rw [hsum_eq, LAT07.integral_nextSiteKernel J lam e hact f]
  have hinj : Set.InjOn (fun k : ℕ => (k, m - k)) (Finset.Icc (z.1 - h) z.1 : Set ℕ) :=
    fun _ _ _ _ h' => congrArg Prod.fst h'
  exact Finset.sum_image hinj

private theorem sum_ite_measureReal_le {μ : Measure (ℕ × ℕ)} [IsProbabilityMeasure μ]
    (S : Finset (ℕ × ℕ)) (P : ℕ × ℕ → Prop) :
    ∑ w ∈ S, (if P w then μ.real {w} else 0) ≤ μ.real {w | P w} := by
  rw [← Finset.sum_filter]
  have hdisj : ((S.filter P : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).PairwiseDisjoint
      (fun w : ℕ × ℕ => ({w} : Set (ℕ × ℕ))) := fun w₁ _ w₂ _ hne =>
    Set.disjoint_singleton.mpr hne
  have hunion : (⋃ w ∈ (S.filter P : Finset (ℕ × ℕ)), ({w} : Set (ℕ × ℕ))) =
      ((S.filter P : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    ext x; simp
  have hmeas_sum : ∑ w ∈ S.filter P, μ.real {w} =
      μ.real ((S.filter P : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    rw [← hunion, measureReal_biUnion_finset hdisj (fun _ _ => MeasurableSet.of_discrete)]
  rw [hmeas_sum]
  refine measureReal_mono (fun w hw => ?_) (measure_ne_top μ _)
  simp only [Finset.mem_coe, Finset.mem_filter] at hw
  exact hw.2

/-- Scalar exponent lower bound for one big-jump step `r < j` (`k = j - 1 - r`):
from `sj ≤ q^(k+1) * sr`, `sr1 ≥ sr / 2`, and `hr ≤ sr`, derives
`c₃ * sj + γ * k ≤ c_tail * u^3` where `u = θ * sr1 / hr^(2/3)`. -/
private theorem jump_exponent_lower {q c₂ c_tail sj sr sr1 hr : ℝ} {k : ℕ}
    (hq_pos : 0 < q) (hq_lt1 : q < 1) (hc₂ : 0 < c₂) (hc_tail : 0 < c_tail)
    (hsj : 1 ≤ sj) (hsr : 0 < sr) (hsr1_ge : (1 / 2 : ℝ) * sr ≤ sr1)
    (hhr_pos : 0 < hr) (hhr_le : hr ≤ sr)
    (hgeom : sj ≤ q ^ (k + 1) * sr) :
    let θ := c₂ * (sj / sr) ^ (1 / 6 : ℝ)
    let u := (θ * sr1) / hr ^ (2 / 3 : ℝ)
    let c₃ := c_tail * (c₂ / 2) ^ 3
    let αq := q ^ (-(1 / 2 : ℝ))
    let γ := c₃ * (αq - 1)
    c₃ * sj + γ * (k : ℝ) ≤ c_tail * u ^ 3 := by
  intro θ u c₃ αq γ
  have hsj_pos : 0 < sj := zero_lt_one.trans_le hsj
  have hsr1_pos : 0 < sr1 := lt_of_lt_of_le (by positivity) hsr1_ge
  have hαq_gt1 : 1 < αq := by
    dsimp [αq]
    rw [Real.rpow_neg hq_pos.le, one_lt_inv_iff₀]
    exact ⟨Real.rpow_pos_of_pos hq_pos _, Real.rpow_lt_one hq_pos.le hq_lt1 (by norm_num)⟩
  have hc₃_pos : 0 < c₃ := by dsimp [c₃]; positivity
  have hh23_le : hr ^ (2 / 3 : ℝ) ≤ sr ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow hhr_pos.le hhr_le (by norm_num)
  have hratio_ge : (1 / 2 : ℝ) * sr ^ (1 / 3 : ℝ) ≤ sr1 / hr ^ (2 / 3 : ℝ) := by
    have h1 : (1 / 2 : ℝ) * sr / sr ^ (2 / 3 : ℝ) ≤ sr1 / hr ^ (2 / 3 : ℝ) :=
      (div_le_div_of_nonneg_right hsr1_ge (Real.rpow_pos_of_pos hsr _).le).trans
        (div_le_div_of_nonneg_left hsr1_pos.le (Real.rpow_pos_of_pos hhr_pos _) hh23_le)
    refine le_trans (le_of_eq ?_) h1
    rw [mul_div_assoc]
    congr 1
    rw [eq_div_iff (Real.rpow_pos_of_pos hsr _).ne', ← Real.rpow_add hsr]
    norm_num
  have hu_ge : (c₂ / 2) * (sj * sr) ^ (1 / 6 : ℝ) ≤ u := by
    have h1 : θ * ((1 / 2 : ℝ) * sr ^ (1 / 3 : ℝ)) ≤ u := by
      dsimp [u]; rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hratio_ge (by dsimp [θ]; positivity)
    refine le_trans (le_of_eq ?_) h1
    dsimp [θ]
    rw [Real.mul_rpow hsj_pos.le hsr.le, Real.div_rpow hsj_pos.le hsr.le]
    have hsr_id : sr ^ (1 / 3 : ℝ) / sr ^ (1 / 6 : ℝ) = sr ^ (1 / 6 : ℝ) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hsr.le, ← Real.rpow_add hsr]; norm_num
    calc
      c₂ / 2 * (sj ^ (1 / 6 : ℝ) * sr ^ (1 / 6 : ℝ))
        = c₂ / 2 * (sj ^ (1 / 6 : ℝ) * (sr ^ (1 / 3 : ℝ) / sr ^ (1 / 6 : ℝ))) := by rw [hsr_id]
      _ = c₂ * (sj ^ (1 / 6 : ℝ) / sr ^ (1 / 6 : ℝ)) * ((1 / 2 : ℝ) * sr ^ (1 / 3 : ℝ)) := by ring
  have hu3_ge : (c₂ / 2) ^ 3 * (sj * sr) ^ (1 / 2 : ℝ) ≤ u ^ 3 := by
    have h1 := pow_le_pow_left₀ (by positivity) hu_ge 3
    refine le_trans (le_of_eq ?_) h1
    rw [mul_pow, ← Real.rpow_natCast ((sj * sr) ^ (1 / 6 : ℝ)) 3,
      ← Real.rpow_mul (mul_nonneg hsj_pos.le hsr.le)]
    norm_num
  have hprod_ge : αq ^ (k + 1) * sj ≤ (sj * sr) ^ (1 / 2 : ℝ) := by
    have hsq_le : (αq ^ (k + 1) * sj) ^ 2 ≤ sj * sr := by
      have hα2 : (αq ^ (k + 1)) ^ 2 = (q ^ (k + 1))⁻¹ := by
        dsimp [αq]
        rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le,
          show (-(1 / 2 : ℝ)) * ((k + 1) * 2 : ℕ) = -((k + 1 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_neg hq_pos.le, Real.rpow_natCast]
      rw [mul_pow, hα2]
      have h1 : (q ^ (k + 1))⁻¹ * sj ≤ sr := (inv_mul_le_iff₀ (pow_pos hq_pos _)).mpr hgeom
      calc
        (q ^ (k + 1))⁻¹ * sj ^ 2 = sj * ((q ^ (k + 1))⁻¹ * sj) := by ring
        _ ≤ sj * sr := mul_le_mul_of_nonneg_left h1 hsj_pos.le
    have hroot := Real.rpow_le_rpow (sq_nonneg _) hsq_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    refine le_trans (le_of_eq ?_) hroot
    rw [← Real.rpow_natCast (αq ^ (k + 1) * sj) 2, ← Real.rpow_mul (by positivity)]
    norm_num
  have hbern : sj + (k : ℝ) * (αq - 1) ≤ αq ^ (k + 1) * sj := by
    have hb := bernoulli_ge (sub_pos.mpr hαq_gt1).le (k + 1)
    rw [add_sub_cancel] at hb
    have h1 : (1 + ((k + 1 : ℕ) : ℝ) * (αq - 1)) * sj ≤ αq ^ (k + 1) * sj :=
      mul_le_mul_of_nonneg_right hb hsj_pos.le
    have hidx : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
    have h2 : (k : ℝ) * (αq - 1) ≤ ((k + 1 : ℕ) : ℝ) * (αq - 1) * sj := by
      calc
        (k : ℝ) * (αq - 1) ≤ ((k + 1 : ℕ) : ℝ) * (αq - 1) :=
          mul_le_mul_of_nonneg_right hidx (sub_pos.mpr hαq_gt1).le
        _ = ((k + 1 : ℕ) : ℝ) * (αq - 1) * 1 := (mul_one _).symm
        _ ≤ ((k + 1 : ℕ) : ℝ) * (αq - 1) * sj := mul_le_mul_of_nonneg_left hsj (by positivity)
    linarith
  have hcomb : c₃ * (sj + (k : ℝ) * (αq - 1)) ≤ c_tail * u ^ 3 := by
    have h1 := mul_le_mul_of_nonneg_left (hbern.trans hprod_ge) hc₃_pos.le
    have h2 := mul_le_mul_of_nonneg_left hu3_ge hc_tail.le
    dsimp [c₃] at h1 ⊢
    linarith
  dsimp [γ]
  linarith

/-- Geometric sum bound for the step-jump thresholds `θ r = c₂ * (sz j / sz r)^(1/6)`. -/
private theorem sum_theta_lt {lam q d : ℝ} {n₁ n j : ℕ}
    (hstep : ∀ m, n₁ ≤ m → 1 ≤ Nat.floor (lam * (m : ℝ)))
    (hpos_step : ∀ m, n₁ ≤ m → 1 ≤ stepSize lam m)
    (hq_pos : 0 < q) (hq_lt1 : q < 1)
    (hshrink : ∀ m, n₁ ≤ m → (stepSize lam m : ℝ) ≤ q * (m : ℝ))
    (hd_pos : 0 < d) (hn : 1 ≤ n) (hjT : j ≤ stopTime lam n₁ n hstep) :
    let c₂ : ℝ := (d / 2) * (1 - q ^ (1 / 6 : ℝ))
    ∑ r ∈ Finset.range j, c₂ * ((sizeAt lam n j : ℝ) / (sizeAt lam n r : ℝ)) ^ (1 / 6 : ℝ) < d := by
  intro c₂
  have hq16_lt1 : q ^ (1 / 6 : ℝ) < 1 := Real.rpow_lt_one hq_pos.le hq_lt1 (by norm_num)
  have hc₂_pos : 0 < c₂ := mul_pos (half_pos hd_pos) (sub_pos.mpr hq16_lt1)
  have hterm_le : ∀ r ∈ Finset.range j,
      c₂ * ((sizeAt lam n j : ℝ) / (sizeAt lam n r : ℝ)) ^ (1 / 6 : ℝ) ≤
        c₂ * (q ^ (1 / 6 : ℝ)) ^ (j - 1 - r) := by
    intro r hr
    have hrj : r < j := Finset.mem_range.mp hr
    have hsz_r_pos : (0 : ℝ) < (sizeAt lam n r : ℝ) := by
      exact_mod_cast (Nat.zero_lt_of_lt (sizeAt_pos_of_le_stopTime hstep hpos_step hn (by omega)))
    have hgeom := sizeAt_geom_le hstep hq_pos.le hshrink (by omega : r ≤ j) hjT
    have hdiv : (sizeAt lam n j : ℝ) / (sizeAt lam n r : ℝ) ≤ q ^ (j - r) :=
      (div_le_iff₀ hsz_r_pos).mpr hgeom
    have hrp : ((sizeAt lam n j : ℝ) / (sizeAt lam n r : ℝ)) ^ (1 / 6 : ℝ) ≤
        (q ^ (1 / 6 : ℝ)) ^ (j - r) := by
      calc
        ((sizeAt lam n j : ℝ) / (sizeAt lam n r : ℝ)) ^ (1 / 6 : ℝ)
          ≤ (q ^ (j - r)) ^ (1 / 6 : ℝ) := Real.rpow_le_rpow (by positivity) hdiv (by norm_num)
        _ = (q ^ ((j - r : ℕ) : ℝ)) ^ (1 / 6 : ℝ) := by rw [Real.rpow_natCast]
        _ = q ^ (((j - r : ℕ) : ℝ) * (1 / 6 : ℝ)) := (Real.rpow_mul hq_pos.le _ _).symm
        _ = q ^ ((1 / 6 : ℝ) * ((j - r : ℕ) : ℝ)) := by congr 1; ring
        _ = (q ^ (1 / 6 : ℝ)) ^ ((j - r : ℕ) : ℝ) := Real.rpow_mul hq_pos.le _ _
        _ = (q ^ (1 / 6 : ℝ)) ^ (j - r) := Real.rpow_natCast _ _
    have hpow_le : (q ^ (1 / 6 : ℝ)) ^ (j - r) ≤ (q ^ (1 / 6 : ℝ)) ^ (j - 1 - r) :=
      pow_le_pow_of_le_one (Real.rpow_nonneg hq_pos.le _) hq16_lt1.le (by omega)
    exact mul_le_mul_of_nonneg_left (hrp.trans hpow_le) hc₂_pos.le
  have hsum1 : ∑ r ∈ Finset.range j,
      c₂ * ((sizeAt lam n j : ℝ) / (sizeAt lam n r : ℝ)) ^ (1 / 6 : ℝ) ≤
      c₂ * ∑ r ∈ Finset.range j, (q ^ (1 / 6 : ℝ)) ^ (j - 1 - r) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm_le
  rw [Finset.sum_range_reflect (fun t => (q ^ (1 / 6 : ℝ)) ^ t) j,
    geom_sum_eq hq16_lt1.ne] at hsum1
  have hgeom_le : ((q ^ (1 / 6 : ℝ)) ^ j - 1) / (q ^ (1 / 6 : ℝ) - 1) ≤
      1 / (1 - q ^ (1 / 6 : ℝ)) := by
    have heq : ((q ^ (1 / 6 : ℝ)) ^ j - 1) / (q ^ (1 / 6 : ℝ) - 1) =
        (1 - (q ^ (1 / 6 : ℝ)) ^ j) / (1 - q ^ (1 / 6 : ℝ)) := by
      have h1 : (q ^ (1 / 6 : ℝ)) ^ j - 1 = -(1 - (q ^ (1 / 6 : ℝ)) ^ j) := by ring
      have h2 : q ^ (1 / 6 : ℝ) - 1 = -(1 - q ^ (1 / 6 : ℝ)) := by ring
      rw [h1, h2, neg_div_neg_eq]
    rw [heq]
    exact div_le_div_of_nonneg_right
      (by linarith [pow_nonneg (Real.rpow_nonneg hq_pos.le (1 / 6 : ℝ)) j])
      (sub_pos.mpr hq16_lt1).le
  have hhalf : c₂ * (1 / (1 - q ^ (1 / 6 : ℝ))) = d / 2 := by
    dsimp [c₂]; field_simp [(sub_pos.mpr hq16_lt1).ne']
  have hle_half := hsum1.trans ((mul_le_mul_of_nonneg_left hgeom_le hc₂_pos.le).trans_eq hhalf)
  linarith

/-- **Lower half of Proposition `prop:point` (`eq:point`)**: uniform `L^p` bound
`‖(f(i, j) - G(0, (i, j)))_+‖_p ≤ C p n^(1/3)` for every closed set `K` contained in the open
velocity range `(b.velocity J.hi, b.velocity J.lo)`, every `e : Environment`, every `i, j : ℕ`
with `1 ≤ i + j` and `i / (i + j) ∈ K`, and every finite real `p ≥ 1`. -/
theorem point_lower_moment (srcIn : IN01.Source) {b : Boundary} {r : Rule} (J : TiltWindow b r)
    {K : Set ℝ} (hK_closed : IsClosed K) (hK_sub : K ⊆ Ioo (b.velocity J.hi) (b.velocity J.lo)) :
    ∃ C > 0,
      ∀ (e : Environment) (i j : ℕ), 1 ≤ i + j →
        (i : ℝ) / ((i : ℝ) + (j : ℝ)) ∈ K →
        ∀ p : ℝ, 1 ≤ p →
          MemLp (LAT07.lowerExcess J i j) (ENNReal.ofReal p) (e.law : Measure Noise) ∧
          eLpNorm (LAT07.lowerExcess J i j) (ENNReal.ofReal p) (e.law : Measure Noise) ≤
            ENNReal.ofReal (C * p * ((i : ℝ) + (j : ℝ)) ^ (1 / 3 : ℝ)) ∧
          Integrable (fun ω => |LAT07.lowerExcess J i j ω| ^ p) (e.law : Measure Noise) ∧
          LAT07.lowerMoment J e p (i, j) ≤ C * p * ((i : ℝ) + (j : ℝ)) ^ (1 / 3 : ℝ) := by
  by_cases hKne : K.Nonempty
  swap
  · refine ⟨1, zero_lt_one, fun e i j _ hdir => (hKne ⟨_, hdir⟩).elim⟩
  -- Step 1: Enlarge `K` to a strictly larger closed interval `K₁ = [a₁, b₁] ⊆ (v_{J.hi}, v_{J.lo})`.
  have hK_comp : IsCompact K :=
    isCompact_Icc.of_isClosed_subset hK_closed (hK_sub.trans Ioo_subset_Icc_self)
  obtain ⟨a, haK, hmin⟩ := hK_comp.exists_isMinOn hKne continuousOn_id
  obtain ⟨bK, hbK, hmax⟩ := hK_comp.exists_isMaxOn hKne continuousOn_id
  have ha_gt : b.velocity J.hi < a := (hK_sub haK).1
  have hbK_lt : bK < b.velocity J.lo := (hK_sub hbK).2
  let a₁ : ℝ := (b.velocity J.hi + a) / 2
  let b₁ : ℝ := (bK + b.velocity J.lo) / 2
  let K₁ : Set ℝ := Icc a₁ b₁
  have hK₁_sub : K₁ ⊆ Ioo (b.velocity J.hi) (b.velocity J.lo) := fun x hx =>
    ⟨by dsimp [K₁, a₁] at hx; linarith [hx.1], by dsimp [K₁, b₁] at hx; linarith [hx.2]⟩
  let d : ℝ := min (a - a₁) (b₁ - bK)
  have hd_pos : 0 < d := lt_min (by dsimp [a₁]; linarith) (by dsimp [b₁]; linarith)
  have hK_in_K₁ : K ⊆ K₁ := fun x hx =>
    ⟨by have hxa : a ≤ x := hmin hx; dsimp [a₁]; linarith,
      by have hxb : x ≤ bK := hmax hx; dsimp [b₁]; linarith⟩
  have hsep : ∀ x ∈ K, ∀ y : ℝ, y ∉ K₁ → d ≤ |y - x| := by
    intro x hx y hy
    have hxa : a ≤ x := hmin hx
    have hxb : x ≤ bK := hmax hx
    have hnot : y < a₁ ∨ b₁ < y := by
      by_contra h; push Not at h; exact hy ⟨h.1, h.2⟩
    rcases hnot with hlt | hgt
    · have : a - a₁ ≤ x - y := by linarith
      exact ((min_le_left _ _).trans this).trans (by rw [abs_sub_comm]; exact le_abs_self _)
    · have : b₁ - bK ≤ y - x := by linarith
      exact ((min_le_right _ _).trans this).trans (le_abs_self _)
  -- Step 2: Obtain uniform parameters from `LAT07.restart` on `K₁` and `LAT06.point_lower_moment_crude_zero`.
  obtain ⟨lam, hlam_pos, hlam_le, n₀, hn₀_ge1, Cr, hCr, C_tail, hC_tail, c_tail, hc_tail, hrest⟩ :=
    LAT07.restart srcIn J hK₁_sub
  obtain ⟨Ccr, hCcr, hcrude⟩ := LAT06.point_lower_moment_crude_zero J
  -- Raise the stopping threshold to `n₁ ≥ max n₀ (⌈2 / lam⌉ + 2)` so every `m ≥ n₁` shrinks strictly.
  let n₁ : ℕ := max n₀ (Nat.ceil (2 / lam) + 2)
  have hn₀_le_n₁ : n₀ ≤ n₁ := le_max_left _ _
  have hn₁_ge1 : 1 ≤ n₁ := hn₀_ge1.trans hn₀_le_n₁
  let q : ℝ := 1 - lam / 2
  have hq_pos : 0 < q := by dsimp [q]; linarith
  have hq_lt1 : q < 1 := by dsimp [q]; linarith
  have hq13_lt1 : q ^ (1 / 3 : ℝ) < 1 := Real.rpow_lt_one hq_pos.le hq_lt1 (by norm_num)
  have hq16_lt1 : q ^ (1 / 6 : ℝ) < 1 := Real.rpow_lt_one hq_pos.le hq_lt1 (by norm_num)
  have hstep_props : ∀ m : ℕ, n₁ ≤ m →
      1 ≤ Nat.floor (lam * (m : ℝ)) ∧
      lam * (m : ℝ) / 2 ≤ (Nat.floor (lam * (m : ℝ)) : ℝ) ∧
      1 ≤ stepSize lam m ∧
      (stepSize lam m : ℝ) ≤ q * (m : ℝ) ∧
      (1 - lam) * (m : ℝ) ≤ (stepSize lam m : ℝ) := by
    intro m hm
    have hceil : 2 / lam ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by dsimp [n₁] at hm; omega : Nat.ceil (2 / lam) ≤ m))
    have hlam_m_ge2 : 2 ≤ lam * (m : ℝ) := by
      have := mul_le_mul_of_nonneg_left hceil hlam_pos.le
      rwa [mul_div_cancel₀ _ hlam_pos.ne'] at this
    have hh_le : (Nat.floor (lam * (m : ℝ)) : ℝ) ≤ lam * (m : ℝ) := Nat.floor_le (by positivity)
    have hh_gt : lam * (m : ℝ) < (Nat.floor (lam * (m : ℝ)) : ℝ) + 1 := Nat.lt_floor_add_one _
    have hhalf : lam * (m : ℝ) / 2 ≤ (Nat.floor (lam * (m : ℝ)) : ℝ) := by linarith
    have hh_ge1 : 1 ≤ Nat.floor (lam * (m : ℝ)) := by
      have : (1 : ℝ) ≤ (Nat.floor (lam * (m : ℝ)) : ℝ) := by linarith
      exact_mod_cast this
    have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by dsimp [n₁] at hm; omega : 2 ≤ m)
    have hh_lt_m : (Nat.floor (lam * (m : ℝ)) : ℝ) + 1 ≤ (m : ℝ) := by nlinarith
    have hh_le_m : Nat.floor (lam * (m : ℝ)) ≤ m := by
      have : (Nat.floor (lam * (m : ℝ)) : ℝ) ≤ (m : ℝ) := by linarith
      exact_mod_cast this
    have hpos_s : 1 ≤ stepSize lam m := by
      have : (1 : ℝ) ≤ (m : ℝ) - (Nat.floor (lam * (m : ℝ)) : ℝ) := by linarith
      have hcast : ((m - Nat.floor (lam * (m : ℝ)) : ℕ) : ℝ) =
          (m : ℝ) - (Nat.floor (lam * (m : ℝ)) : ℝ) := Nat.cast_sub hh_le_m
      have : (1 : ℝ) ≤ ((stepSize lam m : ℕ) : ℝ) := by simpa [stepSize, hcast] using this
      exact_mod_cast this
    have hcast_s : (stepSize lam m : ℝ) = (m : ℝ) - (Nat.floor (lam * (m : ℝ)) : ℝ) := by
      dsimp [stepSize]; exact Nat.cast_sub hh_le_m
    refine ⟨hh_ge1, hhalf, hpos_s, ?_, ?_⟩
    · dsimp [q]; linarith
    · linarith
  have hstep : ∀ m, n₁ ≤ m → 1 ≤ Nat.floor (lam * (m : ℝ)) := fun m hm => (hstep_props m hm).1
  have hpos_step : ∀ m, n₁ ≤ m → 1 ≤ stepSize lam m := fun m hm => (hstep_props m hm).2.2.1
  have hshrink : ∀ m, n₁ ≤ m → (stepSize lam m : ℝ) ≤ q * (m : ℝ) := fun m hm => (hstep_props m hm).2.2.2.1
  -- Step 3: Allowance and first-exit constants (all independent of `e, i, j, p`).
  let D : ℝ := Cr / (1 - q ^ (1 / 3 : ℝ))
  have hD_pos : 0 < D := div_pos hCr (sub_pos.mpr hq13_lt1)
  have hallow : Cr + D * q ^ (1 / 3 : ℝ) ≤ D := by
    have : D * (1 - q ^ (1 / 3 : ℝ)) = Cr := div_mul_cancel₀ _ (sub_pos.mpr hq13_lt1).ne'
    linarith
  let c₂ : ℝ := (d / 2) * (1 - q ^ (1 / 6 : ℝ))
  have hc₂_pos : 0 < c₂ := mul_pos (half_pos hd_pos) (sub_pos.mpr hq16_lt1)
  let c₃ : ℝ := c_tail * (c₂ / 2) ^ 3
  have hc₃_pos : 0 < c₃ := by dsimp [c₃]; positivity
  let αq : ℝ := q ^ (-(1 / 2 : ℝ))
  have hαq_gt1 : 1 < αq := by
    dsimp [αq]
    rw [Real.rpow_neg hq_pos.le, one_lt_inv_iff₀]
    exact ⟨Real.rpow_pos_of_pos hq_pos _, Real.rpow_lt_one hq_pos.le hq_lt1 (by norm_num)⟩
  let γ : ℝ := c₃ * (αq - 1)
  have hγ_pos : 0 < γ := mul_pos hc₃_pos (sub_pos.mpr hαq_gt1)
  let C₄ : ℝ := C_tail / (1 - Real.exp (-γ))
  have hC₄_pos : 0 < C₄ := div_pos hC_tail (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hγ_pos)))
  let M : ℝ := max 1 (2 / c₃)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let C₅ : ℝ := Ccr * max M ((n₁ : ℝ) + 1)
  have hC₅_pos : 0 < C₅ := mul_pos hCcr (lt_of_lt_of_le hM_pos (le_max_left _ _))
  let A₅ : ℝ := 1 + C₄ / (1 - Real.exp (-(c₃ / 2)))
  have hA₅_ge1 : 1 ≤ A₅ := by
    have hden : 0 < 1 - Real.exp (-(c₃ / 2)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (half_pos hc₃_pos)))
    have : 0 ≤ C₄ / (1 - Real.exp (-(c₃ / 2))) := div_nonneg hC₄_pos.le hden.le
    dsimp [A₅]; linarith
  let C : ℝ := max (D + A₅ * C₅) (Ccr * ((n₁ : ℝ) + 1))
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  -- Step 4: Prove the uniform bound for every `(e, i, j, p)`.
  refine ⟨C, hC_pos, fun e i j hij hdir p hp => ?_⟩
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  let n : ℕ := i + j
  have hn_cast : (n : ℝ) = (i : ℝ) + (j : ℝ) := by dsimp [n]; push_cast; rfl
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hij
  have hn13_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow hn_ge1 (by norm_num)
  have hmem := LAT07.memLp_lowerExcess J e i j hp
  -- First prove the scalar inequality `lowerMoment J e p (i, j) ≤ C * p * n^(1/3)`.
  have hscalar : LAT07.lowerMoment J e p (i, j) ≤ C * p * (n : ℝ) ^ (1 / 3 : ℝ) := by
    by_cases hsmall : n < n₁
    · -- Bounded-size case `1 ≤ n < n₁`: directly from `LAT06.point_lower_moment_crude_zero`.
      have hcr := (hcrude e i j p hp).2.2.2
      have hcr' : LAT07.lowerMoment J e p (i, j) ≤ Ccr * ((n : ℝ) + p) := by
        simpa only [LAT07.lowerMoment, LAT07.lowerExcess, hn_cast] using hcr
      have hnp : (n : ℝ) + p ≤ ((n₁ : ℝ) + 1) * p := by
        have hn_lt : (n : ℝ) ≤ (n₁ : ℝ) := by exact_mod_cast hsmall.le
        nlinarith
      calc
        LAT07.lowerMoment J e p (i, j) ≤ Ccr * ((n : ℝ) + p) := hcr'
        _ ≤ Ccr * (((n₁ : ℝ) + 1) * p) := mul_le_mul_of_nonneg_left hnp hCcr.le
        _ = (Ccr * ((n₁ : ℝ) + 1)) * p * 1 := by ring
        _ ≤ C * p * (n : ℝ) ^ (1 / 3 : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) hp_pos.le) hn13_ge1 zero_le_one
            (by positivity)
    · -- Main case `n₁ ≤ n`: run the stopped recursion from `z₀ = (i, j)`.
      push Not at hsmall
      let z₀ : ℕ × ℕ := (i, j)
      let sz : ℕ → ℕ := sizeAt lam n
      let T : ℕ := stopTime lam n₁ n hstep
      let W : (ℕ × ℕ) → (ℕ × ℕ) → ℝ := fun z w => (LAT07.nextSiteKernel J lam e z).real {w}
      have hW_nn : ∀ z w, 0 ≤ W z w := fun _ _ => measureReal_nonneg
      have hz₀_mem : z₀ ∈ layerSet (sz 0) := by rw [mem_layerSet_iff]; rfl
      have hz₀_K₁ : (z₀.1 : ℝ) / (sz 0 : ℝ) ∈ K₁ := by
        simpa only [z₀, sz, sizeAt, hn_cast] using hK_in_K₁ hdir
      have hnorm : ∀ k < T, ∀ z ∈ layerSet (sz k), (z.1 : ℝ) / (sz k : ℝ) ∈ K₁ →
          ∑ w ∈ layerSet (sz (k + 1)), W z w ≤ 1 := by
        intro k _ z _ _
        have h1 := sum_ite_measureReal_le (μ := LAT07.nextSiteKernel J lam e z)
          (layerSet (sz (k + 1))) (fun _ => True)
        simp only [ite_true] at h1
        have huniv : (LAT07.nextSiteKernel J lam e z).real {w : ℕ × ℕ | True} = 1 := by
          change (LAT07.nextSiteKernel J lam e z).real Set.univ = 1
          exact probReal_univ
        exact h1.trans_eq huniv
      -- Excess allowance function `e_p` and its `p`-th power `Φ = e_p^p`.
      let ep : ℕ × ℕ → ℝ := fun w =>
        max (LAT07.lowerMoment J e p w - D * p * ((w.1 + w.2 : ℕ) : ℝ) ^ (1 / 3 : ℝ)) 0
      let Φ : ℕ × ℕ → ℝ := fun w => (ep w) ^ p
      -- Subharmonicity of `Φ` on active sites `k < T` inside `K₁`.
      have hsub : ∀ k < T, ∀ z ∈ layerSet (sz k), (z.1 : ℝ) / (sz k : ℝ) ∈ K₁ →
          Φ z ≤ ∑ w ∈ layerSet (sz (k + 1)), W z w * Φ w := by
        intro k hk z hz hzK
        have hz_sum : z.1 + z.2 = sz k := (mem_layerSet_iff _ _).mp hz
        have hge_n₁ : n₁ ≤ sz k := sizeAt_ge_of_lt_stopTime hstep hk
        have hge_n₀ : n₀ ≤ z.1 + z.2 := by rw [hz_sum]; exact hn₀_le_n₁.trans hge_n₁
        have hzK' : (z.1 : ℝ) / ((z.1 + z.2 : ℕ) : ℝ) ∈ K₁ := by rw [hz_sum]; exact hzK
        obtain ⟨hgeom, ⟨hprob, hsupp⟩, _, hlp⟩ := hrest e z.1 z.2 hge_n₀ hzK'
        have hact : let h := Nat.floor (lam * ((z.1 + z.2 : ℕ) : ℝ)); 1 ≤ h ∧ h ≤ z.1 ∧ h ≤ z.2 :=
          ⟨hgeom.2.1, hgeom.2.2.1, hgeom.2.2.2.1⟩
        have hrec : LAT07.lowerMoment J e p z ≤
            Cr * p * (sz k : ℝ) ^ (1 / 3 : ℝ) +
              (∫ w, (LAT07.lowerMoment J e p w) ^ p ∂LAT07.nextSiteKernel J lam e z) ^ (1 / p) := by
          have h0 := (hlp p hp).2.2.2
          rw [hz_sum] at h0
          exact h0
        have hm_eq : stepSize lam (z.1 + z.2) = sz (k + 1) := by
          dsimp [sz, sizeAt]; rw [hz_sum]
        have hlayer : ∀ w ∈ (Finset.Icc (z.1 - Nat.floor (lam * ((z.1 + z.2 : ℕ) : ℝ))) z.1).image
            (fun k' : ℕ => (k', (z.1 + z.2 - Nat.floor (lam * ((z.1 + z.2 : ℕ) : ℝ))) - k')),
            w.1 + w.2 = sz (k + 1) := by
          intro w hw
          simp only [Finset.mem_image, Finset.mem_Icc] at hw
          rcases hw with ⟨k', hk', rfl⟩
          have : k' ≤ z.1 + z.2 - Nat.floor (lam * ((z.1 + z.2 : ℕ) : ℝ)) := by omega
          have : k' + (z.1 + z.2 - Nat.floor (lam * ((z.1 + z.2 : ℕ) : ℝ)) - k') =
              stepSize lam (z.1 + z.2) := by dsimp [stepSize]; omega
          rw [this, hm_eq]
        have hm_le : (sz (k + 1) : ℝ) ≤ q * (sz k : ℝ) := hshrink _ hge_n₁
        have hex := excess_allowance_step hsupp hlayer (fun w => LAT07.lowerMoment_nonneg J e p w)
          hCr.le hD_pos.le hq_pos.le hp hm_le hallow hz_sum hrec
        have hsum_eq := sum_layerSet_eq_integral_nextSiteKernel J lam e hact Φ
        rw [hm_eq] at hsum_eq
        exact hex.trans_eq hsum_eq.symm
      -- Apply subharmonic telescoping up to `T`.
      have hteles := subharmonic_stopped_sum hW_nn sz hz₀_mem hz₀_K₁ hsub (le_refl T)
      have hn_ge_1 : 1 ≤ n := hij
      -- Bound total first-exit probability at each step `1 ≤ j ≤ T` by `C₄ * exp(-c₃ * sz j)`.
      have hexit_prob : ∀ j : ℕ, 1 ≤ j → j ≤ T →
          ∑ w ∈ layerSet (sz j), exitMass K₁ W sz z₀ j w ≤ C₄ * Real.exp (-c₃ * (sz j : ℝ)) := by
        intro j hj1 hjT
        let θ : ℕ → ℝ := fun r => c₂ * ((sz j : ℝ) / (sz r : ℝ)) ^ (1 / 6 : ℝ)
        have hsz_j_ge1 : (1 : ℝ) ≤ (sz j : ℝ) := by
          exact_mod_cast sizeAt_pos_of_le_stopTime hstep hpos_step hn_ge_1 hjT
        have hθ_sum : ∑ r ∈ Finset.range j, θ r < d :=
          sum_theta_lt hstep hpos_step hq_pos hq_lt1 hshrink hd_pos hn_ge_1 hjT
        have hsep₀ : ∀ y : ℝ, y ∉ K₁ → d ≤ |y - (z₀.1 : ℝ) / (sz 0 : ℝ)| := by
          intro y hy
          simpa only [z₀, sz, sizeAt, hn_cast] using hsep _ hdir y hy
        have hunion := sum_exitMass_le_bigJump hW_nn sz hz₀_mem hnorm hsep₀ hj1 hjT θ hθ_sum
        -- Bound each transition `r < j` via `LAT07.restart`'s uniform landing tail.
        have hjump_r : ∀ r ∈ Finset.range j,
            (∑ z ∈ layerSet (sz r), survMass K₁ W sz z₀ r z *
              (∑ w ∈ layerSet (sz (r + 1)),
                if θ r < |(w.1 : ℝ) / (sz (r + 1) : ℝ) - (z.1 : ℝ) / (sz r : ℝ)| then W z w else 0)) ≤
              C_tail * Real.exp (-c₃ * (sz j : ℝ)) * Real.exp (-γ * ((j - 1 - r : ℕ) : ℝ)) := by
          intro r hr
          have hrj : r < j := Finset.mem_range.mp hr
          have hrT : r < T := lt_of_lt_of_le hrj hjT
          have hge_n₁ : n₁ ≤ sz r := sizeAt_ge_of_lt_stopTime hstep hrT
          have hsz_r_pos : (0 : ℝ) < (sz r : ℝ) := by
            exact_mod_cast (Nat.zero_lt_of_lt (sizeAt_pos_of_le_stopTime hstep hpos_step hn_ge_1 (le_of_lt hrT)))
          have hsz_r1_pos : (0 : ℝ) < (sz (r + 1) : ℝ) := by
            exact_mod_cast (Nat.zero_lt_of_lt (sizeAt_pos_of_le_stopTime hstep hpos_step hn_ge_1 hrT))
          have hinner_z : ∀ z ∈ layerSet (sz r),
              survMass K₁ W sz z₀ r z *
                (∑ w ∈ layerSet (sz (r + 1)),
                  if θ r < |(w.1 : ℝ) / (sz (r + 1) : ℝ) - (z.1 : ℝ) / (sz r : ℝ)| then W z w else 0) ≤
              survMass K₁ W sz z₀ r z *
                (C_tail * Real.exp (-c₃ * (sz j : ℝ)) * Real.exp (-γ * ((j - 1 - r : ℕ) : ℝ))) := by
            intro z hz
            by_cases hs0 : survMass K₁ W sz z₀ r z = 0
            · rw [hs0, zero_mul, zero_mul]
            · refine mul_le_mul_of_nonneg_left ?_ (survMass_nonneg hW_nn sz z₀ r z)
              have hzK := (survMass_mem_K₁ sz hz₀_mem hs0).2
              have hz_sum : z.1 + z.2 = sz r := (mem_layerSet_iff _ _).mp hz
              have hge_n₀ : n₀ ≤ z.1 + z.2 := by rw [hz_sum]; exact hn₀_le_n₁.trans hge_n₁
              have hzK' : (z.1 : ℝ) / ((z.1 + z.2 : ℕ) : ℝ) ∈ K₁ := by rw [hz_sum]; exact hzK
              obtain ⟨hgeom, _, htail_z, _⟩ := hrest e z.1 z.2 hge_n₀ hzK'
              let h_r : ℕ := Nat.floor (lam * ((z.1 + z.2 : ℕ) : ℝ))
              have hh_r_pos : (0 : ℝ) < (h_r : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hgeom.2.1)
              have hm_r1_eq : z.1 + z.2 - h_r = sz (r + 1) := by
                dsimp [sz, sizeAt, stepSize, h_r]; rw [hz_sum]
              let u : ℝ := (θ r * (sz (r + 1) : ℝ)) / (h_r : ℝ) ^ (2 / 3 : ℝ)
              have hu_nn : 0 ≤ u := by dsimp [u, θ]; positivity
              have hstep_sum := sum_ite_measureReal_le (μ := LAT07.nextSiteKernel J lam e z)
                (layerSet (sz (r + 1)))
                (fun w => θ r < |(w.1 : ℝ) / (sz (r + 1) : ℝ) - (z.1 : ℝ) / (sz r : ℝ)|)
              have hset_sub : {w : ℕ × ℕ | θ r < |(w.1 : ℝ) / (sz (r + 1) : ℝ) - (z.1 : ℝ) / (sz r : ℝ)|} ⊆
                  {w : ℕ × ℕ | u * (h_r : ℝ) ^ (2 / 3 : ℝ) <
                    |(w.1 : ℝ) - ((z.1 : ℝ) / ((z.1 + z.2 : ℕ) : ℝ)) * ((z.1 + z.2 - h_r : ℕ) : ℝ)|} := by
                intro w hw
                simp only [Set.mem_ofPred_eq] at hw ⊢
                rw [hm_r1_eq, hz_sum]
                have hu_mul : u * (h_r : ℝ) ^ (2 / 3 : ℝ) = θ r * (sz (r + 1) : ℝ) :=
                  div_mul_cancel₀ _ (Real.rpow_pos_of_pos hh_r_pos _).ne'
                rw [hu_mul]
                have hscaled := mul_lt_mul_of_pos_right hw hsz_r1_pos
                have habs_eq : |(w.1 : ℝ) / (sz (r + 1) : ℝ) - (z.1 : ℝ) / (sz r : ℝ)| * (sz (r + 1) : ℝ) =
                    |(w.1 : ℝ) - ((z.1 : ℝ) / (sz r : ℝ)) * (sz (r + 1) : ℝ)| := by
                  calc
                    |(w.1 : ℝ) / (sz (r + 1) : ℝ) - (z.1 : ℝ) / (sz r : ℝ)| * (sz (r + 1) : ℝ)
                      = |(w.1 : ℝ) / (sz (r + 1) : ℝ) - (z.1 : ℝ) / (sz r : ℝ)| * |(sz (r + 1) : ℝ)| := by
                        rw [abs_of_pos hsz_r1_pos]
                    _ = |((w.1 : ℝ) / (sz (r + 1) : ℝ) - (z.1 : ℝ) / (sz r : ℝ)) * (sz (r + 1) : ℝ)| :=
                        (abs_mul _ _).symm
                    _ = |(w.1 : ℝ) - ((z.1 : ℝ) / (sz r : ℝ)) * (sz (r + 1) : ℝ)| := by
                        rw [sub_mul, div_mul_cancel₀ _ hsz_r1_pos.ne']
                rwa [habs_eq] at hscaled
              have htail_bd := ((hstep_sum.trans
                (measureReal_mono hset_sub (measure_ne_top _ _))).trans (htail_z u hu_nn))
              have hm_r1_ge : (1 / 2 : ℝ) * (sz r : ℝ) ≤ (sz (r + 1) : ℝ) := by
                have hlow := (hstep_props (sz r) hge_n₁).2.2.2.2
                have h12 : (1 / 2 : ℝ) ≤ 1 - lam := by linarith
                exact (mul_le_mul_of_nonneg_right h12 hsz_r_pos.le).trans hlow
              have hh_r_le : (h_r : ℝ) ≤ (sz r : ℝ) := by
                have h1 : (h_r : ℝ) ≤ lam * ((z.1 + z.2 : ℕ) : ℝ) := Nat.floor_le (by positivity)
                rw [hz_sum] at h1
                have hlam1 : lam ≤ 1 := hlam_le.trans (by norm_num)
                exact h1.trans (mul_le_of_le_one_left hsz_r_pos.le hlam1)
              have hgeom_jr : (sz j : ℝ) ≤ q ^ ((j - 1 - r) + 1) * (sz r : ℝ) := by
                have hsub_eq : (j - 1 - r) + 1 = j - r := by omega
                rw [hsub_eq]
                exact sizeAt_geom_le hstep hq_pos.le hshrink (le_of_lt hrj) hjT
              have hexp_arg : c₃ * (sz j : ℝ) + γ * ((j - 1 - r : ℕ) : ℝ) ≤ c_tail * u ^ 3 :=
                jump_exponent_lower hq_pos hq_lt1 hc₂_pos hc_tail hsz_j_ge1 hsz_r_pos hm_r1_ge
                  hh_r_pos hh_r_le hgeom_jr
              refine htail_bd.trans ?_
              rw [mul_assoc, ← Real.exp_add]
              exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC_tail.le
          have hsum_z := Finset.sum_le_sum hinner_z
          rw [← Finset.sum_mul] at hsum_z
          exact hsum_z.trans (mul_le_of_le_one_left (by positivity)
            (sum_survMass_le_one hW_nn sz hz₀_mem hnorm (le_of_lt hrT)))
        have hsum_r := Finset.sum_le_sum hjump_r
        rw [← Finset.mul_sum,
          Finset.sum_range_reflect (fun t => Real.exp (-γ * (t : ℝ))) j] at hsum_r
        have hgeom_r := geom_sum_exp_le hγ_pos j
        refine (hunion.trans hsum_r).trans ?_
        calc
          C_tail * Real.exp (-c₃ * (sz j : ℝ)) * ∑ t ∈ Finset.range j, Real.exp (-γ * (t : ℝ))
            ≤ C_tail * Real.exp (-c₃ * (sz j : ℝ)) * (1 / (1 - Real.exp (-γ))) :=
              mul_le_mul_of_nonneg_left hgeom_r (by positivity)
          _ = C₄ * Real.exp (-c₃ * (sz j : ℝ)) := by dsimp [C₄]; ring
      -- Bound `Φ w` on `layerSet (sz l)` using `LAT06.point_lower_moment_crude_zero`.
      have hΦ_crude : ∀ l : ℕ, ∀ w ∈ layerSet (sz l),
          Φ w ≤ (Ccr * ((sz l : ℝ) + p)) ^ p := by
        intro l w hw
        have hw_sum : w.1 + w.2 = sz l := (mem_layerSet_iff _ _).mp hw
        have hcr := (hcrude e w.1 w.2 p hp).2.2.2
        have hw_cast : (w.1 : ℝ) + (w.2 : ℝ) = (sz l : ℝ) := by
          rw [← Nat.cast_add, hw_sum]
        have hlm_le : LAT07.lowerMoment J e p w ≤ Ccr * ((sz l : ℝ) + p) := by
          simpa only [LAT07.lowerMoment, LAT07.lowerExcess, hw_cast] using hcr
        have hep_le : ep w ≤ Ccr * ((sz l : ℝ) + p) := by
          dsimp [ep]
          refine max_le ?_ (by positivity)
          have hsub_nn : 0 ≤ D * p * ((w.1 + w.2 : ℕ) : ℝ) ^ (1 / 3 : ℝ) := by positivity
          linarith
        exact Real.rpow_le_rpow (le_max_right _ _) hep_le hp_pos.le
      -- Bound the sum of disjoint first-exit `p`-th moment costs over `l ∈ [1, T]`.
      have hexit_cost :
          (∑ l ∈ Finset.Icc 1 T, ∑ w ∈ layerSet (sz l), exitMass K₁ W sz z₀ l w * Φ w) ≤
            (C₄ / (1 - Real.exp (-(c₃ / 2)))) * (C₅ * p) ^ p := by
        have hstep_l : ∀ l ∈ Finset.Icc 1 T,
            (∑ w ∈ layerSet (sz l), exitMass K₁ W sz z₀ l w * Φ w) ≤
              C₄ * (C₅ * p) ^ p * Real.exp (-(c₃ / 2) * (sz l : ℝ)) := by
          intro l hl
          have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
          have hlT : l ≤ T := (Finset.mem_Icc.mp hl).2
          have h1 : (∑ w ∈ layerSet (sz l), exitMass K₁ W sz z₀ l w * Φ w) ≤
              (∑ w ∈ layerSet (sz l), exitMass K₁ W sz z₀ l w) * (Ccr * ((sz l : ℝ) + p)) ^ p := by
            rw [Finset.sum_mul]
            exact Finset.sum_le_sum fun w hw =>
              mul_le_mul_of_nonneg_left (hΦ_crude l w hw) (exitMass_nonneg hW_nn sz z₀ l w)
          have h2 := h1.trans (mul_le_mul_of_nonneg_right (hexit_prob l hl1 hlT) (by positivity))
          have habs := poly_exp_absorb hc₃_pos (Nat.cast_nonneg (sz l)) hp
          have hCcrM : Ccr * M ≤ C₅ := mul_le_mul_of_nonneg_left (le_max_left _ _) hCcr.le
          calc
            (∑ w ∈ layerSet (sz l), exitMass K₁ W sz z₀ l w * Φ w)
              ≤ C₄ * Real.exp (-c₃ * (sz l : ℝ)) * (Ccr * ((sz l : ℝ) + p)) ^ p := h2
            _ = C₄ * Ccr ^ p * (((sz l : ℝ) + p) ^ p * Real.exp (-c₃ * (sz l : ℝ))) := by
                rw [Real.mul_rpow hCcr.le (by positivity)]; ring
            _ ≤ C₄ * Ccr ^ p * ((M * p) ^ p * Real.exp (-(c₃ / 2) * (sz l : ℝ))) :=
                mul_le_mul_of_nonneg_left habs (by positivity)
            _ = C₄ * (Ccr * M * p) ^ p * Real.exp (-(c₃ / 2) * (sz l : ℝ)) := by
                rw [mul_assoc Ccr M p, Real.mul_rpow hCcr.le (by positivity)]; ring
            _ ≤ C₄ * (C₅ * p) ^ p * Real.exp (-(c₃ / 2) * (sz l : ℝ)) := by
                refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC₄_pos.le)
                  (Real.exp_pos _).le
                exact Real.rpow_le_rpow (by positivity)
                  (mul_le_mul_of_nonneg_right hCcrM hp_pos.le) hp_pos.le
        have hsum_l := Finset.sum_le_sum hstep_l
        rw [← Finset.mul_sum] at hsum_l
        -- Inject `sz` on `Finset.Icc 1 T` into `Finset.range (n + 1)` using `sizeAt_strictAnti`.
        have hinj : Set.InjOn sz (Finset.Icc 1 T : Set ℕ) := by
          intro l₁ hl₁ l₂ hl₂ heq
          have h1T := (Finset.mem_Icc.mp hl₁).2
          have h2T := (Finset.mem_Icc.mp hl₂).2
          rcases lt_trichotomy l₁ l₂ with hlt | rfl | hgt
          · exact absurd heq (sizeAt_strictAnti hstep hlt h2T).ne'
          · rfl
          · exact absurd heq (sizeAt_strictAnti hstep hgt h1T).ne
        have himg_sub : (Finset.Icc 1 T).image sz ⊆ Finset.range (n + 1) := by
          intro m hm
          rw [Finset.mem_image] at hm
          rcases hm with ⟨l, hl, rfl⟩
          rw [Finset.mem_range]
          have h1 : 0 < l := (Finset.mem_Icc.mp hl).1
          have h2 : l ≤ T := (Finset.mem_Icc.mp hl).2
          have hlt := sizeAt_strictAnti hstep h1 h2
          change sz l < n at hlt
          omega
        have hexp_sum : ∑ l ∈ Finset.Icc 1 T, Real.exp (-(c₃ / 2) * (sz l : ℝ)) ≤
            1 / (1 - Real.exp (-(c₃ / 2))) := by
          rw [← Finset.sum_image (f := fun m : ℕ => Real.exp (-(c₃ / 2) * (m : ℝ))) hinj]
          exact (Finset.sum_le_sum_of_subset_of_nonneg himg_sub
            (fun _ _ _ => (Real.exp_pos _).le)).trans (geom_sum_exp_le (half_pos hc₃_pos) (n + 1))
        refine hsum_l.trans ?_
        calc
          C₄ * (C₅ * p) ^ p * ∑ l ∈ Finset.Icc 1 T, Real.exp (-(c₃ / 2) * (sz l : ℝ))
            ≤ C₄ * (C₅ * p) ^ p * (1 / (1 - Real.exp (-(c₃ / 2)))) :=
              mul_le_mul_of_nonneg_left hexp_sum (by positivity)
          _ = (C₄ / (1 - Real.exp (-(c₃ / 2)))) * (C₅ * p) ^ p := by ring
      -- Bound the bounded-size surviving term at step `T` (`sz T < n₁`).
      have hterm_T :
          (∑ w ∈ layerSet (sz T), survMass K₁ W sz z₀ T w * Φ w) ≤ (C₅ * p) ^ p := by
        have hszT_lt : sz T < n₁ := sizeAt_stopTime_lt hstep
        have hΦT : ∀ w ∈ layerSet (sz T), Φ w ≤ (C₅ * p) ^ p := fun w hw => by
          refine (hΦ_crude T w hw).trans (Real.rpow_le_rpow (by positivity) ?_ hp_pos.le)
          have hnp : (sz T : ℝ) + p ≤ ((n₁ : ℝ) + 1) * p := by
            have : (sz T : ℝ) ≤ (n₁ : ℝ) := by exact_mod_cast hszT_lt.le
            nlinarith
          have hmax : (n₁ : ℝ) + 1 ≤ max M ((n₁ : ℝ) + 1) := le_max_right _ _
          calc
            Ccr * ((sz T : ℝ) + p) ≤ Ccr * (((n₁ : ℝ) + 1) * p) :=
              mul_le_mul_of_nonneg_left hnp hCcr.le
            _ = (Ccr * ((n₁ : ℝ) + 1)) * p := by ring
            _ ≤ C₅ * p := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hmax hCcr.le) hp_pos.le
        have h1 : (∑ w ∈ layerSet (sz T), survMass K₁ W sz z₀ T w * Φ w) ≤
            (∑ w ∈ layerSet (sz T), survMass K₁ W sz z₀ T w) * (C₅ * p) ^ p := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun w hw =>
            mul_le_mul_of_nonneg_left (hΦT w hw) (survMass_nonneg hW_nn sz z₀ T w)
        exact h1.trans (mul_le_of_le_one_left (by positivity)
          (sum_survMass_le_one hW_nn sz hz₀_mem hnorm (le_refl T)))
      -- Sum the disjoint `p`-th moment costs BEFORE taking the `p`-th root.
      have hΦz₀ : (ep z₀) ^ p ≤ A₅ * (C₅ * p) ^ p := by
        have hsum_all := hteles.trans (add_le_add hexit_cost hterm_T)
        refine hsum_all.trans_eq ?_
        dsimp [A₅]; ring
      have hep_z₀ : ep z₀ ≤ A₅ * C₅ * p := by
        have hroot := Real.rpow_le_rpow (Real.rpow_nonneg (le_max_right _ _) p) hΦz₀ (by positivity : (0 : ℝ) ≤ 1 / p)
        rw [← Real.rpow_mul (le_max_right _ _), mul_one_div_cancel hp_pos.ne', Real.rpow_one,
          Real.mul_rpow (zero_le_one.trans hA₅_ge1) (by positivity),
          ← Real.rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hroot
        have hA_pow : A₅ ^ (1 / p) ≤ A₅ := by
          have h1p : 1 / p ≤ (1 : ℝ) := (div_le_one hp_pos).mpr hp
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hA₅_ge1 h1p
        exact hroot.trans ((mul_le_mul_of_nonneg_right hA_pow (by positivity)).trans_eq (by ring))
      have hlm_z₀ : LAT07.lowerMoment J e p z₀ ≤ D * p * (n : ℝ) ^ (1 / 3 : ℝ) + ep z₀ := by
        dsimp [ep, z₀, n]
        linarith [le_max_left (LAT07.lowerMoment J e p (i, j) - D * p * ((i + j : ℕ) : ℝ) ^ (1 / 3 : ℝ)) 0]
      have hA_scale : A₅ * C₅ * p ≤ A₅ * C₅ * p * (n : ℝ) ^ (1 / 3 : ℝ) :=
        le_mul_of_one_le_right (by positivity) hn13_ge1
      have htot : LAT07.lowerMoment J e p z₀ ≤ (D + A₅ * C₅) * p * (n : ℝ) ^ (1 / 3 : ℝ) := by
        linarith
      exact htot.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hp_pos.le) (by positivity))
  refine ⟨hmem.1, ?_, hmem.2.1, by rwa [← hn_cast]⟩
  rw [hmem.2.2, ← hn_cast]
  exact ENNReal.ofReal_le_ofReal hscalar

/-- **Full interior point estimate of Proposition `prop:point` (`ksz.tex:724-728, eq:point`)**:
for every closed set `K` contained in the open velocity range `(b.velocity J.hi, b.velocity J.lo)`,
there is one uniform constant `C > 0` such that for every `e : Environment`, every `i, j : ℕ` with
`1 ≤ i + j` and `i / (i + j) ∈ K`, and every finite real `p ≥ 1`,
`‖G(0, (i, j)) - f(i, j)‖_p ≤ C p n^(1/3)`. -/
theorem point_moment (srcIn : IN01.Source) {b : Boundary} {r : Rule} (J : TiltWindow b r)
    {K : Set ℝ} (hK_closed : IsClosed K) (hK_sub : K ⊆ Ioo (b.velocity J.hi) (b.velocity J.lo)) :
    ∃ C > 0,
      ∀ (e : Environment) (i j : ℕ), 1 ≤ i + j →
        (i : ℝ) / ((i : ℝ) + (j : ℝ)) ∈ K →
        ∀ p : ℝ, 1 ≤ p →
          let centered := fun ω : Noise =>
            height r ω (0, 0) (i + j) i - J.shape (i : ℝ) (j : ℝ)
          MemLp centered (ENNReal.ofReal p) (e.law : Measure Noise) ∧
          eLpNorm centered (ENNReal.ofReal p) (e.law : Measure Noise) ≤
            ENNReal.ofReal (C * p * ((i : ℝ) + (j : ℝ)) ^ (1 / 3 : ℝ)) ∧
          Integrable (fun ω => |centered ω| ^ p) (e.law : Measure Noise) ∧
          (∫ ω, |centered ω| ^ p ∂(e.law : Measure Noise)) ^ (1 / p) ≤
            C * p * ((i : ℝ) + (j : ℝ)) ^ (1 / 3 : ℝ) := by
  obtain ⟨Clo, hClo, hlow⟩ := point_lower_moment srcIn J hK_closed hK_sub
  obtain ⟨Chi, hChi, hupp⟩ := LAT06.point_upper_moment_subinterval srcIn J hK_sub
  refine ⟨Clo + Chi, add_pos hClo hChi, fun e i j hij hdir p hp => ?_⟩
  intro centered
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have hmeas_c : Measurable centered := (height_meas r (0, 0) (i + j) i).sub measurable_const
  let posExcess : Noise → ℝ := fun ω => max (height r ω (0, 0) (i + j) i - J.shape (i : ℝ) (j : ℝ)) 0
  have hlow_bd := (hlow e i j hij hdir p hp).2.1
  have hupp_bd := (hupp e i j hij hdir p hp).2.1
  have hdom : ∀ᵐ ω ∂(e.law : Measure Noise),
      ‖centered ω‖ ≤ (LAT07.lowerExcess J i j + posExcess) ω := by
    refine ae_of_all _ fun ω => ?_
    rw [Real.norm_eq_abs]
    change |height r ω (0, 0) (i + j) i - J.shape (i : ℝ) (j : ℝ)| ≤
      max (J.shape (i : ℝ) (j : ℝ) - height r ω (0, 0) (i + j) i) 0 +
      max (height r ω (0, 0) (i + j) i - J.shape (i : ℝ) (j : ℝ)) 0
    have hl1 := le_max_left (J.shape (i : ℝ) (j : ℝ) - height r ω (0, 0) (i + j) i) 0
    have hl2 := le_max_right (J.shape (i : ℝ) (j : ℝ) - height r ω (0, 0) (i + j) i) 0
    have hu1 := le_max_left (height r ω (0, 0) (i + j) i - J.shape (i : ℝ) (j : ℝ)) 0
    have hu2 := le_max_right (height r ω (0, 0) (i + j) i - J.shape (i : ℝ) (j : ℝ)) 0
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hbound : eLpNorm centered (ENNReal.ofReal p) (e.law : Measure Noise) ≤
      ENNReal.ofReal ((Clo + Chi) * p * ((i : ℝ) + (j : ℝ)) ^ (1 / 3 : ℝ)) := by
    have h1 := eLpNorm_mono_ae_real (p := ENNReal.ofReal p) hmeas_c.aestronglyMeasurable hdom
    have h2 : eLpNorm (LAT07.lowerExcess J i j + posExcess) (ENNReal.ofReal p) (e.law : Measure Noise) ≤
        eLpNorm (LAT07.lowerExcess J i j) (ENNReal.ofReal p) (e.law : Measure Noise) +
        eLpNorm posExcess (ENNReal.ofReal p) (e.law : Measure Noise) :=
      eLpNorm_add_le hp_enn
    refine ((h1.trans h2).trans (add_le_add hlow_bd hupp_bd)).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  exact LAT04.integrable_rpow_and_norm_le_of_eLpNorm_le hmeas_c.aestronglyMeasurable hp
    (by positivity) hbound

/-- Translation of a noise realization by `src : Site`. -/
def shiftNoise (src : Site) (ω : Noise) : Noise :=
  fun z => ω (src.1 + z.1, src.2 + z.2)

theorem height_eq_shiftNoise (r : Rule) (ω : Noise) (src : Site) (n i : ℕ) :
    height r ω src n i = height r (shiftNoise src ω) (0, 0) n i := by
  induction n generalizing i with
  | zero => simp [height]
  | succ n ih =>
    simp only [height, shiftNoise, zero_add]
    have hsite : (src.1 + (i : ℤ), src.2 + ((n + 1 : ℕ) : ℤ) - (i : ℤ)) =
        (src.1 + (i : ℤ), src.2 + (((n + 1 : ℕ) : ℤ) - (i : ℤ))) := by
      ext <;> ring
    rw [hsite]
    split_ifs
    · rw [ih 0]
    · rw [ih n]
    · rw [ih (i - 1), ih i]

theorem measurePreserving_shiftNoise (e : Environment) (src : Site) :
    MeasurePreserving (shiftNoise src) (e.law : Measure Noise) (e.law : Measure Noise) := by
  have hlaw : (e.law : Measure Noise) = Stationary.iid Site Boundary.uniform := by
    have hq := e.independent.map_fun_eq_infinitePi_map (fun p => measurable_pi_apply p)
    have hid : (fun ω : Noise => fun p => ω p) = id := rfl
    rw [hid, Measure.map_id] at hq
    simp_rw [e.uniform] at hq
    exact hq
  rw [hlaw]
  have hinj : Function.Injective (fun z : Site => (src.1 + z.1, src.2 + z.2)) := by
    intro z₁ z₂ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Prod.ext (add_left_cancel h1) (add_left_cancel h2)
  exact ⟨Measurable.of_eval fun _ => measurable_pi_apply _,
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ => Boundary.uniform) hinj⟩

/-- Translation-invariant version of `point_moment` for an arbitrary source `src : Site`. -/
theorem point_moment_from (srcIn : IN01.Source) {b : Boundary} {r : Rule} (J : TiltWindow b r)
    {K : Set ℝ} (hK_closed : IsClosed K) (hK_sub : K ⊆ Ioo (b.velocity J.hi) (b.velocity J.lo)) :
    ∃ C > 0,
      ∀ (e : Environment) (src : Site) (i j : ℕ), 1 ≤ i + j →
        (i : ℝ) / ((i : ℝ) + (j : ℝ)) ∈ K →
        ∀ p : ℝ, 1 ≤ p →
          let centered := fun ω : Noise =>
            height r ω src (i + j) i - J.shape (i : ℝ) (j : ℝ)
          MemLp centered (ENNReal.ofReal p) (e.law : Measure Noise) ∧
          eLpNorm centered (ENNReal.ofReal p) (e.law : Measure Noise) ≤
            ENNReal.ofReal (C * p * ((i : ℝ) + (j : ℝ)) ^ (1 / 3 : ℝ)) ∧
          Integrable (fun ω => |centered ω| ^ p) (e.law : Measure Noise) ∧
          (∫ ω, |centered ω| ^ p ∂(e.law : Measure Noise)) ^ (1 / p) ≤
            C * p * ((i : ℝ) + (j : ℝ)) ^ (1 / 3 : ℝ) := by
  obtain ⟨C, hC, hmain⟩ := point_moment srcIn J hK_closed hK_sub
  refine ⟨C, hC, fun e src i j hij hdir p hp => ?_⟩
  intro centered
  let centered₀ : Noise → ℝ := fun ω => height r ω (0, 0) (i + j) i - J.shape (i : ℝ) (j : ℝ)
  have hmeas₀ : Measurable centered₀ := (height_meas r (0, 0) (i + j) i).sub measurable_const
  have hcomp : centered = centered₀ ∘ shiftNoise src := by
    funext ω
    dsimp [centered, centered₀, Function.comp_apply]
    rw [height_eq_shiftNoise]
  have hmp := measurePreserving_shiftNoise e src
  have hbd : eLpNorm centered (ENNReal.ofReal p) (e.law : Measure Noise) ≤
      ENNReal.ofReal (C * p * ((i : ℝ) + (j : ℝ)) ^ (1 / 3 : ℝ)) := by
    rw [hcomp, eLpNorm_comp_measurePreserving hmeas₀.aestronglyMeasurable hmp]
    exact (hmain e i j hij hdir p hp).2.1
  exact LAT04.integrable_rpow_and_norm_le_of_eLpNorm_le (hcomp ▸ (hmeas₀.comp hmp.measurable)).aestronglyMeasurable
    hp (by positivity) hbd

end KSZ.Work.LAT08

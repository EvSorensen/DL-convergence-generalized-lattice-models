import KSZ.Work.LAT01
import KSZ.Work.LAT02
import KSZ.Work.LAT03
import KSZ.Velocity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Stationary characteristic moment bounds of all orders (LAT-04)

Implements §3.4 of `ksz.tex` (lines 653–700, Lemma `lem:stationary`, eq. `(stationary)`) for
general boundaries and rules satisfying `b.PC r` and `IN01.Source`:

For every compact interval `[lo, hi] ⊆ {t | b.TiltDomain t}`, there exists one uniform constant
`C > 0` such that for every `s ∈ [lo, hi]`, every `i, j : ℕ` with `n = i + j ≥ 1` and
`|i - v_s n| ≤ 2`, and every finite real `p ≥ 1`,
`‖H^s(i, j) - ℓ_s(i, j)‖_p ≤ C p n^(1/3)`,
exported both on `IN01.law b s (-s) i j` (`stationary_moment_input`) and for a stationary walk
pinned at an arbitrary translated apex `(x, y) : ℤ × ℤ` (`stationary_moment_quadrant`, via `LAT01`),
together with `MemLp` and `Integrable (|·|^p)` statements for downstream consumers (`LAT-06`,
`LAT-07`, `CMP-06`).

Proof structure:
1. Exponential-tail-to-`L^p` conversion (`memLp_and_eLpNorm_le_of_exp_tail`) via the layer-cake
   formula (`lintegral_comp_eq_lintegral_meas_lt_mul`), yielding linear dependence on real `p ≥ 1`.
2. Mixed exponential tails (`mixed_lower_tail` for `H_+ = H^(s + ε, -s)` and `mixed_upper_tail`
   for `H_- = H^(s - ε, -s)`) at `ε = δ n^(-1/3)` via `IN01.mixed` and uniform cubic CGF Taylor
   expansion.
3. Coupled horizontal boundary increment MGF bound `E[exp(λ D_1)] ≤ 1 + C ε` (`coupled_boundary_mgf_le`)
   via the four-exponential / `sinh` inequality and Lipschitz continuity of tilted MGF ratios.
4. Ordinary supporting comparison (`LAT02.input_diff_comparison`) on `uniformInputLaw`, deterministic
   cutoff `k = min i ⌊c₁ u n^(2/3)⌋` and union bound (using no independence between the boundary and
   the selected exit), `LAT03.horizontal_exit_tail` (with `s + ε` stationary exit comparison for
   `H_+`), and conditional Jensen via `Measure.lintegral_compProd` (`coupled_diff_comparison_lp`).

The scalar four-exponential inequality and quadratic Taylor remainder helper are adapted from
`kolodziejek/lattice-growth-lean` at revision `2c1e4ccb9109887d45d4531d14856012c2d60193` (Apache-2.0,
`LatticeGrowth/KPZ/ExactExit.lean` and `LatticeGrowth/Analysis/ExitCGFExpansion.lean`).
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal unitInterval Classical
open KSZ.Model

noncomputable section

namespace KSZ.Work.LAT04

private local instance : IsProbabilityMeasure Boundary.uniform where
  measure_univ := by
    rw [Boundary.uniform, Measure.restrict_apply_univ, Real.volume_Ioo]
    simp

private local instance (b : Boundary) : IsProbabilityMeasure b.incoming := by
  unfold Boundary.incoming
  infer_instance

private local instance (b : Boundary) : IsProbabilityMeasure b.diffLaw := by
  have hm : Measurable Boundary.difference := measurable_fst.sub measurable_snd
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance

/-! ## Section 1: Stationary mean plane and exponential-tail-to-`L^p` conversion -/

/-- The stationary centering plane `ℓ_s(i, j) = i K_μ'(s) + j K_ν'(-s)`. -/
def stationaryPlane (b : Boundary) (s : ℝ) (i j : ℕ) : ℝ :=
  (i : ℝ) * tiltMoment b.μ 1 s + (j : ℝ) * tiltMoment b.ν 1 (-s)

theorem stationaryPlane_eq_means (b : Boundary) {s : ℝ} (hs : b.TiltDomain s) (i j : ℕ) :
    stationaryPlane b s i j = (i : ℝ) * meanOf (b.tilt hs).μ + (j : ℝ) * meanOf (b.tilt hs).ν := by
  simp only [stationaryPlane, tiltMoment, pow_one, meanOf]
  rfl

theorem stationaryPlane_eq_cgf (b : Boundary) {s : ℝ} (hs : b.TiltDomain s) (i j : ℕ) :
    stationaryPlane b s i j =
      (i : ℝ) * deriv (cgf id (b.μ : Measure ℝ)) s +
        (j : ℝ) * deriv (cgf id (b.ν : Measure ℝ)) (-s) := by
  rw [stationaryPlane, tiltMean_eq_cgf hs.1, tiltMean_eq_cgf hs.2]

/-- Convert an `eLpNorm` bound for `p ≥ 1` into `MemLp`, `Integrable (|·|^p)`, and the explicit
Bochner `p`-th moment bound. -/
theorem integrable_rpow_and_norm_le_of_eLpNorm_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : AEStronglyMeasurable f P) {p M : ℝ} (hp : 1 ≤ p) (hM : 0 ≤ M)
    (hbound : eLpNorm f (ENNReal.ofReal p) P ≤ ENNReal.ofReal M) :
    MemLp f (ENNReal.ofReal p) P ∧
      eLpNorm f (ENNReal.ofReal p) P ≤ ENNReal.ofReal M ∧
      Integrable (fun ω => |f ω| ^ p) P ∧
      (∫ ω, |f ω| ^ p ∂P) ^ (1 / p) ≤ M := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmem : MemLp f (ENNReal.ofReal p) P := hbound.trans_lt ENNReal.ofReal_lt_top
  have hint_norm := hmem.integrable_norm_rpow hp0 hp_top
  rw [ENNReal.toReal_ofReal hp_pos.le] at hint_norm
  have hint : Integrable (fun ω => |f ω| ^ p) P := by
    simpa only [Real.norm_eq_abs] using hint_norm
  refine ⟨hmem, hbound, hint, ?_⟩
  have heq : eLpNorm f (ENNReal.ofReal p) P = ENNReal.ofReal ((∫ ω, |f ω| ^ p ∂P) ^ (1 / p)) := by
    rw [eLpNorm_eq_eLpNorm' hp0 hp_top hf, eLpNorm'_eq_lintegral_eNorm,
      ENNReal.toReal_ofReal hp_pos.le]
    have hl : (∫⁻ ω, ‖f ω‖ₑ ^ p ∂P) = ENNReal.ofReal (∫ ω, |f ω| ^ p ∂P) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => Real.rpow_nonneg (abs_nonneg _) _)]
      refine lintegral_congr fun ω => ?_
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
    rw [hl, ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)
      (by positivity)]
  rw [heq] at hbound
  exact (ENNReal.ofReal_le_ofReal_iff hM).mp hbound

private theorem integral_exp_neg_mul_Ioi {r : ℝ} (hr : 0 < r) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-(r * t))) = r⁻¹ := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (1 : ℝ)) zero_lt_one hr
  have heq : (fun t : ℝ => t ^ ((1 : ℝ) - 1) * Real.exp (-(r * t))) =
      fun t : ℝ => Real.exp (-(r * t)) := by
    funext t; rw [sub_self, Real.rpow_zero, one_mul]
  rw [heq, Real.rpow_one, Real.Gamma_one, mul_one, one_div] at h
  exact h

/-- Integrate a uniform exponential tail `P{t < X} ≤ A exp(-c t / S)` via the layer-cake formula to
obtain `MemLp` and a linear-in-`p` `L^p` norm bound `(2 A / c) p S` for every real `p ≥ 1`. -/
theorem memLp_and_eLpNorm_le_of_exp_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hmeas : Measurable X) (hnn : ∀ᵐ ω ∂P, 0 ≤ X ω)
    {A c S : ℝ} (hA : 1 ≤ A) (hc : 0 < c) (hS : 0 < S)
    (htail : ∀ t : ℝ, 0 ≤ t → P.real {ω | t < X ω} ≤ A * Real.exp (-c * t / S))
    {p : ℝ} (hp : 1 ≤ p) :
    MemLp X (ENNReal.ofReal p) P ∧
      eLpNorm X (ENNReal.ofReal p) P ≤ ENNReal.ofReal ((2 * A / c) * p * S) ∧
      Integrable (fun ω => |X ω| ^ p) P ∧
      (∫ ω, |X ω| ^ p ∂P) ^ (1 / p) ≤ (2 * A / c) * p * S := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hA_pos : 0 < A := zero_lt_one.trans_le hA
  have hbound : eLpNorm X (ENNReal.ofReal p) P ≤ ENNReal.ofReal ((2 * A / c) * p * S) := by
    rw [eLpNorm_eq_eLpNorm' hp0 hp_top hmeas.aestronglyMeasurable, eLpNorm'_eq_lintegral_eNorm,
      ENNReal.toReal_ofReal hp_pos.le]
    -- Rewrite `∫⁻ ω, ‖X ω‖ₑ ^ p ∂P` via `lintegral_comp_eq_lintegral_meas_lt_mul`.
    let g : ℝ → ℝ := fun t => p * t ^ (p - 1)
    have hg_cont : ContinuousOn g (Ici 0) := by
      intro t ht
      by_cases hp1 : p = 1
      · subst hp1
        have : g = fun _ => 1 := by funext x; simp [g]
        rw [this]; exact continuousOn_const t ht
      · have hpm1 : 0 < p - 1 := sub_pos.mpr (lt_of_le_of_ne hp (Ne.symm hp1))
        exact (continuousAt_const.mul
          (ContinuousAt.rpow_const continuousAt_id (Or.inr hpm1.le))).continuousWithinAt
    have hg_int : ∀ x : ℝ, 0 ≤ x → IntervalIntegrable g volume 0 x := fun x hx =>
      (hg_cont.mono (by
        rw [uIcc_of_le hx]
        exact fun t ht => ht.1)).intervalIntegrable
    have hftc : ∀ x : ℝ, 0 ≤ x → (∫ t in (0 : ℝ)..x, g t) = x ^ p := fun x hx => by
      have hd : ∀ t ∈ uIcc (0 : ℝ) x, HasDerivAt (fun y : ℝ => y ^ p) (g t) t := fun t _ =>
        Real.hasDerivAt_rpow_const (Or.inr hp)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hg_int x hx),
        Real.zero_rpow hp_pos.ne', sub_zero]
    have hcake := lintegral_comp_eq_lintegral_meas_lt_mul (μ := P) (f := X) (g := g)
      hnn hmeas.aemeasurable (fun t ht => hg_int t ht.le)
      (by
        filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
        exact mul_nonneg hp_pos.le (Real.rpow_nonneg (le_of_lt ht) _))
    have hlhs : (∫⁻ ω, ‖X ω‖ₑ ^ p ∂P) = ∫⁻ ω, ENNReal.ofReal (∫ t in (0 : ℝ)..X ω, g t) ∂P := by
      refine lintegral_congr_ae ?_
      filter_upwards [hnn] with ω hω
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hω,
        ENNReal.ofReal_rpow_of_nonneg hω hp_pos.le, hftc (X ω) hω]
    rw [hlhs, hcake]
    -- Pointwise elementary bound: `t^(p-1) ≤ (2 p S / c)^(p-1) exp(c t / (2 S))` for `t > 0`.
    let K : ℝ := 2 * p * S / c
    have hK_pos : 0 < K := by dsimp [K]; positivity
    have hr_pos : 0 < c / (2 * S) := by positivity
    have hpt : ∀ t ∈ Ioi (0 : ℝ),
        P {ω | t < X ω} * ENNReal.ofReal (g t) ≤
          ENNReal.ofReal ((A * p * K ^ (p - 1)) * Real.exp (-((c / (2 * S)) * t))) := by
      intro t ht
      have ht_pos : 0 < t := ht
      have hmeas_le : P {ω | t < X ω} ≤ ENNReal.ofReal (A * Real.exp (-c * t / S)) := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
        exact ENNReal.ofReal_le_ofReal (htail t ht_pos.le)
      have hpow_le : t ^ (p - 1) ≤ K ^ (p - 1) * Real.exp ((c / (2 * S)) * t) := by
        have hy_pos : 0 < t / K := div_pos ht_pos hK_pos
        have hy_le : t / K ≤ Real.exp (t / K) := by linarith [Real.add_one_le_exp (t / K)]
        have h1 : (t / K) ^ (p - 1) ≤ (Real.exp (t / K)) ^ (p - 1) :=
          Real.rpow_le_rpow hy_pos.le hy_le (sub_nonneg.mpr hp)
        rw [Real.div_rpow ht_pos.le hK_pos.le, ← Real.exp_mul,
          div_le_iff₀ (Real.rpow_pos_of_pos hK_pos _)] at h1
        have hexp_le : Real.exp (t / K * (p - 1)) ≤ Real.exp ((c / (2 * S)) * t) := by
          apply Real.exp_le_exp.mpr
          have heq : t / K * (p - 1) = ((p - 1) / p) * ((c / (2 * S)) * t) := by
            dsimp [K]; field_simp [hp_pos.ne', hc.ne', hS.ne']
          rw [heq]
          have hfrac : (p - 1) / p ≤ 1 := (div_le_one hp_pos).mpr (by linarith)
          exact mul_le_of_le_one_left (by positivity) hfrac
        refine h1.trans ?_
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hexp_le (Real.rpow_nonneg hK_pos.le _)
      have hmul_le : A * Real.exp (-c * t / S) * g t ≤
          (A * p * K ^ (p - 1)) * Real.exp (-((c / (2 * S)) * t)) := by
        have hprod : Real.exp (-c * t / S) * Real.exp ((c / (2 * S)) * t) =
            Real.exp (-((c / (2 * S)) * t)) := by
          rw [← Real.exp_add]; congr 1; field_simp [hS.ne']; ring
        calc
          A * Real.exp (-c * t / S) * (p * t ^ (p - 1))
            ≤ A * Real.exp (-c * t / S) * (p * (K ^ (p - 1) * Real.exp ((c / (2 * S)) * t))) := by
              gcongr
          _ = (A * p * K ^ (p - 1)) * (Real.exp (-c * t / S) * Real.exp ((c / (2 * S)) * t)) := by
              ring
          _ = (A * p * K ^ (p - 1)) * Real.exp (-((c / (2 * S)) * t)) := by rw [hprod]
      have hg_nn : 0 ≤ g t := mul_nonneg hp_pos.le (Real.rpow_nonneg ht_pos.le _)
      calc
        P {ω | t < X ω} * ENNReal.ofReal (g t)
          ≤ ENNReal.ofReal (A * Real.exp (-c * t / S)) * ENNReal.ofReal (g t) := by
            gcongr
        _ = ENNReal.ofReal (A * Real.exp (-c * t / S) * g t) :=
            (ENNReal.ofReal_mul (by positivity)).symm
        _ ≤ ENNReal.ofReal ((A * p * K ^ (p - 1)) * Real.exp (-((c / (2 * S)) * t))) :=
            ENNReal.ofReal_le_ofReal hmul_le
    have hlint_le :
        (∫⁻ t in Ioi (0 : ℝ), P {ω | t < X ω} * ENNReal.ofReal (g t)) ≤
          ENNReal.ofReal (A * K ^ p) := by
      have hmono :
          (∫⁻ t in Ioi (0 : ℝ), P {ω | t < X ω} * ENNReal.ofReal (g t)) ≤
            ∫⁻ t in Ioi (0 : ℝ),
              ENNReal.ofReal ((A * p * K ^ (p - 1)) * Real.exp (-((c / (2 * S)) * t))) := by
        refine lintegral_mono_ae ?_
        filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
        exact hpt t ht
      have hint_exp : IntegrableOn (fun t : ℝ => Real.exp (-((c / (2 * S)) * t))) (Ioi 0) volume := by
        simpa only [neg_mul] using exp_neg_integrableOn_Ioi 0 hr_pos
      have hval_exp : (∫ t in Ioi (0 : ℝ), Real.exp (-((c / (2 * S)) * t))) = 2 * S / c := by
        rw [integral_exp_neg_mul_Ioi hr_pos, inv_div]
      have hconst_nn : 0 ≤ A * p * K ^ (p - 1) := by positivity
      have hofReal :
          (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((A * p * K ^ (p - 1)) *
              Real.exp (-((c / (2 * S)) * t)))) =
            ENNReal.ofReal (A * K ^ p) := by
        rw [← ofReal_integral_eq_lintegral_ofReal (hint_exp.const_mul _)
          (ae_of_all _ fun _ => mul_nonneg hconst_nn (Real.exp_pos _).le),
          integral_const_mul, hval_exp]
        congr 1
        have hKp : K ^ (p - 1) * K = K ^ p := by
          rw [← Real.rpow_add_one hK_pos.ne', sub_add_cancel]
        calc
          A * p * K ^ (p - 1) * (2 * S / c) = A * (K ^ (p - 1) * (2 * p * S / c)) := by ring
          _ = A * (K ^ (p - 1) * K) := rfl
          _ = A * K ^ p := by rw [hKp]
      exact hmono.trans_eq hofReal
    have hpow := ENNReal.rpow_le_rpow hlint_le (by positivity : 0 ≤ 1 / p)
    refine hpow.trans ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ A * K ^ p) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.mul_rpow hA_pos.le (Real.rpow_nonneg hK_pos.le _),
      ← Real.rpow_mul hK_pos.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    have hA_rpow : A ^ (1 / p) ≤ A := by
      have h1p : 1 / p ≤ 1 := (div_le_one hp_pos).mpr hp
      exact (Real.rpow_le_rpow_of_exponent_le hA h1p).trans_eq (Real.rpow_one A)
    calc
      A ^ (1 / p) * K ≤ A * K := mul_le_mul_of_nonneg_right hA_rpow hK_pos.le
      _ = (2 * A / c) * p * S := by dsimp [K]; ring
  exact integrable_rpow_and_norm_le_of_eLpNorm_le hmeas.aestronglyMeasurable hp (by positivity) hbound

/-! ## Section 2: Quadratic Taylor remainder for CGF and mixed exponential tails -/

private theorem nonneg_on_unit_of_hasDerivAt_nonneg {ϕ ϕ' : ℝ → ℝ} (h0 : ϕ 0 = 0)
    (hd : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt ϕ (ϕ' u) u)
    (hge : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ ϕ' u) :
    ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ ϕ u := by
  have hcont : ContinuousOn ϕ (Icc 0 1) :=
    fun u hu => (hd u hu).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ ϕ (interior (Icc 0 1)) :=
    fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt
  have hle := (convex_Icc (0 : ℝ) 1).mul_sub_le_image_sub_of_le_deriv hcont hdiff (C := 0)
    (fun u hu => by rw [(hd u (interior_subset hu)).deriv]; exact hge u (interior_subset hu))
  intro u hu
  have h := hle 0 ⟨le_rfl, zero_le_one⟩ u hu hu.1
  linarith

private theorem abs_le_on_unit_of_hasDerivAt_abs_le {g g' B B' : ℝ → ℝ}
    (hg0 : g 0 = 0) (hB0 : B 0 = 0)
    (hdg : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' u) u)
    (hdB : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt B (B' u) u)
    (hbd : ∀ u ∈ Icc (0 : ℝ) 1, |g' u| ≤ B' u) :
    ∀ u ∈ Icc (0 : ℝ) 1, |g u| ≤ B u := by
  have hsub := nonneg_on_unit_of_hasDerivAt_nonneg (ϕ := fun u => B u - g u)
    (ϕ' := fun u => B' u - g' u) (by simp [hg0, hB0])
    (fun u hu => (hdB u hu).sub (hdg u hu))
    (fun u hu => by linarith [(le_abs_self (g' u)).trans (hbd u hu)])
  have hadd := nonneg_on_unit_of_hasDerivAt_nonneg (ϕ := fun u => B u + g u)
    (ϕ' := fun u => B' u + g' u) (by simp [hg0, hB0])
    (fun u hu => (hdB u hu).add (hdg u hu))
    (fun u hu => by linarith [(neg_le_abs (g' u)).trans (hbd u hu)])
  intro u hu
  exact abs_le.mpr ⟨by linarith [hadd u hu], by linarith [hsub u hu]⟩

/-- Quadratic Taylor remainder bound with signed step `t : ℝ`. Adapted from
`lattice-growth-lean` (`ExitCGFExpansion.lean`, Apache-2.0). -/
private theorem abs_sub_quadratic_taylor_le {f : ℝ → ℝ} {x t M : ℝ}
    (hd : ∀ n < 3, ∀ z ∈ uIcc x (x + t), DifferentiableAt ℝ (iteratedDeriv n f) z)
    (hM : ∀ z ∈ uIcc x (x + t), |iteratedDeriv 3 f z| ≤ M) :
    |f (x + t) - f x - t * deriv f x - (1 / 2) * iteratedDeriv 2 f x * t ^ 2| ≤
      M / 6 * |t| ^ 3 := by
  have hmem (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : x + u * t ∈ uIcc x (x + t) := by
    have heq : x + u * t = (1 - u) • x + u • (x + t) := by simp only [smul_eq_mul]; ring
    rw [heq]
    exact (convex_uIcc x (x + t)) left_mem_uIcc right_mem_uIcc
      (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u)
  have hcomp (n : ℕ) (hn : n < 3) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun v => iteratedDeriv n f (x + v * t))
        (iteratedDeriv (n + 1) f (x + u * t) * t) u := by
    have hz : DifferentiableAt ℝ (iteratedDeriv n f) (x + u * t) := hd n hn _ (hmem u hu)
    have h1 : HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n + 1) f (x + u * t)) (x + u * t) := by
      rw [iteratedDeriv_succ]
      exact hz.hasDerivAt
    have h2 : HasDerivAt (fun v : ℝ => x + v * t) t u := by
      simpa using ((hasDerivAt_id u).mul_const t).const_add x
    exact h1.comp u h2
  let g₂ : ℝ → ℝ := fun u => t ^ 2 * (iteratedDeriv 2 f (x + u * t) - iteratedDeriv 2 f x)
  let g₁ : ℝ → ℝ := fun u => t * (deriv f (x + u * t) - deriv f x) - t ^ 2 * iteratedDeriv 2 f x * u
  let g₀ : ℝ → ℝ := fun u =>
    f (x + u * t) - f x - t * deriv f x * u - (1 / 2) * iteratedDeriv 2 f x * t ^ 2 * u ^ 2
  let B₂ : ℝ → ℝ := fun u => M * |t| ^ 3 * u
  let B₁ : ℝ → ℝ := fun u => M * |t| ^ 3 * u ^ 2 / 2
  let B₀ : ℝ → ℝ := fun u => M * |t| ^ 3 * u ^ 3 / 6
  have hstep₂ : ∀ u ∈ Icc (0 : ℝ) 1, |g₂ u| ≤ B₂ u := by
    refine abs_le_on_unit_of_hasDerivAt_abs_le
      (g' := fun u => t ^ 2 * (iteratedDeriv 3 f (x + u * t) * t))
      (B' := fun _ => M * |t| ^ 3)
      (by simp [g₂]) (by simp [B₂]) ?_ ?_ ?_
    · intro u hu
      have h := ((hcomp 2 (by omega) u hu).sub_const (iteratedDeriv 2 f x)).const_mul (t ^ 2)
      simpa [g₂] using h
    · intro u _
      simpa [B₂] using (hasDerivAt_id u).const_mul (M * |t| ^ 3)
    · intro u hu
      rw [abs_mul, abs_mul, abs_pow]
      have h3 := hM (x + u * t) (hmem u hu)
      calc
        |t| ^ 2 * (|iteratedDeriv 3 f (x + u * t)| * |t|)
          = |t| ^ 3 * |iteratedDeriv 3 f (x + u * t)| := by ring
        _ ≤ |t| ^ 3 * M := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = M * |t| ^ 3 := by ring
  have hstep₁ : ∀ u ∈ Icc (0 : ℝ) 1, |g₁ u| ≤ B₁ u := by
    refine abs_le_on_unit_of_hasDerivAt_abs_le (by simp [g₁]) (by simp [B₁]) ?_ ?_ hstep₂
    · intro u hu
      have h1 := hcomp 1 (by omega) u hu
      simp only [iteratedDeriv_one] at h1
      have h : HasDerivAt g₁
          (t * (iteratedDeriv 2 f (x + u * t) * t) - t ^ 2 * iteratedDeriv 2 f x * 1) u :=
        ((h1.sub_const (deriv f x)).const_mul t).sub
          ((hasDerivAt_id u).const_mul (t ^ 2 * iteratedDeriv 2 f x))
      refine h.congr_deriv ?_
      dsimp [g₂]; ring
    · intro u _
      have h : HasDerivAt B₁ (M * |t| ^ 3 * ((2 : ℕ) * u ^ (2 - 1)) / 2) u :=
        (((hasDerivAt_pow 2 u).const_mul (M * |t| ^ 3)).div_const 2)
      refine h.congr_deriv ?_
      dsimp [B₂]; ring
  have hstep₀ : ∀ u ∈ Icc (0 : ℝ) 1, |g₀ u| ≤ B₀ u := by
    refine abs_le_on_unit_of_hasDerivAt_abs_le (by simp [g₀]) (by simp [B₀]) ?_ ?_ hstep₁
    · intro u hu
      have h0 := hcomp 0 (by omega) u hu
      simp only [iteratedDeriv_zero, zero_add, iteratedDeriv_one] at h0
      have h : HasDerivAt g₀
          (deriv f (x + u * t) * t - t * deriv f x * 1 -
            (1 / 2) * iteratedDeriv 2 f x * t ^ 2 * ((2 : ℕ) * u ^ (2 - 1))) u :=
        (((h0.sub_const (f x)).sub ((hasDerivAt_id u).const_mul (t * deriv f x))).sub
          ((hasDerivAt_pow 2 u).const_mul ((1 / 2) * iteratedDeriv 2 f x * t ^ 2)))
      refine h.congr_deriv ?_
      dsimp [g₁]; ring
    · intro u _
      have h : HasDerivAt B₀ (M * |t| ^ 3 * ((3 : ℕ) * u ^ (3 - 1)) / 6) u :=
        (((hasDerivAt_pow 3 u).const_mul (M * |t| ^ 3)).div_const 6)
      refine h.congr_deriv ?_
      dsimp [B₁]; ring
  have h1 := hstep₀ 1 ⟨zero_le_one, le_rfl⟩
  have hg₀1 : g₀ 1 = f (x + t) - f x - t * deriv f x - (1 / 2) * iteratedDeriv 2 f x * t ^ 2 := by
    dsimp [g₀]; rw [one_mul]; ring
  have hB₀1 : B₀ 1 = M / 6 * |t| ^ 3 := by dsimp [B₀]; ring
  rwa [hg₀1, hB₀1] at h1

private theorem analyticOnNhd_iteratedDeriv_cgf (η : Measure ℝ) (n : ℕ) :
    AnalyticOnNhd ℝ (iteratedDeriv n (cgf id η)) (interior (integrableExpSet id η)) := by
  rw [iteratedDeriv_eq_iterate]
  exact analyticOnNhd_cgf.iterated_deriv n

private theorem exists_iteratedDeriv_cgf_bound (η : Measure ℝ) {K : Set ℝ} (hK : IsCompact K)
    (hsub : K ⊆ interior (integrableExpSet id η)) (n : ℕ) :
    ∃ M ≥ 0, ∀ t ∈ K, |iteratedDeriv n (cgf id η) t| ≤ M := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, le_rfl, fun _ ht => False.elim ht⟩
  have hcont : ContinuousOn (fun t => |iteratedDeriv n (cgf id η) t|) K := fun t ht =>
    ((analyticOnNhd_iteratedDeriv_cgf η n t (hsub ht)).continuousAt.norm).continuousWithinAt
  obtain ⟨t₀, _, hmax⟩ := hK.exists_isMaxOn hne hcont
  exact ⟨|iteratedDeriv n (cgf id η) t₀|, abs_nonneg _, fun t ht => isMaxOn_iff.mp hmax t ht⟩

private theorem markov_exp_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hmeas : Measurable Y) {α t M : ℝ}
    (hα : 0 < α) (hint : Integrable (fun ω => Real.exp (α * Y ω)) P)
    (hM : (∫ ω, Real.exp (α * Y ω) ∂P) ≤ M) :
    P.real {ω | t < Y ω} ≤ M * Real.exp (-α * t) := by
  have hms : MeasurableSet {ω | t < Y ω} := measurableSet_lt measurable_const hmeas
  have hle : Real.exp (α * t) * P.real {ω | t < Y ω} ≤ ∫ ω, Real.exp (α * Y ω) ∂P := by
    have h1 : Real.exp (α * t) * P.real {ω | t < Y ω} =
        ∫ ω, ({ω' | t < Y ω'}).indicator (fun _ => Real.exp (α * t)) ω ∂P := by
      rw [integral_indicator_const _ hms, smul_eq_mul, mul_comm]
    rw [h1]
    refine integral_mono ((integrable_const _).indicator hms) hint fun ω => ?_
    by_cases hω : t < Y ω
    · rw [Set.indicator_of_mem hω]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω.le hα.le)
    · rw [Set.indicator_of_notMem hω]
      exact (Real.exp_pos _).le
  have hpos : 0 < Real.exp (α * t) := Real.exp_pos _
  have hdiv : P.real {ω | t < Y ω} ≤ M / Real.exp (α * t) :=
    (le_div_iff₀' hpos).mpr (hle.trans hM)
  rwa [div_eq_mul_inv, ← Real.exp_neg, show -(α * t) = -α * t by ring] at hdiv

/-- Mixed-transform exponential lower tail for `H_+ = H^(s + ε, -s)` at `ε = δ n^(-1/3)` on the
characteristic band `|i - v_s n| ≤ 2`, uniform on `[lo, hi]`. -/
theorem mixed_lower_tail (src : IN01.Source) {b : Boundary} {r : Rule} (pc : b.PC r)
    {lo hi δ : ℝ} (hδ : 0 < δ)
    (hJ : ∀ t ∈ Icc (lo - 2 * δ) (hi + 2 * δ), b.TiltDomain t) :
    ∃ M ≥ (1 : ℝ),
      ∀ s ∈ Icc lo hi, ∀ i j : ℕ, 1 ≤ i + j →
        |(i : ℝ) - b.velocity s * ((i : ℝ) + (j : ℝ))| ≤ 2 →
        let ε := δ * ((i : ℝ) + (j : ℝ)) ^ (-(1 / 3 : ℝ))
        ∀ t : ℝ, 0 ≤ t →
          (IN01.law b (s + ε) (-s) i j).real
              {ω | t < stationaryPlane b s i j - IN01.fieldAt r ω i j} ≤
            M * Real.exp (-δ * t / ((i : ℝ) + (j : ℝ)) ^ (1 / 3 : ℝ)) := by
  by_cases hord : lo ≤ hi
  swap
  · refine ⟨1, le_rfl, fun s hs => ?_⟩
    exact absurd (hs.1.trans hs.2) hord
  have hμ : Icc (lo - 2 * δ) (hi + 2 * δ) ⊆ interior (integrableExpSet id (b.μ : Measure ℝ)) :=
    fun t ht => (hJ t ht).1
  have hν : Icc (-(hi + 2 * δ)) (-(lo - 2 * δ)) ⊆ interior (integrableExpSet id (b.ν : Measure ℝ)) :=
    fun t ht => by
      have := (hJ (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).2
      simpa using this
  obtain ⟨Mμ, hMμ0, hMμ⟩ := exists_iteratedDeriv_cgf_bound (b.μ : Measure ℝ) isCompact_Icc hμ 3
  obtain ⟨Mν, hMν0, hMν⟩ := exists_iteratedDeriv_cgf_bound (b.ν : Measure ℝ) isCompact_Icc hν 3
  obtain ⟨S2μ, _, hS2μ⟩ := exists_iteratedDeriv_cgf_bound (b.μ : Measure ℝ) isCompact_Icc hμ 2
  obtain ⟨S2ν, _, hS2ν⟩ := exists_iteratedDeriv_cgf_bound (b.ν : Measure ℝ) isCompact_Icc hν 2
  let Smax : ℝ := S2μ + S2ν
  have hSmax_nn : 0 ≤ Smax := add_nonneg (by linarith [hS2μ lo ⟨by linarith, by linarith⟩, abs_nonneg (iteratedDeriv 2 (cgf id (b.μ : Measure ℝ)) lo)])
    (by linarith [hS2ν (-lo) ⟨by linarith, by linarith⟩, abs_nonneg (iteratedDeriv 2 (cgf id (b.ν : Measure ℝ)) (-lo))])
  let M : ℝ := Real.exp (Smax * δ ^ 2 + (Mμ + Mν) / 6 * δ ^ 3)
  have hM_ge1 : 1 ≤ M := Real.one_le_exp (by positivity)
  refine ⟨M, hM_ge1, fun s hs i j hij hchar => ?_⟩
  intro ε t _
  let nR : ℝ := (i : ℝ) + (j : ℝ)
  have hnR_ge1 : 1 ≤ nR := by dsimp [nR]; exact_mod_cast hij
  have hnR_pos : 0 < nR := zero_lt_one.trans_le hnR_ge1
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hε_le : ε ≤ δ := by
    have hr : nR ^ (-(1 / 3 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg hnR_pos.le]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow hnR_ge1 (by norm_num))
    calc
      ε = δ * nR ^ (-(1 / 3 : ℝ)) := rfl
      _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hr hδ.le
      _ = δ := mul_one _
  have h₀ : b.TiltDomain s := hJ s ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h₁ : b.TiltDomain (s + ε) := hJ (s + ε) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hadm : IN01.Admissible b (s + ε) (-s) := IN01.admissible_of_interior h₁ (by simpa using h₀)
  have := hadm.probability i j
  have hcoeff : -((s + ε) + (-s)) = -ε := by ring
  have hmix := IN01.mixed src pc hadm i j
  have hint0 := IN01.mixed_integrable src pc hadm i j
  rw [hcoeff] at hmix hint0
  have hint : Integrable (fun ω => Real.exp (ε * (stationaryPlane b s i j - IN01.fieldAt r ω i j)))
      (IN01.law b (s + ε) (-s) i j) := by
    have heq : (fun ω : IN01.Input i j =>
          Real.exp (ε * (stationaryPlane b s i j - IN01.fieldAt r ω i j))) =
        fun ω : IN01.Input i j =>
          Real.exp (ε * stationaryPlane b s i j) * Real.exp (-ε * IN01.fieldAt r ω i j) := by
      funext ω; rw [← Real.exp_add]; congr 1; ring
    rw [heq]
    exact hint0.const_mul _
  have hmgf_val :
      (∫ ω, Real.exp (ε * (stationaryPlane b s i j - IN01.fieldAt r ω i j))
          ∂IN01.law b (s + ε) (-s) i j) =
        Real.exp (ε * stationaryPlane b s i j + IN01.exponent b (s + ε) (-s) i j) := by
    have heq : (fun ω : IN01.Input i j =>
          Real.exp (ε * (stationaryPlane b s i j - IN01.fieldAt r ω i j))) =
        fun ω : IN01.Input i j =>
          Real.exp (ε * stationaryPlane b s i j) * Real.exp (-ε * IN01.fieldAt r ω i j) := by
      funext ω; rw [← Real.exp_add]; congr 1; ring
    rw [heq, integral_const_mul, hmix, ← Real.exp_add]
  -- Bound the exponent using quadratic Taylor expansion with cubic remainder.
  have hsegμ : uIcc s (s + ε) ⊆ Icc (lo - 2 * δ) (hi + 2 * δ) :=
    uIcc_subset_Icc ⟨by linarith [hs.1], by linarith [hs.2]⟩ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hsegν : uIcc (-s) (-s + (-ε)) ⊆ Icc (-(hi + 2 * δ)) (-(lo - 2 * δ)) :=
    uIcc_subset_Icc ⟨by linarith [hs.2], by linarith [hs.1]⟩ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have htμ := abs_sub_quadratic_taylor_le (f := cgf id (b.μ : Measure ℝ)) (x := s) (t := ε) (M := Mμ)
    (fun m _ z hz => (analyticOnNhd_iteratedDeriv_cgf _ m z (hμ (hsegμ hz))).differentiableAt)
    (fun z hz => hMμ z (hsegμ hz))
  have htν := abs_sub_quadratic_taylor_le (f := cgf id (b.ν : Measure ℝ)) (x := -s) (t := -ε) (M := Mν)
    (fun m _ z hz => (analyticOnNhd_iteratedDeriv_cgf _ m z (hν (hsegν hz))).differentiableAt)
    (fun z hz => hMν z (hsegν hz))
  rw [abs_of_nonneg hε_pos.le] at htμ
  rw [abs_neg, abs_of_nonneg hε_pos.le] at htν
  let Rμ := cgf id (b.μ : Measure ℝ) (s + ε) - cgf id (b.μ : Measure ℝ) s -
    ε * deriv (cgf id (b.μ : Measure ℝ)) s - (1 / 2) * iteratedDeriv 2 (cgf id (b.μ : Measure ℝ)) s * ε ^ 2
  let Rν := cgf id (b.ν : Measure ℝ) (-s + -ε) - cgf id (b.ν : Measure ℝ) (-s) -
    (-ε) * deriv (cgf id (b.ν : Measure ℝ)) (-s) -
    (1 / 2) * iteratedDeriv 2 (cgf id (b.ν : Measure ℝ)) (-s) * (-ε) ^ 2
  have hexp_eq : ε * stationaryPlane b s i j + IN01.exponent b (s + ε) (-s) i j =
      -(1 / 2 : ℝ) * LAT03.imbalance b s i j * ε ^ 2 - (i : ℝ) * Rμ + (j : ℝ) * Rν := by
    unfold stationaryPlane IN01.exponent LAT03.imbalance
    rw [tiltMean_eq_cgf h₀.1, tiltMean_eq_cgf h₀.2, tiltVar_eq_cgf h₀.1, tiltVar_eq_cgf h₀.2]
    dsimp [Rμ, Rν]
    rw [show - -s = s by ring, show -(s + ε) = -s + -ε by ring]
    ring
  have himb_abs : |LAT03.imbalance b s i j| ≤ 2 * Smax := by
    rw [LAT03.imbalance_eq_S_mul b h₀ i j, abs_mul]
    have hS_pos : 0 < tiltVar b.μ s + tiltVar b.ν (-s) := (b.tilt h₀).S_pos
    have hS_le : tiltVar b.μ s + tiltVar b.ν (-s) ≤ Smax := by
      rw [tiltVar_eq_cgf h₀.1, tiltVar_eq_cgf h₀.2]
      have h1 := (le_abs_self _).trans (hS2μ s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      have h2 := (le_abs_self _).trans (hS2ν (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)
      dsimp [Smax]; linarith
    rw [abs_of_pos hS_pos]
    calc
      (tiltVar b.μ s + tiltVar b.ν (-s)) * |(i : ℝ) - b.velocity s * ((i : ℝ) + (j : ℝ))|
        ≤ Smax * 2 := mul_le_mul hS_le hchar (abs_nonneg _) hSmax_nn
      _ = 2 * Smax := by ring
  have hnε3 : nR * ε ^ 3 = δ ^ 3 := by
    have hcube : (nR ^ (-(1 / 3 : ℝ))) ^ 3 = nR⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnR_pos.le]
      norm_num
      exact Real.rpow_neg_one nR
    dsimp [ε]
    calc
      nR * (δ * nR ^ (-(1 / 3 : ℝ))) ^ 3
        = δ ^ 3 * (nR * (nR ^ (-(1 / 3 : ℝ))) ^ 3) := by ring
      _ = δ ^ 3 * (nR * nR⁻¹) := by rw [hcube]
      _ = δ ^ 3 := by rw [mul_inv_cancel₀ hnR_pos.ne', mul_one]
  have hexp_le : ε * stationaryPlane b s i j + IN01.exponent b (s + ε) (-s) i j ≤
      Smax * δ ^ 2 + (Mμ + Mν) / 6 * δ ^ 3 := by
    rw [hexp_eq]
    have h1 : -(1 / 2 : ℝ) * LAT03.imbalance b s i j * ε ^ 2 ≤ Smax * δ ^ 2 := by
      have ha : -LAT03.imbalance b s i j ≤ 2 * Smax := (neg_le_abs _).trans himb_abs
      have hε2 : ε ^ 2 ≤ δ ^ 2 := sq_le_sq' (by linarith) hε_le
      calc
        -(1 / 2 : ℝ) * LAT03.imbalance b s i j * ε ^ 2
          = (1 / 2 : ℝ) * (-LAT03.imbalance b s i j) * ε ^ 2 := by ring
        _ ≤ (1 / 2 : ℝ) * (2 * Smax) * δ ^ 2 := by
            have := mul_le_mul_of_nonneg_left ha (by positivity : (0 : ℝ) ≤ 1 / 2)
            exact mul_le_mul this hε2 (sq_nonneg _) (by positivity)
        _ = Smax * δ ^ 2 := by ring
    have h2 : -(i : ℝ) * Rμ + (j : ℝ) * Rν ≤ (Mμ + Mν) / 6 * δ ^ 3 := by
      have hiR : -(i : ℝ) * Rμ ≤ (i : ℝ) * (Mμ / 6 * ε ^ 3) := by
        have := (neg_le_abs Rμ).trans htμ
        have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℝ) i)
        linarith
      have hjR : (j : ℝ) * Rν ≤ (j : ℝ) * (Mν / 6 * ε ^ 3) :=
        mul_le_mul_of_nonneg_left ((le_abs_self Rν).trans htν) (Nat.cast_nonneg (α := ℝ) j)
      have hM_le : (i : ℝ) * (Mμ / 6 * ε ^ 3) + (j : ℝ) * (Mν / 6 * ε ^ 3) ≤
          nR * ((Mμ + Mν) / 6 * ε ^ 3) := by
        dsimp [nR]
        have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
        have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        have h1' : (i : ℝ) * (Mμ / 6 * ε ^ 3) ≤ (i : ℝ) * ((Mμ + Mν) / 6 * ε ^ 3) := by
          gcongr; linarith
        have h2' : (j : ℝ) * (Mν / 6 * ε ^ 3) ≤ (j : ℝ) * ((Mμ + Mν) / 6 * ε ^ 3) := by
          gcongr; linarith
        linarith
      have hrew : nR * ((Mμ + Mν) / 6 * ε ^ 3) = (Mμ + Mν) / 6 * (nR * ε ^ 3) := by ring
      rw [hrew, hnε3] at hM_le
      linarith
    linarith
  have hmarkov := markov_exp_tail (P := IN01.law b (s + ε) (-s) i j)
    (measurable_const.sub (IN01.fieldAt_meas r i j)) hε_pos hint
    (hmgf_val.trans_le (Real.exp_le_exp.mpr hexp_le)) (t := t)
  refine hmarkov.trans_eq ?_
  congr 2
  dsimp [ε, nR]
  rw [Real.rpow_neg hnR_pos.le, div_eq_mul_inv]
  ring

/-- Mixed-transform exponential upper tail for `H_- = H^(s - ε, -s)` at `ε = δ n^(-1/3)` on the
characteristic band `|i - v_s n| ≤ 2`, uniform on `[lo, hi]`. -/
theorem mixed_upper_tail (src : IN01.Source) {b : Boundary} {r : Rule} (pc : b.PC r)
    {lo hi δ : ℝ} (hδ : 0 < δ)
    (hJ : ∀ t ∈ Icc (lo - 2 * δ) (hi + 2 * δ), b.TiltDomain t) :
    ∃ M ≥ (1 : ℝ),
      ∀ s ∈ Icc lo hi, ∀ i j : ℕ, 1 ≤ i + j →
        |(i : ℝ) - b.velocity s * ((i : ℝ) + (j : ℝ))| ≤ 2 →
        let ε := δ * ((i : ℝ) + (j : ℝ)) ^ (-(1 / 3 : ℝ))
        ∀ t : ℝ, 0 ≤ t →
          (IN01.law b (s - ε) (-s) i j).real
              {ω | t < IN01.fieldAt r ω i j - stationaryPlane b s i j} ≤
            M * Real.exp (-δ * t / ((i : ℝ) + (j : ℝ)) ^ (1 / 3 : ℝ)) := by
  by_cases hord : lo ≤ hi
  swap
  · refine ⟨1, le_rfl, fun s hs => ?_⟩
    exact absurd (hs.1.trans hs.2) hord
  have hμ : Icc (lo - 2 * δ) (hi + 2 * δ) ⊆ interior (integrableExpSet id (b.μ : Measure ℝ)) :=
    fun t ht => (hJ t ht).1
  have hν : Icc (-(hi + 2 * δ)) (-(lo - 2 * δ)) ⊆ interior (integrableExpSet id (b.ν : Measure ℝ)) :=
    fun t ht => by
      have := (hJ (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).2
      simpa using this
  obtain ⟨Mμ, hMμ0, hMμ⟩ := exists_iteratedDeriv_cgf_bound (b.μ : Measure ℝ) isCompact_Icc hμ 3
  obtain ⟨Mν, hMν0, hMν⟩ := exists_iteratedDeriv_cgf_bound (b.ν : Measure ℝ) isCompact_Icc hν 3
  obtain ⟨S2μ, _, hS2μ⟩ := exists_iteratedDeriv_cgf_bound (b.μ : Measure ℝ) isCompact_Icc hμ 2
  obtain ⟨S2ν, _, hS2ν⟩ := exists_iteratedDeriv_cgf_bound (b.ν : Measure ℝ) isCompact_Icc hν 2
  let Smax : ℝ := S2μ + S2ν
  have hSmax_nn : 0 ≤ Smax := add_nonneg
    (by linarith [hS2μ lo ⟨by linarith, by linarith⟩, abs_nonneg (iteratedDeriv 2 (cgf id (b.μ : Measure ℝ)) lo)])
    (by linarith [hS2ν (-lo) ⟨by linarith, by linarith⟩, abs_nonneg (iteratedDeriv 2 (cgf id (b.ν : Measure ℝ)) (-lo))])
  let M : ℝ := Real.exp (Smax * δ ^ 2 + (Mμ + Mν) / 6 * δ ^ 3)
  have hM_ge1 : 1 ≤ M := Real.one_le_exp (by positivity)
  refine ⟨M, hM_ge1, fun s hs i j hij hchar => ?_⟩
  intro ε t _
  let nR : ℝ := (i : ℝ) + (j : ℝ)
  have hnR_ge1 : 1 ≤ nR := by dsimp [nR]; exact_mod_cast hij
  have hnR_pos : 0 < nR := zero_lt_one.trans_le hnR_ge1
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hε_le : ε ≤ δ := by
    have hr : nR ^ (-(1 / 3 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg hnR_pos.le]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow hnR_ge1 (by norm_num))
    calc
      ε = δ * nR ^ (-(1 / 3 : ℝ)) := rfl
      _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hr hδ.le
      _ = δ := mul_one _
  have h₀ : b.TiltDomain s := hJ s ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h₁ : b.TiltDomain (s - ε) := hJ (s - ε) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hadm : IN01.Admissible b (s - ε) (-s) := IN01.admissible_of_interior h₁ (by simpa using h₀)
  have := hadm.probability i j
  have hcoeff : -((s - ε) + (-s)) = ε := by ring
  have hmix := IN01.mixed src pc hadm i j
  have hint0 := IN01.mixed_integrable src pc hadm i j
  rw [hcoeff] at hmix hint0
  have hint : Integrable (fun ω => Real.exp (ε * (IN01.fieldAt r ω i j - stationaryPlane b s i j)))
      (IN01.law b (s - ε) (-s) i j) := by
    have heq : (fun ω : IN01.Input i j =>
          Real.exp (ε * (IN01.fieldAt r ω i j - stationaryPlane b s i j))) =
        fun ω : IN01.Input i j =>
          Real.exp (-ε * stationaryPlane b s i j) * Real.exp (ε * IN01.fieldAt r ω i j) := by
      funext ω; rw [← Real.exp_add]; congr 1; ring
    rw [heq]
    exact hint0.const_mul _
  have hmgf_val :
      (∫ ω, Real.exp (ε * (IN01.fieldAt r ω i j - stationaryPlane b s i j))
          ∂IN01.law b (s - ε) (-s) i j) =
        Real.exp (-ε * stationaryPlane b s i j + IN01.exponent b (s - ε) (-s) i j) := by
    have heq : (fun ω : IN01.Input i j =>
          Real.exp (ε * (IN01.fieldAt r ω i j - stationaryPlane b s i j))) =
        fun ω : IN01.Input i j =>
          Real.exp (-ε * stationaryPlane b s i j) * Real.exp (ε * IN01.fieldAt r ω i j) := by
      funext ω; rw [← Real.exp_add]; congr 1; ring
    rw [heq, integral_const_mul, hmix, ← Real.exp_add]
  have hsegμ : uIcc s (s + (-ε)) ⊆ Icc (lo - 2 * δ) (hi + 2 * δ) :=
    uIcc_subset_Icc ⟨by linarith [hs.1], by linarith [hs.2]⟩ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hsegν : uIcc (-s) (-s + ε) ⊆ Icc (-(hi + 2 * δ)) (-(lo - 2 * δ)) :=
    uIcc_subset_Icc ⟨by linarith [hs.2], by linarith [hs.1]⟩ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have htμ := abs_sub_quadratic_taylor_le (f := cgf id (b.μ : Measure ℝ)) (x := s) (t := -ε) (M := Mμ)
    (fun m _ z hz => (analyticOnNhd_iteratedDeriv_cgf _ m z (hμ (hsegμ hz))).differentiableAt)
    (fun z hz => hMμ z (hsegμ hz))
  have htν := abs_sub_quadratic_taylor_le (f := cgf id (b.ν : Measure ℝ)) (x := -s) (t := ε) (M := Mν)
    (fun m _ z hz => (analyticOnNhd_iteratedDeriv_cgf _ m z (hν (hsegν hz))).differentiableAt)
    (fun z hz => hMν z (hsegν hz))
  rw [abs_neg, abs_of_nonneg hε_pos.le] at htμ
  rw [abs_of_nonneg hε_pos.le] at htν
  let Rμ := cgf id (b.μ : Measure ℝ) (s + -ε) - cgf id (b.μ : Measure ℝ) s -
    (-ε) * deriv (cgf id (b.μ : Measure ℝ)) s -
    (1 / 2) * iteratedDeriv 2 (cgf id (b.μ : Measure ℝ)) s * (-ε) ^ 2
  let Rν := cgf id (b.ν : Measure ℝ) (-s + ε) - cgf id (b.ν : Measure ℝ) (-s) -
    ε * deriv (cgf id (b.ν : Measure ℝ)) (-s) -
    (1 / 2) * iteratedDeriv 2 (cgf id (b.ν : Measure ℝ)) (-s) * ε ^ 2
  have hexp_eq : -ε * stationaryPlane b s i j + IN01.exponent b (s - ε) (-s) i j =
      -(1 / 2 : ℝ) * LAT03.imbalance b s i j * ε ^ 2 - (i : ℝ) * Rμ + (j : ℝ) * Rν := by
    unfold stationaryPlane IN01.exponent LAT03.imbalance
    rw [tiltMean_eq_cgf h₀.1, tiltMean_eq_cgf h₀.2, tiltVar_eq_cgf h₀.1, tiltVar_eq_cgf h₀.2]
    dsimp [Rμ, Rν]
    rw [show - -s = s by ring, show -(s - ε) = -s + ε by ring, show s - ε = s + -ε by ring]
    ring
  have himb_abs : |LAT03.imbalance b s i j| ≤ 2 * Smax := by
    rw [LAT03.imbalance_eq_S_mul b h₀ i j, abs_mul]
    have hS_pos : 0 < tiltVar b.μ s + tiltVar b.ν (-s) := (b.tilt h₀).S_pos
    have hS_le : tiltVar b.μ s + tiltVar b.ν (-s) ≤ Smax := by
      rw [tiltVar_eq_cgf h₀.1, tiltVar_eq_cgf h₀.2]
      have h1 := (le_abs_self _).trans (hS2μ s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      have h2 := (le_abs_self _).trans (hS2ν (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)
      dsimp [Smax]; linarith
    rw [abs_of_pos hS_pos]
    calc
      (tiltVar b.μ s + tiltVar b.ν (-s)) * |(i : ℝ) - b.velocity s * ((i : ℝ) + (j : ℝ))|
        ≤ Smax * 2 := mul_le_mul hS_le hchar (abs_nonneg _) hSmax_nn
      _ = 2 * Smax := by ring
  have hnε3 : nR * ε ^ 3 = δ ^ 3 := by
    have hcube : (nR ^ (-(1 / 3 : ℝ))) ^ 3 = nR⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnR_pos.le]
      norm_num
      exact Real.rpow_neg_one nR
    dsimp [ε]
    calc
      nR * (δ * nR ^ (-(1 / 3 : ℝ))) ^ 3
        = δ ^ 3 * (nR * (nR ^ (-(1 / 3 : ℝ))) ^ 3) := by ring
      _ = δ ^ 3 * (nR * nR⁻¹) := by rw [hcube]
      _ = δ ^ 3 := by rw [mul_inv_cancel₀ hnR_pos.ne', mul_one]
  have hexp_le : -ε * stationaryPlane b s i j + IN01.exponent b (s - ε) (-s) i j ≤
      Smax * δ ^ 2 + (Mμ + Mν) / 6 * δ ^ 3 := by
    rw [hexp_eq]
    have h1 : -(1 / 2 : ℝ) * LAT03.imbalance b s i j * ε ^ 2 ≤ Smax * δ ^ 2 := by
      have ha : -LAT03.imbalance b s i j ≤ 2 * Smax := (neg_le_abs _).trans himb_abs
      have hε2 : ε ^ 2 ≤ δ ^ 2 := sq_le_sq' (by linarith) hε_le
      calc
        -(1 / 2 : ℝ) * LAT03.imbalance b s i j * ε ^ 2
          = (1 / 2 : ℝ) * (-LAT03.imbalance b s i j) * ε ^ 2 := by ring
        _ ≤ (1 / 2 : ℝ) * (2 * Smax) * δ ^ 2 := by
            have := mul_le_mul_of_nonneg_left ha (by positivity : (0 : ℝ) ≤ 1 / 2)
            exact mul_le_mul this hε2 (sq_nonneg _) (by positivity)
        _ = Smax * δ ^ 2 := by ring
    have h2 : -(i : ℝ) * Rμ + (j : ℝ) * Rν ≤ (Mμ + Mν) / 6 * δ ^ 3 := by
      have hiR : -(i : ℝ) * Rμ ≤ (i : ℝ) * (Mμ / 6 * ε ^ 3) := by
        have := (neg_le_abs Rμ).trans htμ
        have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℝ) i)
        linarith
      have hjR : (j : ℝ) * Rν ≤ (j : ℝ) * (Mν / 6 * ε ^ 3) :=
        mul_le_mul_of_nonneg_left ((le_abs_self Rν).trans htν) (Nat.cast_nonneg (α := ℝ) j)
      have hM_le : (i : ℝ) * (Mμ / 6 * ε ^ 3) + (j : ℝ) * (Mν / 6 * ε ^ 3) ≤
          nR * ((Mμ + Mν) / 6 * ε ^ 3) := by
        dsimp [nR]
        have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
        have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        have h1' : (i : ℝ) * (Mμ / 6 * ε ^ 3) ≤ (i : ℝ) * ((Mμ + Mν) / 6 * ε ^ 3) := by
          gcongr; linarith
        have h2' : (j : ℝ) * (Mν / 6 * ε ^ 3) ≤ (j : ℝ) * ((Mμ + Mν) / 6 * ε ^ 3) := by
          gcongr; linarith
        linarith
      have hrew : nR * ((Mμ + Mν) / 6 * ε ^ 3) = (Mμ + Mν) / 6 * (nR * ε ^ 3) := by ring
      rw [hrew, hnε3] at hM_le
      linarith
    linarith
  have hmarkov := markov_exp_tail (P := IN01.law b (s - ε) (-s) i j)
    ((IN01.fieldAt_meas r i j).sub measurable_const) hε_pos hint
    (hmgf_val.trans_le (Real.exp_le_exp.mpr hexp_le)) (t := t)
  refine hmarkov.trans_eq ?_
  congr 2
  dsimp [ε, nR]
  rw [Real.rpow_neg hnR_pos.le, div_eq_mul_inv]
  ring

/-! ## Section 3: Coupled horizontal boundary increment MGF (`E[exp(λ D_1)] ≤ 1 + C ε`) -/

/-- Scalar four-exponential bound (`exp(λ(y - x)) - 1 ≤ 2 (sinh(2λy) - sinh(2λx))`) for `x ≤ y`
and `0 ≤ λ`. Adapted from `lattice-growth-lean` (`ExactExit.lean`, Apache-2.0). -/
private theorem exp_diff_sub_one_le_four_exp {x y t₀ : ℝ} (hxy : x ≤ y) (ht₀ : 0 ≤ t₀) :
    Real.exp (t₀ * (y - x)) - 1 ≤
      (Real.exp (2 * t₀ * y) - Real.exp (2 * t₀ * x)) +
        (Real.exp (-2 * t₀ * x) - Real.exp (-2 * t₀ * y)) := by
  let u : ℝ := Real.exp (t₀ * x)
  let r : ℝ := Real.exp (t₀ * (y - x))
  have hu_pos : 0 < u := Real.exp_pos _
  have hr_ge : 1 ≤ r := Real.one_le_exp (mul_nonneg ht₀ (sub_nonneg.mpr hxy))
  have hr_pos : 0 < r := zero_lt_one.trans_le hr_ge
  have he2x : Real.exp (2 * t₀ * x) = u ^ 2 := by
    dsimp [u]; rw [sq, ← Real.exp_add]; congr 1; ring
  have he2y : Real.exp (2 * t₀ * y) = u ^ 2 * r ^ 2 := by
    dsimp [u, r]; rw [sq, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hen2x : Real.exp (-2 * t₀ * x) = (u ^ 2)⁻¹ := by
    rw [show -2 * t₀ * x = -(2 * t₀ * x) by ring, Real.exp_neg, he2x]
  have hen2y : Real.exp (-2 * t₀ * y) = (u ^ 2 * r ^ 2)⁻¹ := by
    rw [show -2 * t₀ * y = -(2 * t₀ * y) by ring, Real.exp_neg, he2y]
  change r - 1 ≤ _
  rw [he2y, he2x, hen2x, hen2y]
  have hid :
      ((u ^ 2 * r ^ 2 - u ^ 2) + ((u ^ 2)⁻¹ - (u ^ 2 * r ^ 2)⁻¹)) - (r - 1) =
        (r ^ 2 - 1) * (u - (u * r)⁻¹) ^ 2 + (r - 1) * (r + 2) / r := by
    field_simp [hu_pos.ne', hr_pos.ne']
    ring
  have hr2_nn : 0 ≤ r ^ 2 - 1 := by nlinarith
  have hterm1 : 0 ≤ (r ^ 2 - 1) * (u - (u * r)⁻¹) ^ 2 := mul_nonneg hr2_nn (sq_nonneg _)
  have hterm2 : 0 ≤ (r - 1) * (r + 2) / r := div_nonneg (by nlinarith) hr_pos.le
  linarith

private theorem integrable_exp_expTilt {μ : Measure ℝ} [IsProbabilityMeasure μ] {a t : ℝ}
    (hat : a + t ∈ integrableExpSet id μ) :
    Integrable (fun x : ℝ => Real.exp (t * x)) (expTilt μ a) := by
  rw [expTilt, integrable_withDensity_iff_integrable_smul' (measurable_expWeight μ a)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hi : Integrable (fun x : ℝ => Real.exp ((a + t) * x)) μ := hat
  have heq : (fun x : ℝ => (expWeight μ a x).toReal • Real.exp (t * x)) =
      fun x => Real.exp ((a + t) * x) / mgf id μ a := by
    funext x
    unfold expWeight
    rw [smul_eq_mul, ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le mgf_nonneg),
      div_mul_eq_mul_div, ← Real.exp_add, add_mul]
  rw [heq]
  exact hi.div_const _

private theorem lipschitz_mgf_ratio (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {u v r : ℝ} (huv : u ≤ v)
    (h1 : Icc u v ⊆ interior (integrableExpSet id μ))
    (h2 : ∀ t ∈ Icc u v, t + r ∈ interior (integrableExpSet id μ)) :
    ∃ L ≥ (0 : ℝ), ∀ a₁ ∈ Icc u v, ∀ a₂ ∈ Icc u v,
      |mgf id μ (a₂ + r) / mgf id μ a₂ - mgf id μ (a₁ + r) / mgf id μ a₁| ≤ L * |a₂ - a₁| := by
  let g : ℝ → ℝ := fun t => mgf id μ (t + r) / mgf id μ t
  have hana : ∀ t ∈ Icc u v, AnalyticAt ℝ g t := fun t ht => by
    have hshift : AnalyticAt ℝ (fun z : ℝ => z + r) t := analyticAt_id.add analyticAt_const
    have hnum : AnalyticAt ℝ (fun z => mgf id μ (z + r)) t :=
      AnalyticAt.comp (g := mgf id μ) (f := fun z : ℝ => z + r)
        (analyticAt_mgf (X := id) (μ := μ) (h2 t ht)) hshift
    have hden : AnalyticAt ℝ (mgf id μ) t := analyticAt_mgf (X := id) (μ := μ) (h1 ht)
    exact hnum.div hden (mgf_pos (interior_subset (h1 ht))).ne'
  have hcont : ContinuousOn (fun t => |deriv g t|) (Icc u v) := fun t ht =>
    (hana t ht).deriv.continuousAt.norm.continuousWithinAt
  obtain ⟨t₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr huv) hcont
  let L : ℝ := |deriv g t₀|
  refine ⟨L, abs_nonneg _, fun a₁ ha₁ a₂ ha₂ => ?_⟩
  have hm := (convex_Icc u v).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (f' := deriv g)
    (fun t ht => (hana t ht).differentiableAt.hasDerivAt.hasDerivWithinAt)
    (fun t ht => by simpa [Real.norm_eq_abs] using hmax ht) ha₁ ha₂
  simpa [Real.norm_eq_abs, g] using hm

/-- Uniform exponential moment bound `E[exp(λ D_1)] ≤ 1 + C (a₂ - a₁)` for a single coupled
horizontal boundary increment `D_1 = F_{a₂}⁻¹(U) - F_{a₁}⁻¹(U)` at fixed `λ = δ / 2 > 0`. -/
theorem coupled_boundary_mgf_le (b : Boundary) {lo hi δ : ℝ} (hord : lo ≤ hi) (hδ : 0 < δ)
    (hJ : ∀ t ∈ Icc (lo - 2 * δ) (hi + 2 * δ), b.TiltDomain t) :
    ∃ C > 0,
      ∀ a₁ ∈ Icc (lo - δ) (hi + δ), ∀ a₂ ∈ Icc (lo - δ) (hi + δ), a₁ ≤ a₂ →
        let φ := fun u : ℝ =>
          LAT02.lowerQuantile (expTilt (b.μ : Measure ℝ) a₂) u -
            LAT02.lowerQuantile (expTilt (b.μ : Measure ℝ) a₁) u
        Integrable (fun u => Real.exp ((δ / 2) * φ u)) Boundary.uniform ∧
          (∫ u, Real.exp ((δ / 2) * φ u) ∂Boundary.uniform) ≤ 1 + C * (a₂ - a₁) := by
  let lam : ℝ := δ / 2
  have hlam : 0 < lam := half_pos hδ
  have hsub1 : Icc (lo - δ) (hi + δ) ⊆ interior (integrableExpSet id (b.μ : Measure ℝ)) :=
    fun t ht => (hJ t ⟨by linarith [ht.1], by linarith [ht.2]⟩).1
  obtain ⟨L₁, hL₁, hlip₁⟩ := lipschitz_mgf_ratio (b.μ : Measure ℝ) (r := 2 * lam)
    (by linarith : lo - δ ≤ hi + δ) hsub1
    (fun t ht => (hJ (t + 2 * lam) ⟨by dsimp [lam]; linarith [ht.1], by dsimp [lam]; linarith [ht.2]⟩).1)
  obtain ⟨L₂, hL₂, hlip₂⟩ := lipschitz_mgf_ratio (b.μ : Measure ℝ) (r := -(2 * lam))
    (by linarith : lo - δ ≤ hi + δ) hsub1
    (fun t ht => (hJ (t + -(2 * lam)) ⟨by dsimp [lam]; linarith [ht.1], by dsimp [lam]; linarith [ht.2]⟩).1)
  refine ⟨L₁ + L₂ + 1, by linarith, fun a₁ ha₁ a₂ ha₂ hle => ?_⟩
  intro φ
  have ha₁_dom : a₁ ∈ integrableExpSet id (b.μ : Measure ℝ) := interior_subset (hsub1 ha₁)
  have ha₂_dom : a₂ ∈ integrableExpSet id (b.μ : Measure ℝ) := interior_subset (hsub1 ha₂)
  have := expTilt_probability ha₁_dom
  have := expTilt_probability ha₂_dom
  have hint_pos (a : ℝ) (ha : a ∈ Icc (lo - δ) (hi + δ)) (s : ℝ)
      (hs : a + s ∈ interior (integrableExpSet id (b.μ : Measure ℝ))) :
      Integrable (fun u => Real.exp (s * LAT02.lowerQuantile (expTilt (b.μ : Measure ℝ) a) u))
        Boundary.uniform ∧
      (∫ u, Real.exp (s * LAT02.lowerQuantile (expTilt (b.μ : Measure ℝ) a) u) ∂Boundary.uniform) =
        mgf id (b.μ : Measure ℝ) (a + s) / mgf id (b.μ : Measure ℝ) a := by
    have ha' : a ∈ integrableExpSet id (b.μ : Measure ℝ) := interior_subset (hsub1 ha)
    have := expTilt_probability ha'
    have hmp : MeasurePreserving (LAT02.lowerQuantile (expTilt (b.μ : Measure ℝ) a))
        Boundary.uniform (expTilt (b.μ : Measure ℝ) a) :=
      ⟨LAT02.measurable_lowerQuantile _, LAT02.map_lowerQuantile _⟩
    have hi := integrable_exp_expTilt (interior_subset hs)
    refine ⟨hmp.integrable_comp_of_integrable hi, ?_⟩
    have hm : Measurable (fun x : ℝ => Real.exp (s * x)) :=
      Real.measurable_exp.comp (measurable_const.mul measurable_id)
    have h1 : (∫ u, Real.exp (s * LAT02.lowerQuantile (expTilt (b.μ : Measure ℝ) a) u) ∂Boundary.uniform) =
        ∫ x, Real.exp (s * x) ∂expTilt (b.μ : Measure ℝ) a := by
      conv_rhs => rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hm.aestronglyMeasurable]
    rw [h1]
    simpa [mgf] using mgf_expTilt (b.μ : Measure ℝ) a s
  obtain ⟨hi2p, hv2p⟩ := hint_pos a₂ ha₂ (2 * lam)
    (hJ (a₂ + 2 * lam) ⟨by dsimp [lam]; linarith [ha₂.1], by dsimp [lam]; linarith [ha₂.2]⟩).1
  obtain ⟨hi1p, hv1p⟩ := hint_pos a₁ ha₁ (2 * lam)
    (hJ (a₁ + 2 * lam) ⟨by dsimp [lam]; linarith [ha₁.1], by dsimp [lam]; linarith [ha₁.2]⟩).1
  obtain ⟨hi1n, hv1n⟩ := hint_pos a₁ ha₁ (-(2 * lam))
    (hJ (a₁ + -(2 * lam)) ⟨by dsimp [lam]; linarith [ha₁.1], by dsimp [lam]; linarith [ha₁.2]⟩).1
  obtain ⟨hi2n, hv2n⟩ := hint_pos a₂ ha₂ (-(2 * lam))
    (hJ (a₂ + -(2 * lam)) ⟨by dsimp [lam]; linarith [ha₂.1], by dsimp [lam]; linarith [ha₂.2]⟩).1
  have hmeas_φ : Measurable (fun u => Real.exp (lam * φ u)) :=
    Real.measurable_exp.comp (measurable_const.mul
      ((LAT02.measurable_lowerQuantile _).sub (LAT02.measurable_lowerQuantile _)))
  have hae_bound : ∀ᵐ u ∂Boundary.uniform,
      Real.exp (lam * φ u) ≤
        1 + ((Real.exp (2 * lam * LAT02.lowerQuantile (expTilt (b.μ : Measure ℝ) a₂) u) -
              Real.exp (2 * lam * LAT02.lowerQuantile (expTilt (b.μ : Measure ℝ) a₁) u)) +
            (Real.exp (-(2 * lam) * LAT02.lowerQuantile (expTilt (b.μ : Measure ℝ) a₁) u) -
              Real.exp (-(2 * lam) * LAT02.lowerQuantile (expTilt (b.μ : Measure ℝ) a₂) u))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hxy := LAT02.lowerQuantile_expTilt_mono (b.μ : Measure ℝ) hle ha₁_dom ha₂_dom hu
    have h4 := exp_diff_sub_one_le_four_exp hxy hlam.le
    rw [show -2 * lam * LAT02.lowerQuantile (expTilt (b.μ : Measure ℝ) a₁) u =
          -(2 * lam) * LAT02.lowerQuantile (expTilt (b.μ : Measure ℝ) a₁) u by ring,
        show -2 * lam * LAT02.lowerQuantile (expTilt (b.μ : Measure ℝ) a₂) u =
          -(2 * lam) * LAT02.lowerQuantile (expTilt (b.μ : Measure ℝ) a₂) u by ring] at h4
    dsimp [φ]; linarith
  have hint_rhs : Integrable (fun u =>
      1 + ((Real.exp (2 * lam * LAT02.lowerQuantile (expTilt (b.μ : Measure ℝ) a₂) u) -
            Real.exp (2 * lam * LAT02.lowerQuantile (expTilt (b.μ : Measure ℝ) a₁) u)) +
          (Real.exp (-(2 * lam) * LAT02.lowerQuantile (expTilt (b.μ : Measure ℝ) a₁) u) -
            Real.exp (-(2 * lam) * LAT02.lowerQuantile (expTilt (b.μ : Measure ℝ) a₂) u))))
      Boundary.uniform :=
    (integrable_const 1).add ((hi2p.sub hi1p).add (hi1n.sub hi2n))
  have hint_lhs : Integrable (fun u => Real.exp (lam * φ u)) Boundary.uniform := by
    refine hint_rhs.mono' hmeas_φ.aestronglyMeasurable ?_
    filter_upwards [hae_bound] with u hu
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hu
  refine ⟨hint_lhs, ?_⟩
  have hmono := integral_mono_ae hint_lhs hint_rhs hae_bound
  have hint_diff1 : Integrable (fun u =>
      Real.exp (2 * lam * LAT02.lowerQuantile (expTilt (b.μ : Measure ℝ) a₂) u) -
        Real.exp (2 * lam * LAT02.lowerQuantile (expTilt (b.μ : Measure ℝ) a₁) u))
      Boundary.uniform := hi2p.sub hi1p
  have hint_diff2 : Integrable (fun u =>
      Real.exp (-(2 * lam) * LAT02.lowerQuantile (expTilt (b.μ : Measure ℝ) a₁) u) -
        Real.exp (-(2 * lam) * LAT02.lowerQuantile (expTilt (b.μ : Measure ℝ) a₂) u))
      Boundary.uniform := hi1n.sub hi2n
  have hint_sum : Integrable (fun u =>
      (Real.exp (2 * lam * LAT02.lowerQuantile (expTilt (b.μ : Measure ℝ) a₂) u) -
        Real.exp (2 * lam * LAT02.lowerQuantile (expTilt (b.μ : Measure ℝ) a₁) u)) +
      (Real.exp (-(2 * lam) * LAT02.lowerQuantile (expTilt (b.μ : Measure ℝ) a₁) u) -
        Real.exp (-(2 * lam) * LAT02.lowerQuantile (expTilt (b.μ : Measure ℝ) a₂) u)))
      Boundary.uniform := hint_diff1.add hint_diff2
  have hrhs_eq :
      (∫ u, (1 + ((Real.exp (2 * lam * LAT02.lowerQuantile (expTilt (b.μ : Measure ℝ) a₂) u) -
            Real.exp (2 * lam * LAT02.lowerQuantile (expTilt (b.μ : Measure ℝ) a₁) u)) +
          (Real.exp (-(2 * lam) * LAT02.lowerQuantile (expTilt (b.μ : Measure ℝ) a₁) u) -
            Real.exp (-(2 * lam) * LAT02.lowerQuantile (expTilt (b.μ : Measure ℝ) a₂) u))))
          ∂Boundary.uniform) =
        1 + ((mgf id (b.μ : Measure ℝ) (a₂ + 2 * lam) / mgf id (b.μ : Measure ℝ) a₂ -
              mgf id (b.μ : Measure ℝ) (a₁ + 2 * lam) / mgf id (b.μ : Measure ℝ) a₁) +
            (mgf id (b.μ : Measure ℝ) (a₁ + -(2 * lam)) / mgf id (b.μ : Measure ℝ) a₁ -
              mgf id (b.μ : Measure ℝ) (a₂ + -(2 * lam)) / mgf id (b.μ : Measure ℝ) a₂)) := by
    rw [integral_add (integrable_const (1 : ℝ)) hint_sum,
      integral_const, probReal_univ, one_smul,
      integral_add hint_diff1 hint_diff2,
      integral_sub hi2p hi1p, integral_sub hi1n hi2n,
      hv2p, hv1p, hv1n, hv2n]
  rw [hrhs_eq] at hmono
  have hd₁ : mgf id (b.μ : Measure ℝ) (a₂ + 2 * lam) / mgf id (b.μ : Measure ℝ) a₂ -
      mgf id (b.μ : Measure ℝ) (a₁ + 2 * lam) / mgf id (b.μ : Measure ℝ) a₁ ≤ L₁ * (a₂ - a₁) := by
    have := (le_abs_self _).trans (hlip₁ a₁ ha₁ a₂ ha₂)
    rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at this
  have hd₂ : mgf id (b.μ : Measure ℝ) (a₁ + -(2 * lam)) / mgf id (b.μ : Measure ℝ) a₁ -
      mgf id (b.μ : Measure ℝ) (a₂ + -(2 * lam)) / mgf id (b.μ : Measure ℝ) a₂ ≤ L₂ * (a₂ - a₁) := by
    have := (neg_le_abs _).trans (hlip₂ a₁ ha₁ a₂ ha₂)
    rw [abs_of_nonneg (sub_nonneg.mpr hle)] at this
    linarith
  have hnn : 0 ≤ a₂ - a₁ := sub_nonneg.mpr hle
  linarith

/-! ## Section 4: Coupled field comparison via ordinary supporting inequality and cutoff -/

private theorem integral_rpow_quenchedPathMeasure_ge (q : LAT02.TransitionField) {m n : ℕ}
    {g : LAT02.UpRightPath m n → ℝ} (hg : ∀ π, 0 ≤ g π) {p : ℝ} (hp : 1 ≤ p) :
    (∫ π, g π ∂LAT02.quenchedPathMeasure q m n) ^ p ≤
      ∫ π, (g π) ^ p ∂LAT02.quenchedPathMeasure q m n := by
  simp_rw [LAT02.integral_quenchedPathMeasure]
  simpa only [smul_eq_mul] using
    (convexOn_rpow hp).map_sum_le (fun π _ => LAT02.UpRightPath.weight_nonneg q π)
      (LAT02.UpRightPath.sum_weight q m n) (fun π _ => hg π)

private theorem exit_fst_le {m n : ℕ} (π : LAT02.UpRightPath m n) : π.exit.1 ≤ m := by
  rcases π.exit_on_axes with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega

private theorem fieldAt_bottom_sub {r : Rule} {m n : ℕ} (ω₁ ω₂ : IN01.Input m n) (k : ℕ)
    (hk : k ≤ m) :
    IN01.fieldAt r ω₂ k 0 - IN01.fieldAt r ω₁ k 0 =
      ∑ l : Fin k, (ω₂.1 ⟨l.val, by omega⟩ - ω₁.1 ⟨l.val, by omega⟩) := by
  induction k with
  | zero => simp [IN01.fieldAt]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← ih (by omega),
      (IN01.solves_fieldAt r ω₂).bottom ⟨k, hk⟩, (IN01.solves_fieldAt r ω₁).bottom ⟨k, hk⟩]
    ring

private theorem fieldAt_left_eq {r : Rule} {m n : ℕ} {ω₁ ω₂ : IN01.Input m n}
    (hleft : ω₁.2.1 = ω₂.2.1) (j : ℕ) (hj : j ≤ n) :
    IN01.fieldAt r ω₂ 0 j = IN01.fieldAt r ω₁ 0 j := by
  induction j with
  | zero => simp [IN01.fieldAt]
  | succ j ih =>
    rw [(IN01.solves_fieldAt r ω₂).left ⟨j, hj⟩, (IN01.solves_fieldAt r ω₁).left ⟨j, hj⟩,
      ih (by omega), hleft]

private theorem velocity_lipschitz (b : Boundary) {u v : ℝ} (huv : u ≤ v)
    (hJ : ∀ t ∈ Icc u v, b.TiltDomain t) :
    ∃ L ≥ (0 : ℝ), ∀ s₁ ∈ Icc u v, ∀ s₂ ∈ Icc u v,
      |b.velocity s₂ - b.velocity s₁| ≤ L * |s₂ - s₁| := by
  have hana : ∀ t ∈ Icc u v, AnalyticAt ℝ b.velocity t := fun t ht => by
    have hd := hJ t ht
    have hμ : AnalyticAt ℝ (tiltVar b.μ) t := by
      apply (analyticAt_cgf hd.1).deriv.deriv.congr
      filter_upwards [isOpen_interior.eventually_mem hd.1] with z hz
      simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using (tiltVar_eq_cgf (μ := b.μ) hz).symm
    have hν : AnalyticAt ℝ (fun z => tiltVar b.ν (-z)) t := by
      have h0 : AnalyticAt ℝ (tiltVar b.ν) (-t) := by
        apply (analyticAt_cgf hd.2).deriv.deriv.congr
        filter_upwards [isOpen_interior.eventually_mem hd.2] with z hz
        simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using (tiltVar_eq_cgf (μ := b.ν) hz).symm
      exact h0.comp analyticAt_id.neg
    exact hν.div (hμ.add hν) (b.tilt hd).S_pos.ne'
  have hcont : ContinuousOn (fun t => |deriv b.velocity t|) (Icc u v) := fun t ht =>
    (hana t ht).deriv.continuousAt.norm.continuousWithinAt
  obtain ⟨t₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr huv) hcont
  refine ⟨|deriv b.velocity t₀|, abs_nonneg _, fun s₁ hs₁ s₂ hs₂ => ?_⟩
  have hm := (convex_Icc u v).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := b.velocity) (f' := deriv b.velocity)
    (fun t ht => (hana t ht).differentiableAt.hasDerivAt.hasDerivWithinAt)
    (fun t ht => by simpa [Real.norm_eq_abs] using hmax ht) hs₁ hs₂
  simpa [Real.norm_eq_abs] using hm

private theorem coupled_cutoff_mgf_tail (b : Boundary) {i j k : ℕ} (hk_le_i : k ≤ i)
    {a₁ a₂ lam Cd ε t : ℝ} (ha₁₂ : a₁ ≤ a₂)
    (ha₁_dom : a₁ ∈ integrableExpSet id (b.μ : Measure ℝ))
    (ha₂_dom : a₂ ∈ integrableExpSet id (b.μ : Measure ℝ))
    (hlam : 0 < lam) (hCd : 0 < Cd) (hε : 0 < ε)
    (hint_1 : Integrable (fun u => Real.exp (lam *
      (LAT02.lowerQuantile (expTilt (b.μ : Measure ℝ) a₂) u -
        LAT02.lowerQuantile (expTilt (b.μ : Measure ℝ) a₁) u))) Boundary.uniform)
    (hmgf_1 : (∫ u, Real.exp (lam *
      (LAT02.lowerQuantile (expTilt (b.μ : Measure ℝ) a₂) u -
        LAT02.lowerQuantile (expTilt (b.μ : Measure ℝ) a₁) u)) ∂Boundary.uniform) ≤ 1 + Cd * ε) :
    let φ : ℝ → ℝ := fun u =>
      LAT02.lowerQuantile (expTilt (b.μ : Measure ℝ) a₂) u -
        LAT02.lowerQuantile (expTilt (b.μ : Measure ℝ) a₁) u
    let Dk : IN01.Input i j → ℝ := fun ω =>
      ∑ l : Fin (min k i), φ (ω.1 ⟨l.val, lt_of_lt_of_le l.isLt (min_le_right _ _)⟩)
    (LAT02.uniformInputLaw i j).real {ω | t < Dk ω} ≤ Real.exp (Cd * ε * (k : ℝ) - lam * t) := by
  intro φ Dk
  have hmeas_Dk : Measurable Dk :=
    Finset.measurable_sum _ fun l _ =>
      ((LAT02.measurable_lowerQuantile _).sub (LAT02.measurable_lowerQuantile _)).comp
        ((measurable_pi_apply _).comp measurable_fst)
  have hmp_k : MeasurePreserving
      (fun ω : IN01.Input i j => fun l : Fin k => ω.1 ⟨l.val, lt_of_lt_of_le l.isLt hk_le_i⟩)
      (LAT02.uniformInputLaw i j) (Measure.pi fun _ : Fin k => Boundary.uniform) := by
    have h1 : MeasurePreserving (fun ω : IN01.Input i j => ω.1)
        (LAT02.uniformInputLaw i j) (Stationary.iid (Fin i) Boundary.uniform) :=
      measurePreserving_fst
    have h2 : MeasurePreserving
        (fun x : Fin i → ℝ => fun l : Fin k => x ⟨l.val, lt_of_lt_of_le l.isLt hk_le_i⟩)
        (Stationary.iid (Fin i) Boundary.uniform) (Stationary.iid (Fin k) Boundary.uniform) :=
      ⟨Measurable.of_eval fun _ => measurable_pi_apply _,
        Measure.map_infinitePi_infinitePi_of_inj (P := fun _ => Boundary.uniform)
          (fun l₁ l₂ h => Fin.ext (by simpa using congrArg Fin.val h))⟩
    simpa only [Stationary.iid, Measure.infinitePi_eq_pi, Function.comp_def] using h2.comp h1
  let M1 : ℝ := ∫ x, Real.exp (lam * φ x) ∂Boundary.uniform
  have hM1_ge1 : 1 ≤ M1 := by
    have hae1 : ∀ᵐ u ∂Boundary.uniform, (1 : ℝ) ≤ Real.exp (lam * φ u) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      exact Real.one_le_exp (mul_nonneg hlam.le
        (sub_nonneg.mpr (LAT02.lowerQuantile_expTilt_mono (b.μ : Measure ℝ) ha₁₂ ha₁_dom ha₂_dom hu)))
    have h := integral_mono_ae (integrable_const (1 : ℝ)) hint_1 hae1
    simpa [M1, integral_const, probReal_univ] using h
  have hM1_pos : 0 < M1 := zero_lt_one.trans_le hM1_ge1
  let g : (Fin k → ℝ) → ℝ := fun x => ∏ l : Fin k, Real.exp (lam * φ (x l))
  have hg_meas : Measurable g :=
    Finset.measurable_prod _ fun l _ =>
      Real.measurable_exp.comp (measurable_const.mul
        (((LAT02.measurable_lowerQuantile _).sub (LAT02.measurable_lowerQuantile _)).comp
          (measurable_pi_apply l)))
  have hg_int_eq : (∫ x, g x ∂Measure.pi fun _ : Fin k => Boundary.uniform) = M1 ^ k := by
    simpa [g, M1, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      MeasureTheory.integral_fintype_prod_eq_prod (μ := fun _ : Fin k => Boundary.uniform)
        (f := fun (_ : Fin k) (u : ℝ) => Real.exp (lam * φ u))
  have hg_int : Integrable g (Measure.pi fun _ : Fin k => Boundary.uniform) := by
    by_contra hni
    have h0 := integral_undef hni
    rw [hg_int_eq] at h0
    exact (pow_pos hM1_pos k).ne' h0
  have hD_eq_sum : ∀ ω : IN01.Input i j,
      Dk ω = ∑ l : Fin k, φ (ω.1 ⟨l.val, lt_of_lt_of_le l.isLt hk_le_i⟩) := fun ω => by
    dsimp [Dk]
    refine Finset.sum_equiv (finCongr (min_eq_left hk_le_i)) (by simp) fun l _ => ?_
    rfl
  have hcomp_exp : (fun ω : IN01.Input i j => Real.exp (lam * Dk ω)) =
      g ∘ (fun ω : IN01.Input i j => fun l : Fin k => ω.1 ⟨l.val, lt_of_lt_of_le l.isLt hk_le_i⟩) := by
    funext ω
    simp only [Function.comp_apply, g, hD_eq_sum, Finset.mul_sum, Real.exp_sum]
  have hD_int : Integrable (fun ω => Real.exp (lam * Dk ω)) (LAT02.uniformInputLaw i j) := by
    rw [hcomp_exp]
    exact hmp_k.integrable_comp_of_integrable hg_int
  have hD_mgf : (∫ ω, Real.exp (lam * Dk ω) ∂LAT02.uniformInputLaw i j) ≤
      Real.exp (Cd * ε * (k : ℝ)) := by
    have hint_eq : (∫ ω, Real.exp (lam * Dk ω) ∂LAT02.uniformInputLaw i j) = M1 ^ k := by
      rw [hcomp_exp]
      calc
        (∫ ω, g (fun l : Fin k => ω.1 ⟨l.val, lt_of_lt_of_le l.isLt hk_le_i⟩) ∂LAT02.uniformInputLaw i j)
          = ∫ x, g x ∂Measure.map
              (fun ω : IN01.Input i j => fun l : Fin k => ω.1 ⟨l.val, lt_of_lt_of_le l.isLt hk_le_i⟩)
              (LAT02.uniformInputLaw i j) :=
            (integral_map hmp_k.measurable.aemeasurable hg_meas.aestronglyMeasurable).symm
        _ = M1 ^ k := by rw [hmp_k.map_eq, hg_int_eq]
    rw [hint_eq]
    have h1_le_exp : 1 + Cd * ε ≤ Real.exp (Cd * ε) := by
      linarith [Real.add_one_le_exp (Cd * ε)]
    calc
      M1 ^ k ≤ (1 + Cd * ε) ^ k := pow_le_pow_left₀ hM1_pos.le hmgf_1 k
      _ ≤ (Real.exp (Cd * ε)) ^ k := pow_le_pow_left₀ (by positivity) h1_le_exp k
      _ = Real.exp (Cd * ε * (k : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hmk := markov_exp_tail (P := LAT02.uniformInputLaw i j) hmeas_Dk hlam hD_int hD_mgf (t := t)
  exact hmk.trans_eq (by rw [← Real.exp_add]; congr 1; ring)

private theorem coupled_exit_tail_step {b : Boundary} {r : Rule} (pc : b.PC r)
    {s a₂ : ℝ} (hsa₂ : s ≤ a₂)
    (ha₂_dom : a₂ ∈ integrableExpSet id (b.μ : Measure ℝ))
    (hsν_dom : -s ∈ integrableExpSet id (b.ν : Measure ℝ))
    (ha₂ν_dom : -a₂ ∈ integrableExpSet id (b.ν : Measure ℝ))
    (ha₂_tilt : b.TiltDomain a₂)
    {i j k₀ : ℕ} {w : ℝ}
    (hw_lt : max (LAT03.exitShift b a₂ i j) 0 + w < (k₀ : ℝ) + 1) :
    let κ : ProbabilityTheory.Kernel (IN01.Input i j) (LAT02.UpRightPath i j) :=
      (LAT02.inputPathKernel b r pc i j).comap (LAT02.coupleInput b a₂ (-s) i j)
        (LAT02.coupleInput_measurePreserving b ha₂_dom hsν_dom i j).measurable
    ((LAT02.uniformInputLaw i j).compProd κ).real {z | k₀ + 1 ≤ z.2.exit.1} ≤
      ∫ ω, (LAT02.inputPathKernel b r pc i j ω).real
          {π | max (LAT03.exitShift b a₂ i j) 0 + w < (π.exit.1 : ℝ)}
          ∂IN01.law b a₂ (-a₂) i j := by
  intro κ
  have : IsMarkovKernel κ := by unfold κ; infer_instance
  have hmeas_E1 : MeasurableSet {z : IN01.Input i j × LAT02.UpRightPath i j | k₀ + 1 ≤ z.2.exit.1} :=
    (MeasurableSet.of_discrete (s := {π : LAT02.UpRightPath i j | k₀ + 1 ≤ π.exit.1})).preimage
      measurable_snd
  have h1_eq : ((LAT02.uniformInputLaw i j).compProd κ).real {z | k₀ + 1 ≤ z.2.exit.1} =
      ∫ ω, (LAT02.inputPathKernel b r pc i j ω).real {π | k₀ + 1 ≤ π.exit.1}
        ∂IN01.law b a₂ (-s) i j := by
    have hmp := LAT02.coupleInput_measurePreserving b ha₂_dom hsν_dom i j
    rw [measureReal_def, Measure.compProd_apply hmeas_E1]
    have hpre (ω : IN01.Input i j) :
        Prod.mk ω ⁻¹' {z : IN01.Input i j × LAT02.UpRightPath i j | k₀ + 1 ≤ z.2.exit.1} =
          {π | k₀ + 1 ≤ π.exit.1} := by ext π; rfl
    simp_rw [hpre]
    have htoR (ω : IN01.Input i j) :
        κ ω {π | k₀ + 1 ≤ π.exit.1} = ENNReal.ofReal ((κ ω).real {π | k₀ + 1 ≤ π.exit.1}) := by
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    simp_rw [htoR]
    have hint_k : Integrable (fun ω => (κ ω).real {π | k₀ + 1 ≤ π.exit.1})
        (LAT02.uniformInputLaw i j) := by
      refine Integrable.of_bound
        ((κ.measurable_coe MeasurableSet.of_discrete).ennreal_toReal).aestronglyMeasurable 1
        (ae_of_all _ fun ω => ?_)
      rw [Real.norm_of_nonneg measureReal_nonneg, measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_k (ae_of_all _ fun _ => measureReal_nonneg),
      ENNReal.toReal_ofReal (integral_nonneg fun _ => measureReal_nonneg)]
    have hmeas_q : Measurable (fun ω : IN01.Input i j =>
        (LAT02.inputPathKernel b r pc i j ω).real {π | k₀ + 1 ≤ π.exit.1}) := by
      simpa only [measureReal_def] using
        ((LAT02.inputPathKernel b r pc i j).measurable_coe MeasurableSet.of_discrete).ennreal_toReal
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hmeas_q.aestronglyMeasurable]
    rfl
  rw [h1_eq]
  have hset_cast : ({π : LAT02.UpRightPath i j | ((k₀ + 1 : ℕ) : ℝ) ≤ (π.exit.1 : ℝ)} : Set _) =
      {π | k₀ + 1 ≤ π.exit.1} := by ext π; exact_mod_cast Iff.rfl
  have hstat_ord := (LAT02.annealed_exit_tail_order pc i j (le_rfl : a₂ ≤ a₂)
    (by linarith : -a₂ ≤ -s) ha₂_dom hsν_dom ha₂_dom ha₂ν_dom ((k₀ + 1 : ℕ) : ℝ)).1
  rw [hset_cast] at hstat_ord
  have hsub_set : {π : LAT02.UpRightPath i j | k₀ + 1 ≤ π.exit.1} ⊆
      {π | max (LAT03.exitShift b a₂ i j) 0 + w < (π.exit.1 : ℝ)} := by
    intro π hπ
    have hπ' : (k₀ : ℝ) + 1 ≤ (π.exit.1 : ℝ) := by exact_mod_cast hπ
    exact hw_lt.trans_le hπ'
  have := (IN01.admissible_of_interior (b := -a₂) ha₂_tilt (by simpa using ha₂_tilt)).probability i j
  have hmono_int :
      (∫ ω, (LAT02.inputPathKernel b r pc i j ω).real {π | k₀ + 1 ≤ π.exit.1}
          ∂IN01.law b a₂ (-a₂) i j) ≤
      ∫ ω, (LAT02.inputPathKernel b r pc i j ω).real
          {π | max (LAT03.exitShift b a₂ i j) 0 + w < (π.exit.1 : ℝ)}
          ∂IN01.law b a₂ (-a₂) i j := by
    refine integral_mono ?_ ?_ fun ω => measureReal_mono hsub_set (measure_ne_top _ _)
    · refine Integrable.of_bound
        (((LAT02.inputPathKernel b r pc i j).measurable_coe MeasurableSet.of_discrete).ennreal_toReal).aestronglyMeasurable 1
        (ae_of_all _ fun ω => by
          rw [Real.norm_of_nonneg measureReal_nonneg, measureReal_def]
          exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one))
    · refine Integrable.of_bound
        (((LAT02.inputPathKernel b r pc i j).measurable_coe MeasurableSet.of_discrete).ennreal_toReal).aestronglyMeasurable 1
        (ae_of_all _ fun ω => by
          rw [Real.norm_of_nonneg measureReal_nonneg, measureReal_def]
          exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one))
  exact hstat_ord.trans hmono_int

private theorem coupleInput_left_eq (b : Boundary) (a₁ a₂ t : ℝ) (i j : ℕ) (ω : IN01.Input i j) :
    (LAT02.coupleInput b a₁ t i j ω).2.1 = (LAT02.coupleInput b a₂ t i j ω).2.1 := rfl

private theorem coupleInput_bulk_eq (b : Boundary) (a₁ a₂ t : ℝ) (i j : ℕ) (ω : IN01.Input i j) :
    (LAT02.coupleInput b a₁ t i j ω).2.2 = (LAT02.coupleInput b a₂ t i j ω).2.2 := rfl

private theorem coupled_diff_ae_comp {b : Boundary} {r : Rule} (pc : b.PC r)
    {s a₁ a₂ : ℝ} (ha₁₂ : a₁ ≤ a₂)
    (ha₁_dom : a₁ ∈ integrableExpSet id (b.μ : Measure ℝ))
    (ha₂_dom : a₂ ∈ integrableExpSet id (b.μ : Measure ℝ))
    (hsν_dom : -s ∈ integrableExpSet id (b.ν : Measure ℝ)) (i j : ℕ) :
    let φ : ℝ → ℝ := fun u =>
      LAT02.lowerQuantile (expTilt (b.μ : Measure ℝ) a₂) u -
        LAT02.lowerQuantile (expTilt (b.μ : Measure ℝ) a₁) u
    let D : IN01.Input i j → ℕ → ℝ := fun ω k =>
      ∑ l : Fin (min k i), φ (ω.1 ⟨l.val, lt_of_lt_of_le l.isLt (min_le_right _ _)⟩)
    let κ : ProbabilityTheory.Kernel (IN01.Input i j) (LAT02.UpRightPath i j) :=
      (LAT02.inputPathKernel b r pc i j).comap (LAT02.coupleInput b a₂ (-s) i j)
        (LAT02.coupleInput_measurePreserving b ha₂_dom hsν_dom i j).measurable
    let diff : IN01.Input i j → ℝ := fun ω =>
      IN01.fieldAt r (LAT02.coupleInput b a₂ (-s) i j ω) i j -
        IN01.fieldAt r (LAT02.coupleInput b a₁ (-s) i j ω) i j
    ∀ᵐ ω ∂LAT02.uniformInputLaw i j, 0 ≤ diff ω ∧ diff ω ≤ ∫ π, D ω π.exit.1 ∂κ ω := by
  intro φ D κ diff
  filter_upwards [LAT02.ae_goodUniformInput pc i j] with ω hω
  let ω₁ := LAT02.coupleInput b a₁ (-s) i j ω
  let ω₂ := LAT02.coupleInput b a₂ (-s) i j ω
  have hφ_nn (l : Fin i) : 0 ≤ φ (ω.1 l) :=
    sub_nonneg.mpr (LAT02.lowerQuantile_expTilt_mono (b.μ : Measure ℝ) ha₁₂ ha₁_dom ha₂_dom (hω.1 l))
  have hD_eq (π : LAT02.UpRightPath i j) :
      IN01.fieldAt r ω₂ π.exit.1 π.exit.2 - IN01.fieldAt r ω₁ π.exit.1 π.exit.2 =
        D ω π.exit.1 := by
    rcases π.exit_on_axes with ⟨hle, h0⟩ | ⟨h0, hle⟩
    · rw [h0, fieldAt_bottom_sub ω₁ ω₂ π.exit.1 hle]
      dsimp [D, ω₁, ω₂, LAT02.coupleInput, φ]
      refine (Finset.sum_equiv (finCongr (min_eq_left hle)) (by simp) fun _ _ => rfl).symm
    · rw [h0, fieldAt_left_eq (ω₁ := ω₁) (ω₂ := ω₂)
        (coupleInput_left_eq b a₁ a₂ (-s) i j ω) π.exit.2 hle, sub_self]
      exact (Finset.sum_eq_zero fun l _ => absurd l.isLt (by simp)).symm
  have hD_nn (π : LAT02.UpRightPath i j) : 0 ≤ D ω π.exit.1 :=
    Finset.sum_nonneg fun l _ => hφ_nn _
  have h1 := LAT02.input_diff_comparison pc (k := 0) (ω := ω₁) (ω' := ω₂)
    (fun k => LAT02.lowerQuantile_expTilt_mem_supp _ ha₁_dom (hω.1 k))
    (fun k => LAT02.lowerQuantile_expTilt_mem_supp _ hsν_dom (hω.2.1 k))
    (fun k => LAT02.lowerQuantile_expTilt_mem_supp _ ha₂_dom (hω.1 k))
    (fun k => LAT02.lowerQuantile_expTilt_mem_supp _ hsν_dom (hω.2.1 k))
    hω.2.2 (coupleInput_bulk_eq b a₁ a₂ (-s) i j ω)
  have h2 := LAT02.input_diff_comparison pc (k := 0) (ω := ω₂) (ω' := ω₁)
    (fun k => LAT02.lowerQuantile_expTilt_mem_supp _ ha₂_dom (hω.1 k))
    (fun k => LAT02.lowerQuantile_expTilt_mem_supp _ hsν_dom (hω.2.1 k))
    (fun k => LAT02.lowerQuantile_expTilt_mem_supp _ ha₁_dom (hω.1 k))
    (fun k => LAT02.lowerQuantile_expTilt_mem_supp _ hsν_dom (hω.2.1 k))
    hω.2.2 (coupleInput_bulk_eq b a₂ a₁ (-s) i j ω)
  simp_rw [LAT02.UpRightPath.stopAtLayer_zero] at h1 h2
  have hlo : 0 ≤ diff ω := by
    have hnn_int : 0 ≤ ∫ π, (IN01.fieldAt r ω₂ π.exit.1 π.exit.2 -
        IN01.fieldAt r ω₁ π.exit.1 π.exit.2) ∂LAT02.inputPathKernel b r pc i j ω₁ :=
      integral_nonneg fun π => by rw [hD_eq π]; exact hD_nn π
    exact hnn_int.trans h1
  have hhi : diff ω ≤ ∫ π, D ω π.exit.1 ∂κ ω := by
    have hκ_eq : κ ω = LAT02.inputPathKernel b r pc i j ω₂ :=
      ProbabilityTheory.Kernel.comap_apply _ _ ω
    rw [hκ_eq]
    have hneg : (∫ π, (IN01.fieldAt r ω₁ π.exit.1 π.exit.2 -
          IN01.fieldAt r ω₂ π.exit.1 π.exit.2) ∂LAT02.inputPathKernel b r pc i j ω₂) =
        -(∫ π, D ω π.exit.1 ∂LAT02.inputPathKernel b r pc i j ω₂) := by
      rw [← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun π => ?_)
      dsimp only
      rw [← hD_eq π]; ring
    rw [hneg] at h2
    dsimp [diff, ω₁, ω₂] at *
    linarith
  exact ⟨hlo, hhi⟩

private theorem coupled_diff_eLpNorm_le_joint {b : Boundary} {r : Rule} (pc : b.PC r)
    {s a₁ a₂ : ℝ} (ha₁₂ : a₁ ≤ a₂)
    (ha₁_dom : a₁ ∈ integrableExpSet id (b.μ : Measure ℝ))
    (ha₂_dom : a₂ ∈ integrableExpSet id (b.μ : Measure ℝ))
    (hsν_dom : -s ∈ integrableExpSet id (b.ν : Measure ℝ))
    {i j : ℕ} {p : ℝ} (hp : 1 ≤ p) :
    let φ : ℝ → ℝ := fun u =>
      LAT02.lowerQuantile (expTilt (b.μ : Measure ℝ) a₂) u -
        LAT02.lowerQuantile (expTilt (b.μ : Measure ℝ) a₁) u
    let D : IN01.Input i j → ℕ → ℝ := fun ω k =>
      ∑ l : Fin (min k i), φ (ω.1 ⟨l.val, lt_of_lt_of_le l.isLt (min_le_right _ _)⟩)
    let κ : ProbabilityTheory.Kernel (IN01.Input i j) (LAT02.UpRightPath i j) :=
      (LAT02.inputPathKernel b r pc i j).comap (LAT02.coupleInput b a₂ (-s) i j)
        (LAT02.coupleInput_measurePreserving b ha₂_dom hsν_dom i j).measurable
    let diff : IN01.Input i j → ℝ := fun ω =>
      IN01.fieldAt r (LAT02.coupleInput b a₂ (-s) i j ω) i j -
        IN01.fieldAt r (LAT02.coupleInput b a₁ (-s) i j ω) i j
    let Z : IN01.Input i j × LAT02.UpRightPath i j → ℝ := fun z => max (D z.1 z.2.exit.1) 0
    eLpNorm diff (ENNReal.ofReal p) (LAT02.uniformInputLaw i j) ≤
      eLpNorm Z (ENNReal.ofReal p) ((LAT02.uniformInputLaw i j).compProd κ) := by
  intro φ D κ diff Z
  have : IsMarkovKernel κ := by unfold κ; infer_instance
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmeas_diff : Measurable diff :=
    ((IN01.fieldAt_meas r i j).comp (LAT02.coupleInput_measurePreserving b ha₂_dom hsν_dom i j).measurable).sub
      ((IN01.fieldAt_meas r i j).comp (LAT02.coupleInput_measurePreserving b ha₁_dom hsν_dom i j).measurable)
  have hmeas_D : ∀ k : ℕ, Measurable (fun ω : IN01.Input i j => D ω k) := fun k =>
    Finset.measurable_sum _ fun l _ =>
      ((LAT02.measurable_lowerQuantile _).sub (LAT02.measurable_lowerQuantile _)).comp
        ((measurable_pi_apply _).comp measurable_fst)
  have hmeas_Z : Measurable Z := by
    have hD_joint : Measurable (fun z : IN01.Input i j × LAT02.UpRightPath i j => D z.1 z.2.exit.1) := by
      have heq : (fun z : IN01.Input i j × LAT02.UpRightPath i j => D z.1 z.2.exit.1) =
          fun z => ∑ π : LAT02.UpRightPath i j, if z.2 = π then D z.1 π.exit.1 else 0 := by
        funext ⟨ω, π⟩; simp
      rw [heq]
      refine Finset.measurable_sum _ fun π _ => ?_
      exact Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
        ((hmeas_D π.exit.1).comp measurable_fst) measurable_const
    exact hD_joint.max measurable_const
  have hae_comp := coupled_diff_ae_comp pc ha₁₂ ha₁_dom ha₂_dom hsν_dom i j
  rw [eLpNorm_eq_eLpNorm' hp0 hp_top hmeas_diff.aestronglyMeasurable,
    eLpNorm_eq_eLpNorm' hp0 hp_top hmeas_Z.aestronglyMeasurable,
    eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm,
    ENNReal.toReal_ofReal hp_pos.le]
  apply ENNReal.rpow_le_rpow _ (by positivity)
  rw [Measure.lintegral_compProd ((hmeas_Z.eNorm).pow_const p)]
  refine lintegral_mono_ae ?_
  filter_upwards [hae_comp, LAT02.ae_goodUniformInput pc i j] with ω ⟨hlo, hhi⟩ hω
  have hφ_nn (l : Fin i) : 0 ≤ φ (ω.1 l) :=
    sub_nonneg.mpr (LAT02.lowerQuantile_expTilt_mono (b.μ : Measure ℝ) ha₁₂ ha₁_dom ha₂_dom (hω.1 l))
  have hD_nn (π : LAT02.UpRightPath i j) : 0 ≤ D ω π.exit.1 :=
    Finset.sum_nonneg fun l _ => hφ_nn _
  have hκ_eq : κ ω = LAT02.quenchedPathMeasure
      (LAT02.inputTransition b r pc (LAT02.coupleInput b a₂ (-s) i j ω)) i j := by
    rw [show κ ω = LAT02.inputPathKernel b r pc i j (LAT02.coupleInput b a₂ (-s) i j ω) from
      ProbabilityTheory.Kernel.comap_apply _ _ ω, LAT02.inputPathKernel_apply]
  have hjen : (∫ π, D ω π.exit.1 ∂κ ω) ^ p ≤ ∫ π, (D ω π.exit.1) ^ p ∂κ ω := by
    rw [hκ_eq]
    exact integral_rpow_quenchedPathMeasure_ge
      (LAT02.inputTransition b r pc (LAT02.coupleInput b a₂ (-s) i j ω)) hD_nn hp
  have hpow_le : (diff ω) ^ p ≤ ∫ π, (D ω π.exit.1) ^ p ∂κ ω :=
    (Real.rpow_le_rpow hlo hhi hp_pos.le).trans hjen
  rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hlo,
    ENNReal.ofReal_rpow_of_nonneg hlo hp_pos.le]
  refine (ENNReal.ofReal_le_ofReal hpow_le).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
    (ae_of_all _ fun π => Real.rpow_nonneg (hD_nn π) _)]
  refine le_of_eq (lintegral_congr fun π => ?_)
  have hZ_eq : Z (ω, π) = D ω π.exit.1 := max_eq_left (hD_nn π)
  rw [hZ_eq, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hD_nn π),
    ENNReal.ofReal_rpow_of_nonneg (hD_nn π) hp_pos.le]

/-- Unified `L^p` comparison bound for the coupled horizontal boundary perturbation
`0 ≤ H^(a₂, -s) - H^(a₁, -s)` when `a₁ ≤ a₂` with `a₂ - a₁ = δ n^(-1/3)` and `a₂ ∈ {s, s + ε}`.
Covers both `H^s - H_-` (`a₁ = s - ε, a₂ = s`) and `H_+ - H^s` (`a₁ = s, a₂ = s + ε`) without
assuming independence between boundary increments and the selected exit. -/
theorem coupled_diff_comparison_lp (src : IN01.Source) {b : Boundary} {r : Rule} (pc : b.PC r)
    {lo hi δ : ℝ} (hord : lo ≤ hi) (hδ : 0 < δ)
    (hJ : ∀ t ∈ Icc (lo - 2 * δ) (hi + 2 * δ), b.TiltDomain t) :
    ∃ C > 0,
      ∀ s ∈ Icc lo hi, ∀ i j : ℕ, 1 ≤ i + j →
        |(i : ℝ) - b.velocity s * ((i : ℝ) + (j : ℝ))| ≤ 2 →
        let ε := δ * ((i : ℝ) + (j : ℝ)) ^ (-(1 / 3 : ℝ))
        ∀ a₁ a₂ : ℝ, a₁ ≤ a₂ → a₂ - a₁ = ε → s ≤ a₂ → a₂ ≤ s + ε →
        ∀ p : ℝ, 1 ≤ p →
          let diff := fun ω : IN01.Input i j =>
            IN01.fieldAt r (LAT02.coupleInput b a₂ (-s) i j ω) i j -
              IN01.fieldAt r (LAT02.coupleInput b a₁ (-s) i j ω) i j
          (∀ᵐ ω ∂LAT02.uniformInputLaw i j, 0 ≤ diff ω) ∧
          MemLp diff (ENNReal.ofReal p) (LAT02.uniformInputLaw i j) ∧
          eLpNorm diff (ENNReal.ofReal p) (LAT02.uniformInputLaw i j) ≤
            ENNReal.ofReal (C * p * ((i : ℝ) + (j : ℝ)) ^ (1 / 3 : ℝ)) := by
  have hsub : ∀ t ∈ Icc (lo - δ) (hi + δ), b.TiltDomain t :=
    fun t ht => hJ t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨Ce, hCe, ce, hce, hexit⟩ :=
    LAT03.horizontal_exit_tail src pc (by linarith : lo - δ ≤ hi + δ) hsub
  obtain ⟨Cd, hCd, hmgf⟩ := coupled_boundary_mgf_le b hord hδ hJ
  obtain ⟨Lv, hLv, hvlip⟩ := velocity_lipschitz b (by linarith : lo - δ ≤ hi + δ) hsub
  -- Uniform bounds on `A_t` (below) and `S_t` (above) on `[lo - δ, hi + δ]`.
  have hμ : Icc (lo - δ) (hi + δ) ⊆ interior (integrableExpSet id (b.μ : Measure ℝ)) :=
    fun t ht => (hsub t ht).1
  have hν : Icc (-(hi + δ)) (-(lo - δ)) ⊆ interior (integrableExpSet id (b.ν : Measure ℝ)) :=
    fun t ht => by
      have := (hsub (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).2
      simpa using this
  have hcontA : ContinuousOn (tiltVar b.μ) (Icc (lo - δ) (hi + δ)) := fun t ht => by
    have ha := (analyticOnNhd_iteratedDeriv_cgf (b.μ : Measure ℝ) 2 t (hμ ht)).continuousAt
    have heq : tiltVar b.μ =ᶠ[𝓝 t] iteratedDeriv 2 (cgf id (b.μ : Measure ℝ)) := by
      filter_upwards [isOpen_interior.eventually_mem (hμ ht)] with z hz
      exact tiltVar_eq_cgf hz
    exact (ha.congr heq.symm).continuousWithinAt
  obtain ⟨tA, htA, hminA⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (by linarith)) hcontA
  let Amin : ℝ := tiltVar b.μ tA
  have hAmin : 0 < Amin := (b.tilt (hsub tA htA)).hA
  obtain ⟨S2μ, _, hS2μ⟩ := exists_iteratedDeriv_cgf_bound (b.μ : Measure ℝ) isCompact_Icc hμ 2
  obtain ⟨S2ν, _, hS2ν⟩ := exists_iteratedDeriv_cgf_bound (b.ν : Measure ℝ) isCompact_Icc hν 2
  let Smax : ℝ := S2μ + S2ν + 1
  have hSmax_pos : 0 < Smax := by
    have h1 := (abs_nonneg _).trans (hS2μ lo ⟨by linarith, by linarith⟩)
    have h2 := (abs_nonneg _).trans (hS2ν (-lo) ⟨by linarith, by linarith⟩)
    dsimp [Smax]; linarith
  -- Uniform constants for the deterministic cutoff and union bound.
  let lam : ℝ := δ / 2
  have hlam : 0 < lam := half_pos hδ
  let c₁ : ℝ := lam / (2 * Cd * δ)
  have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
  let Md : ℝ := (Smax / Amin) * (2 + Lv * δ)
  have hMd_nn : 0 ≤ Md := by dsimp [Md]; positivity
  let u₀ : ℝ := 2 * (Md + 1) / c₁ + 1
  have hu₀_ge1 : 1 ≤ u₀ := by dsimp [u₀]; linarith [show 0 ≤ 2 * (Md + 1) / c₁ by positivity]
  let c₂ : ℝ := min (ce * (c₁ / 2) ^ 3) (lam / 2)
  have hc₂ : 0 < c₂ := lt_min (by positivity) (by positivity)
  let A₂ : ℝ := max (Ce + 1) (Real.exp (c₂ * u₀))
  have hA₂_ge1 : 1 ≤ A₂ := (Real.one_le_exp (by positivity)).trans (le_max_right _ _)
  let C : ℝ := 2 * A₂ / c₂
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun s hs i j hij hchar => ?_⟩
  intro ε a₁ a₂ ha₁₂ hdiff_a hsa₂ ha₂s p hp diff
  let nR : ℝ := (i : ℝ) + (j : ℝ)
  have hnR_ge1 : 1 ≤ nR := by dsimp [nR]; exact_mod_cast hij
  have hnR_pos : 0 < nR := zero_lt_one.trans_le hnR_ge1
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hε_le : ε ≤ δ := by
    have hr : nR ^ (-(1 / 3 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg hnR_pos.le]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow hnR_ge1 (by norm_num))
    calc
      ε = δ * nR ^ (-(1 / 3 : ℝ)) := rfl
      _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hr hδ.le
      _ = δ := mul_one _
  have ha₁_mem : a₁ ∈ Icc (lo - δ) (hi + δ) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have ha₂_mem : a₂ ∈ Icc (lo - δ) (hi + δ) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h₀ : b.TiltDomain s := hsub s ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have ha₁_dom : a₁ ∈ integrableExpSet id (b.μ : Measure ℝ) := interior_subset (hsub a₁ ha₁_mem).1
  have ha₂_dom : a₂ ∈ integrableExpSet id (b.μ : Measure ℝ) := interior_subset (hsub a₂ ha₂_mem).1
  have hsν_dom : -s ∈ integrableExpSet id (b.ν : Measure ℝ) := interior_subset h₀.2
  have ha₂ν_dom : -a₂ ∈ integrableExpSet id (b.ν : Measure ℝ) := interior_subset (hsub a₂ ha₂_mem).2
  -- Define the coupled boundary increments and joint field-path law for `ω_hi`.
  let φ : ℝ → ℝ := fun u =>
    LAT02.lowerQuantile (expTilt (b.μ : Measure ℝ) a₂) u -
      LAT02.lowerQuantile (expTilt (b.μ : Measure ℝ) a₁) u
  let D : IN01.Input i j → ℕ → ℝ := fun ω k =>
    ∑ l : Fin (min k i), φ (ω.1 ⟨l.val, lt_of_lt_of_le l.isLt (min_le_right _ _)⟩)
  let κ : ProbabilityTheory.Kernel (IN01.Input i j) (LAT02.UpRightPath i j) :=
    (LAT02.inputPathKernel b r pc i j).comap (LAT02.coupleInput b a₂ (-s) i j)
      (LAT02.coupleInput_measurePreserving b ha₂_dom hsν_dom i j).measurable
  have : IsMarkovKernel κ := by unfold κ; infer_instance
  -- Step 1: Pointwise a.s. ordinary supporting comparison `0 ≤ diff ω ≤ ∫ π, D ω π.exit.1 ∂κ ω`.
  have hae_comp := coupled_diff_ae_comp pc ha₁₂ ha₁_dom ha₂_dom hsν_dom i j
  -- Step 2: Uniform exponential tail for `Z(ω, π) = max (D ω π.exit.1) 0` on `P_joint = uniformInputLaw.compProd κ`.
  let Pjoint := (LAT02.uniformInputLaw i j).compProd κ
  let Z : IN01.Input i j × LAT02.UpRightPath i j → ℝ := fun z => max (D z.1 z.2.exit.1) 0
  have hmeas_D : ∀ k : ℕ, Measurable (fun ω : IN01.Input i j => D ω k) := fun k =>
    Finset.measurable_sum _ fun l _ =>
      ((LAT02.measurable_lowerQuantile _).sub (LAT02.measurable_lowerQuantile _)).comp
        ((measurable_pi_apply _).comp measurable_fst)
  have hmeas_Z : Measurable Z := by
    have hD_joint : Measurable (fun z : IN01.Input i j × LAT02.UpRightPath i j => D z.1 z.2.exit.1) := by
      have heq : (fun z : IN01.Input i j × LAT02.UpRightPath i j => D z.1 z.2.exit.1) =
          fun z => ∑ π : LAT02.UpRightPath i j, if z.2 = π then D z.1 π.exit.1 else 0 := by
        funext ⟨ω, π⟩; simp
      rw [heq]
      refine Finset.measurable_sum _ fun π _ => ?_
      exact Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
        ((hmeas_D π.exit.1).comp measurable_fst) measurable_const
    exact hD_joint.max measurable_const
  have hZ_tail : ∀ t : ℝ, 0 ≤ t →
      Pjoint.real {z | t < Z z} ≤ A₂ * Real.exp (-c₂ * t / nR ^ (1 / 3 : ℝ)) := by
    intro t ht
    let u : ℝ := t / nR ^ (1 / 3 : ℝ)
    have hu_nn : 0 ≤ u := by dsimp [u]; positivity
    have ht_eq : t = u * nR ^ (1 / 3 : ℝ) := by
      dsimp [u]; exact (div_mul_cancel₀ t (Real.rpow_pos_of_pos hnR_pos _).ne').symm
    have harg : -c₂ * t / nR ^ (1 / 3 : ℝ) = -c₂ * u := by dsimp [u]; ring
    rw [harg]
    by_cases hu_small : u < u₀
    · -- Bounded `u < u₀` absorbed in `A₂ ≥ exp(c₂ u₀)`.
      have hle1 : Pjoint.real {z | t < Z z} ≤ 1 := by
        rw [measureReal_def]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
      have h1_le : 1 ≤ A₂ * Real.exp (-c₂ * u) := by
        have h1 : 1 ≤ Real.exp (c₂ * u₀) * Real.exp (-c₂ * u) := by
          rw [← Real.exp_add]; apply Real.one_le_exp; nlinarith
        exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
      exact hle1.trans h1_le
    · push Not at hu_small
      -- Deterministic cutoff `k = min i ⌊c₁ u n^(2/3)⌋` and union bound (no independence assumed).
      let k₀ : ℕ := Nat.floor (c₁ * u * nR ^ (2 / 3 : ℝ))
      let k : ℕ := min i k₀
      have hk_le_i : k ≤ i := min_le_left i k₀
      have hk_le_k₀ : k ≤ k₀ := min_le_right i k₀
      -- Split `{t < Z z}` into `{k₀ + 1 ≤ z.2.exit.1}` and `{t < D z.1 k}` a.e. under `Pjoint`.
      have hmeas_E : MeasurableSet {z : IN01.Input i j × LAT02.UpRightPath i j | t < Z z} :=
        measurableSet_lt measurable_const hmeas_Z
      have hmeas_E1 : MeasurableSet {z : IN01.Input i j × LAT02.UpRightPath i j | k₀ + 1 ≤ z.2.exit.1} :=
        (MeasurableSet.of_discrete (s := {π : LAT02.UpRightPath i j | k₀ + 1 ≤ π.exit.1})).preimage
          measurable_snd
      have hmeas_E2 : MeasurableSet {z : IN01.Input i j × LAT02.UpRightPath i j | t < D z.1 k} :=
        measurableSet_lt measurable_const ((hmeas_D k).comp measurable_fst)
      have hae_sub : ∀ᵐ z ∂Pjoint,
          z ∈ {z | t < Z z} → z ∈ {z | k₀ + 1 ≤ z.2.exit.1} ∪ {z | t < D z.1 k} := by
        have hmp_fst : MeasurePreserving Prod.fst Pjoint (LAT02.uniformInputLaw i j) :=
          ⟨measurable_fst, Measure.fst_compProd (LAT02.uniformInputLaw i j) κ⟩
        have hgood_joint : ∀ᵐ z ∂Pjoint, LAT02.GoodUniformInput b r i j z.1 :=
          hmp_fst.quasiMeasurePreserving.ae (LAT02.ae_goodUniformInput pc i j)
        filter_upwards [hgood_joint] with ⟨ω, π⟩ hω hz
        have hφ_nn (l : Fin i) : 0 ≤ φ (ω.1 l) :=
          sub_nonneg.mpr (LAT02.lowerQuantile_expTilt_mono (b.μ : Measure ℝ) ha₁₂ ha₁_dom ha₂_dom (hω.1 l))
        have hD_mono : ∀ {a c : ℕ}, a ≤ c → D ω a ≤ D ω c := fun {a c} hac => by
          dsimp [D]
          have hmin_le : min a i ≤ min c i := min_le_min_right i hac
          let f : Fin (min a i) ↪ Fin (min c i) :=
            ⟨fun l => ⟨l.val, lt_of_lt_of_le l.isLt hmin_le⟩,
              fun l₁ l₂ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
          have hsum_eq :
              (∑ l : Fin (min a i), φ (ω.1 ⟨l.val, lt_of_lt_of_le l.isLt (min_le_right _ _)⟩)) =
              ∑ l ∈ Finset.univ.map f, φ (ω.1 ⟨l.val, lt_of_lt_of_le l.isLt (min_le_right _ _)⟩) := by
            rw [Finset.sum_map]; rfl
          rw [hsum_eq]
          exact Finset.sum_le_univ_sum_of_nonneg fun l => hφ_nn _
        by_cases hgt : k₀ + 1 ≤ π.exit.1
        · exact Or.inl hgt
        · right
          have hle_k₀ : π.exit.1 ≤ k₀ := by omega
          have hle_k : π.exit.1 ≤ k := le_min (exit_fst_le π) hle_k₀
          have hZ_eq : Z (ω, π) = D ω π.exit.1 :=
            max_eq_left (Finset.sum_nonneg fun l _ => hφ_nn _)
          have htZ : t < Z (ω, π) := hz
          rw [hZ_eq] at htZ
          exact htZ.trans_le (hD_mono hle_k)
      have hunion : Pjoint.real {z | t < Z z} ≤
          Pjoint.real {z | k₀ + 1 ≤ z.2.exit.1} + Pjoint.real {z | t < D z.1 k} := by
        have hle := measure_mono_ae hae_sub
        have hu' := measure_union_le (μ := Pjoint) {z | k₀ + 1 ≤ z.2.exit.1} {z | t < D z.1 k}
        have hcomb := hle.trans hu'
        rw [measureReal_def, measureReal_def, measureReal_def,
          ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
        exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hcomb
      -- Bound Term 1 (exit tail) via `coupled_exit_tail_step` + `LAT03.horizontal_exit_tail`.
      have hterm1 : Pjoint.real {z | k₀ + 1 ≤ z.2.exit.1} ≤ Ce * Real.exp (-c₂ * u) := by
        -- Bound `max (exitShift b a₂ i j) 0 ≤ Md * n^(2/3)`.
        have hd_le : max (LAT03.exitShift b a₂ i j) 0 ≤ Md * nR ^ (2 / 3 : ℝ) := by
          apply max_le _ (by positivity)
          have ha₂_dom' : b.TiltDomain a₂ := hsub a₂ ha₂_mem
          have hA_ge : Amin ≤ tiltVar b.μ a₂ := hminA ha₂_mem
          have hA_pos : 0 < tiltVar b.μ a₂ := hAmin.trans_le hA_ge
          have hS_le : tiltVar b.μ a₂ + tiltVar b.ν (-a₂) ≤ Smax := by
            rw [tiltVar_eq_cgf ha₂_dom'.1, tiltVar_eq_cgf ha₂_dom'.2]
            have h1 := (le_abs_self _).trans (hS2μ a₂ ha₂_mem)
            have h2 := (le_abs_self _).trans (hS2ν (-a₂) ⟨by linarith [ha₂_mem.2], by linarith [ha₂_mem.1]⟩)
            dsimp [Smax]; linarith
          have hv_diff : |b.velocity a₂ - b.velocity s| ≤ Lv * ε := by
            have := hvlip s ⟨by linarith [hs.1], by linarith [hs.2]⟩ a₂ ha₂_mem
            have hdist : |a₂ - s| ≤ ε := by rw [abs_of_nonneg (sub_nonneg.mpr hsa₂)]; linarith
            exact this.trans (mul_le_mul_of_nonneg_left hdist hLv)
          have hchar₂ : |(i : ℝ) - b.velocity a₂ * nR| ≤ (2 + Lv * δ) * nR ^ (2 / 3 : ℝ) := by
            have htri : |(i : ℝ) - b.velocity a₂ * nR| ≤
                |(i : ℝ) - b.velocity s * nR| + |b.velocity a₂ - b.velocity s| * nR := by
              have heq : (i : ℝ) - b.velocity a₂ * nR =
                  ((i : ℝ) - b.velocity s * nR) - (b.velocity a₂ - b.velocity s) * nR := by ring
              rw [heq]
              exact (abs_sub _ _).trans (by rw [abs_mul, abs_of_pos hnR_pos])
            have hn23_ge1 : 1 ≤ nR ^ (2 / 3 : ℝ) := Real.one_le_rpow hnR_ge1 (by norm_num)
            have hεn : ε * nR = δ * nR ^ (2 / 3 : ℝ) := by
              dsimp [ε]
              calc
                δ * nR ^ (-(1 / 3 : ℝ)) * nR = δ * (nR ^ (-(1 / 3 : ℝ)) * nR ^ (1 : ℝ)) := by
                    rw [Real.rpow_one]; ring
                _ = δ * nR ^ (2 / 3 : ℝ) := by rw [← Real.rpow_add hnR_pos]; norm_num
            have hv_n : |b.velocity a₂ - b.velocity s| * nR ≤ Lv * δ * nR ^ (2 / 3 : ℝ) := calc
              |b.velocity a₂ - b.velocity s| * nR ≤ (Lv * ε) * nR :=
                mul_le_mul_of_nonneg_right hv_diff hnR_pos.le
              _ = Lv * (ε * nR) := by ring
              _ = Lv * δ * nR ^ (2 / 3 : ℝ) := by rw [hεn]; ring
            calc
              |(i : ℝ) - b.velocity a₂ * nR| ≤ 2 + Lv * δ * nR ^ (2 / 3 : ℝ) := by linarith
              _ ≤ 2 * nR ^ (2 / 3 : ℝ) + Lv * δ * nR ^ (2 / 3 : ℝ) := by linarith
              _ = (2 + Lv * δ) * nR ^ (2 / 3 : ℝ) := by ring
          have himb_le : LAT03.imbalance b a₂ i j ≤ Smax * (2 + Lv * δ) * nR ^ (2 / 3 : ℝ) := by
            rw [LAT03.imbalance_eq_S_mul b ha₂_dom' i j]
            have hS_pos : 0 < tiltVar b.μ a₂ + tiltVar b.ν (-a₂) := (b.tilt ha₂_dom').S_pos
            calc
              (tiltVar b.μ a₂ + tiltVar b.ν (-a₂)) * ((i : ℝ) - b.velocity a₂ * nR)
                ≤ (tiltVar b.μ a₂ + tiltVar b.ν (-a₂)) * |(i : ℝ) - b.velocity a₂ * nR| :=
                  mul_le_mul_of_nonneg_left (le_abs_self _) hS_pos.le
              _ ≤ Smax * ((2 + Lv * δ) * nR ^ (2 / 3 : ℝ)) :=
                  mul_le_mul hS_le hchar₂ (abs_nonneg _) hSmax_pos.le
              _ = Smax * (2 + Lv * δ) * nR ^ (2 / 3 : ℝ) := by ring
          unfold LAT03.exitShift
          calc
            LAT03.imbalance b a₂ i j / tiltVar b.μ a₂
              ≤ (Smax * (2 + Lv * δ) * nR ^ (2 / 3 : ℝ)) / tiltVar b.μ a₂ :=
                div_le_div_of_nonneg_right himb_le hA_pos.le
            _ ≤ (Smax * (2 + Lv * δ) * nR ^ (2 / 3 : ℝ)) / Amin :=
                div_le_div_of_nonneg_left (by positivity) hAmin hA_ge
            _ = Md * nR ^ (2 / 3 : ℝ) := by dsimp [Md]; ring
        let w : ℝ := (c₁ / 2) * u * nR ^ (2 / 3 : ℝ)
        have hw_nn : 0 ≤ w := by dsimp [w]; positivity
        have hw_lt : max (LAT03.exitShift b a₂ i j) 0 + w < (k₀ : ℝ) + 1 := by
          have hn23_ge1 : 1 ≤ nR ^ (2 / 3 : ℝ) := Real.one_le_rpow hnR_ge1 (by norm_num)
          have h1 : Md + 1 ≤ (c₁ / 2) * u := by
            have : 2 * (Md + 1) / c₁ ≤ u := by dsimp [u₀] at hu_small; linarith
            have := (div_le_iff₀ hc₁).mp this
            linarith
          have hfl : c₁ * u * nR ^ (2 / 3 : ℝ) < (k₀ : ℝ) + 1 := Nat.lt_floor_add_one _
          have hgap : (Md + 1) * nR ^ (2 / 3 : ℝ) ≤ (c₁ / 2) * u * nR ^ (2 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
          dsimp [w]
          linarith
        have hstep := coupled_exit_tail_step pc hsa₂ ha₂_dom hsν_dom ha₂ν_dom (hsub a₂ ha₂_mem) hw_lt
        have htail_bd := hexit a₂ ha₂_mem i j hij w hw_nn
        have hw3_eq : w ^ 3 / nR ^ 2 = (c₁ / 2) ^ 3 * u ^ 3 := by
          have hn23_3 : (nR ^ (2 / 3 : ℝ)) ^ 3 = nR ^ 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hnR_pos.le]
            norm_num
          dsimp [w]
          rw [mul_pow, mul_pow, hn23_3, mul_div_cancel_right₀ _ (sq_pos_of_pos hnR_pos).ne']
        have hu_le_u3 : u ≤ u ^ 3 := by
          have hu1 : 1 ≤ u := hu₀_ge1.trans hu_small
          nlinarith [sq_nonneg u]
        have hexp_mon : -ce * w ^ 3 / nR ^ 2 ≤ -c₂ * u := by
          have hc₂_le : c₂ ≤ ce * (c₁ / 2) ^ 3 := min_le_left _ _
          calc
            -ce * w ^ 3 / nR ^ 2 = -(ce * (w ^ 3 / nR ^ 2)) := by ring
            _ = -(ce * (c₁ / 2) ^ 3) * u ^ 3 := by rw [hw3_eq]; ring
            _ ≤ -(ce * (c₁ / 2) ^ 3) * u := by
                have := mul_le_mul_of_nonneg_left hu_le_u3 (by positivity : 0 ≤ ce * (c₁ / 2) ^ 3)
                linarith
            _ ≤ -c₂ * u := by
                have := mul_le_mul_of_nonneg_right hc₂_le hu_nn
                linarith
        exact (hstep.trans htail_bd).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_mon) hCe.le)
      -- Bound Term 2 (deterministic cutoff boundary MGF) via `coupled_cutoff_mgf_tail`.
      have hterm2 : Pjoint.real {z | t < D z.1 k} ≤ Real.exp (-c₂ * u) := by
        have hfst : Pjoint.real {z | t < D z.1 k} =
            (LAT02.uniformInputLaw i j).real {ω | t < D ω k} := by
          rw [measureReal_def, measureReal_def,
            show {z : IN01.Input i j × LAT02.UpRightPath i j | t < D z.1 k} =
              Prod.fst ⁻¹' {ω | t < D ω k} from rfl,
            ← Measure.map_apply measurable_fst (measurableSet_lt measurable_const (hmeas_D k))]
          change (Pjoint.fst {ω | t < D ω k}).toReal = _
          rw [Measure.fst_compProd]
        rw [hfst]
        obtain ⟨hint_1, hmgf_1⟩ := hmgf a₁ ha₁_mem a₂ ha₂_mem ha₁₂
        have hmgf_1' : (∫ x, Real.exp (lam * φ x) ∂Boundary.uniform) ≤ 1 + Cd * ε := by
          simpa [lam, φ, hdiff_a] using hmgf_1
        have hmk := coupled_cutoff_mgf_tail b (j := j) hk_le_i ha₁₂ ha₁_dom ha₂_dom hlam hCd hε_pos
          hint_1 hmgf_1' (t := t)
        have hexp_le : Cd * ε * (k : ℝ) - lam * t ≤ -c₂ * u := by
          have hk_le : (k : ℝ) ≤ c₁ * u * nR ^ (2 / 3 : ℝ) :=
            (Nat.cast_le.mpr hk_le_k₀).trans (Nat.floor_le (by positivity))
          have hεn : ε * nR ^ (2 / 3 : ℝ) = δ * nR ^ (1 / 3 : ℝ) := by
            dsimp [ε]
            rw [mul_assoc, ← Real.rpow_add hnR_pos]
            norm_num
          have hprod : Cd * ε * (k : ℝ) ≤ (lam / 2) * t := calc
            Cd * ε * (k : ℝ) ≤ Cd * ε * (c₁ * u * nR ^ (2 / 3 : ℝ)) :=
              mul_le_mul_of_nonneg_left hk_le (by positivity)
            _ = Cd * c₁ * u * (ε * nR ^ (2 / 3 : ℝ)) := by ring
            _ = Cd * c₁ * δ * (u * nR ^ (1 / 3 : ℝ)) := by rw [hεn]; ring
            _ = (lam / 2) * t := by
                rw [← ht_eq]
                dsimp [c₁]
                field_simp [hCd.ne', hδ.ne']
          have hn13_ge1 : 1 ≤ nR ^ (1 / 3 : ℝ) := Real.one_le_rpow hnR_ge1 (by norm_num)
          have hu_le_t : u ≤ t := calc
            u = u * 1 := (mul_one u).symm
            _ ≤ u * nR ^ (1 / 3 : ℝ) := mul_le_mul_of_nonneg_left hn13_ge1 hu_nn
            _ = t := ht_eq.symm
          have hc₂_le : c₂ ≤ lam / 2 := min_le_right _ _
          have hc₂u : c₂ * u ≤ (lam / 2) * t :=
            mul_le_mul hc₂_le hu_le_t hu_nn (half_pos hlam).le
          linarith
        exact hmk.trans (Real.exp_le_exp.mpr hexp_le)
      -- Combine Term 1 and Term 2.
      have hsum_le : Pjoint.real {z | t < Z z} ≤ (Ce + 1) * Real.exp (-c₂ * u) := by
        linarith
      exact hsum_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  -- Step 3: Apply `memLp_and_eLpNorm_le_of_exp_tail` to `Z` on `Pjoint`, then conditional Jensen.
  have hZ_lp := memLp_and_eLpNorm_le_of_exp_tail hmeas_Z (ae_of_all _ fun _ => le_max_right _ _)
    hA₂_ge1 hc₂ (Real.rpow_pos_of_pos hnR_pos _) hZ_tail hp
  have hdiff_le_Z := coupled_diff_eLpNorm_le_joint pc ha₁₂ ha₁_dom ha₂_dom hsν_dom (i := i) (j := j) hp
  have hdiff_bd : eLpNorm diff (ENNReal.ofReal p) (LAT02.uniformInputLaw i j) ≤
      ENNReal.ofReal (C * p * nR ^ (1 / 3 : ℝ)) :=
    hdiff_le_Z.trans hZ_lp.2.1
  exact ⟨hae_comp.mono fun _ h => h.1, hdiff_bd.trans_lt ENNReal.ofReal_lt_top, hdiff_bd⟩

/-! ## Section 5: Main stationary characteristic moment theorems (`eq:stationary`) -/

/-- **Main Theorem of LAT-04 on `IN01.law` (`eq:stationary`)**: uniform two-sided `L^p` bound
`‖H^s(i, j) - ℓ_s(i, j)‖_p ≤ C p n^(1/3)` for all `s` in any compact interval `[lo, hi]` inside
`{t | b.TiltDomain t}`, all `i, j : ℕ` with `n = i + j ≥ 1` and `|i - v_s n| ≤ 2`, and every
finite real `p ≥ 1`, together with `MemLp` and `Integrable (|·|^p)`. -/
theorem stationary_moment_input (src : IN01.Source) {b : Boundary} {r : Rule} (pc : b.PC r)
    {lo hi : ℝ} (hord : lo ≤ hi) (hdom : ∀ t ∈ Icc lo hi, b.TiltDomain t) :
    ∃ C > 0,
      ∀ s ∈ Icc lo hi, ∀ i j : ℕ, 1 ≤ i + j →
        |(i : ℝ) - b.velocity s * ((i : ℝ) + (j : ℝ))| ≤ 2 →
        ∀ p : ℝ, 1 ≤ p →
          let centered := fun ω : IN01.Input i j =>
            IN01.fieldAt r ω i j - stationaryPlane b s i j
          MemLp centered (ENNReal.ofReal p) (IN01.law b s (-s) i j) ∧
          eLpNorm centered (ENNReal.ofReal p) (IN01.law b s (-s) i j) ≤
            ENNReal.ofReal (C * p * ((i : ℝ) + (j : ℝ)) ^ (1 / 3 : ℝ)) ∧
          Integrable (fun ω => |centered ω| ^ p) (IN01.law b s (-s) i j) ∧
          (∫ ω, |centered ω| ^ p ∂IN01.law b s (-s) i j) ^ (1 / p) ≤
            C * p * ((i : ℝ) + (j : ℝ)) ^ (1 / 3 : ℝ) := by
  obtain ⟨δ, hδ, hJ⟩ := LAT03.tiltDomain_margin b hord hdom
  obtain ⟨Mp, hMp, hlow⟩ := mixed_lower_tail src pc hδ hJ
  obtain ⟨Mm, hMm, hupp⟩ := mixed_upper_tail src pc hδ hJ
  obtain ⟨Ccmp, hCcmp, hcmp⟩ := coupled_diff_comparison_lp src pc hord hδ hJ
  let C : ℝ := 2 * Mp / δ + 2 * Mm / δ + 2 * Ccmp
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun s hs i j hij hchar p hp => ?_⟩
  intro centered
  let nR : ℝ := (i : ℝ) + (j : ℝ)
  have hnR_ge1 : 1 ≤ nR := by dsimp [nR]; exact_mod_cast hij
  have hnR_pos : 0 < nR := zero_lt_one.trans_le hnR_ge1
  let ε : ℝ := δ * nR ^ (-(1 / 3 : ℝ))
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hε_le : ε ≤ δ := by
    have hr : nR ^ (-(1 / 3 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg hnR_pos.le]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow hnR_ge1 (by norm_num))
    calc
      ε = δ * nR ^ (-(1 / 3 : ℝ)) := rfl
      _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hr hδ.le
      _ = δ := mul_one _
  have h₀ : b.TiltDomain s := hdom s hs
  have hp_dom : b.TiltDomain (s + ε) := hJ (s + ε) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hm_dom : b.TiltDomain (s - ε) := hJ (s - ε) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hsμ : s ∈ integrableExpSet id (b.μ : Measure ℝ) := interior_subset h₀.1
  have hsν : -s ∈ integrableExpSet id (b.ν : Measure ℝ) := interior_subset h₀.2
  have hpμ : s + ε ∈ integrableExpSet id (b.μ : Measure ℝ) := interior_subset hp_dom.1
  have hmμ : s - ε ∈ integrableExpSet id (b.μ : Measure ℝ) := interior_subset hm_dom.1
  have := (IN01.admissible_of_interior (b := -s) h₀ (by simpa using h₀)).probability i j
  have := (IN01.admissible_of_interior (b := -s) hp_dom (by simpa using h₀)).probability i j
  have := (IN01.admissible_of_interior (b := -s) hm_dom (by simpa using h₀)).probability i j
  -- Pull back everything to `uniformInputLaw i j`.
  have hmp0 := LAT02.coupleInput_measurePreserving b hsμ hsν i j
  have hmpp := LAT02.coupleInput_measurePreserving b hpμ hsν i j
  have hmpm := LAT02.coupleInput_measurePreserving b hmμ hsν i j
  let Hs : IN01.Input i j → ℝ := fun ω => IN01.fieldAt r (LAT02.coupleInput b s (-s) i j ω) i j
  let Hp : IN01.Input i j → ℝ := fun ω => IN01.fieldAt r (LAT02.coupleInput b (s + ε) (-s) i j ω) i j
  let Hm : IN01.Input i j → ℝ := fun ω => IN01.fieldAt r (LAT02.coupleInput b (s - ε) (-s) i j ω) i j
  let ℓ : ℝ := stationaryPlane b s i j
  -- Four nonnegative pieces on `uniformInputLaw i j`:
  -- (1) `X₁ = max (ℓ - Hp) 0` (lower tail of `H_+`)
  let X₁_raw : IN01.Input i j → ℝ := fun ω => max (ℓ - IN01.fieldAt r ω i j) 0
  have hmeas_X₁ : Measurable X₁_raw :=
    (measurable_const.sub (IN01.fieldAt_meas r i j)).max measurable_const
  have hX₁_tail : ∀ t : ℝ, 0 ≤ t →
      (IN01.law b (s + ε) (-s) i j).real {ω | t < X₁_raw ω} ≤
        Mp * Real.exp (-δ * t / nR ^ (1 / 3 : ℝ)) := fun t ht => by
    have hset : {ω | t < X₁_raw ω} = {ω | t < ℓ - IN01.fieldAt r ω i j} := by
      ext ω; simp only [Set.mem_ofPred_eq, X₁_raw, lt_max_iff]
      exact ⟨fun h => h.resolve_right (not_lt.mpr ht), Or.inl⟩
    rw [hset]
    exact hlow s hs i j hij hchar t ht
  have hX₁_lp := memLp_and_eLpNorm_le_of_exp_tail hmeas_X₁
    (ae_of_all _ fun _ => le_max_right _ _) hMp hδ (Real.rpow_pos_of_pos hnR_pos _) hX₁_tail hp
  have hX₁_pull : eLpNorm (fun ω => max (ℓ - Hp ω) 0) (ENNReal.ofReal p) (LAT02.uniformInputLaw i j) ≤
      ENNReal.ofReal ((2 * Mp / δ) * p * nR ^ (1 / 3 : ℝ)) := by
    have heq := eLpNorm_comp_measurePreserving hmeas_X₁.aestronglyMeasurable hmpp (p := ENNReal.ofReal p)
    exact heq.le.trans hX₁_lp.2.1
  -- (2) `X₂ = max (Hm - ℓ) 0` (upper tail of `H_-`)
  let X₂_raw : IN01.Input i j → ℝ := fun ω => max (IN01.fieldAt r ω i j - ℓ) 0
  have hmeas_X₂ : Measurable X₂_raw :=
    ((IN01.fieldAt_meas r i j).sub measurable_const).max measurable_const
  have hX₂_tail : ∀ t : ℝ, 0 ≤ t →
      (IN01.law b (s - ε) (-s) i j).real {ω | t < X₂_raw ω} ≤
        Mm * Real.exp (-δ * t / nR ^ (1 / 3 : ℝ)) := fun t ht => by
    have hset : {ω | t < X₂_raw ω} = {ω | t < IN01.fieldAt r ω i j - ℓ} := by
      ext ω; simp only [Set.mem_ofPred_eq, X₂_raw, lt_max_iff]
      exact ⟨fun h => h.resolve_right (not_lt.mpr ht), Or.inl⟩
    rw [hset]
    exact hupp s hs i j hij hchar t ht
  have hX₂_lp := memLp_and_eLpNorm_le_of_exp_tail hmeas_X₂
    (ae_of_all _ fun _ => le_max_right _ _) hMm hδ (Real.rpow_pos_of_pos hnR_pos _) hX₂_tail hp
  have hX₂_pull : eLpNorm (fun ω => max (Hm ω - ℓ) 0) (ENNReal.ofReal p) (LAT02.uniformInputLaw i j) ≤
      ENNReal.ofReal ((2 * Mm / δ) * p * nR ^ (1 / 3 : ℝ)) := by
    have heq := eLpNorm_comp_measurePreserving hmeas_X₂.aestronglyMeasurable hmpm (p := ENNReal.ofReal p)
    exact heq.le.trans hX₂_lp.2.1
  -- (3) `D_+ = Hp - Hs` and (4) `D_- = Hs - Hm` via `coupled_diff_comparison_lp`.
  obtain ⟨hDp_nn, _, hDp_bd⟩ := hcmp s hs i j hij hchar s (s + ε) (by linarith) (by ring)
    (by linarith) le_rfl p hp
  obtain ⟨hDm_nn, _, hDm_bd⟩ := hcmp s hs i j hij hchar (s - ε) s (by linarith) (by ring)
    le_rfl (by linarith) p hp
  -- Pointwise domination: `|Hs - ℓ| ≤ max (ℓ - Hp) 0 + max (Hm - ℓ) 0 + (Hp - Hs) + (Hs - Hm)`.
  have hmeas_c : Measurable centered := (IN01.fieldAt_meas r i j).sub measurable_const
  have hp_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have hbound_unif : eLpNorm (centered ∘ LAT02.coupleInput b s (-s) i j) (ENNReal.ofReal p)
      (LAT02.uniformInputLaw i j) ≤ ENNReal.ofReal (C * p * nR ^ (1 / 3 : ℝ)) := by
    let F1 : IN01.Input i j → ℝ := fun ω => max (ℓ - Hp ω) 0
    let F2 : IN01.Input i j → ℝ := fun ω => max (Hm ω - ℓ) 0
    let F3 : IN01.Input i j → ℝ := fun ω => Hp ω - Hs ω
    let F4 : IN01.Input i j → ℝ := fun ω => Hs ω - Hm ω
    have hdom_ae : ∀ᵐ ω ∂LAT02.uniformInputLaw i j,
        ‖(centered ∘ LAT02.coupleInput b s (-s) i j) ω‖ ≤ ((F1 + F2) + (F3 + F4)) ω := by
      filter_upwards [hDp_nn, hDm_nn] with ω h3 h4
      rw [Real.norm_eq_abs]
      change |Hs ω - ℓ| ≤ max (ℓ - Hp ω) 0 + max (Hm ω - ℓ) 0 + ((Hp ω - Hs ω) + (Hs ω - Hm ω))
      have h1 : 0 ≤ max (ℓ - Hp ω) 0 := le_max_right _ _
      have h1' : ℓ - Hp ω ≤ max (ℓ - Hp ω) 0 := le_max_left _ _
      have h2 : 0 ≤ max (Hm ω - ℓ) 0 := le_max_right _ _
      have h2' : Hm ω - ℓ ≤ max (Hm ω - ℓ) 0 := le_max_left _ _
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hmono := eLpNorm_mono_ae_real (p := ENNReal.ofReal p)
      (hmeas_c.comp hmp0.measurable).aestronglyMeasurable hdom_ae
    have htri : eLpNorm ((F1 + F2) + (F3 + F4)) (ENNReal.ofReal p) (LAT02.uniformInputLaw i j) ≤
        (eLpNorm F1 (ENNReal.ofReal p) (LAT02.uniformInputLaw i j) +
          eLpNorm F2 (ENNReal.ofReal p) (LAT02.uniformInputLaw i j)) +
        (eLpNorm F3 (ENNReal.ofReal p) (LAT02.uniformInputLaw i j) +
          eLpNorm F4 (ENNReal.ofReal p) (LAT02.uniformInputLaw i j)) :=
      (eLpNorm_add_le (f := F1 + F2) (g := F3 + F4) hp_enn).trans
        (add_le_add (eLpNorm_add_le (f := F1) (g := F2) hp_enn)
          (eLpNorm_add_le (f := F3) (g := F4) hp_enn))
    have hsum := (hmono.trans htri).trans (add_le_add (add_le_add hX₁_pull hX₂_pull)
      (add_le_add hDp_bd hDm_bd))
    refine hsum.trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    dsimp [C]
    ring
  have hbound : eLpNorm centered (ENNReal.ofReal p) (IN01.law b s (-s) i j) ≤
      ENNReal.ofReal (C * p * nR ^ (1 / 3 : ℝ)) := by
    rw [← eLpNorm_comp_measurePreserving hmeas_c.aestronglyMeasurable hmp0]
    exact hbound_unif
  exact integrable_rpow_and_norm_le_of_eLpNorm_le hmeas_c.aestronglyMeasurable hp
    (by positivity) hbound

/-- **Main Theorem of LAT-04 for a translated pinned stationary walk (`LAT01.quadrant`)**:
transfers `stationary_moment_input` via `LAT01.tilted_input` and `LAT01.quadrant_eq` to a
stationary walk pinned at any translated apex `(x, y) : ℤ × ℤ` in any `Environment`, uniformly
over `s` in `[lo, hi]`, `i + j ≥ 1` with `|i - v_s (i + j)| ≤ 2`, and finite real `p ≥ 1`. -/
theorem stationary_moment_quadrant (src : IN01.Source) {b : Boundary} {r : Rule} (pc : b.PC r)
    {lo hi : ℝ} (hord : lo ≤ hi) (hdom : ∀ t ∈ Icc lo hi, b.TiltDomain t) :
    ∃ C > 0,
      ∀ (s : ℝ) (hs : b.TiltDomain s), s ∈ Icc lo hi →
      ∀ (e : Environment) (x y : ℤ) (i j : ℕ), 1 ≤ i + j →
        |(i : ℝ) - b.velocity s * ((i : ℝ) + (j : ℝ))| ≤ 2 →
        ∀ p : ℝ, 1 ≤ p →
          let P := (Stationary.iid ℤ (b.tilt hs).diffLaw).prod (e.law : Measure Noise)
          let centered := fun q : Stationary.Layer × Noise =>
            LAT01.quadrant r x y q i j - stationaryPlane b s i j
          MemLp centered (ENNReal.ofReal p) P ∧
          eLpNorm centered (ENNReal.ofReal p) P ≤
            ENNReal.ofReal (C * p * ((i : ℝ) + (j : ℝ)) ^ (1 / 3 : ℝ)) ∧
          Integrable (fun q => |centered q| ^ p) P ∧
          (∫ q, |centered q| ^ p ∂P) ^ (1 / p) ≤
            C * p * ((i : ℝ) + (j : ℝ)) ^ (1 / 3 : ℝ) := by
  obtain ⟨C, hC, hmain⟩ := stationary_moment_input src pc hord hdom
  refine ⟨C, hC, fun s hs hs_mem e x y i j hij hchar p hp => ?_⟩
  intro P centered
  obtain ⟨_, hbd, _, _⟩ := hmain s hs_mem i j hij hchar p hp
  have hmp := LAT01.tilted_input pc hs e x y i j
  let centered_in : IN01.Input i j → ℝ := fun ω => IN01.fieldAt r ω i j - stationaryPlane b s i j
  have hmeas_in : Measurable centered_in := (IN01.fieldAt_meas r i j).sub measurable_const
  have hcomp : centered = centered_in ∘ LAT01.input r x y i j := by
    funext q
    simp only [centered, centered_in, Function.comp_apply, LAT01.quadrant_eq r x y i j q le_rfl le_rfl]
  have hmeas_c : Measurable centered := hcomp ▸ hmeas_in.comp hmp.measurable
  have hbd' : eLpNorm centered (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (C * p * ((i : ℝ) + (j : ℝ)) ^ (1 / 3 : ℝ)) := by
    rw [hcomp, eLpNorm_comp_measurePreserving hmeas_in.aestronglyMeasurable hmp]
    exact hbd
  exact integrable_rpow_and_norm_le_of_eLpNorm_le hmeas_c.aestronglyMeasurable hp
    (by positivity) hbd'

end KSZ.Work.LAT04

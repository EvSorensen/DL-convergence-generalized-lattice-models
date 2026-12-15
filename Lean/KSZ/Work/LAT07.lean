import KSZ.Work.LAT02
import KSZ.Work.LAT03
import KSZ.Work.LAT04
import KSZ.Work.LAT05
import KSZ.Slabs
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Late-cut restart inequality (§4.1, `LAT-07`)

Implements the late-cut restart inequality (`ksz.tex:747-782`, eq. `(restart)`) for general
`J : TiltWindow b r` and `IN01.Source`:

For every closed set `K₁` strictly inside the open velocity range `(b.velocity J.hi, b.velocity J.lo)`,
there exist uniform constants `lam ∈ (0, 1/4]`, `n₀ ≥ 1`, `C > 0`, `C_tail > 0`, `c_tail > 0`
such that for every `e : Environment`, every site `(i, j)` with `n = i + j ≥ n₀` and
`ρ = i / n ∈ K₁`, putting `h = ⌊lam * n⌋₊` and `m = n - h`:
1. All ancestors of `(i, j)` on layer `m` are reachable from `(0, 0)` (`h ≤ i`, `h ≤ j`, `1 ≤ h`,
   `1 ≤ m`, `lam * n / 2 ≤ h`, `m ≤ (1 - lam / 2) * n`).
2. The annealed marginal next-site kernel `nextSiteKernel J lam e` is a Markov kernel supported on
   `{(k, m - k) | k ∈ [i - h, i]}` satisfying the uniform cubic landing tail centered at
   `i - v_s h = ρ * m`.
3. The upper stationary construction and its supporting path law are independent of the entire
   lower noise through layer `m`, including all cut-layer uniforms (`upper_indep_lower`).
4. For every finite real `p ≥ 1`, `lowerExcess J i j` belongs to `L^p(e.law)`, `|lowerExcess|^p` is
   integrable, and
   `r_p(i, j) ≤ C * p * n^(1/3) + (∫ w, (r_p(w)) ^ p ∂nextSiteKernel J lam e (i, j)) ^ (1 / p)`
   with recursive coefficient identically equal to `1`.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal unitInterval Classical
open KSZ.Model

noncomputable section

namespace KSZ.Work.LAT07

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

/-! ## Section 1: Lower excess, `MemLp`, and conditional Jensen -/

/-- The lower excess `R(i, j) = (f(i, j) - G(0, (i, j)))_+` matching the source-omitting point
height in `KSZ.Model.height` and `LAT06.point_lower_moment_crude_zero`. -/
def lowerExcess {b : Boundary} {r : Rule} (J : TiltWindow b r) (i j : ℕ) (ω : Noise) : ℝ :=
  max (J.shape (i : ℝ) (j : ℝ) - height r ω (0, 0) (i + j) i) 0

/-- The `L^p` norm `r_p(z) = ‖(f(z) - G(0, z))_+‖_p` of the lower excess at site `z = (i, j)`. -/
def lowerMoment {b : Boundary} {r : Rule} (J : TiltWindow b r) (e : Environment) (p : ℝ)
    (z : ℕ × ℕ) : ℝ :=
  (∫ ω, |lowerExcess J z.1 z.2 ω| ^ p ∂(e.law : Measure Noise)) ^ (1 / p)

theorem lowerExcess_nonneg {b : Boundary} {r : Rule} (J : TiltWindow b r) (i j : ℕ) (ω : Noise) :
    0 ≤ lowerExcess J i j ω :=
  le_max_right _ _

theorem measurable_lowerExcess {b : Boundary} {r : Rule} (J : TiltWindow b r) (i j : ℕ) :
    Measurable (lowerExcess J i j) :=
  (measurable_const.sub (height_meas r (0, 0) (i + j) i)).max measurable_const

theorem lowerMoment_nonneg {b : Boundary} {r : Rule} (J : TiltWindow b r) (e : Environment)
    (p : ℝ) (z : ℕ × ℕ) : 0 ≤ lowerMoment J e p z :=
  Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _

private theorem height_bottom_axis_zero (r : Rule) (ω : Noise) (i : ℕ) :
    height r ω (0, 0) i i = ∑ m : Fin i, r.a (ω ((m.val + 1 : ℕ), 0)) := by
  induction i with
  | zero => simp [height]
  | succ i ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [height, Fin.val_castSucc, Fin.val_last, Nat.succ_ne_zero, ↓reduceIte, zero_add]
    rw [← ih]
    congr 3
    exact Prod.ext rfl (by dsimp; omega)

private theorem eastNorth_lower_zero {b : Boundary} {r : Rule} {ω : Noise}
    (hg : Gradients b r ω) (hm : Marks b r ω) (i j : ℕ) :
    (∑ m : Fin i, r.a (ω ((m.val + 1 : ℕ), 0))) +
        (∑ l : Fin j, r.b (ω ((i : ℤ), (l.val + 1 : ℕ)))) ≤
      height r ω (0, 0) (i + j) i := by
  induction j with
  | zero => simp [height_bottom_axis_zero]
  | succ j ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hstep := south_le hg hm (0, 0) (i + j) i (by omega)
    have hsite : arrive (0, 0) (i + j + 1) i = ((i : ℤ), ((j + 1 : ℕ) : ℤ)) := by
      ext <;> simp only [arrive] <;> omega
    rw [hsite] at hstep
    rw [show i + (j + 1) = i + j + 1 by omega]
    linarith

private theorem memLp_edge_cost {b : Boundary} {r : Rule} (pc : b.PC r) (e : Environment)
    (q : Site) {p : ℝ} (hp : 1 ≤ p) :
    MemLp (fun ω : Noise => |r.a (ω q)| + |r.b (ω q)|) (ENNReal.ofReal p) (e.law : Measure Noise) := by
  obtain ⟨c, hc, hint⟩ := pc.edgeExp
  let cost : ℝ → ℝ := fun u => |r.a u| + |r.b u|
  have hmeas_cost : Measurable cost :=
    (continuous_abs.measurable.comp r.ha).add (continuous_abs.measurable.comp r.hb)
  let M : ℝ := ∫ u, Real.exp (c * cost u) ∂Boundary.uniform
  have hM_ge1 : 1 ≤ M := by
    have hae : ∀ᵐ u ∂Boundary.uniform, (1 : ℝ) ≤ Real.exp (c * cost u) :=
      ae_of_all _ fun u => Real.one_le_exp (mul_nonneg hc.le (add_nonneg (abs_nonneg _) (abs_nonneg _)))
    simpa [M, integral_const, probReal_univ] using
      integral_mono_ae (integrable_const (1 : ℝ)) hint hae
  have htail : ∀ t : ℝ, 0 ≤ t →
      Boundary.uniform.real {u | t < cost u} ≤ M * Real.exp (-c * t / 1) := by
    intro t _
    have hsub : {u | t < cost u} ⊆ {u | Real.exp (c * t) ≤ Real.exp (c * cost u)} := fun u hu =>
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hu) hc.le)
    have hle := measureReal_mono (μ := Boundary.uniform) hsub (measure_ne_top _ _)
    have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all Boundary.uniform fun _ => (Real.exp_pos _).le)
      hint (Real.exp (c * t))
    have hdiv : Boundary.uniform.real {u | Real.exp (c * t) ≤ Real.exp (c * cost u)} ≤
        M / Real.exp (c * t) := by
      rw [le_div_iff₀ (Real.exp_pos _), mul_comm]
      exact hmk
    refine hle.trans (hdiv.trans_eq ?_)
    rw [div_one, div_eq_mul_inv, ← Real.exp_neg, neg_mul]
  have hmem_u := (LAT04.memLp_and_eLpNorm_le_of_exp_tail hmeas_cost
    (ae_of_all _ fun _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) hM_ge1 hc one_pos htail hp).1
  have hmp : MeasurePreserving (fun ω : Noise => ω q) (e.law : Measure Noise) Boundary.uniform :=
    ⟨measurable_pi_apply q, e.uniform q⟩
  exact hmem_u.comp_measurePreserving hmp

/-- Unconditional `L^p` membership and Bochner norm identity for `lowerExcess J i j` at EVERY
`(i, j) : ℕ × ℕ` and every finite real `p ≥ 1`, proved directly from `J.pc.edgeExp`. -/
theorem memLp_lowerExcess {b : Boundary} {r : Rule} (J : TiltWindow b r) (e : Environment)
    (i j : ℕ) {p : ℝ} (hp : 1 ≤ p) :
    MemLp (lowerExcess J i j) (ENNReal.ofReal p) (e.law : Measure Noise) ∧
      Integrable (fun ω => |lowerExcess J i j ω| ^ p) (e.law : Measure Noise) ∧
      eLpNorm (lowerExcess J i j) (ENNReal.ofReal p) (e.law : Measure Noise) =
        ENNReal.ofReal (lowerMoment J e p (i, j)) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  let fA : Fin i → Noise → ℝ := fun m ω =>
    |r.a (ω (((m.val + 1 : ℕ) : ℤ), 0))| + |r.b (ω (((m.val + 1 : ℕ) : ℤ), 0))|
  let fB : Fin j → Noise → ℝ := fun l ω =>
    |r.a (ω ((i : ℤ), ((l.val + 1 : ℕ) : ℤ)))| + |r.b (ω ((i : ℤ), ((l.val + 1 : ℕ) : ℤ)))|
  let bound : Noise → ℝ := fun ω =>
    |J.shape (i : ℝ) (j : ℝ)| + (∑ m : Fin i, fA m ω) + (∑ l : Fin j, fB l ω)
  have hmem_sum {ι : Type} (s : Finset ι) (f : ι → Noise → ℝ)
      (hf : ∀ k ∈ s, MemLp (f k) (ENNReal.ofReal p) (e.law : Measure Noise)) :
      MemLp (fun ω => ∑ k ∈ s, f k ω) (ENNReal.ofReal p) (e.law : Measure Noise) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact memLp_const (0 : ℝ)
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))
  have hmem_A : MemLp (fun ω => ∑ m : Fin i, fA m ω) (ENNReal.ofReal p) (e.law : Measure Noise) :=
    hmem_sum Finset.univ fA fun m _ => memLp_edge_cost J.pc e _ hp
  have hmem_B : MemLp (fun ω => ∑ l : Fin j, fB l ω) (ENNReal.ofReal p) (e.law : Measure Noise) :=
    hmem_sum Finset.univ fB fun l _ => memLp_edge_cost J.pc e _ hp
  have hmem_bound : MemLp bound (ENNReal.ofReal p) (e.law : Measure Noise) :=
    ((memLp_const _).add hmem_A).add hmem_B
  have hdom : ∀ᵐ ω ∂(e.law : Measure Noise), ‖lowerExcess J i j ω‖ ≤ ‖bound ω‖ := by
    filter_upwards [valid_of_PC b r e J.pc, marks_ae b r e J.pc] with ω hg hm
    have hnn_b : 0 ≤ bound ω := by
      refine add_nonneg (add_nonneg (abs_nonneg _) ?_) ?_
      · exact Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
      · exact Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
    rw [Real.norm_of_nonneg (lowerExcess_nonneg J i j ω), Real.norm_of_nonneg hnn_b]
    refine max_le ?_ hnn_b
    have hpath := eastNorth_lower_zero hg hm i j
    have ha : -(∑ m : Fin i, r.a (ω (((m.val + 1 : ℕ) : ℤ), 0))) ≤ ∑ m : Fin i, fA m ω := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun m _ =>
        (neg_le_abs _).trans (le_add_of_nonneg_right (abs_nonneg _))
    have hb : -(∑ l : Fin j, r.b (ω ((i : ℤ), ((l.val + 1 : ℕ) : ℤ)))) ≤ ∑ l : Fin j, fB l ω := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun l _ =>
        (neg_le_abs _).trans (le_add_of_nonneg_left (abs_nonneg _))
    have hsh : J.shape (i : ℝ) (j : ℝ) ≤ |J.shape (i : ℝ) (j : ℝ)| := le_abs_self _
    change J.shape (i : ℝ) (j : ℝ) - height r ω (0, 0) (i + j) i ≤
      |J.shape (i : ℝ) (j : ℝ)| + (∑ m : Fin i, fA m ω) + (∑ l : Fin j, fB l ω)
    linarith
  have hmem : MemLp (lowerExcess J i j) (ENNReal.ofReal p) (e.law : Measure Noise) :=
    hmem_bound.mono (measurable_lowerExcess J i j).aestronglyMeasurable hdom
  have hint_norm := hmem.integrable_norm_rpow hp0 hp_top
  rw [ENNReal.toReal_ofReal hp_pos.le] at hint_norm
  have hint : Integrable (fun ω => |lowerExcess J i j ω| ^ p) (e.law : Measure Noise) := by
    simpa only [Real.norm_eq_abs] using hint_norm
  refine ⟨hmem, hint, ?_⟩
  rw [eLpNorm_eq_eLpNorm' hp0 hp_top (measurable_lowerExcess J i j).aestronglyMeasurable,
    eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp_pos.le]
  have hl : (∫⁻ ω, ‖lowerExcess J i j ω‖ₑ ^ p ∂(e.law : Measure Noise)) =
      ENNReal.ofReal (∫ ω, |lowerExcess J i j ω| ^ p ∂(e.law : Measure Noise)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun _ => Real.rpow_nonneg (abs_nonneg _) _)]
    refine lintegral_congr fun ω => ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
  rw [hl, ENNReal.ofReal_rpow_of_nonneg
    (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) (by positivity)]
  rfl

/-- Helper: any function on `α × β` with finite discrete `β` whose slices `a ↦ f (a, b)` are
measurable is jointly measurable, without triggering typeclass search on `Fintype`. -/
private theorem measurable_of_fintype_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Fintype β] [DiscreteMeasurableSpace β] {f : α × β → ℝ}
    (hf : ∀ b : β, Measurable (fun a => f (a, b))) : Measurable f := by
  have hsum : f = fun x : α × β =>
      ∑ b : β, ({b} : Set β).indicator (fun _ => (1 : ℝ)) x.2 * f (x.1, b) := by
    funext ⟨a, b₀⟩
    rw [Finset.sum_eq_single b₀]
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro h; exact (h (Finset.mem_univ b₀)).elim
  rw [hsum]
  refine Finset.measurable_sum Finset.univ fun b _ => ?_
  have h1 : Measurable (fun x : α × β => ({b} : Set β).indicator (fun _ => (1 : ℝ)) x.2) :=
    (Measurable.of_discrete (f := fun y : β => ({b} : Set β).indicator (fun _ => (1 : ℝ)) y)).comp
      measurable_snd
  exact h1.mul ((hf b).comp measurable_fst)

/-- Conditional Jensen inequality for a Markov kernel `κ` into a finite discrete space `β` and
any nonnegative measurable function `g : α × β → ℝ`, for every finite real `p ≥ 1`. -/
private theorem eLpNorm_integral_kernel_le_compProd {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [Fintype β] [DiscreteMeasurableSpace β]
    {P : Measure α} [IsProbabilityMeasure P] (κ : ProbabilityTheory.Kernel α β) [IsMarkovKernel κ]
    {g : α × β → ℝ} (hmeas : Measurable g) (hnn : ∀ x, 0 ≤ g x) {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm (fun a => ∫ b, g (a, b) ∂κ a) (ENNReal.ofReal p) P ≤
      eLpNorm g (ENNReal.ofReal p) (P.compProd κ) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmeas_int : Measurable (fun a => ∫ b, g (a, b) ∂κ a) := by
    have hsum : (fun a => ∫ b, g (a, b) ∂κ a) = fun a => ∑ b : β, (κ a).real {b} * g (a, b) := by
      funext a
      rw [integral_fintype (f := fun b => g (a, b)) (μ := κ a) .of_finite]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [smul_eq_mul]
    rw [hsum]
    refine Finset.measurable_sum Finset.univ fun b _ => ?_
    have hm1 : Measurable (fun a => (κ a).real {b}) :=
      (κ.measurable_coe (measurableSet_singleton b)).ennreal_toReal
    exact hm1.mul (hmeas.comp (measurable_id.prodMk measurable_const))
  rw [eLpNorm_eq_eLpNorm' hp0 hp_top hmeas_int.aestronglyMeasurable,
    eLpNorm_eq_eLpNorm' hp0 hp_top hmeas.aestronglyMeasurable,
    eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm,
    ENNReal.toReal_ofReal hp_pos.le]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  have hpt : ∀ a, ‖∫ b, g (a, b) ∂κ a‖ₑ ^ p ≤ ∫⁻ b, ‖g (a, b)‖ₑ ^ p ∂κ a := by
    intro a
    have hsum_eq : (∫ b, g (a, b) ∂κ a) = ∑ b : β, (κ a).real {b} * g (a, b) := by
      rw [integral_fintype (f := fun b => g (a, b)) (μ := κ a) .of_finite]
      exact Finset.sum_congr rfl fun b _ => smul_eq_mul _ _
    have hsum_w : ∑ b : β, (κ a).real {b} = 1 := by
      have h1 := integral_fintype (f := fun _ : β => (1 : ℝ)) (μ := κ a) .of_finite
      simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h1
      exact h1.symm
    have hconv : ConvexOn ℝ (Ici (0 : ℝ)) (fun x : ℝ => x ^ p) := convexOn_rpow hp
    have hjen : (∫ b, g (a, b) ∂κ a) ^ p ≤ ∫ b, g (a, b) ^ p ∂κ a := by
      rw [hsum_eq, integral_fintype (f := fun b => g (a, b) ^ p) (μ := κ a) .of_finite]
      simpa only [smul_eq_mul] using
        hconv.map_sum_le (t := Finset.univ) (w := fun b => (κ a).real {b}) (p := fun b => g (a, b))
          (fun b _ => measureReal_nonneg) hsum_w (fun b _ => hnn (a, b))
    have hint_nn : 0 ≤ ∫ b, g (a, b) ∂κ a := integral_nonneg fun b => hnn (a, b)
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hint_nn,
      ENNReal.ofReal_rpow_of_nonneg hint_nn hp_pos.le]
    have hrhs : (∫⁻ b, ‖g (a, b)‖ₑ ^ p ∂κ a) = ENNReal.ofReal (∫ b, g (a, b) ^ p ∂κ a) := by
      rw [ofReal_integral_eq_lintegral_ofReal .of_finite
        (ae_of_all _ fun b => Real.rpow_nonneg (hnn (a, b)) _)]
      refine lintegral_congr fun b => ?_
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnn (a, b)),
        ENNReal.ofReal_rpow_of_nonneg (hnn (a, b)) hp_pos.le]
    rw [hrhs]
    exact ENNReal.ofReal_le_ofReal hjen
  calc
    (∫⁻ a, ‖∫ b, g (a, b) ∂κ a‖ₑ ^ p ∂P)
      ≤ ∫⁻ a, ∫⁻ b, ‖g (a, b)‖ₑ ^ p ∂κ a ∂P := lintegral_mono hpt
    _ = ∫⁻ x, ‖g x‖ₑ ^ p ∂P.compProd κ :=
      (Measure.lintegral_compProd (hmeas.eNorm.pow_const p)).symm

/-! ## Section 2: Exponential maximal inequality and two-sided centered walk bound -/

private theorem one_le_mgf_of_mean_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h1 : Integrable (fun x : ℝ => x) μ) (hm : (∫ x, x ∂μ) = 0) {θ : ℝ}
    (hexp : Integrable (fun x : ℝ => Real.exp (θ * x)) μ) :
    1 ≤ ∫ x, Real.exp (θ * x) ∂μ := by
  have hlin : Integrable (fun x : ℝ => θ * x + 1) μ := (h1.const_mul θ).add (integrable_const 1)
  have hle : ∀ x : ℝ, θ * x + 1 ≤ Real.exp (θ * x) := fun x => Real.add_one_le_exp (θ * x)
  have hint := integral_mono hlin hexp hle
  rw [integral_add (h1.const_mul θ) (integrable_const 1), integral_const_mul, hm, mul_zero,
    zero_add, integral_const, probReal_univ, one_smul] at hint
  exact hint

/-- Elementary exponential maximal inequality for partial sums of `L` i.i.d. mean-zero random
variables via the first-hitting decomposition `E_k = {S_0 ≤ t, ..., S_{k-1} ≤ t, S_k > t}`. -/
private theorem iid_prefix_max_exp_tail {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h1 : Integrable (fun x : ℝ => x) μ) (hm : (∫ x, x ∂μ) = 0) {θ : ℝ} (hθ : 0 < θ)
    (hexp : Integrable (fun x : ℝ => Real.exp (θ * x)) μ) (L : ℕ) (t : ℝ) :
    let P : Measure (Fin L → ℝ) := Measure.pi (fun _ : Fin L => μ)
    let S : ℕ → (Fin L → ℝ) → ℝ := fun k x => ∑ r ∈ Finset.univ.filter (fun r : Fin L => r.val < k), x r
    let M : (Fin L → ℝ) → ℝ := fun x =>
      Finset.sup' (Finset.range (L + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos L)⟩ (fun k => S k x)
    P.real {x | t < M x} ≤ Real.exp (-θ * t) * (∫ y, Real.exp (θ * y) ∂μ) ^ L := by
  intro P S M
  have hP_prob : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  let m : ℝ := ∫ y, Real.exp (θ * y) ∂μ
  have hm_ge1 : 1 ≤ m := one_le_mgf_of_mean_zero h1 hm hexp
  have hm_pos : 0 < m := zero_lt_one.trans_le hm_ge1
  have hS_meas (k : ℕ) : Measurable (S k) :=
    Finset.measurable_sum _ fun r _ => measurable_pi_apply r
  -- For any finset `A ⊆ Fin L`, `exp (θ * ∑_{r ∈ A} x r)` is integrable with integral `m ^ A.card`.
  have hprod_int (A : Finset (Fin L)) :
      Integrable (fun x : Fin L → ℝ => Real.exp (θ * ∑ r ∈ A, x r)) P ∧
      (∫ x, Real.exp (θ * ∑ r ∈ A, x r) ∂P) = m ^ A.card := by
    let f : Fin L → ℝ → ℝ := fun r y => if r ∈ A then Real.exp (θ * y) else 1
    have hfun : (fun x : Fin L → ℝ => Real.exp (θ * ∑ r ∈ A, x r)) = fun x => ∏ r : Fin L, f r (x r) := by
      funext x
      rw [Finset.mul_sum, Real.exp_sum]
      symm
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
      congr 1
      ext r; simp
    have hval : (∫ x, ∏ r : Fin L, f r (x r) ∂P) = m ^ A.card := by
      rw [MeasureTheory.integral_fintype_prod_eq_prod (μ := fun _ : Fin L => μ) (f := f)]
      have hcard : (∏ r : Fin L, ∫ y, f r y ∂μ) = ∏ r ∈ A, m := by
        have hstep (r : Fin L) : (∫ y, f r y ∂μ) = if r ∈ A then m else 1 := by
          dsimp [f]
          split_ifs
          · rfl
          · simp [integral_const, probReal_univ]
        simp_rw [hstep, Finset.prod_ite, Finset.prod_const_one, mul_one]
        congr 1
        ext r; simp
      rw [hcard, Finset.prod_const]
    have hint : Integrable (fun x : Fin L → ℝ => ∏ r : Fin L, f r (x r)) P := by
      by_contra hni
      have h0 := integral_undef hni
      rw [hval] at h0
      exact (pow_pos hm_pos A.card).ne' h0
    rw [hfun]
    exact ⟨hint, hval⟩
  -- First-hitting sets `E k` for `k ∈ Finset.range (L + 1)`.
  let E : ℕ → Set (Fin L → ℝ) := fun k => {x | (∀ j < k, S j x ≤ t) ∧ t < S k x}
  have hE_meas (k : ℕ) : MeasurableSet (E k) := by
    have h1' : MeasurableSet {x | ∀ j < k, S j x ≤ t} := by
      have heq : {x | ∀ j < k, S j x ≤ t} = ⋂ j ∈ Finset.range k, {x | S j x ≤ t} := by
        ext x; simp
      rw [heq]
      exact Finset.measurableSet_biInter _ fun j _ => measurableSet_le (hS_meas j) measurable_const
    exact h1'.inter (measurableSet_lt measurable_const (hS_meas k))
  have hE_disj : PairwiseDisjoint (Finset.range (L + 1) : Set ℕ) E := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x h₁ h₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact not_lt.mpr (h₂.1 k₁ hlt) h₁.2
    · exact not_lt.mpr (h₁.1 k₂ hgt) h₂.2
  have hunion_eq : {x | t < M x} = ⋃ k ∈ Finset.range (L + 1), E k := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, E, M]
    constructor
    · intro hlt
      obtain ⟨k, hk, hmax⟩ := Finset.exists_mem_eq_sup'
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos L)⟩ (fun k => S k x)
      rw [hmax] at hlt
      have hex : ∃ m : ℕ, m < L + 1 ∧ t < S m x := ⟨k, Finset.mem_range.mp hk, hlt⟩
      let k₀ := Nat.find hex
      have hk₀ := Nat.find_spec hex
      refine ⟨k₀, hk₀.1, fun j hj => ?_, hk₀.2⟩
      have hnot := Nat.find_min hex hj
      push Not at hnot
      exact hnot (hj.trans hk₀.1)
    · rintro ⟨k, hk, _, hgt⟩
      exact hgt.trans_le (Finset.le_sup' (f := fun j => S j x) (Finset.mem_range.mpr hk))
  -- For each `k ≤ L`, bound `exp(θ t) * P.real (E k) ≤ ∫ (E k).indicator (exp (θ * S L))`.
  have hSL_eq : S L = fun x => ∑ r ∈ (Finset.univ : Finset (Fin L)), x r := by
    funext x; dsimp [S]
    congr 1; ext r; simp
  have hSL_int : Integrable (fun x => Real.exp (θ * S L x)) P ∧
      (∫ x, Real.exp (θ * S L x) ∂P) = m ^ L := by
    rw [hSL_eq]
    simpa [Finset.card_univ, Fintype.card_fin] using hprod_int Finset.univ
  have hstep_k : ∀ k ∈ Finset.range (L + 1),
      Real.exp (θ * t) * P.real (E k) ≤
        ∫ x, (E k).indicator (fun y => Real.exp (θ * S L y)) x ∂P := by
    intro k hk
    let A : Finset (Fin L) := Finset.univ.filter (fun r : Fin L => r.val < k)
    let B : Finset (Fin L) := Finset.univ.filter (fun r : Fin L => k ≤ r.val)
    let T : (Fin L → ℝ) → ℝ := fun x => ∑ r ∈ B, x r
    have hsplit (x : Fin L → ℝ) : S L x = S k x + T x := by
      rw [hSL_eq]
      dsimp only
      have hd : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h₁ h₂ => not_lt.mpr h₂ h₁
      have hu : A ∪ B = Finset.univ := by
        ext r; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        exact lt_or_ge r.val k
      rw [← hu, Finset.sum_union hd]
    have hind_factor : (fun x => (E k).indicator (fun y => Real.exp (θ * S L y)) x) =
        fun x => (E k).indicator (fun y => Real.exp (θ * S k y)) x * Real.exp (θ * T x) := by
      funext x
      by_cases hx : x ∈ E k
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, hsplit x, mul_add, Real.exp_add]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul]
    -- Independence of the prefix indicator (depends only on `A`) and the suffix exponential (`B`).
    have hi_pi : iIndepFun (fun (r : Fin L) (x : Fin L → ℝ) => x r) P :=
      iIndepFun_pi (X := fun _ => (id : ℝ → ℝ)) (fun _ => measurable_id.aemeasurable)
    have hdis_set : Disjoint (A : Set (Fin L)) (B : Set (Fin L)) :=
      Finset.disjoint_coe.mpr (Finset.disjoint_filter.mpr fun _ _ h₁ h₂ => not_lt.mpr h₂ h₁)
    have hind_AB := hi_pi.indepFun_set (A : Set (Fin L)) (B : Set (Fin L)) hdis_set
      (fun r => measurable_pi_apply r)
    let extA : (↥(A : Set (Fin L)) → ℝ) → (Fin L → ℝ) := fun w r =>
      if hr : r ∈ (A : Set (Fin L)) then w ⟨r, hr⟩ else 0
    let extB : (↥(B : Set (Fin L)) → ℝ) → (Fin L → ℝ) := fun w r =>
      if hr : r ∈ (B : Set (Fin L)) then w ⟨r, hr⟩ else 0
    have hextA_meas : Measurable extA := Measurable.of_eval fun r => by
      by_cases hr : r ∈ (A : Set (Fin L))
      · simp only [extA, dite_eq_left hr]; exact measurable_pi_apply _
      · simp only [extA, dite_eq_right hr]; exact measurable_const
    have hextB_meas : Measurable extB := Measurable.of_eval fun r => by
      by_cases hr : r ∈ (B : Set (Fin L))
      · simp only [extB, dite_eq_left hr]; exact measurable_pi_apply _
      · simp only [extB, dite_eq_right hr]; exact measurable_const
    have hS_rec (j : ℕ) (hj : j ≤ k) (x : Fin L → ℝ) :
        S j (extA (fun r : ↥(A : Set (Fin L)) => x r)) = S j x := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrA : r ∈ (A : Set (Fin L)) := by
        simp only [A, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        exact lt_of_lt_of_le (Finset.mem_filter.mp hr).2 hj
      simp only [extA, dite_eq_left hrA]
    have hE_rec (x : Fin L → ℝ) :
        extA (fun r : ↥(A : Set (Fin L)) => x r) ∈ E k ↔ x ∈ E k := by
      simp only [E, Set.mem_ofPred_eq]
      constructor
      · intro h
        refine ⟨fun j hj => ?_, ?_⟩
        · have := h.1 j hj; rwa [hS_rec j hj.le x] at this
        · have := h.2; rwa [hS_rec k le_rfl x] at this
      · intro h
        refine ⟨fun j hj => ?_, ?_⟩
        · rw [hS_rec j hj.le x]; exact h.1 j hj
        · rw [hS_rec k le_rfl x]; exact h.2
    have hT_rec (x : Fin L → ℝ) :
        T (extB (fun r : ↥(B : Set (Fin L)) => x r)) = T x := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrB : r ∈ (B : Set (Fin L)) := Finset.mem_coe.mpr hr
      simp only [extB, dite_eq_left hrB]
    have hpref_eq : (fun x => (E k).indicator (fun y => Real.exp (θ * S k y)) x) =
        (fun y => (E k).indicator (fun z => Real.exp (θ * S k z)) (extA y)) ∘
          (fun x (r : ↥(A : Set (Fin L))) => x r) := by
      funext x
      simp only [Function.comp_apply]
      by_cases hx : x ∈ E k
      · have hx' : extA (fun r : ↥(A : Set (Fin L)) => x r) ∈ E k := (hE_rec x).mpr hx
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx', hS_rec k le_rfl x]
      · have hx' : extA (fun r : ↥(A : Set (Fin L)) => x r) ∉ E k := mt (hE_rec x).mp hx
        rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']
    have hsuff_eq : (fun x => Real.exp (θ * T x)) =
        (fun y => Real.exp (θ * T (extB y))) ∘ (fun x (r : ↥(B : Set (Fin L))) => x r) := by
      funext x; simp only [Function.comp_apply, hT_rec x]
    have hind_fg : IndepFun
        (fun x => (E k).indicator (fun y => Real.exp (θ * S k y)) x)
        (fun x => Real.exp (θ * T x)) P := by
      rw [hpref_eq, hsuff_eq]
      exact hind_AB.comp
        (((Real.measurable_exp.comp (measurable_const.mul (hS_meas k))).indicator (hE_meas k)).comp hextA_meas)
        ((Real.measurable_exp.comp (measurable_const.mul
          (Finset.measurable_sum _ fun r _ => measurable_pi_apply r))).comp hextB_meas)
    have hpref_int : Integrable (fun x => (E k).indicator (fun y => Real.exp (θ * S k y)) x) P :=
      (hprod_int A).1.indicator (hE_meas k)
    have hsuff_int : Integrable (fun x => Real.exp (θ * T x)) P := (hprod_int B).1
    have hprod_eq := hind_fg.integral_mul_eq_mul_integral
      hpref_int.aestronglyMeasurable hsuff_int.aestronglyMeasurable
    simp only [Pi.mul_apply] at hprod_eq
    rw [hind_factor, hprod_eq, (hprod_int B).2]
    have hm_pow_ge1 : 1 ≤ m ^ B.card := one_le_pow₀ hm_ge1
    have hpref_ge : Real.exp (θ * t) * P.real (E k) ≤
        ∫ x, (E k).indicator (fun y => Real.exp (θ * S k y)) x ∂P := by
      have hlhs : Real.exp (θ * t) * P.real (E k) =
          ∫ x, (E k).indicator (fun _ => Real.exp (θ * t)) x ∂P := by
        rw [integral_indicator_const _ (hE_meas k), smul_eq_mul, mul_comm]
      rw [hlhs]
      refine integral_mono ((integrable_const _).indicator (hE_meas k)) hpref_int fun x => ?_
      by_cases hx : x ∈ E k
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2.le hθ.le)
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
    have hpref_nn : 0 ≤ ∫ x, (E k).indicator (fun y => Real.exp (θ * S k y)) x ∂P :=
      integral_nonneg fun x => Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) x
    calc
      Real.exp (θ * t) * P.real (E k)
        ≤ ∫ x, (E k).indicator (fun y => Real.exp (θ * S k y)) x ∂P := hpref_ge
      _ = (∫ x, (E k).indicator (fun y => Real.exp (θ * S k y)) x ∂P) * 1 := (mul_one _).symm
      _ ≤ (∫ x, (E k).indicator (fun y => Real.exp (θ * S k y)) x ∂P) * m ^ B.card :=
          mul_le_mul_of_nonneg_left hm_pow_ge1 hpref_nn
  -- Sum over `k ∈ Finset.range (L + 1)`.
  have hmeas_union : P.real {x | t < M x} = ∑ k ∈ Finset.range (L + 1), P.real (E k) := by
    rw [hunion_eq, measureReal_biUnion_finset hE_disj (fun k _ => hE_meas k)]
  have hsum_le : Real.exp (θ * t) * P.real {x | t < M x} ≤ m ^ L := by
    rw [hmeas_union, Finset.mul_sum]
    have h1 := Finset.sum_le_sum hstep_k
    have h2 : (∑ k ∈ Finset.range (L + 1), ∫ x, (E k).indicator (fun y => Real.exp (θ * S L y)) x ∂P) =
        ∫ x, (⋃ k ∈ Finset.range (L + 1), E k).indicator (fun y => Real.exp (θ * S L y)) x ∂P := by
      rw [← integral_finsetSum _ (fun k _ => hSL_int.1.indicator (hE_meas k))]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      by_cases hx : ∃ k ∈ Finset.range (L + 1), x ∈ E k
      · rcases hx with ⟨k, hk, hxk⟩
        rw [Set.indicator_of_mem (Set.mem_iUnion₂.mpr ⟨k, hk, hxk⟩), Finset.sum_eq_single k]
        · exact Set.indicator_of_mem hxk _
        · intro k' hk' hne
          exact Set.indicator_of_notMem (fun hxk' => Set.disjoint_left.mp (hE_disj hk hk' hne.symm) hxk hxk') _
        · intro h; exact (h hk).elim
      · push Not at hx
        rw [Set.indicator_of_notMem (by simpa [Set.mem_iUnion₂] using hx), Finset.sum_eq_zero]
        intro k hk
        exact Set.indicator_of_notMem (hx k hk) _
    have h3 : (∫ x, (⋃ k ∈ Finset.range (L + 1), E k).indicator (fun y => Real.exp (θ * S L y)) x ∂P) ≤
        ∫ x, Real.exp (θ * S L x) ∂P := by
      refine integral_mono (hSL_int.1.indicator (Finset.measurableSet_biUnion _ fun k _ => hE_meas k))
        hSL_int.1 fun x => ?_
      by_cases hx : x ∈ ⋃ k ∈ Finset.range (L + 1), E k
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx]; exact (Real.exp_pos _).le
    exact (h1.trans_eq h2).trans (h3.trans_eq hSL_int.2)
  have hdiv : P.real {x | t < M x} ≤ m ^ L / Real.exp (θ * t) := by
    rw [le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact hsum_le
  refine hdiv.trans_eq ?_
  rw [div_eq_mul_inv, mul_comm, ← Real.exp_neg, neg_mul]

/-- The centered stationary walk on the cut layer pinned at integer station `i₀`. -/
private def centeredWalk {b : Boundary} {r : Rule} (J : TiltWindow b r) (s : ℝ) (i₀ : ℤ)
    (v : Stationary.Layer) (w : ℤ) : ℝ :=
  (Stationary.pinned v w - Stationary.pinned v i₀) - ((w : ℝ) - (i₀ : ℝ)) * J.slope s

private theorem measurable_centeredWalk {b : Boundary} {r : Rule} (J : TiltWindow b r) (s : ℝ)
    (i₀ w : ℤ) : Measurable (fun v : Stationary.Layer => centeredWalk J s i₀ v w) := by
  have hpin (z : ℤ) : Measurable (fun v : Stationary.Layer => Stationary.pinned v z) :=
    (Finset.measurable_sum (Finset.Ioc 0 z) fun k _ => measurable_pi_apply k).sub
      (Finset.measurable_sum (Finset.Ioc z 0) fun k _ => measurable_pi_apply k)
  exact ((hpin w).sub (hpin i₀)).sub measurable_const

private theorem pinned_sub_pinned (v : Stationary.Layer) (i₀ w : ℤ) :
    Stationary.pinned v w - Stationary.pinned v i₀ =
      if i₀ ≤ w then ∑ k ∈ Finset.Ioc i₀ w, v k
      else -(∑ k ∈ Finset.Ioc w i₀, v k) := by
  have hrec : ∀ n : ℕ, Stationary.pinned v (i₀ + n) - Stationary.pinned v i₀ =
      ∑ k ∈ Finset.Ioc i₀ (i₀ + n), v k := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hinc := congrFun (Stationary.increments_pinned v) (i₀ + (n + 1 : ℕ))
      unfold Stationary.increments at hinc
      have hsub : i₀ + ((n + 1 : ℕ) : ℤ) - 1 = i₀ + (n : ℤ) := by omega
      rw [hsub] at hinc
      have hioc : Finset.Ioc i₀ (i₀ + ((n + 1 : ℕ) : ℤ)) =
          insert (i₀ + ((n + 1 : ℕ) : ℤ)) (Finset.Ioc i₀ (i₀ + (n : ℤ))) := by
        ext j; simp only [Finset.mem_insert, Finset.mem_Ioc]; omega
      rw [hioc, Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega)]
      linarith
  split_ifs with hle
  · let n : ℕ := (w - i₀).toNat
    have hw : w = i₀ + n := by dsimp [n]; omega
    rw [hw]
    exact hrec n
  · push Not at hle
    let n : ℕ := (i₀ - w).toNat
    have hi : i₀ = w + n := by dsimp [n]; omega
    have hrec' : Stationary.pinned v (w + n) - Stationary.pinned v w =
        ∑ k ∈ Finset.Ioc w (w + n), v k := by
      clear hrec
      induction n with
      | zero => simp
      | succ n ih =>
        have hinc := congrFun (Stationary.increments_pinned v) (w + (n + 1 : ℕ))
        unfold Stationary.increments at hinc
        have hsub : w + ((n + 1 : ℕ) : ℤ) - 1 = w + (n : ℤ) := by omega
        rw [hsub] at hinc
        have hioc : Finset.Ioc w (w + ((n + 1 : ℕ) : ℤ)) =
            insert (w + ((n + 1 : ℕ) : ℤ)) (Finset.Ioc w (w + (n : ℤ))) := by
          ext j; simp only [Finset.mem_insert, Finset.mem_Ioc]; omega
        rw [hioc, Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega)]
        linarith
    rw [hi]
    linarith

private theorem diffLaw_mean_eq_slope {b : Boundary} {r : Rule} (J : TiltWindow b r)
    {s : ℝ} (hs : b.TiltDomain s) :
    Integrable (fun x : ℝ => x) (b.tilt hs).diffLaw ∧
      (∫ x, x ∂(b.tilt hs).diffLaw) = J.slope s := by
  have hm : Measurable Boundary.difference := measurable_fst.sub measurable_snd
  have h1μ : Integrable (fun x : ℝ => x) ((b.tilt hs).μ : Measure ℝ) := (b.tilt hs).hμ.integrable
  have h1ν : Integrable (fun x : ℝ => x) ((b.tilt hs).ν : Measure ℝ) := (b.tilt hs).hν.integrable
  have hdiff_int : Integrable Boundary.difference (b.tilt hs).incoming := by
    unfold Boundary.difference Boundary.incoming
    exact (h1μ.comp_fst _).sub (h1ν.comp_snd _)
  have hint : Integrable (fun x : ℝ => x) (b.tilt hs).diffLaw := by
    rw [Boundary.diffLaw, integrable_map_measure (g := fun x : ℝ => x)
      measurable_id.aestronglyMeasurable hm.aemeasurable]
    exact hdiff_int
  refine ⟨hint, ?_⟩
  rw [Boundary.diffLaw, integral_map hm.aemeasurable (f := fun x : ℝ => x)
    measurable_id.aestronglyMeasurable]
  unfold Boundary.difference Boundary.incoming
  rw [integral_sub (h1μ.comp_fst _) (h1ν.comp_snd _),
    integral_prod_symm (fun p : ℝ × ℝ => p.1) (h1μ.comp_fst _),
    integral_prod (fun p : ℝ × ℝ => p.2) (h1ν.comp_snd _)]
  simp only [integral_const, probReal_univ, one_smul]
  simp only [TiltWindow.slope, tiltMoment, pow_one]
  rfl

private theorem quadratic_taylor_upper {f : ℝ → ℝ} {x t M : ℝ}
    (h1 : ∀ z ∈ uIcc x (x + t), DifferentiableAt ℝ f z)
    (h2 : ∀ z ∈ uIcc x (x + t), DifferentiableAt ℝ (deriv f) z)
    (hM : ∀ z ∈ uIcc x (x + t), |iteratedDeriv 2 f z| ≤ M) :
    |f (x + t) - f x - t * deriv f x| ≤ M / 2 * t ^ 2 := by
  have hmem (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : x + u * t ∈ uIcc x (x + t) := by
    have heq : x + u * t = (1 - u) • x + u • (x + t) := by simp only [smul_eq_mul]; ring
    rw [heq]
    exact (convex_uIcc x (x + t)) left_mem_uIcc right_mem_uIcc
      (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u)
  have hnonneg {ϕ ϕ' : ℝ → ℝ} (h0 : ϕ 0 = 0)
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
  have habs {g g' B B' : ℝ → ℝ} (hg0 : g 0 = 0) (hB0 : B 0 = 0)
      (hdg : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' u) u)
      (hdB : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt B (B' u) u)
      (hbd : ∀ u ∈ Icc (0 : ℝ) 1, |g' u| ≤ B' u) :
      ∀ u ∈ Icc (0 : ℝ) 1, |g u| ≤ B u := by
    have hsub := hnonneg (ϕ := fun u => B u - g u) (ϕ' := fun u => B' u - g' u)
      (by simp [hg0, hB0]) (fun u hu => (hdB u hu).sub (hdg u hu))
      (fun u hu => by linarith [(le_abs_self (g' u)).trans (hbd u hu)])
    have hadd := hnonneg (ϕ := fun u => B u + g u) (ϕ' := fun u => B' u + g' u)
      (by simp [hg0, hB0]) (fun u hu => (hdB u hu).add (hdg u hu))
      (fun u hu => by linarith [(neg_le_abs (g' u)).trans (hbd u hu)])
    intro u hu
    exact abs_le.mpr ⟨by linarith [hadd u hu], by linarith [hsub u hu]⟩
  let g₁ : ℝ → ℝ := fun u => t * (deriv f (x + u * t) - deriv f x)
  let g₀ : ℝ → ℝ := fun u => f (x + u * t) - f x - t * deriv f x * u
  let B₁ : ℝ → ℝ := fun u => M * t ^ 2 * u
  let B₀ : ℝ → ℝ := fun u => M * t ^ 2 * u ^ 2 / 2
  have hstep₁ : ∀ u ∈ Icc (0 : ℝ) 1, |g₁ u| ≤ B₁ u := by
    refine habs (g' := fun u => t * (iteratedDeriv 2 f (x + u * t) * t))
      (B' := fun _ => M * t ^ 2) (by simp [g₁]) (by simp [B₁]) ?_ ?_ ?_
    · intro u hu
      have hlin : HasDerivAt (fun v : ℝ => x + v * t) t u := by
        simpa using ((hasDerivAt_id u).mul_const t).const_add x
      have hd2 : HasDerivAt (deriv f) (iteratedDeriv 2 f (x + u * t)) (x + u * t) := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        exact (h2 _ (hmem u hu)).hasDerivAt
      exact ((hd2.comp u hlin).sub_const (deriv f x)).const_mul t
    · intro u _
      simpa [B₁] using (hasDerivAt_id u).const_mul (M * t ^ 2)
    · intro u hu
      rw [abs_mul, abs_mul]
      have hbd := hM (x + u * t) (hmem u hu)
      calc
        |t| * (|iteratedDeriv 2 f (x + u * t)| * |t|)
          = |iteratedDeriv 2 f (x + u * t)| * t ^ 2 := by rw [← sq_abs]; ring
        _ ≤ M * t ^ 2 := mul_le_mul_of_nonneg_right hbd (sq_nonneg t)
  have hstep₀ : ∀ u ∈ Icc (0 : ℝ) 1, |g₀ u| ≤ B₀ u := by
    refine habs (by simp [g₀]) (by simp [B₀]) ?_ ?_ hstep₁
    · intro u hu
      have hlin : HasDerivAt (fun v : ℝ => x + v * t) t u := by
        simpa using ((hasDerivAt_id u).mul_const t).const_add x
      have hd1 : HasDerivAt f (deriv f (x + u * t)) (x + u * t) := (h1 _ (hmem u hu)).hasDerivAt
      have hd := ((hd1.comp u hlin).sub_const (f x)).sub ((hasDerivAt_id u).const_mul (t * deriv f x))
      refine hd.congr_deriv ?_
      dsimp [g₁]; ring
    · intro u _
      have hd : HasDerivAt B₀ (M * t ^ 2 * ((2 : ℕ) * u ^ (2 - 1)) / 2) u :=
        ((hasDerivAt_pow 2 u).const_mul (M * t ^ 2)).div_const 2
      refine hd.congr_deriv ?_
      dsimp [B₁]
      norm_num
      ring
  have hres := hstep₀ 1 ⟨zero_le_one, le_rfl⟩
  have hg₀1 : g₀ 1 = f (x + t) - f x - t * deriv f x := by dsimp [g₀]; rw [one_mul]; ring
  have hB₀1 : B₀ 1 = M / 2 * t ^ 2 := by dsimp [B₀]; ring
  rwa [hg₀1, hB₀1] at hres

/-- Uniform quadratic log-MGF bound for centered increments `X - J.slope s` under
`(b.tilt hs).diffLaw`, for all `s ∈ [J.lo, J.hi]` and `|θ| ≤ δ`. -/
private theorem diffLaw_centered_mgf_bound {b : Boundary} {r : Rule} (J : TiltWindow b r) :
    ∃ δ > 0, ∃ K > 0,
      ∀ (s : ℝ) (hs : s ∈ Icc J.lo J.hi) (θ : ℝ), |θ| ≤ δ →
        Integrable (fun x : ℝ => Real.exp (θ * (x - J.slope s))) (b.tilt (J.inside s hs)).diffLaw ∧
        (∫ x, Real.exp (θ * (x - J.slope s)) ∂(b.tilt (J.inside s hs)).diffLaw) ≤
          Real.exp (K * θ ^ 2) := by
  obtain ⟨δ, hδ, hJ⟩ := LAT03.tiltDomain_margin b J.ordered J.inside
  have hμ_sub : Icc (J.lo - 2 * δ) (J.hi + 2 * δ) ⊆ interior (integrableExpSet id (b.μ : Measure ℝ)) :=
    fun t ht => (hJ t ht).1
  have hν_sub : Icc (-(J.hi + 2 * δ)) (-(J.lo - 2 * δ)) ⊆
      interior (integrableExpSet id (b.ν : Measure ℝ)) := fun t ht => by
    have := (hJ (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).2
    simpa using this
  have hexists_bound (η : Measure ℝ) {a c : ℝ} (hac : a ≤ c)
      (hsub : Icc a c ⊆ interior (integrableExpSet id η)) :
      ∃ M ≥ 0, ∀ t ∈ Icc a c, |iteratedDeriv 2 (cgf id η) t| ≤ M := by
    have han : AnalyticOnNhd ℝ (iteratedDeriv 2 (cgf id η)) (interior (integrableExpSet id η)) := by
      rw [iteratedDeriv_eq_iterate]; exact analyticOnNhd_cgf.iterated_deriv 2
    have hcont : ContinuousOn (fun t => |iteratedDeriv 2 (cgf id η) t|) (Icc a c) := fun t ht =>
      ((han t (hsub ht)).continuousAt.norm).continuousWithinAt
    obtain ⟨t₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hac) hcont
    exact ⟨|iteratedDeriv 2 (cgf id η) t₀|, abs_nonneg _, fun t ht => isMaxOn_iff.mp hmax t ht⟩
  obtain ⟨Mμ, hMμ0, hMμ⟩ := hexists_bound (b.μ : Measure ℝ) (by linarith [J.ordered]) hμ_sub
  obtain ⟨Mν, hMν0, hMν⟩ := hexists_bound (b.ν : Measure ℝ) (by linarith [J.ordered]) hν_sub
  let K : ℝ := (Mμ + Mν) / 2 + 1
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨δ, hδ, K, hK, fun s hs θ hθ => ?_⟩
  have hdom_s : b.TiltDomain s := J.inside s hs
  have hdom_st : b.TiltDomain (s + θ) :=
    hJ (s + θ) ⟨by linarith [hs.1, (abs_le.mp hθ).1], by linarith [hs.2, (abs_le.mp hθ).2]⟩
  -- Integrability of `exp (θ * x)` under `(b.tilt hdom_s).diffLaw = expTilt b.diffLaw s`.
  have hdiff_st : s + θ ∈ integrableExpSet id b.diffLaw := by
    have hm : Measurable Boundary.difference := measurable_fst.sub measurable_snd
    change Integrable (fun x : ℝ => Real.exp ((s + θ) * x)) b.diffLaw
    rw [Boundary.diffLaw, integrable_map_measure (g := fun x : ℝ => Real.exp ((s + θ) * x))
      (by fun_prop) hm.aemeasurable]
    have heq : (fun p : ℝ × ℝ => Real.exp ((s + θ) * (p.1 - p.2))) =
        fun p : ℝ × ℝ => Real.exp ((s + θ) * p.1) * Real.exp (-(s + θ) * p.2) := by
      funext p; rw [← Real.exp_add]; congr 1; ring
    change Integrable (fun p : ℝ × ℝ => Real.exp ((s + θ) * (p.1 - p.2)))
      ((b.μ : Measure ℝ).prod (b.ν : Measure ℝ))
    rw [heq]
    exact Integrable.mul_prod (interior_subset hdom_st.1) (interior_subset hdom_st.2)
  have hexp_raw : Integrable (fun x : ℝ => Real.exp (θ * x)) (b.tilt hdom_s).diffLaw := by
    rw [b.tilt_diffLaw_eq hdom_s, expTilt,
      integrable_withDensity_iff_integrable_smul' (measurable_expWeight _ _)
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have heq : (fun x : ℝ => (expWeight b.diffLaw s x).toReal • Real.exp (θ * x)) =
        fun x : ℝ => (mgf id b.diffLaw s)⁻¹ * Real.exp ((s + θ) * x) := by
      funext x
      rw [smul_eq_mul, expWeight, ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le mgf_nonneg),
        div_eq_inv_mul, mul_assoc, ← Real.exp_add, ← add_mul]
    rw [heq]
    exact hdiff_st.const_mul _
  have hrew : (fun x : ℝ => Real.exp (θ * (x - J.slope s))) =
      fun x : ℝ => Real.exp (-θ * J.slope s) * Real.exp (θ * x) := by
    funext x; rw [← Real.exp_add]; congr 1; ring
  have hint : Integrable (fun x : ℝ => Real.exp (θ * (x - J.slope s))) (b.tilt hdom_s).diffLaw := by
    rw [hrew]; exact hexp_raw.const_mul _
  refine ⟨hint, ?_⟩
  rw [hrew, integral_const_mul]
  have hmgf_eq : (∫ x, Real.exp (θ * x) ∂(b.tilt hdom_s).diffLaw) =
      mgf id (b.μ : Measure ℝ) (s + θ) / mgf id (b.μ : Measure ℝ) s *
        (mgf id (b.ν : Measure ℝ) (-(s + θ)) / mgf id (b.ν : Measure ℝ) (-s)) := by
    change mgf id (b.tilt hdom_s).diffLaw θ = _
    rw [b.tilt_diffLaw_eq hdom_s, mgf_expTilt, b.mgf_difference, b.mgf_difference]
    ring
  rw [hmgf_eq]
  have hpos_μ1 : 0 < mgf id (b.μ : Measure ℝ) (s + θ) := mgf_pos (interior_subset hdom_st.1)
  have hpos_μ0 : 0 < mgf id (b.μ : Measure ℝ) s := mgf_pos (interior_subset hdom_s.1)
  have hpos_ν1 : 0 < mgf id (b.ν : Measure ℝ) (-(s + θ)) := mgf_pos (interior_subset hdom_st.2)
  have hpos_ν0 : 0 < mgf id (b.ν : Measure ℝ) (-s) := mgf_pos (interior_subset hdom_s.2)
  have hcgf_μ : mgf id (b.μ : Measure ℝ) (s + θ) / mgf id (b.μ : Measure ℝ) s =
      Real.exp (cgf id (b.μ : Measure ℝ) (s + θ) - cgf id (b.μ : Measure ℝ) s) := by
    rw [Real.exp_sub, cgf, cgf, Real.exp_log hpos_μ1, Real.exp_log hpos_μ0]
  have hcgf_ν : mgf id (b.ν : Measure ℝ) (-(s + θ)) / mgf id (b.ν : Measure ℝ) (-s) =
      Real.exp (cgf id (b.ν : Measure ℝ) (-s + (-θ)) - cgf id (b.ν : Measure ℝ) (-s)) := by
    rw [show -(s + θ) = -s + (-θ) by ring] at hpos_ν1 ⊢
    rw [Real.exp_sub, cgf, cgf, Real.exp_log hpos_ν1, Real.exp_log hpos_ν0]
  rw [hcgf_μ, hcgf_ν, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hslope_eq : J.slope s = deriv (cgf id (b.μ : Measure ℝ)) s -
      deriv (cgf id (b.ν : Measure ℝ)) (-s) := by
    rw [TiltWindow.slope, tiltMean_eq_cgf hdom_s.1, tiltMean_eq_cgf hdom_s.2]
  have hsegμ : uIcc s (s + θ) ⊆ Icc (J.lo - 2 * δ) (J.hi + 2 * δ) :=
    uIcc_subset_Icc ⟨by linarith [hs.1], by linarith [hs.2]⟩
      ⟨by linarith [hs.1, (abs_le.mp hθ).1], by linarith [hs.2, (abs_le.mp hθ).2]⟩
  have hsegν : uIcc (-s) (-s + (-θ)) ⊆ Icc (-(J.hi + 2 * δ)) (-(J.lo - 2 * δ)) :=
    uIcc_subset_Icc ⟨by linarith [hs.2], by linarith [hs.1]⟩
      ⟨by linarith [hs.2, (abs_le.mp hθ).2], by linarith [hs.1, (abs_le.mp hθ).1]⟩
  have han1 (η : Measure ℝ) (z : ℝ) (hz : z ∈ interior (integrableExpSet id η)) :
      DifferentiableAt ℝ (cgf id η) z ∧ DifferentiableAt ℝ (deriv (cgf id η)) z := by
    have h0 : AnalyticAt ℝ (cgf id η) z := analyticAt_cgf hz
    exact ⟨h0.differentiableAt, h0.deriv.differentiableAt⟩
  have htμ := quadratic_taylor_upper (f := cgf id (b.μ : Measure ℝ)) (x := s) (t := θ) (M := Mμ)
    (fun z hz => (han1 _ z (hμ_sub (hsegμ hz))).1)
    (fun z hz => (han1 _ z (hμ_sub (hsegμ hz))).2)
    (fun z hz => hMμ z (hsegμ hz))
  have htν := quadratic_taylor_upper (f := cgf id (b.ν : Measure ℝ)) (x := -s) (t := -θ) (M := Mν)
    (fun z hz => (han1 _ z (hν_sub (hsegν hz))).1)
    (fun z hz => (han1 _ z (hν_sub (hsegν hz))).2)
    (fun z hz => hMν z (hsegν hz))
  rw [hslope_eq]
  have h1 := (le_abs_self _).trans htμ
  have h2 := (le_abs_self _).trans htν
  dsimp [K]
  nlinarith [sq_nonneg θ]

/-- Two-sided exponential maximal bound for the centered stationary walk on `[i₀ - L, i₀ + L]`. -/
private theorem walk_twoSided_max_tail {b : Boundary} {r : Rule} (J : TiltWindow b r)
    {δ K : ℝ} (_hK : 0 < K)
    (hmgf : ∀ (s : ℝ) (hs : s ∈ Icc J.lo J.hi) (θ : ℝ), |θ| ≤ δ →
      Integrable (fun x : ℝ => Real.exp (θ * (x - J.slope s))) (b.tilt (J.inside s hs)).diffLaw ∧
      (∫ x, Real.exp (θ * (x - J.slope s)) ∂(b.tilt (J.inside s hs)).diffLaw) ≤
        Real.exp (K * θ ^ 2))
    {s : ℝ} (hs : s ∈ Icc J.lo J.hi) (i₀ : ℤ) (L : ℕ) {θ : ℝ} (hθ_pos : 0 < θ) (hθ_le : θ ≤ δ)
    (t : ℝ) :
    (Stationary.iid ℤ (b.tilt (J.inside s hs)).diffLaw).real
        {v | ∃ w ∈ Finset.Icc (i₀ - (L : ℤ)) (i₀ + (L : ℤ)), t < |centeredWalk J s i₀ v w|} ≤
      4 * Real.exp (-θ * t + K * (L : ℝ) * θ ^ 2) := by
  let hs_dom : b.TiltDomain s := J.inside s hs
  let d : Measure ℝ := (b.tilt hs_dom).diffLaw
  let Q : Measure Stationary.Layer := Stationary.iid ℤ d
  have hQ_prob : IsProbabilityMeasure Q := by dsimp [Q, Stationary.iid]; infer_instance
  obtain ⟨hd_int, hd_mean⟩ := diffLaw_mean_eq_slope J hs_dom
  -- Build one-sided centered step measures `μ₊` (for `X - slope`) and `μ₋` (for `-(X - slope)`).
  let fpos : ℝ → ℝ := fun x => x - J.slope s
  let fneg : ℝ → ℝ := fun x => -(x - J.slope s)
  have hfpos_meas : Measurable fpos := measurable_id.sub measurable_const
  have hfneg_meas : Measurable fneg := hfpos_meas.neg
  let μp : Measure ℝ := d.map fpos
  let μn : Measure ℝ := d.map fneg
  have : IsProbabilityMeasure μp :=
    (Measure.isProbabilityMeasure_map_iff hfpos_meas.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure μn :=
    (Measure.isProbabilityMeasure_map_iff hfneg_meas.aemeasurable).mpr inferInstance
  have hμp_stats : Integrable (fun x : ℝ => x) μp ∧ (∫ x, x ∂μp) = 0 ∧
      Integrable (fun x : ℝ => Real.exp (θ * x)) μp ∧
      (∫ x, Real.exp (θ * x) ∂μp) ≤ Real.exp (K * θ ^ 2) := by
    have h1 : Integrable (fun x : ℝ => x) μp := by
      dsimp [μp]
      rw [integrable_map_measure (g := fun x : ℝ => x) measurable_id.aestronglyMeasurable hfpos_meas.aemeasurable]
      exact hd_int.sub (integrable_const _)
    have hm : (∫ x, x ∂μp) = 0 := by
      dsimp [μp]
      rw [integral_map hfpos_meas.aemeasurable (f := fun x : ℝ => x) measurable_id.aestronglyMeasurable]
      dsimp [fpos, d]
      rw [integral_sub hd_int (integrable_const _), hd_mean, integral_const, probReal_univ,
        one_smul, sub_self]
    have hmgf_p := hmgf s hs θ (by rw [abs_of_pos hθ_pos]; exact hθ_le)
    have hex : Integrable (fun x : ℝ => Real.exp (θ * x)) μp := by
      dsimp [μp]
      rw [integrable_map_measure (g := fun x : ℝ => Real.exp (θ * x)) (by fun_prop)
        hfpos_meas.aemeasurable]
      exact hmgf_p.1
    have hbd : (∫ x, Real.exp (θ * x) ∂μp) ≤ Real.exp (K * θ ^ 2) := by
      dsimp [μp]
      rw [integral_map hfpos_meas.aemeasurable (f := fun x : ℝ => Real.exp (θ * x)) (by fun_prop)]
      exact hmgf_p.2
    exact ⟨h1, hm, hex, hbd⟩
  have hμn_stats : Integrable (fun x : ℝ => x) μn ∧ (∫ x, x ∂μn) = 0 ∧
      Integrable (fun x : ℝ => Real.exp (θ * x)) μn ∧
      (∫ x, Real.exp (θ * x) ∂μn) ≤ Real.exp (K * θ ^ 2) := by
    have h1 : Integrable (fun x : ℝ => x) μn := by
      dsimp [μn]
      rw [integrable_map_measure (g := fun x : ℝ => x) measurable_id.aestronglyMeasurable hfneg_meas.aemeasurable]
      exact (hd_int.sub (integrable_const _)).neg
    have hm : (∫ x, x ∂μn) = 0 := by
      dsimp [μn]
      rw [integral_map hfneg_meas.aemeasurable (f := fun x : ℝ => x) measurable_id.aestronglyMeasurable]
      dsimp [fneg, d]
      rw [integral_neg, integral_sub hd_int (integrable_const _), hd_mean, integral_const,
        probReal_univ, one_smul, sub_self, neg_zero]
    have hmgf_n := hmgf s hs (-θ) (by rw [abs_neg, abs_of_pos hθ_pos]; exact hθ_le)
    have hrew : (fun x : ℝ => Real.exp (θ * fneg x)) = fun x => Real.exp (-θ * (x - J.slope s)) := by
      funext x; dsimp [fneg]; congr 1; ring
    have hex : Integrable (fun x : ℝ => Real.exp (θ * x)) μn := by
      dsimp [μn]
      rw [integrable_map_measure (g := fun x : ℝ => Real.exp (θ * x)) (by fun_prop)
        hfneg_meas.aemeasurable]
      simpa only [Function.comp_def, hrew] using hmgf_n.1
    have hbd : (∫ x, Real.exp (θ * x) ∂μn) ≤ Real.exp (K * θ ^ 2) := by
      dsimp [μn]
      rw [integral_map hfneg_meas.aemeasurable (f := fun x : ℝ => Real.exp (θ * x)) (by fun_prop)]
      have := hmgf_n.2
      rw [neg_sq] at this
      simpa only [hrew] using this
    exact ⟨h1, hm, hex, hbd⟩
  have hneL : (Finset.range (L + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos L)⟩
  -- Helper: bound max of prefix sums along an injective index map `idx : Fin L → ℤ` with sign `f`.
  have hone_side (idx : Fin L → ℤ) (hinj : Function.Injective idx) (f : ℝ → ℝ) (hf : Measurable f)
      (μf : Measure ℝ) [IsProbabilityMeasure μf] (hmap : d.map f = μf)
      (h1 : Integrable (fun x : ℝ => x) μf) (hm : (∫ x, x ∂μf) = 0)
      (hex : Integrable (fun x : ℝ => Real.exp (θ * x)) μf)
      (hbd : (∫ x, Real.exp (θ * x) ∂μf) ≤ Real.exp (K * θ ^ 2)) :
      Q.real {v | t < Finset.sup' (Finset.range (L + 1)) hneL
        (fun k => ∑ r ∈ Finset.univ.filter (fun r : Fin L => r.val < k), f (v (idx r)))} ≤
        Real.exp (-θ * t + K * (L : ℝ) * θ ^ 2) := by
    let φ : Stationary.Layer → (Fin L → ℝ) := fun v r => f (v (idx r))
    have hmp1 : MeasurePreserving (fun v : Stationary.Layer => fun r : Fin L => v (idx r))
        Q (Measure.pi fun _ : Fin L => d) := by
      refine ⟨Measurable.of_eval fun _ => measurable_pi_apply _, ?_⟩
      simpa only [Q, Stationary.iid, Measure.infinitePi_eq_pi] using
        Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℤ => d) hinj
    have hmp2 : MeasurePreserving (fun y : Fin L → ℝ => fun r : Fin L => f (y r))
        (Measure.pi fun _ : Fin L => d) (Measure.pi fun _ : Fin L => μf) := by
      refine ⟨Measurable.of_eval fun r => hf.comp (measurable_pi_apply r), ?_⟩
      have hl := Measure.infinitePi_map_pi (fun _ : Fin L => d) (f := fun _ => f) (fun _ => hf)
      simp only [hmap, Measure.infinitePi_eq_pi] at hl
      exact hl
    have hmp : MeasurePreserving φ Q (Measure.pi fun _ : Fin L => μf) := hmp2.comp hmp1
    let Sset : Set (Fin L → ℝ) :=
      {x | t < Finset.sup' (Finset.range (L + 1)) hneL
        (fun k => ∑ r ∈ Finset.univ.filter (fun r : Fin L => r.val < k), x r)}
    have hSset_meas : MeasurableSet Sset := by
      have heq : Sset = ⋃ k ∈ Finset.range (L + 1),
          {x : Fin L → ℝ | t < ∑ r ∈ Finset.univ.filter (fun r : Fin L => r.val < k), x r} := by
        ext x; simp [Sset]
      rw [heq]
      exact Finset.measurableSet_biUnion _ fun k _ =>
        measurableSet_lt measurable_const (Finset.measurable_sum _ fun r _ => measurable_pi_apply r)
    have hpre : {v | t < Finset.sup' (Finset.range (L + 1)) hneL
        (fun k => ∑ r ∈ Finset.univ.filter (fun r : Fin L => r.val < k), f (v (idx r)))} =
        φ ⁻¹' Sset := rfl
    rw [hpre, measureReal_def, ← Measure.map_apply hmp.measurable hSset_meas, hmp.map_eq]
    have htail := iid_prefix_max_exp_tail h1 hm hθ_pos hex L t
    change (Measure.pi fun _ : Fin L => μf).real Sset ≤ _
    refine htail.trans ?_
    have hpow : (∫ y, Real.exp (θ * y) ∂μf) ^ L ≤ Real.exp (K * (L : ℝ) * θ ^ 2) := by
      calc
        (∫ y, Real.exp (θ * y) ∂μf) ^ L ≤ (Real.exp (K * θ ^ 2)) ^ L :=
          pow_le_pow_left₀ (integral_nonneg fun _ => (Real.exp_pos _).le) hbd L
        _ = Real.exp ((L : ℝ) * (K * θ ^ 2)) := (Real.exp_nat_mul _ L).symm
        _ = Real.exp (K * (L : ℝ) * θ ^ 2) := by congr 1; ring
    calc
      Real.exp (-θ * t) * (∫ y, Real.exp (θ * y) ∂μf) ^ L
        ≤ Real.exp (-θ * t) * Real.exp (K * (L : ℝ) * θ ^ 2) :=
          mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
      _ = Real.exp (-θ * t + K * (L : ℝ) * θ ^ 2) := (Real.exp_add _ _).symm
  -- Four one-sided maximal events: right (+), right (-), left (+), left (-).
  let idxR : Fin L → ℤ := fun r => i₀ + (r.val : ℤ) + 1
  let idxL : Fin L → ℤ := fun r => i₀ - (r.val : ℤ)
  have hinjR : Function.Injective idxR := fun r₁ r₂ h => Fin.ext (by dsimp [idxR] at h; omega)
  have hinjL : Function.Injective idxL := fun r₁ r₂ h => Fin.ext (by dsimp [idxL] at h; omega)
  let A₁ : Set Stationary.Layer :=
    {v | t < Finset.sup' (Finset.range (L + 1)) hneL
      (fun k => ∑ r ∈ Finset.univ.filter (fun r : Fin L => r.val < k), fpos (v (idxR r)))}
  let A₂ : Set Stationary.Layer :=
    {v | t < Finset.sup' (Finset.range (L + 1)) hneL
      (fun k => ∑ r ∈ Finset.univ.filter (fun r : Fin L => r.val < k), fneg (v (idxR r)))}
  let A₃ : Set Stationary.Layer :=
    {v | t < Finset.sup' (Finset.range (L + 1)) hneL
      (fun k => ∑ r ∈ Finset.univ.filter (fun r : Fin L => r.val < k), fneg (v (idxL r)))}
  let A₄ : Set Stationary.Layer :=
    {v | t < Finset.sup' (Finset.range (L + 1)) hneL
      (fun k => ∑ r ∈ Finset.univ.filter (fun r : Fin L => r.val < k), fpos (v (idxL r)))}
  have hsub : {v | ∃ w ∈ Finset.Icc (i₀ - (L : ℤ)) (i₀ + (L : ℤ)), t < |centeredWalk J s i₀ v w|} ⊆
      (A₁ ∪ A₂) ∪ (A₃ ∪ A₄) := by
    intro v hv
    rcases hv with ⟨w, hw, hgt⟩
    rw [Finset.mem_Icc] at hw
    by_cases hle : i₀ ≤ w
    · let k : ℕ := (w - i₀).toNat
      have hk_mem : k ∈ Finset.range (L + 1) := Finset.mem_range.mpr (by dsimp [k]; omega)
      have hwalk_eq : centeredWalk J s i₀ v w =
          ∑ r ∈ Finset.univ.filter (fun r : Fin L => r.val < k), fpos (v (idxR r)) := by
        unfold centeredWalk
        rw [pinned_sub_pinned, ite_eq_left hle]
        have hbij : (∑ j ∈ Finset.Ioc i₀ w, (v j - J.slope s)) =
            ∑ r ∈ Finset.univ.filter (fun r : Fin L => r.val < k), fpos (v (idxR r)) := by
          refine Finset.sum_bij (fun j hj => ⟨(j - i₀ - 1).toNat, by rw [Finset.mem_Ioc] at hj; omega⟩) ?_ ?_ ?_ ?_
          · intro j hj
            rw [Finset.mem_Ioc] at hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            dsimp [k]; omega
          · intro j₁ hj₁ j₂ hj₂ h
            rw [Finset.mem_Ioc] at hj₁ hj₂
            have hv' := congrArg Fin.val h; dsimp at hv'; omega
          · intro r hr
            have hrk : r.val < k := (Finset.mem_filter.mp hr).2
            refine ⟨i₀ + (r.val : ℤ) + 1, Finset.mem_Ioc.mpr (by dsimp [k] at hrk; omega), ?_⟩
            apply Fin.ext; dsimp; omega
          · intro j hj
            rw [Finset.mem_Ioc] at hj
            dsimp [fpos, idxR]
            congr 2; omega
        rw [← hbij, Finset.sum_sub_distrib, Finset.sum_const, Int.card_Ioc, nsmul_eq_mul]
        have hcast : (((w - i₀).toNat : ℕ) : ℝ) = (w : ℝ) - (i₀ : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hle)
        rw [hcast]
      have hneg_eq : -centeredWalk J s i₀ v w =
          ∑ r ∈ Finset.univ.filter (fun r : Fin L => r.val < k), fneg (v (idxR r)) := by
        rw [hwalk_eq, ← Finset.sum_neg_distrib]
      rcases lt_abs.mp hgt with hpos | hneg
      · left; left
        show t < Finset.sup' _ hneL _
        exact hpos.trans_le (by rw [hwalk_eq]; exact Finset.le_sup' (f := fun m =>
          ∑ r ∈ Finset.univ.filter (fun r : Fin L => r.val < m), fpos (v (idxR r))) hk_mem)
      · left; right
        show t < Finset.sup' _ hneL _
        exact hneg.trans_le (by rw [hneg_eq]; exact Finset.le_sup' (f := fun m =>
          ∑ r ∈ Finset.univ.filter (fun r : Fin L => r.val < m), fneg (v (idxR r))) hk_mem)
    · push Not at hle
      let k : ℕ := (i₀ - w).toNat
      have hk_mem : k ∈ Finset.range (L + 1) := Finset.mem_range.mpr (by dsimp [k]; omega)
      have hwalk_eq : centeredWalk J s i₀ v w =
          ∑ r ∈ Finset.univ.filter (fun r : Fin L => r.val < k), fneg (v (idxL r)) := by
        unfold centeredWalk
        rw [pinned_sub_pinned, ite_eq_right (not_le.mpr hle)]
        have hbij : (∑ j ∈ Finset.Ioc w i₀, -(v j - J.slope s)) =
            ∑ r ∈ Finset.univ.filter (fun r : Fin L => r.val < k), fneg (v (idxL r)) := by
          refine Finset.sum_bij (fun j hj => ⟨(i₀ - j).toNat, by rw [Finset.mem_Ioc] at hj; omega⟩) ?_ ?_ ?_ ?_
          · intro j hj
            rw [Finset.mem_Ioc] at hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            dsimp [k]; omega
          · intro j₁ hj₁ j₂ hj₂ h
            rw [Finset.mem_Ioc] at hj₁ hj₂
            have hv' := congrArg Fin.val h; dsimp at hv'; omega
          · intro r hr
            have hrk : r.val < k := (Finset.mem_filter.mp hr).2
            refine ⟨i₀ - (r.val : ℤ), Finset.mem_Ioc.mpr (by dsimp [k] at hrk; omega), ?_⟩
            apply Fin.ext; dsimp; omega
          · intro j hj
            rw [Finset.mem_Ioc] at hj
            dsimp [fneg, idxL]
            congr 3; omega
        rw [← hbij, Finset.sum_neg_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Int.card_Ioc, nsmul_eq_mul]
        have hcast : (((i₀ - w).toNat : ℕ) : ℝ) = (i₀ : ℝ) - (w : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (by omega)
        rw [hcast]; ring
      have hneg_eq : -centeredWalk J s i₀ v w =
          ∑ r ∈ Finset.univ.filter (fun r : Fin L => r.val < k), fpos (v (idxL r)) := by
        rw [hwalk_eq, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun r _ => by dsimp [fneg, fpos]; ring
      rcases lt_abs.mp hgt with hpos | hneg
      · right; left
        show t < Finset.sup' _ hneL _
        exact hpos.trans_le (by rw [hwalk_eq]; exact Finset.le_sup' (f := fun m =>
          ∑ r ∈ Finset.univ.filter (fun r : Fin L => r.val < m), fneg (v (idxL r))) hk_mem)
      · right; right
        show t < Finset.sup' _ hneL _
        exact hneg.trans_le (by rw [hneg_eq]; exact Finset.le_sup' (f := fun m =>
          ∑ r ∈ Finset.univ.filter (fun r : Fin L => r.val < m), fpos (v (idxL r))) hk_mem)
  have h1 := hone_side idxR hinjR fpos hfpos_meas μp rfl hμp_stats.1 hμp_stats.2.1 hμp_stats.2.2.1 hμp_stats.2.2.2
  have h2 := hone_side idxR hinjR fneg hfneg_meas μn rfl hμn_stats.1 hμn_stats.2.1 hμn_stats.2.2.1 hμn_stats.2.2.2
  have h3 := hone_side idxL hinjL fneg hfneg_meas μn rfl hμn_stats.1 hμn_stats.2.1 hμn_stats.2.2.1 hμn_stats.2.2.2
  have h4 := hone_side idxL hinjL fpos hfpos_meas μp rfl hμp_stats.1 hμp_stats.2.1 hμp_stats.2.2.1 hμp_stats.2.2.2
  have hunion : Q.real {v | ∃ w ∈ Finset.Icc (i₀ - (L : ℤ)) (i₀ + (L : ℤ)), t < |centeredWalk J s i₀ v w|} ≤
      Q.real A₁ + Q.real A₂ + (Q.real A₃ + Q.real A₄) :=
    ((measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)).trans
      (add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _))
  linarith

/-- Uniform `L^p` bound for `|Z_cut(v, π.landing i)|` under the joint stationary-field and
supporting-path measure `P.compProd κ`, combining the two-sided maximal inequality on the
deterministic interval of radius `⌈2 u n^(2/3)⌉` around the rounded integer pin `i₀` with
`LAT03.layer_landing_tail_compProd`, without assuming independence between walk and landing. -/
private theorem walk_at_landing_lp (srcIn : IN01.Source) {b : Boundary} {r : Rule}
    (J : TiltWindow b r) :
    ∃ C > 0,
      ∀ (s : ℝ) (hs : s ∈ Icc J.lo J.hi) (e : Environment) (m i i₀ : ℤ) (h n : ℕ),
        1 ≤ h → h ≤ n →
        |(i₀ : ℝ) - ((i : ℝ) - b.velocity s * (h : ℝ))| ≤ 1 →
        ∀ p : ℝ, 1 ≤ p →
          let P := (Stationary.iid ℤ (b.tilt (J.inside s hs)).diffLaw).prod (e.law : Measure Noise)
          let Pjoint := P.compProd (LAT02.stationaryLayerKernel b r J.pc m h i)
          eLpNorm (fun q : (Stationary.Layer × Noise) × LAT02.LayerPath h =>
              |centeredWalk J s i₀ q.1.1 (q.2.landing i)|)
            (ENNReal.ofReal p) Pjoint ≤
            ENNReal.ofReal (C * p * (n : ℝ) ^ (1 / 3 : ℝ)) := by
  obtain ⟨δ, hδ, K, hK, hmgf⟩ := diffLaw_centered_mgf_bound J
  obtain ⟨Cl, hCl, cl, hcl, hland⟩ := LAT03.layer_landing_tail_compProd srcIn J.pc J.ordered J.inside
  let c₀ : ℝ := min δ (1 / (6 * K))
  have hc₀ : 0 < c₀ := lt_min hδ (by positivity)
  let c : ℝ := min (c₀ / 2) cl
  have hc : 0 < c := lt_min (half_pos hc₀) hcl
  let A : ℝ := max (4 + Cl) (Real.exp c)
  have hA_ge1 : 1 ≤ A := (Real.one_le_exp hc.le).trans (le_max_right _ _)
  refine ⟨2 * A / c, by positivity, fun s hs e m i i₀ h n hh hhn hpin p hp => ?_⟩
  intro P Pjoint
  have hP_prob : IsProbabilityMeasure P := by
    dsimp [P, Stationary.iid]; infer_instance
  have hPj_prob : IsProbabilityMeasure Pjoint := by
    dsimp [Pjoint]; infer_instance
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hh.trans hhn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn_ge1
  let X : (Stationary.Layer × Noise) × LAT02.LayerPath h → ℝ :=
    fun q => |centeredWalk J s i₀ q.1.1 (q.2.landing i)|
  have hmeas_X : Measurable X :=
    measurable_of_fintype_snd fun π =>
      continuous_abs.measurable.comp ((measurable_centeredWalk J s i₀ (π.landing i)).comp measurable_fst)
  have htail : ∀ t : ℝ, 0 ≤ t →
      Pjoint.real {q | t < X q} ≤ A * Real.exp (-c * t / (n : ℝ) ^ (1 / 3 : ℝ)) := by
    intro t ht
    let u : ℝ := t / (n : ℝ) ^ (1 / 3 : ℝ)
    have hu_nn : 0 ≤ u := by dsimp [u]; positivity
    have harg : -c * t / (n : ℝ) ^ (1 / 3 : ℝ) = -c * u := by dsimp [u]; ring
    rw [harg]
    by_cases hu1 : u < 1
    · have hle1 : Pjoint.real {q | t < X q} ≤ 1 := by
        rw [measureReal_def]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
      have h1 : 1 ≤ A * Real.exp (-c * u) := by
        have : 1 ≤ Real.exp c * Real.exp (-c * u) := by
          rw [← Real.exp_add]; apply Real.one_le_exp; nlinarith
        exact this.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
      exact hle1.trans h1
    · push Not at hu1
      have ht_eq : t = u * (n : ℝ) ^ (1 / 3 : ℝ) := by
        dsimp [u]; exact (div_mul_cancel₀ t (Real.rpow_pos_of_pos hn_pos _).ne').symm
      let L : ℕ := Nat.ceil (2 * u * (n : ℝ) ^ (2 / 3 : ℝ))
      let E1 : Set ((Stationary.Layer × Noise) × LAT02.LayerPath h) :=
        {q | u * (h : ℝ) ^ (2 / 3 : ℝ) < |(q.2.landing i : ℝ) - ((i : ℝ) - b.velocity s * (h : ℝ))|}
      let E2 : Set ((Stationary.Layer × Noise) × LAT02.LayerPath h) :=
        {q | ∃ w ∈ Finset.Icc (i₀ - (L : ℤ)) (i₀ + (L : ℤ)), t < |centeredWalk J s i₀ q.1.1 w|}
      have hsub : {q | t < X q} ⊆ E1 ∪ E2 := by
        intro q hq
        by_cases hmem : q.2.landing i ∈ Finset.Icc (i₀ - (L : ℤ)) (i₀ + (L : ℤ))
        · exact Or.inr ⟨q.2.landing i, hmem, hq⟩
        · left
          rw [Finset.mem_Icc] at hmem
          have habs_gt : (L : ℝ) < |(q.2.landing i : ℝ) - (i₀ : ℝ)| := by
            by_cases hlt : q.2.landing i < i₀ - (L : ℤ)
            · have : (L : ℝ) < (i₀ : ℝ) - (q.2.landing i : ℝ) := by exact_mod_cast (by omega : (L : ℤ) < i₀ - q.2.landing i)
              exact this.trans_le (by rw [abs_sub_comm]; exact le_abs_self _)
            · have hgt : i₀ + (L : ℤ) < q.2.landing i := by omega
              have : (L : ℝ) < (q.2.landing i : ℝ) - (i₀ : ℝ) := by exact_mod_cast (by omega : (L : ℤ) < q.2.landing i - i₀)
              exact this.trans_le (le_abs_self _)
          have hL_ge : 2 * u * (n : ℝ) ^ (2 / 3 : ℝ) ≤ (L : ℝ) := Nat.le_ceil _
          have hn23_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow hn_ge1 (by norm_num)
          have htri : |(q.2.landing i : ℝ) - (i₀ : ℝ)| ≤
              |(q.2.landing i : ℝ) - ((i : ℝ) - b.velocity s * (h : ℝ))| +
                |(i₀ : ℝ) - ((i : ℝ) - b.velocity s * (h : ℝ))| := by
            have := abs_sub_le (q.2.landing i : ℝ) ((i : ℝ) - b.velocity s * (h : ℝ)) (i₀ : ℝ)
            rwa [abs_sub_comm ((i : ℝ) - b.velocity s * (h : ℝ)) (i₀ : ℝ)] at this
          have hh23_le : (h : ℝ) ^ (2 / 3 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg h) (Nat.cast_le.mpr hhn) (by norm_num)
          change u * (h : ℝ) ^ (2 / 3 : ℝ) < |(q.2.landing i : ℝ) - ((i : ℝ) - b.velocity s * (h : ℝ))|
          nlinarith
      have hunion : Pjoint.real {q | t < X q} ≤ Pjoint.real E1 + Pjoint.real E2 :=
        (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le E1 E2)
      -- Bound `E1` by `LAT03.layer_landing_tail_compProd`.
      have hE1 : Pjoint.real E1 ≤ Cl * Real.exp (-c * u) := by
        have h1 := hland s (J.inside s hs) hs e m i h hh u hu_nn
        have hu_le_u3 : u ≤ u ^ 3 := by nlinarith [sq_nonneg u]
        have hexp : -cl * u ^ 3 ≤ -c * u := by
          have hc_le : c ≤ cl := min_le_right _ _
          nlinarith
        exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hCl.le)
      -- Bound `E2` by `walk_twoSided_max_tail` at `θ = c₀ * n^(-1/3)`.
      have hE2 : Pjoint.real E2 ≤ 4 * Real.exp (-c * u) := by
        let S2 : Set Stationary.Layer :=
          {v | ∃ w ∈ Finset.Icc (i₀ - (L : ℤ)) (i₀ + (L : ℤ)), t < |centeredWalk J s i₀ v w|}
        have hS2_meas : MeasurableSet S2 := by
          have heq : S2 = ⋃ w ∈ Finset.Icc (i₀ - (L : ℤ)) (i₀ + (L : ℤ)),
              {v | t < |centeredWalk J s i₀ v w|} := by
            ext v; simp [S2]
          rw [heq]
          refine Finset.measurableSet_biUnion _ fun w _ =>
            measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_centeredWalk J s i₀ w))
        have hproj : Pjoint.real E2 =
            (Stationary.iid ℤ (b.tilt (J.inside s hs)).diffLaw).real S2 := by
          have hE2_eq : E2 = (Prod.fst ∘ Prod.fst) ⁻¹' S2 := rfl
          rw [hE2_eq, measureReal_def, measureReal_def,
            ← Measure.map_apply (measurable_fst.comp measurable_fst) hS2_meas,
            ← Measure.map_map measurable_fst measurable_fst]
          change ((Pjoint.fst).map Prod.fst S2).toReal = _
          rw [Measure.fst_compProd, Measure.map_fst_prod, measure_univ, one_smul]
        rw [hproj]
        let θ : ℝ := c₀ * (n : ℝ) ^ (-(1 / 3 : ℝ))
        have hθ_pos : 0 < θ := by dsimp [θ]; positivity
        have hθ_le : θ ≤ δ := by
          have hr : (n : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 := by
            rw [Real.rpow_neg hn_pos.le]
            exact inv_le_one_of_one_le₀ (Real.one_le_rpow hn_ge1 (by norm_num))
          calc
            θ = c₀ * (n : ℝ) ^ (-(1 / 3 : ℝ)) := rfl
            _ ≤ c₀ * 1 := mul_le_mul_of_nonneg_left hr hc₀.le
            _ = c₀ := mul_one _
            _ ≤ δ := min_le_left _ _
        have hw := walk_twoSided_max_tail J hK hmgf hs i₀ L hθ_pos hθ_le t
        refine hw.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
        have hn23_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow hn_ge1 (by norm_num)
        have hL_le : (L : ℝ) ≤ 3 * u * (n : ℝ) ^ (2 / 3 : ℝ) := by
          have hcl' : (L : ℝ) < 2 * u * (n : ℝ) ^ (2 / 3 : ℝ) + 1 :=
            Nat.ceil_lt_add_one (by positivity)
          nlinarith
        have hθt : θ * t = c₀ * u := by
          rw [ht_eq]
          dsimp [θ]
          have hcanc : (n : ℝ) ^ (-(1 / 3 : ℝ)) * (n : ℝ) ^ (1 / 3 : ℝ) = 1 := by
            rw [← Real.rpow_add hn_pos]; norm_num
          calc
            c₀ * (n : ℝ) ^ (-(1 / 3 : ℝ)) * (u * (n : ℝ) ^ (1 / 3 : ℝ))
              = c₀ * u * ((n : ℝ) ^ (-(1 / 3 : ℝ)) * (n : ℝ) ^ (1 / 3 : ℝ)) := by ring
            _ = c₀ * u := by rw [hcanc, mul_one]
        have hLθ2 : K * (L : ℝ) * θ ^ 2 ≤ (c₀ / 2) * u := by
          have hcanc2 : (n : ℝ) ^ (2 / 3 : ℝ) * ((n : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 = 1 := by
            rw [sq, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; norm_num
          have hKc₀ : 3 * K * c₀ ≤ 1 / 2 := by
            have h1 : c₀ ≤ 1 / (6 * K) := min_le_right _ _
            have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 3 * K)
            have h3 : 3 * K * (1 / (6 * K)) = 1 / 2 := by field_simp [hK.ne']; ring
            linarith
          calc
            K * (L : ℝ) * θ ^ 2
              ≤ K * (3 * u * (n : ℝ) ^ (2 / 3 : ℝ)) * (c₀ * (n : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 := by
                gcongr
            _ = (3 * K * c₀) * (c₀ * u) *
                  ((n : ℝ) ^ (2 / 3 : ℝ) * ((n : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2) := by ring
            _ = (3 * K * c₀) * (c₀ * u) := by rw [hcanc2, mul_one]
            _ ≤ (1 / 2) * (c₀ * u) := mul_le_mul_of_nonneg_right hKc₀ (by positivity)
            _ = (c₀ / 2) * u := by ring
        have hc_le : c ≤ c₀ / 2 := min_le_left _ _
        nlinarith
      have hsum : Pjoint.real {q | t < X q} ≤ (4 + Cl) * Real.exp (-c * u) := by linarith
      exact hsum.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  exact (LAT04.memLp_and_eLpNorm_le_of_exp_tail hmeas_X (ae_of_all _ fun _ => abs_nonneg _)
    hA_ge1 hc (Real.rpow_pos_of_pos hn_pos _) htail hp).2.1

/-! ## Section 3: Quadratic landing remainder `L^p` bound -/

/-- Uniform `L^p` bound on `(π.landing i - (i - v_s h))^2` at scale `h^(4/3)`, derived directly
from `LAT03.layer_landing_tail_compProd` and `LAT04.memLp_and_eLpNorm_le_of_exp_tail`. -/
private theorem landing_sq_lp (srcIn : IN01.Source) {b : Boundary} {r : Rule}
    (J : TiltWindow b r) :
    ∃ C > 0,
      ∀ (s : ℝ) (hs : s ∈ Icc J.lo J.hi) (e : Environment) (m i : ℤ) (h : ℕ),
        1 ≤ h → ∀ p : ℝ, 1 ≤ p →
          let P := (Stationary.iid ℤ (b.tilt (J.inside s hs)).diffLaw).prod (e.law : Measure Noise)
          let Pjoint := P.compProd (LAT02.stationaryLayerKernel b r J.pc m h i)
          eLpNorm (fun q : (Stationary.Layer × Noise) × LAT02.LayerPath h =>
              ((q.2.landing i : ℝ) - ((i : ℝ) - b.velocity s * (h : ℝ))) ^ 2)
            (ENNReal.ofReal p) Pjoint ≤
            ENNReal.ofReal (C * p * (h : ℝ) ^ (4 / 3 : ℝ)) := by
  obtain ⟨Cl, hCl, cl, hcl, hland⟩ := LAT03.layer_landing_tail_compProd srcIn J.pc J.ordered J.inside
  let A : ℝ := max 1 (Cl * Real.exp cl)
  have hA_ge1 : 1 ≤ A := le_max_left _ _
  refine ⟨2 * A / cl, by positivity, fun s hs e m i h hh p hp => ?_⟩
  intro P Pjoint
  have hP_prob : IsProbabilityMeasure P := by dsimp [P, Stationary.iid]; infer_instance
  have hPj_prob : IsProbabilityMeasure Pjoint := by dsimp [Pjoint]; infer_instance
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hh)
  let Y : (Stationary.Layer × Noise) × LAT02.LayerPath h → ℝ :=
    fun q => ((q.2.landing i : ℝ) - ((i : ℝ) - b.velocity s * (h : ℝ))) ^ 2
  have hmeas_Y : Measurable Y :=
    (Measurable.of_discrete (f := fun π : LAT02.LayerPath h =>
      ((π.landing i : ℝ) - ((i : ℝ) - b.velocity s * (h : ℝ))) ^ 2)).comp measurable_snd
  have htail : ∀ t : ℝ, 0 ≤ t →
      Pjoint.real {q | t < Y q} ≤ A * Real.exp (-cl * t / (h : ℝ) ^ (4 / 3 : ℝ)) := by
    intro t ht
    let u : ℝ := Real.sqrt t / (h : ℝ) ^ (2 / 3 : ℝ)
    have hu_nn : 0 ≤ u := by dsimp [u]; positivity
    have hset : {q | t < Y q} =
        {q | u * (h : ℝ) ^ (2 / 3 : ℝ) < |(q.2.landing i : ℝ) - ((i : ℝ) - b.velocity s * (h : ℝ))|} := by
      ext q
      simp only [Set.mem_ofPred_eq, Y]
      have hu_mul : u * (h : ℝ) ^ (2 / 3 : ℝ) = Real.sqrt t :=
        div_mul_cancel₀ _ (Real.rpow_pos_of_pos hh_pos _).ne'
      rw [hu_mul, ← sq_abs]
      set a : ℝ := |(q.2.landing i : ℝ) - ((i : ℝ) - b.velocity s * (h : ℝ))|
      have ha : 0 ≤ a := abs_nonneg _
      constructor
      · intro hlt
        have ha_pos : 0 < a := by
          by_contra hle; push Not at hle
          have h0 : a = 0 := le_antisymm hle ha
          rw [h0] at hlt; linarith
        exact (Real.sqrt_lt' ha_pos).mpr hlt
      · intro hlt
        have ha_pos : 0 < a := lt_of_le_of_lt (Real.sqrt_nonneg t) hlt
        exact (Real.sqrt_lt' ha_pos).mp hlt
    rw [hset]
    have h1 := hland s (J.inside s hs) hs e m i h hh u hu_nn
    -- Compare `u^3 = (t / h^(4/3))^(3/2) ≥ t / h^(4/3) - 1`.
    let x : ℝ := t / (h : ℝ) ^ (4 / 3 : ℝ)
    have hx_nn : 0 ≤ x := by dsimp [x]; positivity
    have hu2_eq : u ^ 2 = x := by
      dsimp [u, x]
      rw [div_pow, Real.sq_sqrt ht, ← Real.rpow_natCast, ← Real.rpow_mul hh_pos.le]
      norm_num
    have hx_le : x - 1 ≤ u ^ 3 := by
      by_cases hx1 : x ≤ 1
      · linarith [pow_nonneg hu_nn 3]
      · push Not at hx1
        have hu_ge1 : 1 ≤ u := by
          by_contra hlt; push Not at hlt
          have : u ^ 2 < 1 := by nlinarith
          linarith
        have : u ^ 2 ≤ u ^ 3 := by nlinarith [sq_nonneg u]
        linarith
    have hexp : Cl * Real.exp (-cl * u ^ 3) ≤ A * Real.exp (-cl * t / (h : ℝ) ^ (4 / 3 : ℝ)) := by
      have harg : -cl * t / (h : ℝ) ^ (4 / 3 : ℝ) = -cl * x := by dsimp [x]; ring
      rw [harg]
      calc
        Cl * Real.exp (-cl * u ^ 3)
          ≤ Cl * Real.exp (-cl * (x - 1)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hCl.le
        _ = (Cl * Real.exp cl) * Real.exp (-cl * x) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ A * Real.exp (-cl * x) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
    exact h1.trans hexp
  exact (LAT04.memLp_and_eLpNorm_le_of_exp_tail hmeas_Y (ae_of_all _ fun _ => sq_nonneg _)
    hA_ge1 hcl (Real.rpow_pos_of_pos hh_pos _) htail hp).2.1

/-! ## Section 4: Cut-layer independence and marginal next-site kernel -/

/-- All sites at or below cut layer `m`, including ALL cut-layer uniforms (`z.1 + z.2 = m`). -/
def lowerSites (m : ℤ) : Set Site := {z | z.1 + z.2 ≤ m}

/-- All sites strictly above cut layer `m` (`z.1 + z.2 > m`). -/
def upperSites (m : ℤ) : Set Site := {z | m < z.1 + z.2}

theorem disjoint_lowerSites_upperSites (m : ℤ) : Disjoint (lowerSites m) (upperSites m) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ => not_lt.mpr (show _ ≤ m from h₁) (show m < _ from h₂)

/-- The stationary evolution `Stationary.H` started at layer `m` uses only uniforms strictly above
layer `m` (`upperSites m`). -/
theorem stationary_H_local (r : Rule) (m : ℤ) (v : Stationary.Layer) {ω ω' : Noise}
    (h : Set.EqOn ω ω' (upperSites m)) (t : ℕ) (j : ℤ) :
    Stationary.H r (v, ω) m t j = Stationary.H r (v, ω') m t j := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    simp only [Stationary.H_step, Stationary.increments]
    have hmark : ω (j, m + ((t + 1 : ℕ) : ℤ) - j) = ω' (j, m + ((t + 1 : ℕ) : ℤ) - j) := by
      apply h
      simp only [upperSites, Set.mem_ofPred_eq]
      omega
    rw [ih (j - 1), ih j, hmark]

/-- The stationary whole-layer transition field from layer `m` uses only uniforms strictly above
layer `m` (`upperSites m`). -/
theorem stationaryLayerTransition_local {b : Boundary} {r : Rule} (pc : b.PC r) (m : ℤ)
    (v : Stationary.Layer) {ω ω' : Noise} (h : Set.EqOn ω ω' (upperSites m)) :
    LAT02.stationaryLayerTransition b r pc m (v, ω) =
      LAT02.stationaryLayerTransition b r pc m (v, ω') := by
  funext t j
  unfold LAT02.stationaryLayerTransition LAT02.layerTransition
  dsimp only
  have hmark : ω (j, m + ((t + 1 : ℕ) : ℤ) - j) = ω' (j, m + ((t + 1 : ℕ) : ℤ) - j) := by
    apply h
    simp only [upperSites, Set.mem_ofPred_eq]
    omega
  rw [hmark, stationary_H_local r m v h t j, stationary_H_local r m v h t (j - 1)]

/-- **Cut-layer independence**: under the product law of the fresh initial stationary layer and the
bulk environment, the entire upper stationary transition field (and hence the upper supporting path
kernel and its landing distribution) is independent of the entire lower noise through layer `m`,
including all cut-layer uniforms. -/
theorem upper_indep_lower {b : Boundary} {r : Rule} (pc : b.PC r) {s : ℝ} (hs : b.TiltDomain s)
    (e : Environment) (m : ℤ) :
    IndepFun
      (fun q : Stationary.Layer × Noise => LAT02.stationaryLayerTransition b r pc m q)
      (fun q : Stationary.Layer × Noise => fun z : lowerSites m => q.2 z)
      ((Stationary.iid ℤ (b.tilt hs).diffLaw).prod (e.law : Measure Noise)) := by
  let μ₁ : Measure Stationary.Layer := Stationary.iid ℤ (b.tilt hs).diffLaw
  let μ₂ : Measure Noise := (e.law : Measure Noise)
  have hμ₁ : IsProbabilityMeasure μ₁ := by dsimp [μ₁, Stationary.iid]; infer_instance
  -- Under `μ₂`, the restrictions to `upperSites m` and `lowerSites m` are independent.
  have hU_ind_L : IndepFun
      (fun ω : Noise => fun z : upperSites m => ω z)
      (fun ω : Noise => fun z : lowerSites m => ω z) μ₂ :=
    e.independent.indepFun_set (upperSites m) (lowerSites m)
      (disjoint_lowerSites_upperSites m).symm (fun p => measurable_pi_apply p)
  have hmeas_U : Measurable (fun ω : Noise => fun z : upperSites m => ω z) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have hmeas_L : Measurable (fun ω : Noise => fun z : lowerSites m => ω z) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  -- Lift independence to `μ₁.prod μ₂`: `(v, ω|_{upper})` is independent of `ω|_{lower}`.
  have hpair_ind : IndepFun
      (fun q : Stationary.Layer × Noise => (q.1, fun z : upperSites m => q.2 z))
      (fun q : Stationary.Layer × Noise => fun z : lowerSites m => q.2 z) (μ₁.prod μ₂) := by
    let gU : Noise → (upperSites m → ℝ) := fun ω z => ω z
    let gL : Noise → (lowerSites m → ℝ) := fun ω z => ω z
    refine (indepFun_iff_map_prod_eq_prod_map_map
      (f := fun q : Stationary.Layer × Noise => (q.1, gU q.2))
      (g := fun q : Stationary.Layer × Noise => gL q.2)
      (measurable_fst.prodMk (hmeas_U.comp measurable_snd)).aemeasurable
      (hmeas_L.comp measurable_snd).aemeasurable).mpr ?_
    have hUL := hU_ind_L.map_prod_eq_prod_map_map hmeas_U.aemeasurable hmeas_L.aemeasurable
    have hmap1 : (μ₁.prod μ₂).map (fun q : Stationary.Layer × Noise => (q.1, gU q.2)) =
        μ₁.prod (μ₂.map gU) := by
      have h := (Measure.map_prod_map μ₁ μ₂ measurable_id hmeas_U).symm
      rw [Measure.map_id] at h
      exact h
    have hmap2 : (μ₁.prod μ₂).map (fun q : Stationary.Layer × Noise => gL q.2) = μ₂.map gL := by
      rw [show (fun q : Stationary.Layer × Noise => gL q.2) = gL ∘ Prod.snd from rfl,
        ← Measure.map_map hmeas_L measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]
    rw [hmap1, hmap2]
    let eAssoc : (Stationary.Layer × (upperSites m → ℝ)) × (lowerSites m → ℝ) ≃ᵐ
        Stationary.Layer × ((upperSites m → ℝ) × (lowerSites m → ℝ)) := MeasurableEquiv.prodAssoc
    have hmf : Measurable (fun q : Stationary.Layer × Noise => (q.1, (gU q.2, gL q.2))) :=
      measurable_fst.prodMk ((hmeas_U.prodMk hmeas_L).comp measurable_snd)
    have hcomp : (fun q : Stationary.Layer × Noise => ((q.1, gU q.2), gL q.2)) =
        eAssoc.symm ∘ (fun q : Stationary.Layer × Noise => (q.1, (gU q.2, gL q.2))) := rfl
    rw [hcomp, ← Measure.map_map eAssoc.symm.measurable hmf]
    have hprod2 : (μ₁.prod μ₂).map (fun q : Stationary.Layer × Noise => (q.1, (gU q.2, gL q.2))) =
        μ₁.prod (μ₂.map (fun ω => (gU ω, gL ω))) := by
      have h := (Measure.map_prod_map μ₁ μ₂ measurable_id (hmeas_U.prodMk hmeas_L)).symm
      rw [Measure.map_id] at h
      exact h
    rw [hprod2, hUL]
    exact ((measurePreserving_prodAssoc μ₁ (μ₂.map gU) (μ₂.map gL)).symm eAssoc).map_eq
  -- Compose the left component with `extend (upperSites m)` and `stationaryLayerTransition`.
  let F : Stationary.Layer × (upperSites m → ℝ) → LAT02.LayerTransition :=
    fun x => LAT02.stationaryLayerTransition b r pc m (x.1, Slabs.extend (upperSites m) x.2)
  have hF_meas : Measurable F :=
    (LAT02.measurable_stationaryLayerTransition b r pc m).comp
      (measurable_fst.prodMk ((Slabs.extend_meas (upperSites m)).comp measurable_snd))
  have hcomp_ind := hpair_ind.comp hF_meas measurable_id
  refine hcomp_ind.congr (Eventually.of_forall fun q => ?_) (Eventually.of_forall fun _ => rfl)
  exact (stationaryLayerTransition_local pc m q.1 (Slabs.recover (upperSites m) q.2)).symm

/-- Annealed marginal landing distribution on `ℤ` for a whole-layer stationary supporting path of
`h` backward steps from `(m + h, i)` down to layer `m`. -/
def landingMeasure (b : Boundary) (r : Rule) (pc : b.PC r) {s : ℝ} (hs : b.TiltDomain s)
    (e : Environment) (m : ℤ) (h : ℕ) (i : ℤ) : Measure ℤ :=
  (((Stationary.iid ℤ (b.tilt hs).diffLaw).prod (e.law : Measure Noise)).compProd
    (LAT02.stationaryLayerKernel b r pc m h i)).map (fun q => q.2.landing i)

instance (b : Boundary) (r : Rule) (pc : b.PC r) {s : ℝ} (hs : b.TiltDomain s)
    (e : Environment) (m : ℤ) (h : ℕ) (i : ℤ) :
    IsProbabilityMeasure (landingMeasure b r pc hs e m h i) := by
  unfold landingMeasure
  have : IsProbabilityMeasure (Stationary.iid ℤ (b.tilt hs).diffLaw) := by
    unfold Stationary.iid; infer_instance
  exact (Measure.isProbabilityMeasure_map_iff
    ((Measurable.of_discrete (f := fun π : LAT02.LayerPath h => π.landing i)).comp
      measurable_snd).aemeasurable).mpr inferInstance

theorem landingMeasure_support (b : Boundary) (r : Rule) (pc : b.PC r) {s : ℝ} (hs : b.TiltDomain s)
    (e : Environment) (m : ℤ) (h : ℕ) (i : ℤ) :
    landingMeasure b r pc hs e m h i ((Finset.Icc (i - (h : ℤ)) i : Set ℤ)ᶜ) = 0 := by
  unfold landingMeasure
  have hmeas : Measurable (fun q : (Stationary.Layer × Noise) × LAT02.LayerPath h => q.2.landing i) :=
    (Measurable.of_discrete (f := fun π : LAT02.LayerPath h => π.landing i)).comp measurable_snd
  rw [Measure.map_apply hmeas MeasurableSet.of_discrete]
  have hempty : (fun q : (Stationary.Layer × Noise) × LAT02.LayerPath h => q.2.landing i) ⁻¹'
      ((Finset.Icc (i - (h : ℤ)) i : Set ℤ)ᶜ) = ∅ := by
    ext q
    simp only [Set.mem_preimage, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_Icc,
      Set.mem_empty_iff_false, iff_false, not_not]
    exact q.2.landing_mem_Icc i
  rw [hempty, measure_empty]

private theorem integral_eq_finset_sum_of_support {α : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] (S : Finset α)
    (hsupp : μ (S : Set α)ᶜ = 0) (f : α → ℝ) :
    (∫ x, f x ∂μ) = ∑ x ∈ S, μ.real {x} * f x := by
  have hae : ∀ᵐ x ∂μ, x ∈ (S : Set α) := by
    have := compl_mem_ae_iff.mpr hsupp
    rwa [compl_compl] at this
  have hrestr : μ.restrict (S : Set α) = μ := Measure.restrict_eq_self_of_ae_mem hae
  have hind : (fun x => (S : Set α).indicator f x) =ᵐ[μ] f :=
    hae.mono fun x hx => Set.indicator_of_mem hx f
  rw [← integral_congr_ae hind]
  have hsum_ind : (fun x => (S : Set α).indicator f x) =
      fun x => ∑ y ∈ S, ({y} : Set α).indicator (fun _ => f y) x := by
    funext x
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx, Finset.sum_eq_single x]
      · simp
      · intro y _ hy; simp [Ne.symm hy]
      · intro h; exact (h hx).elim
    · rw [Set.indicator_of_notMem hx, Finset.sum_eq_zero]
      intro y hy
      exact Set.indicator_of_notMem (fun h => hx (by rw [Set.mem_singleton_iff.mp h]; exact hy)) _
  rw [hsum_ind, integral_finsetSum S (fun y _ => (integrable_const (f y)).indicator MeasurableSet.of_discrete)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul]

theorem integral_landingMeasure (b : Boundary) (r : Rule) (pc : b.PC r) {s : ℝ}
    (hs : b.TiltDomain s) (e : Environment) (m : ℤ) (h : ℕ) (i : ℤ) (f : ℤ → ℝ) :
    (∫ x, f x ∂landingMeasure b r pc hs e m h i) =
      ∑ x ∈ Finset.Icc (i - (h : ℤ)) i, (landingMeasure b r pc hs e m h i).real {x} * f x :=
  integral_eq_finset_sum_of_support _ _ (landingMeasure_support b r pc hs e m h i) f

/-- Marginal next-site Markov kernel on `ℕ × ℕ` for the late-cut restart step at parameter `lam`:
at an active site `(i, j)` with `h = ⌊lam * (i + j)⌋₊` satisfying `1 ≤ h ∧ h ≤ i ∧ h ≤ j`, it
samples the annealed landing station `x ∈ [i - h, i]` on layer `m = i + j - h` under tilt
`s = J.tilt (i / (i + j))` and outputs `(x.toNat, m - x.toNat)`; outside that region it stays at
`(i, j)` (Dirac). -/
def nextSiteKernel {b : Boundary} {r : Rule} (J : TiltWindow b r) (lam : ℝ) (e : Environment) :
    ProbabilityTheory.Kernel (ℕ × ℕ) (ℕ × ℕ) where
  toFun z :=
    let n : ℕ := z.1 + z.2
    let h : ℕ := Nat.floor (lam * (n : ℝ))
    let m : ℕ := n - h
    if 1 ≤ h ∧ h ≤ z.1 ∧ h ≤ z.2 then
      let s : ℝ := J.tilt ((z.1 : ℝ) / (n : ℝ))
      (landingMeasure b r J.pc (J.inside s (J.tilt_mem _)) e (m : ℤ) h (z.1 : ℤ)).map
        (fun x : ℤ => (x.toNat, m - x.toNat))
    else
      Measure.dirac z
  measurable' := Measurable.of_discrete

instance {b : Boundary} {r : Rule} (J : TiltWindow b r) (lam : ℝ) (e : Environment) :
    IsMarkovKernel (nextSiteKernel J lam e) := by
  refine ⟨fun z => ?_⟩
  dsimp [nextSiteKernel]
  split_ifs with hact
  · exact (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
  · infer_instance

theorem nextSiteKernel_active_eq {b : Boundary} {r : Rule} (J : TiltWindow b r) (lam : ℝ)
    (e : Environment) {i j : ℕ}
    (hact : let h := Nat.floor (lam * ((i + j : ℕ) : ℝ)); 1 ≤ h ∧ h ≤ i ∧ h ≤ j) :
    let n := i + j
    let h := Nat.floor (lam * (n : ℝ))
    let m := n - h
    let s := J.tilt ((i : ℝ) / (n : ℝ))
    nextSiteKernel J lam e (i, j) =
      (landingMeasure b r J.pc (J.inside s (J.tilt_mem _)) e (m : ℤ) h (i : ℤ)).map
        (fun x : ℤ => (x.toNat, m - x.toNat)) := by
  change (if 1 ≤ Nat.floor (lam * ((i + j : ℕ) : ℝ)) ∧ Nat.floor (lam * ((i + j : ℕ) : ℝ)) ≤ i ∧
      Nat.floor (lam * ((i + j : ℕ) : ℝ)) ≤ j then _ else _) = _
  rw [ite_eq_left hact]

/-- Support of `nextSiteKernel J lam e (i, j)` in the active region: every next site `w` has
`w = (k, m - k)` with `i - h ≤ k ≤ i` (and hence `w.1 + w.2 = m = n - h`). -/
theorem nextSiteKernel_support {b : Boundary} {r : Rule} (J : TiltWindow b r) (lam : ℝ)
    (e : Environment) {i j : ℕ}
    (hact : let h := Nat.floor (lam * ((i + j : ℕ) : ℝ)); 1 ≤ h ∧ h ≤ i ∧ h ≤ j) :
    let n := i + j
    let h := Nat.floor (lam * (n : ℝ))
    let m := n - h
    nextSiteKernel J lam e (i, j)
      (((Finset.Icc (i - h) i).image (fun k : ℕ => (k, m - k)) : Set (ℕ × ℕ))ᶜ) = 0 := by
  intro n h m
  rw [nextSiteKernel_active_eq J lam e hact]
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  refine measure_mono_null ?_ (landingMeasure_support b r J.pc _ e (m : ℤ) h (i : ℤ))
  intro x hx
  simp only [Set.mem_preimage, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_image,
    Finset.mem_Icc] at hx ⊢
  intro hIcc
  apply hx
  refine ⟨x.toNat, ⟨by omega, by omega⟩, rfl⟩

/-- Finite-sum expectation formula for `nextSiteKernel J lam e (i, j)` in the active region. -/
theorem integral_nextSiteKernel {b : Boundary} {r : Rule} (J : TiltWindow b r) (lam : ℝ)
    (e : Environment) {i j : ℕ}
    (hact : let h := Nat.floor (lam * ((i + j : ℕ) : ℝ)); 1 ≤ h ∧ h ≤ i ∧ h ≤ j)
    (f : ℕ × ℕ → ℝ) :
    let n := i + j
    let h := Nat.floor (lam * (n : ℝ))
    let m := n - h
    (∫ w, f w ∂nextSiteKernel J lam e (i, j)) =
      ∑ k ∈ Finset.Icc (i - h) i,
        (nextSiteKernel J lam e (i, j)).real {(k, m - k)} * f (k, m - k) := by
  intro n h m
  let S : Finset (ℕ × ℕ) := (Finset.Icc (i - h) i).image (fun k : ℕ => (k, m - k))
  rw [integral_eq_finset_sum_of_support _ S (nextSiteKernel_support J lam e hact) f]
  have hinj : Set.InjOn (fun k : ℕ => (k, m - k)) (Finset.Icc (i - h) i : Set ℕ) :=
    fun _ _ _ _ h' => congrArg Prod.fst h'
  exact Finset.sum_image hinj

/-- Uniform cubic landing tail for `nextSiteKernel J lam e (i, j)` centered at `i - v_s h = ρ * m`. -/
theorem nextSiteKernel_tail (srcIn : IN01.Source) {b : Boundary} {r : Rule} (J : TiltWindow b r) :
    ∃ C > 0, ∃ c > 0,
      ∀ (lam : ℝ) (e : Environment) (i j : ℕ),
        1 ≤ i + j →
        (i : ℝ) / ((i : ℝ) + (j : ℝ)) ∈ Icc (b.velocity J.hi) (b.velocity J.lo) →
        let n := i + j
        let h := Nat.floor (lam * (n : ℝ))
        let m := n - h
        (1 ≤ h ∧ h ≤ i ∧ h ≤ j) →
        ∀ u : ℝ, 0 ≤ u →
          (nextSiteKernel J lam e (i, j)).real
              {w | u * (h : ℝ) ^ (2 / 3 : ℝ) <
                |(w.1 : ℝ) - ((i : ℝ) / ((i : ℝ) + (j : ℝ))) * (m : ℝ)|} ≤
            C * Real.exp (-c * u ^ 3) := by
  obtain ⟨C, hC, c, hc, hland⟩ := LAT03.layer_landing_tail_compProd srcIn J.pc J.ordered J.inside
  refine ⟨C, hC, c, hc, fun lam e i j hij hdir => ?_⟩
  intro n h m hact u hu
  let s : ℝ := J.tilt ((i : ℝ) / ((n : ℕ) : ℝ))
  have hs_mem : s ∈ Icc J.lo J.hi := J.tilt_mem _
  have hcast_n : ((n : ℕ) : ℝ) = (i : ℝ) + (j : ℝ) := by dsimp [n]; push_cast; rfl
  have hn_pos : (0 : ℝ) < (i : ℝ) + (j : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hij)
  have hvel : b.velocity s = (i : ℝ) / ((i : ℝ) + (j : ℝ)) := by
    dsimp [s]; rw [hcast_n, J.velocity_tilt_of_mem hdir]
  have hcenter : ((i : ℝ) - b.velocity s * (h : ℝ)) =
      ((i : ℝ) / ((i : ℝ) + (j : ℝ))) * (m : ℝ) := by
    rw [hvel]
    have hm_cast : (m : ℝ) = ((i : ℝ) + (j : ℝ)) - (h : ℝ) := by
      dsimp [m, n]; rw [Nat.cast_sub (by omega : h ≤ i + j)]; push_cast; rfl
    rw [hm_cast]
    field_simp [hn_pos.ne']
  rw [nextSiteKernel_active_eq J lam e hact]
  rw [measureReal_def, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  unfold landingMeasure
  have hmeas_l : Measurable (fun q : (Stationary.Layer × Noise) × LAT02.LayerPath h => q.2.landing (i : ℤ)) :=
    (Measurable.of_discrete (f := fun π : LAT02.LayerPath h => π.landing (i : ℤ))).comp measurable_snd
  rw [Measure.map_apply hmeas_l MeasurableSet.of_discrete]
  have hpre :
      (fun q : (Stationary.Layer × Noise) × LAT02.LayerPath h => q.2.landing i) ⁻¹'
        ((fun x : ℤ => (x.toNat, m - x.toNat)) ⁻¹'
          {w : ℕ × ℕ | u * (h : ℝ) ^ (2 / 3 : ℝ) <
            |(w.1 : ℝ) - ((i : ℝ) / ((i : ℝ) + (j : ℝ))) * (m : ℝ)|}) =
      {q : (Stationary.Layer × Noise) × LAT02.LayerPath h |
        u * (h : ℝ) ^ (2 / 3 : ℝ) <
          |(q.2.landing i : ℝ) - ((i : ℝ) - b.velocity s * (h : ℝ))|} := by
    ext q
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have hnn : 0 ≤ q.2.landing i := by
      have := (q.2.landing_mem_Icc (i : ℤ)).1
      omega
    have htoNat : ((q.2.landing i).toNat : ℝ) = (q.2.landing i : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hnn
    rw [htoNat, hcenter]
  rw [hpre]
  exact hland s (J.inside s hs_mem) hs_mem e (m : ℤ) (i : ℤ) h hact.1 u hu

/-- Recursive term `L^p` bound with coefficient identically `1`: conditional Jensen on the finite
path sum plus cut-layer independence (`upper_indep_lower`). -/
private theorem lower_recursive_term_lp {b : Boundary} {r : Rule} (J : TiltWindow b r) (lam : ℝ)
    (e : Environment) {i j : ℕ}
    (hact : let h := Nat.floor (lam * ((i + j : ℕ) : ℝ)); 1 ≤ h ∧ h ≤ i ∧ h ≤ j)
    {p : ℝ} (hp : 1 ≤ p) :
    let n := i + j
    let h := Nat.floor (lam * (n : ℝ))
    let m := n - h
    let s := J.tilt ((i : ℝ) / (n : ℝ))
    let P := (Stationary.iid ℤ (b.tilt (J.inside s (J.tilt_mem _))).diffLaw).prod (e.law : Measure Noise)
    let κ := LAT02.stationaryLayerKernel b r J.pc (m : ℤ) h (i : ℤ)
    eLpNorm (fun q : Stationary.Layer × Noise =>
        ∫ π, lowerExcess J (π.landing (i : ℤ)).toNat (m - (π.landing (i : ℤ)).toNat) q.2 ∂κ q)
      (ENNReal.ofReal p) P ≤
      ENNReal.ofReal ((∫ w, (lowerMoment J e p w) ^ p ∂nextSiteKernel J lam e (i, j)) ^ (1 / p)) := by
  intro n h m s P κ
  have hP_prob : IsProbabilityMeasure P := by dsimp [P, Stationary.iid]; infer_instance
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  let Rsite : LAT02.LayerPath h → Noise → ℝ :=
    fun π ω => lowerExcess J (π.landing (i : ℤ)).toNat (m - (π.landing (i : ℤ)).toNat) ω
  let wPath : LAT02.LayerPath h → Stationary.Layer × Noise → ℝ :=
    fun π q => π.weight (LAT02.stationaryLayerTransition b r J.pc (m : ℤ) q) 0 (i : ℤ)
  have hw_meas (π : LAT02.LayerPath h) : Measurable (wPath π) :=
    (LAT02.LayerPath.measurable_weight 0 (i : ℤ) π).comp
      (LAT02.measurable_stationaryLayerTransition b r J.pc (m : ℤ))
  have hw_nn (π : LAT02.LayerPath h) (q : Stationary.Layer × Noise) : 0 ≤ wPath π q :=
    LAT02.LayerPath.weight_nonneg _ 0 (i : ℤ) π
  have hw_le1 (π : LAT02.LayerPath h) (q : Stationary.Layer × Noise) : wPath π q ≤ 1 := by
    have hsum := LAT02.LayerPath.sum_weight (LAT02.stationaryLayerTransition b r J.pc (m : ℤ) q) 0 h (i : ℤ)
    rw [← hsum]
    exact Finset.single_le_sum (fun π' _ => hw_nn π' q) (Finset.mem_univ π)
  have hw_int (π : LAT02.LayerPath h) : Integrable (wPath π) P :=
    Integrable.of_bound (hw_meas π).aestronglyMeasurable 1
      (ae_of_all _ fun q => by rw [Real.norm_of_nonneg (hw_nn π q)]; exact hw_le1 π q)
  -- Express the quenched integral as a finite sum over `π : LayerPath h`.
  let G : Stationary.Layer × Noise → ℝ :=
    fun q => ∫ π, Rsite π q.2 ∂κ q
  have hG_eq : G = fun q => ∑ π : LAT02.LayerPath h, wPath π q * Rsite π q.2 := by
    funext q
    exact LAT02.integral_layerPathMeasure _ 0 h (i : ℤ) _
  have hG_meas : Measurable G := by
    rw [hG_eq]
    refine Finset.measurable_sum _ fun π _ =>
      (hw_meas π).mul ((measurable_lowerExcess J _ _).comp measurable_snd)
  have hG_nn (q : Stationary.Layer × Noise) : 0 ≤ G q := by
    rw [hG_eq]
    exact Finset.sum_nonneg fun π _ => mul_nonneg (hw_nn π q) (lowerExcess_nonneg J _ _ q.2)
  -- Pointwise finite Jensen: `(G q)^p ≤ ∑ π, wPath π q * (Rsite π q.2)^p`.
  have hjensen (q : Stationary.Layer × Noise) :
      (G q) ^ p ≤ ∑ π : LAT02.LayerPath h, wPath π q * (Rsite π q.2) ^ p := by
    rw [hG_eq]
    have hconv : ConvexOn ℝ (Ici (0 : ℝ)) (fun x : ℝ => x ^ p) := convexOn_rpow hp
    simpa only [smul_eq_mul] using
      hconv.map_sum_le (t := Finset.univ) (w := fun π => wPath π q) (p := fun π => Rsite π q.2)
        (fun π _ => hw_nn π q)
        (LAT02.LayerPath.sum_weight _ 0 h (i : ℤ))
        (fun π _ => lowerExcess_nonneg J _ _ q.2)
  -- Independence of `wPath π` and `(Rsite π ∘ Prod.snd)^p` via `upper_indep_lower`.
  have hind_π (π : LAT02.LayerPath h) :
      IndepFun (wPath π) (fun q : Stationary.Layer × Noise => (Rsite π q.2) ^ p) P := by
    have hbase := upper_indep_lower J.pc (J.inside s (J.tilt_mem _)) e (m : ℤ)
    let k : ℕ := (π.landing (i : ℤ)).toNat
    have hk_le_m : k ≤ m := by
      have hbd := π.landing_mem_Icc (i : ℤ)
      have hact' : 1 ≤ h ∧ h ≤ i ∧ h ≤ j := hact
      dsimp [k, m, n]; omega
    have hkm : k + (m - k) = m := Nat.add_sub_of_le hk_le_m
    let φL : (lowerSites (m : ℤ) → ℝ) → ℝ := fun u =>
      (lowerExcess J k (m - k) (Slabs.extend (lowerSites (m : ℤ)) u)) ^ p
    have hφL_meas : Measurable φL :=
      ((measurable_lowerExcess J k (m - k)).comp (Slabs.extend_meas (lowerSites (m : ℤ)))).pow_const p
    have hcomp := hbase.comp (LAT02.LayerPath.measurable_weight 0 (i : ℤ) π) hφL_meas
    refine hcomp.congr (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun q => ?_)
    dsimp [φL, Rsite, k, lowerExcess]
    congr 3
    rw [hkm]
    refine (Slabs.height_local r (0, 0) m k ?_).symm
    intro z hz
    apply Slabs.recover (lowerSites (m : ℤ)) q.2
    simp only [lowerSites, Slabs.rows, Set.mem_ofPred_eq] at hz ⊢
    omega
  -- Integrate each term using `IndepFun.integral_mul_eq_mul_integral`.
  have hterm_int (π : LAT02.LayerPath h) :
      Integrable (fun q : Stationary.Layer × Noise => (Rsite π q.2) ^ p) P ∧
      (∫ q, (Rsite π q.2) ^ p ∂P) = (lowerMoment J e p ((π.landing (i : ℤ)).toNat, m - (π.landing (i : ℤ)).toNat)) ^ p := by
    have hmem := memLp_lowerExcess J e (π.landing (i : ℤ)).toNat (m - (π.landing (i : ℤ)).toNat) hp
    have hmp_snd : MeasurePreserving Prod.snd P (e.law : Measure Noise) := measurePreserving_snd
    have habs_eq : (fun ω => (Rsite π ω) ^ p) = fun ω => |Rsite π ω| ^ p := by
      funext ω; rw [abs_of_nonneg (lowerExcess_nonneg J _ _ ω)]
    have hint_e : Integrable (fun ω => (Rsite π ω) ^ p) (e.law : Measure Noise) := by
      rw [habs_eq]; exact hmem.2.1
    refine ⟨hmp_snd.integrable_comp_of_integrable hint_e, ?_⟩
    have hmeas_Rp : Measurable (fun ω : Noise => (Rsite π ω) ^ p) :=
      (measurable_lowerExcess J _ _).pow_const p
    have hint_eq : (∫ q, (Rsite π q.2) ^ p ∂P) = ∫ ω, (Rsite π ω) ^ p ∂(e.law : Measure Noise) := by
      rw [← hmp_snd.map_eq, integral_map measurable_snd.aemeasurable hmeas_Rp.aestronglyMeasurable]
    rw [hint_eq, habs_eq]
    unfold lowerMoment
    rw [← Real.rpow_mul (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _),
      one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  have hmul_int (π : LAT02.LayerPath h) :
      Integrable (fun q => wPath π q * (Rsite π q.2) ^ p) P := by
    refine (hterm_int π).1.mono ((hw_meas π).mul
      (((measurable_lowerExcess J _ _).comp measurable_snd).pow_const p)).aestronglyMeasurable
      (ae_of_all _ fun q => ?_)
    have h1 := hw_nn π q
    have h2 : 0 ≤ (Rsite π q.2) ^ p := Real.rpow_nonneg (lowerExcess_nonneg J _ _ q.2) p
    rw [Real.norm_of_nonneg (mul_nonneg h1 h2), Real.norm_of_nonneg h2]
    exact mul_le_of_le_one_left h2 (hw_le1 π q)
  have hmul_val (π : LAT02.LayerPath h) :
      (∫ q, wPath π q * (Rsite π q.2) ^ p ∂P) =
        (∫ q, wPath π q ∂P) *
          (lowerMoment J e p ((π.landing (i : ℤ)).toNat, m - (π.landing (i : ℤ)).toNat)) ^ p := by
    have hprod := (hind_π π).integral_mul_eq_mul_integral (hw_int π).aestronglyMeasurable
      (hterm_int π).1.aestronglyMeasurable
    simp only [Pi.mul_apply] at hprod
    rw [hprod, (hterm_int π).2]
  -- Identify `∑ π, (∫ wPath π) * Φ (landing π)` with `∫ w, Φ w ∂nextSiteKernel`.
  let Φ : ℕ × ℕ → ℝ := fun w => (lowerMoment J e p w) ^ p
  have hsum_eq_kernel :
      (∑ π : LAT02.LayerPath h,
        (∫ q, wPath π q ∂P) * Φ ((π.landing (i : ℤ)).toNat, m - (π.landing (i : ℤ)).toNat)) =
      ∫ w, Φ w ∂nextSiteKernel J lam e (i, j) := by
    rw [nextSiteKernel_active_eq J lam e hact]
    unfold landingMeasure
    have hmeas_to : Measurable (fun x : ℤ => (x.toNat, m - x.toNat)) := Measurable.of_discrete
    have hmeas_l : Measurable (fun q : (Stationary.Layer × Noise) × LAT02.LayerPath h => q.2.landing (i : ℤ)) :=
      (Measurable.of_discrete (f := fun π : LAT02.LayerPath h => π.landing (i : ℤ))).comp measurable_snd
    rw [Measure.map_map hmeas_to hmeas_l,
      integral_map (hmeas_to.comp hmeas_l).aemeasurable Measurable.of_discrete.aestronglyMeasurable]
    change _ = ∫ q : (Stationary.Layer × Noise) × LAT02.LayerPath h,
      Φ ((q.2.landing (i : ℤ)).toNat, m - (q.2.landing (i : ℤ)).toNat) ∂(P.compProd κ)
    have hint_comp : Integrable (fun q : (Stationary.Layer × Noise) × LAT02.LayerPath h =>
        Φ ((q.2.landing (i : ℤ)).toNat, m - (q.2.landing (i : ℤ)).toNat)) (P.compProd κ) := by
      have hne_path : (Finset.univ : Finset (LAT02.LayerPath h)).Nonempty := by
        let rec mkPath : (t : ℕ) → LAT02.LayerPath t
          | 0 => .nil
          | t + 1 => .south (mkPath t)
        exact ⟨mkPath h, Finset.mem_univ _⟩
      let Mφ : ℝ := Finset.sup' Finset.univ hne_path
        (fun π : LAT02.LayerPath h => |Φ ((π.landing (i : ℤ)).toNat, m - (π.landing (i : ℤ)).toNat)|)
      refine Integrable.of_bound
        ((Measurable.of_discrete (f := fun π : LAT02.LayerPath h =>
          Φ ((π.landing (i : ℤ)).toNat, m - (π.landing (i : ℤ)).toNat))).comp measurable_snd).aestronglyMeasurable
        Mφ (ae_of_all _ fun q => ?_)
      rw [Real.norm_eq_abs]
      exact Finset.le_sup' (f := fun π : LAT02.LayerPath h =>
        |Φ ((π.landing (i : ℤ)).toNat, m - (π.landing (i : ℤ)).toNat)|) (Finset.mem_univ q.2)
    rw [Measure.integral_compProd hint_comp]
    have hinner (q : Stationary.Layer × Noise) :
        (∫ π, Φ ((π.landing (i : ℤ)).toNat, m - (π.landing (i : ℤ)).toNat) ∂κ q) =
          ∑ π : LAT02.LayerPath h, wPath π q * Φ ((π.landing (i : ℤ)).toNat, m - (π.landing (i : ℤ)).toNat) :=
      LAT02.integral_layerPathMeasure _ 0 h (i : ℤ) _
    simp_rw [hinner]
    rw [integral_finsetSum _ fun π _ => (hw_int π).mul_const _]
    refine Finset.sum_congr rfl fun π _ => (integral_mul_const _ _).symm
  -- Finish the `eLpNorm` bound on `G`.
  have hGp_int : Integrable (fun q => (G q) ^ p) P := by
    refine (integrable_finsetSum Finset.univ fun π _ => hmul_int π).mono
      (hG_meas.pow_const p).aestronglyMeasurable (ae_of_all _ fun q => ?_)
    have hnn1 : 0 ≤ (G q) ^ p := Real.rpow_nonneg (hG_nn q) p
    have hnn2 : 0 ≤ ∑ π : LAT02.LayerPath h, wPath π q * (Rsite π q.2) ^ p :=
      Finset.sum_nonneg fun π _ => mul_nonneg (hw_nn π q) (Real.rpow_nonneg (lowerExcess_nonneg J _ _ q.2) p)
    rw [Real.norm_of_nonneg hnn1, Real.norm_of_nonneg hnn2]
    exact hjensen q
  have hGp_le : (∫ q, (G q) ^ p ∂P) ≤ ∫ w, Φ w ∂nextSiteKernel J lam e (i, j) := by
    calc
      (∫ q, (G q) ^ p ∂P)
        ≤ ∫ q, ∑ π : LAT02.LayerPath h, wPath π q * (Rsite π q.2) ^ p ∂P :=
          integral_mono hGp_int (integrable_finsetSum _ fun π _ => hmul_int π) hjensen
      _ = ∑ π : LAT02.LayerPath h, ∫ q, wPath π q * (Rsite π q.2) ^ p ∂P :=
          integral_finsetSum _ fun π _ => hmul_int π
      _ = ∑ π : LAT02.LayerPath h,
            (∫ q, wPath π q ∂P) * Φ ((π.landing (i : ℤ)).toNat, m - (π.landing (i : ℤ)).toNat) :=
          Finset.sum_congr rfl fun π _ => hmul_val π
      _ = ∫ w, Φ w ∂nextSiteKernel J lam e (i, j) := hsum_eq_kernel
  rw [eLpNorm_eq_eLpNorm' hp0 hp_top hG_meas.aestronglyMeasurable, eLpNorm'_eq_lintegral_eNorm,
    ENNReal.toReal_ofReal hp_pos.le]
  have hl : (∫⁻ q, ‖G q‖ₑ ^ p ∂P) = ENNReal.ofReal (∫ q, (G q) ^ p ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hGp_int
      (ae_of_all _ fun q => Real.rpow_nonneg (hG_nn q) p)]
    refine lintegral_congr fun q => ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hG_nn q),
      ENNReal.ofReal_rpow_of_nonneg (hG_nn q) hp_pos.le]
  rw [hl, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun q => Real.rpow_nonneg (hG_nn q) p)
    (by positivity)]
  exact ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow (integral_nonneg fun q => Real.rpow_nonneg (hG_nn q) p) hGp_le (by positivity))

/-! ## Section 5: Supporting comparison and main late-cut restart theorem (`LAT-07`) -/

/-- Pointwise late-cut supporting inequality from `LAT02.layer_diff_comparison` with the stationary
field pinned at the rounded integer station `i₀ = round (ρ * m)`. -/
private theorem pointwise_restart_bound {b : Boundary} {r : Rule} (J : TiltWindow b r)
    {Ctan : ℝ} (hCtan : 0 < Ctan)
    (htan : ∀ x y n : ℝ, 0 < n → |J.shape y (n - y) - J.plane (J.tilt x) y (n - y)| ≤
      Ctan * (y - x * n) ^ 2 / n)
    {i j h : ℕ} (hh : 1 ≤ h) (hhi : h ≤ i) (hhj : h ≤ j)
    {s : ℝ} (hs_eq : s = J.tilt ((i : ℝ) / ((i + j : ℕ) : ℝ)))
    (hs_dom : b.TiltDomain s)
    {i₀ : ℤ} {i' j' : ℕ} (hi' : (i' : ℤ) = (i : ℤ) - i₀) (hj' : i' + j' = h)
    {v : Stationary.Layer} {ω : Noise}
    (hg : Gradients b r ω) (hm : Marks b r ω) (hvl : Stationary.ValidLayer (b.tilt hs_dom) r (v, ω)) :
    let n : ℕ := i + j
    let m : ℕ := n - h
    let ρ : ℝ := (i : ℝ) / (n : ℝ)
    let Q := LAT02.layerPathMeasure (LAT02.stationaryLayerTransition b r J.pc (m : ℤ) (v, ω)) 0 h (i : ℤ)
    lowerExcess J i j ω ≤
      |LAT01.quadrant r i₀ ((m : ℤ) - i₀) (v, ω) i' j' - LAT04.stationaryPlane b s i' j'| +
      (∫ π, |centeredWalk J s i₀ v (π.landing (i : ℤ))| ∂Q) +
      (∫ π, Ctan * ((π.landing (i : ℤ) : ℝ) - ρ * (m : ℝ)) ^ 2 / (m : ℝ) ∂Q) +
      (∫ π, lowerExcess J (π.landing (i : ℤ)).toNat (m - (π.landing (i : ℤ)).toNat) ω ∂Q) := by
  intro n m ρ Q
  have hm_pos : 0 < m := by dsimp [m, n]; omega
  have hm_Rpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  -- Apply `LAT02.layer_diff_comparison` to `H = Stationary.H` and `H' = height`.
  have hcmp := LAT02.layer_diff_comparison J.pc
    (H := fun t x => Stationary.H r (v, ω) (m : ℤ) t x)
    (H' := fun t x => height r ω (0, 0) (m + t) x.toNat)
    (U := fun t x => ω (x, (m : ℤ) + ((t + 1 : ℕ) : ℤ) - x))
    (t₀ := 0) (s := h) (i := (i : ℤ))
    (fun k hk x _ _ => (hm _).1)
    (fun k hk x _ _ => Stationary.H_step r (v, ω) (m : ℤ) (0 + k) x)
    (fun k hk x hx1 hx2 => by
      have hx_pos : 1 ≤ x := by omega
      have hx_le : x ≤ (m : ℤ) + (k : ℤ) := by dsimp [m, n]; omega
      have hx_toNat_pos : x.toNat ≠ 0 := by omega
      have hx_toNat_ne : x.toNat ≠ m + (0 + k) + 1 := by omega
      have hx_pred : (x - 1).toNat = x.toNat - 1 := by omega
      have hx_cast : (x.toNat : ℤ) = x := Int.toNat_of_nonneg (by omega)
      have hsite : (0 + (x.toNat : ℤ), 0 + ((m + (0 + k) + 1 : ℕ) : ℤ) - (x.toNat : ℤ)) =
          (x, (m : ℤ) + ((0 + k + 1 : ℕ) : ℤ) - x) := by
        ext <;> simp only [hx_cast] <;> omega
      rw [show m + (0 + k + 1) = m + (0 + k) + 1 by omega]
      simp only [height, ite_eq_right hx_toNat_pos, ite_eq_right hx_toNat_ne, hx_pred, hsite])
    (fun k hk x _ _ => by
      have h1 := hvl (m : ℤ) (0 + k) x
      rwa [b.tilt_I hs_dom] at h1)
    (fun k hk x hx1 hx2 => by
      have hx_pos : 0 < x.toNat := by omega
      have hx_le : x.toNat ≤ m + (0 + k) := by dsimp [m, n]; omega
      have hx_pred : (x - 1).toNat = x.toNat - 1 := by omega
      rw [hx_pred]
      exact hg (0, 0) (m + (0 + k)) x.toNat hx_pos hx_le)
  -- Simplify top endpoints (`t = h`) and cut endpoints (`t = 0`).
  have hmh : m + h = n := Nat.sub_add_cancel (by dsimp [n]; omega)
  have hi_toNat : ((i : ℤ)).toNat = i := Int.toNat_natCast i
  have htop_H' : height r ω (0, 0) (m + (0 + h)) ((i : ℤ)).toNat = height r ω (0, 0) n i := by
    rw [zero_add, hmh, hi_toNat]
  have hquad_eq : LAT01.quadrant r i₀ ((m : ℤ) - i₀) (v, ω) i' j' =
      Stationary.H r (v, ω) (m : ℤ) h (i : ℤ) - Stationary.pinned v i₀ := by
    unfold LAT01.quadrant
    rw [show i₀ + ((m : ℤ) - i₀) = (m : ℤ) by ring, hj', show i₀ + (i' : ℤ) = (i : ℤ) by omega]
  have hplane_add : J.plane s (i₀ : ℝ) ((m : ℝ) - (i₀ : ℝ)) + LAT04.stationaryPlane b s i' j' =
      J.shape (i : ℝ) (j : ℝ) := by
    have hshape_eq : J.shape (i : ℝ) (j : ℝ) = J.plane s (i : ℝ) (j : ℝ) := by
      unfold TiltWindow.shape
      rw [hs_eq]
      congr 2; push_cast; rfl
    rw [hshape_eq, LAT04.stationaryPlane, TiltWindow.plane, TiltWindow.plane]
    have hi'_R : (i' : ℝ) = (i : ℝ) - (i₀ : ℝ) := by exact_mod_cast hi'
    have hj'_R : (j' : ℝ) = (j : ℝ) - ((m : ℝ) - (i₀ : ℝ)) := by
      have h1 : (i' : ℝ) + (j' : ℝ) = (h : ℝ) := by exact_mod_cast hj'
      have h2 : (m : ℝ) + (h : ℝ) = (i : ℝ) + (j : ℝ) := by exact_mod_cast hmh
      linarith
    rw [hi'_R, hj'_R]; ring
  -- Rewrite the cut integrand pointwise on `Q`.
  let c_pin : ℝ := J.plane s (i₀ : ℝ) ((m : ℝ) - (i₀ : ℝ)) - Stationary.pinned v i₀
  have htop_rew :
      height r ω (0, 0) (m + (0 + h)) ((i : ℤ)).toNat - Stationary.H r (v, ω) (m : ℤ) (0 + h) (i : ℤ) =
      (height r ω (0, 0) n i - J.shape (i : ℝ) (j : ℝ)) -
        (LAT01.quadrant r i₀ ((m : ℤ) - i₀) (v, ω) i' j' - LAT04.stationaryPlane b s i' j') + c_pin := by
    rw [htop_H', zero_add, hquad_eq]
    dsimp [c_pin]; linarith
  have hcut_le : ∀ π : LAT02.LayerPath h,
      c_pin - (|centeredWalk J s i₀ v (π.landing (i : ℤ))| +
        Ctan * ((π.landing (i : ℤ) : ℝ) - ρ * (m : ℝ)) ^ 2 / (m : ℝ) +
        lowerExcess J (π.landing (i : ℤ)).toNat (m - (π.landing (i : ℤ)).toNat) ω) ≤
      height r ω (0, 0) (m + 0) (π.landing (i : ℤ)).toNat -
        Stationary.H r (v, ω) (m : ℤ) 0 (π.landing (i : ℤ)) := by
    intro π
    let w : ℤ := π.landing (i : ℤ)
    have hw_Icc := π.landing_mem_Icc (i : ℤ)
    have hw_nn : 0 ≤ w := by dsimp [w]; omega
    have hw_le_m : w.toNat ≤ m := by dsimp [w, m, n]; omega
    have hw_cast : (w.toNat : ℝ) = (w : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hw_nn
    have hmw_cast : ((m - w.toNat : ℕ) : ℝ) = (m : ℝ) - (w : ℝ) := by
      rw [Nat.cast_sub hw_le_m, hw_cast]
    have hadd_m : w.toNat + (m - w.toNat) = m := Nat.add_sub_of_le hw_le_m
    have hplane_diff : J.plane s (w : ℝ) ((m : ℝ) - (w : ℝ)) -
        J.plane s (i₀ : ℝ) ((m : ℝ) - (i₀ : ℝ)) = ((w : ℝ) - (i₀ : ℝ)) * J.slope s := by
      unfold TiltWindow.plane TiltWindow.slope; ring
    have htan_w : J.plane s (w : ℝ) ((m : ℝ) - (w : ℝ)) - J.shape (w : ℝ) ((m : ℝ) - (w : ℝ)) ≤
        Ctan * ((w : ℝ) - ρ * (m : ℝ)) ^ 2 / (m : ℝ) := by
      have h1 := htan ρ (w : ℝ) (m : ℝ) hm_Rpos
      rw [← hs_eq] at h1
      have h2 := neg_le_abs (J.shape (w : ℝ) ((m : ℝ) - (w : ℝ)) - J.plane s (w : ℝ) ((m : ℝ) - (w : ℝ)))
      linarith
    have hwalk_le : centeredWalk J s i₀ v w ≤ |centeredWalk J s i₀ v w| := le_abs_self _
    have hR_le : J.shape (w : ℝ) ((m : ℝ) - (w : ℝ)) - height r ω (0, 0) m w.toNat ≤
        lowerExcess J w.toNat (m - w.toNat) ω := by
      unfold lowerExcess
      rw [hadd_m, hw_cast, hmw_cast]
      exact le_max_left _ _
    change c_pin - (|centeredWalk J s i₀ v w| +
        Ctan * ((w : ℝ) - ρ * (m : ℝ)) ^ 2 / (m : ℝ) +
        lowerExcess J w.toNat (m - w.toNat) ω) ≤
      height r ω (0, 0) (m + 0) w.toNat - Stationary.H r (v, ω) (m : ℤ) 0 w
    rw [Nat.add_zero, Stationary.H_zero]
    have hwalk_def : centeredWalk J s i₀ v w =
        (Stationary.pinned v w - Stationary.pinned v i₀) - ((w : ℝ) - (i₀ : ℝ)) * J.slope s := rfl
    dsimp [c_pin]
    linarith
  have hint_le :
      c_pin - ((∫ π, |centeredWalk J s i₀ v (π.landing (i : ℤ))| ∂Q) +
        (∫ π, Ctan * ((π.landing (i : ℤ) : ℝ) - ρ * (m : ℝ)) ^ 2 / (m : ℝ) ∂Q) +
        (∫ π, lowerExcess J (π.landing (i : ℤ)).toNat (m - (π.landing (i : ℤ)).toNat) ω ∂Q)) ≤
      ∫ π, (height r ω (0, 0) (m + 0) (π.landing (i : ℤ)).toNat -
        Stationary.H r (v, ω) (m : ℤ) 0 (π.landing (i : ℤ))) ∂Q := by
    have hrew : c_pin - ((∫ π, |centeredWalk J s i₀ v (π.landing (i : ℤ))| ∂Q) +
        (∫ π, Ctan * ((π.landing (i : ℤ) : ℝ) - ρ * (m : ℝ)) ^ 2 / (m : ℝ) ∂Q) +
        (∫ π, lowerExcess J (π.landing (i : ℤ)).toNat (m - (π.landing (i : ℤ)).toNat) ω ∂Q)) =
        ∫ π, (c_pin - (|centeredWalk J s i₀ v (π.landing (i : ℤ))| +
          Ctan * ((π.landing (i : ℤ) : ℝ) - ρ * (m : ℝ)) ^ 2 / (m : ℝ) +
          lowerExcess J (π.landing (i : ℤ)).toNat (m - (π.landing (i : ℤ)).toNat) ω)) ∂Q := by
      rw [integral_sub .of_finite .of_finite, integral_const, probReal_univ, one_smul,
        integral_add .of_finite .of_finite, integral_add .of_finite .of_finite]
    rw [hrew]
    exact integral_mono .of_finite .of_finite hcut_le
  have hcomb : c_pin - ((∫ π, |centeredWalk J s i₀ v (π.landing (i : ℤ))| ∂Q) +
        (∫ π, Ctan * ((π.landing (i : ℤ) : ℝ) - ρ * (m : ℝ)) ^ 2 / (m : ℝ) ∂Q) +
        (∫ π, lowerExcess J (π.landing (i : ℤ)).toNat (m - (π.landing (i : ℤ)).toNat) ω ∂Q)) ≤
      height r ω (0, 0) (m + (0 + h)) ((i : ℤ)).toNat - Stationary.H r (v, ω) (m : ℤ) (0 + h) (i : ℤ) :=
    hint_le.trans hcmp
  rw [htop_rew] at hcomb
  have htop_abs : -(LAT01.quadrant r i₀ ((m : ℤ) - i₀) (v, ω) i' j' - LAT04.stationaryPlane b s i' j') ≤
      |LAT01.quadrant r i₀ ((m : ℤ) - i₀) (v, ω) i' j' - LAT04.stationaryPlane b s i' j'| :=
    neg_le_abs _
  have hrhs_nn : 0 ≤
      |LAT01.quadrant r i₀ ((m : ℤ) - i₀) (v, ω) i' j' - LAT04.stationaryPlane b s i' j'| +
      (∫ π, |centeredWalk J s i₀ v (π.landing (i : ℤ))| ∂Q) +
      (∫ π, Ctan * ((π.landing (i : ℤ) : ℝ) - ρ * (m : ℝ)) ^ 2 / (m : ℝ) ∂Q) +
      (∫ π, lowerExcess J (π.landing (i : ℤ)).toNat (m - (π.landing (i : ℤ)).toNat) ω ∂Q) := by
    refine add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) ?_) ?_) ?_
    · exact integral_nonneg fun _ => abs_nonneg _
    · exact integral_nonneg fun _ => by positivity
    · exact integral_nonneg fun _ => lowerExcess_nonneg J _ _ ω
  change max (J.shape (i : ℝ) (j : ℝ) - height r ω (0, 0) n i) 0 ≤ _
  exact max_le (by linarith) hrhs_nn

/-- **Main Theorem of LAT-07 (`ksz.tex:747-782`, eq. `(restart)`)**:
For any general `J : TiltWindow b r`, `IN01.Source`, and any closed set `K₁` strictly inside the
open velocity range `(b.velocity J.hi, b.velocity J.lo)`, there exist uniform constants
`lam ∈ (0, 1/4]`, `n₀ ≥ 1`, `C > 0`, `C_tail > 0`, `c_tail > 0` such that for every environment `e`,
every site `(i, j)` with `n = i + j ≥ n₀` and `i / n ∈ K₁`, putting `h = ⌊lam * n⌋₊` and
`m = n - h`:
- all ancestors of `(i, j)` on layer `m` are reachable from `(0, 0)` and `h ≥ lam * n / 2`,
- `nextSiteKernel J lam e (i, j)` is a normalized probability measure supported on
  `{(k, m - k) | k ∈ [i - h, i]}` with the uniform cubic landing tail centered at `ρ * m = i - v_s h`,
- and for every finite real `p ≥ 1`, `lowerExcess J i j` belongs to `L^p(e.law)`, `|lowerExcess|^p`
  is integrable, `(lowerMoment J e p ·)^p` is integrable under `nextSiteKernel`, and
  `lowerMoment J e p (i, j) ≤ C * p * n^(1/3) + (∫ w, (lowerMoment J e p w)^p ∂nextSiteKernel J lam e (i, j))^(1/p)`. -/
theorem restart (srcIn : IN01.Source) {b : Boundary} {r : Rule} (J : TiltWindow b r)
    {K₁ : Set ℝ} (hK₁_sub : K₁ ⊆ Ioo (b.velocity J.hi) (b.velocity J.lo)) :
    ∃ lam > 0, lam ≤ 1 / 4 ∧
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧
    ∃ C > 0, ∃ C_tail > 0, ∃ c_tail > 0,
      ∀ (e : Environment) (i j : ℕ),
        let n : ℕ := i + j
        let h : ℕ := Nat.floor (lam * (n : ℝ))
        let m : ℕ := n - h
        let μ : Measure (ℕ × ℕ) := nextSiteKernel J lam e (i, j)
        n₀ ≤ n → (i : ℝ) / (n : ℝ) ∈ K₁ →
          (lam * (n : ℝ) / 2 ≤ (h : ℝ) ∧ 1 ≤ h ∧ h ≤ i ∧ h ≤ j ∧ 1 ≤ m ∧
            (m : ℝ) ≤ (1 - lam / 2) * (n : ℝ) ∧ (1 - lam) * (n : ℝ) ≤ (m : ℝ)) ∧
          (IsProbabilityMeasure μ ∧
            μ (((Finset.Icc (i - h) i).image (fun k : ℕ => (k, m - k)) : Set (ℕ × ℕ))ᶜ) = 0) ∧
          (∀ u : ℝ, 0 ≤ u →
            μ.real {w | u * (h : ℝ) ^ (2 / 3 : ℝ) <
              |(w.1 : ℝ) - ((i : ℝ) / (n : ℝ)) * (m : ℝ)|} ≤
              C_tail * Real.exp (-c_tail * u ^ 3)) ∧
          (∀ p : ℝ, 1 ≤ p →
            MemLp (lowerExcess J i j) (ENNReal.ofReal p) (e.law : Measure Noise) ∧
            Integrable (fun ω => |lowerExcess J i j ω| ^ p) (e.law : Measure Noise) ∧
            Integrable (fun w => (lowerMoment J e p w) ^ p) μ ∧
            lowerMoment J e p (i, j) ≤
              C * p * (n : ℝ) ^ (1 / 3 : ℝ) +
                (∫ w, (lowerMoment J e p w) ^ p ∂μ) ^ (1 / p)) := by
  -- Step 1: Uniform geometry parameters `lam ∈ (0, 1/4]` and `n₀ ≥ 2`.
  have hhi_dom : b.TiltDomain J.hi := J.inside J.hi ⟨J.ordered, le_rfl⟩
  have hlo_dom : b.TiltDomain J.lo := J.inside J.lo ⟨le_rfl, J.ordered⟩
  have hv_hi_int : 0 < b.velocity J.hi ∧ b.velocity J.hi < 1 := by
    rw [b.velocity_eq hhi_dom]; exact (b.tilt hhi_dom).v_interior
  have hv_lo_int : 0 < b.velocity J.lo ∧ b.velocity J.lo < 1 := by
    rw [b.velocity_eq hlo_dom]; exact (b.tilt hlo_dom).v_interior
  let δ_end : ℝ := min (b.velocity J.hi) (1 - b.velocity J.lo)
  have hδ_end_pos : 0 < δ_end := lt_min hv_hi_int.1 (sub_pos.mpr hv_lo_int.2)
  have hδ_end_le : δ_end ≤ 1 / 2 := by
    have hord := J.velocity_order
    have h1 : δ_end ≤ b.velocity J.hi := min_le_left _ _
    have h2 : δ_end ≤ 1 - b.velocity J.lo := min_le_right _ _
    linarith
  let lam : ℝ := δ_end / 2
  have hlam_pos : 0 < lam := half_pos hδ_end_pos
  have hlam_le : lam ≤ 1 / 4 := by dsimp [lam]; linarith
  let n₀ : ℕ := Nat.ceil (2 / lam ^ 2) + 2
  have hn₀_ge1 : 1 ≤ n₀ := by dsimp [n₀]; omega
  -- Step 2: Gather uniform constants for the three additive terms and the landing tail.
  obtain ⟨Cstat, hCstat, hstat⟩ := LAT04.stationary_moment_quadrant srcIn J.pc J.ordered J.inside
  obtain ⟨Cwalk, hCwalk, hwalk⟩ := walk_at_landing_lp srcIn J
  obtain ⟨Ctan, hCtan, htan⟩ := J.shape_tangent_bound
  obtain ⟨Cquad, hCquad, hquad⟩ := landing_sq_lp srcIn J
  obtain ⟨C_tail, hC_tail, c_tail, hc_tail, htail_k⟩ := nextSiteKernel_tail srcIn J
  let C : ℝ := Cstat + Cwalk + 2 * Ctan * Cquad
  have hC_pos : 0 < C := by dsimp [C]; positivity
  refine ⟨lam, hlam_pos, hlam_le, n₀, hn₀_ge1, C, hC_pos, C_tail, hC_tail, c_tail, hc_tail,
    fun e i j => ?_⟩
  intro n h m μ hn_ge hdir
  have hdir_Ioo : (i : ℝ) / (n : ℝ) ∈ Ioo (b.velocity J.hi) (b.velocity J.lo) := hK₁_sub hdir
  have hdir_Icc : (i : ℝ) / (n : ℝ) ∈ Icc (b.velocity J.hi) (b.velocity J.lo) :=
    Ioo_subset_Icc_self hdir_Ioo
  have hn_cast : ((n : ℕ) : ℝ) = (i : ℝ) + (j : ℝ) := by dsimp [n]; push_cast; rfl
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 2 ≤ n := le_trans (by dsimp [n₀]; omega) hn_ge
    exact_mod_cast (by omega : 0 < n)
  have hlam2_n : 2 ≤ lam ^ 2 * (n : ℝ) := by
    have hceil : 2 / lam ^ 2 ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by dsimp [n₀] at hn_ge; omega : Nat.ceil (2 / lam ^ 2) ≤ n))
    have := mul_le_mul_of_nonneg_left hceil (sq_nonneg lam)
    rwa [mul_div_cancel₀ _ (pow_pos hlam_pos 2).ne'] at this
  have hlam_n_ge2 : 2 ≤ lam * (n : ℝ) := by nlinarith
  -- Verify geometry and reachability of all ancestors on layer `m`.
  have hh_le_lamn : (h : ℝ) ≤ lam * (n : ℝ) := Nat.floor_le (by positivity)
  have hlamn_lt_h1 : lam * (n : ℝ) < (h : ℝ) + 1 := Nat.lt_floor_add_one _
  have hh_ge_half : lam * (n : ℝ) / 2 ≤ (h : ℝ) := by linarith
  have hh_ge1 : 1 ≤ h := by
    have : (1 : ℝ) ≤ (h : ℝ) := by linarith
    exact_mod_cast this
  have hρ_ge : δ_end ≤ (i : ℝ) / (n : ℝ) := (min_le_left _ _).trans hdir_Icc.1
  have h1ρ_ge : δ_end ≤ 1 - (i : ℝ) / (n : ℝ) := by
    have h2 : δ_end ≤ 1 - b.velocity J.lo := min_le_right _ _
    linarith [hdir_Icc.2]
  have hhi : h ≤ i := by
    have hi_ge : δ_end * (n : ℝ) ≤ (i : ℝ) := by
      have := mul_le_mul_of_nonneg_right hρ_ge hn_pos.le
      rwa [div_mul_cancel₀ _ hn_pos.ne'] at this
    have : (h : ℝ) ≤ (i : ℝ) := by dsimp [lam] at hh_le_lamn; linarith
    exact_mod_cast this
  have hhj : h ≤ j := by
    have hj_ge : δ_end * (n : ℝ) ≤ (j : ℝ) := by
      have h1 : (j : ℝ) / (n : ℝ) = 1 - (i : ℝ) / (n : ℝ) := by
        rw [hn_cast]; field_simp [show (i : ℝ) + (j : ℝ) ≠ 0 by linarith [hn_cast, hn_pos]]; ring
      have := mul_le_mul_of_nonneg_right (h1 ▸ h1ρ_ge) hn_pos.le
      rwa [div_mul_cancel₀ _ hn_pos.ne'] at this
    have : (h : ℝ) ≤ (j : ℝ) := by dsimp [lam] at hh_le_lamn; linarith
    exact_mod_cast this
  have hact : 1 ≤ h ∧ h ≤ i ∧ h ≤ j := ⟨hh_ge1, hhi, hhj⟩
  have hhn : h ≤ n := by dsimp [n]; omega
  have hm_cast : (m : ℝ) = (n : ℝ) - (h : ℝ) := Nat.cast_sub hhn
  have hm_ge_low : (1 - lam) * (n : ℝ) ≤ (m : ℝ) := by rw [hm_cast]; linarith
  have hm_le_hi : (m : ℝ) ≤ (1 - lam / 2) * (n : ℝ) := by rw [hm_cast]; linarith
  have hm_ge1 : 1 ≤ m := by
    have : (1 : ℝ) ≤ (m : ℝ) := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by dsimp [n₀] at hn_ge; omega : 2 ≤ n)
      nlinarith
    exact_mod_cast this
  have hm_ge_half : (n : ℝ) / 2 ≤ (m : ℝ) := by nlinarith
  -- Package Clauses 1, 2, 3.
  refine ⟨⟨hh_ge_half, hh_ge1, hhi, hhj, hm_ge1, hm_le_hi, hm_ge_low⟩,
    ⟨inferInstance, nextSiteKernel_support J lam e hact⟩, ?_, ?_⟩
  · -- Clause 3: Uniform landing tail of `μ`.
    intro u hu
    have htail := htail_k lam e i j (by dsimp [n] at hn_ge; dsimp [n₀] at hn_ge; omega)
      (by rwa [← hn_cast]) hact u hu
    simpa only [n, h, m, μ, hn_cast] using htail
  · -- Clause 4: Scalar restart inequality for every finite real `p ≥ 1`.
    intro p hp
    have hp_pos : 0 < p := zero_lt_one.trans_le hp
    have hp_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
    have hmem_z := memLp_lowerExcess J e i j hp
    -- Integrability of `(lowerMoment J e p ·)^p` under `μ` (finite support!).
    have hint_μ : Integrable (fun w => (lowerMoment J e p w) ^ p) μ := by
      let S : Finset (ℕ × ℕ) := (Finset.Icc (i - h) i).image (fun k : ℕ => (k, m - k))
      have hsupp : μ (S : Set (ℕ × ℕ))ᶜ = 0 := nextSiteKernel_support J lam e hact
      have hS_ne : S.Nonempty := ⟨(i, m - i), Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, rfl⟩⟩
      let Mφ : ℝ := Finset.sup' S hS_ne (fun w => |(lowerMoment J e p w) ^ p|)
      refine Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable Mφ ?_
      have haeS : ∀ᵐ w ∂μ, w ∈ (S : Set (ℕ × ℕ)) := by
        have := compl_mem_ae_iff.mpr hsupp; rwa [compl_compl] at this
      filter_upwards [haeS] with w hw
      rw [Real.norm_eq_abs]
      exact Finset.le_sup' (f := fun w => |(lowerMoment J e p w) ^ p|) hw
    refine ⟨hmem_z.1, hmem_z.2.1, hint_μ, ?_⟩
    -- Set up the tilted stationary product space `P` and rounded integer pin `i₀ = round (ρ * m)`.
    let ρ : ℝ := (i : ℝ) / (n : ℝ)
    let s : ℝ := J.tilt ρ
    have hs_mem : s ∈ Icc J.lo J.hi := J.tilt_mem ρ
    have hs_dom : b.TiltDomain s := J.inside s hs_mem
    have hvel_s : b.velocity s = ρ := J.velocity_tilt_of_mem hdir_Icc
    have hcenter_eq : (i : ℝ) - b.velocity s * (h : ℝ) = ρ * (m : ℝ) := by
      rw [hvel_s, hm_cast]; dsimp [ρ]; field_simp [hn_pos.ne']
    let i₀ : ℤ := round (ρ * (m : ℝ))
    have hpin_half : |(i₀ : ℝ) - ρ * (m : ℝ)| ≤ 1 / 2 := by
      rw [abs_sub_comm]; exact abs_sub_round (ρ * (m : ℝ))
    have hpin_1 : |(i₀ : ℝ) - ((i : ℝ) - b.velocity s * (h : ℝ))| ≤ 1 := by
      rw [hcenter_eq]; linarith
    -- Check `i₀ ≤ i` and `i - i₀ ≤ h` so `i' = (i - i₀).toNat` and `j' = h - i'` satisfy `i' + j' = h`.
    have hδh_ge2 : 2 ≤ δ_end * (h : ℝ) := by
      have : δ_end * (h : ℝ) = 2 * lam * (h : ℝ) := by dsimp [lam]; ring
      nlinarith
    have hi₀_le : i₀ ≤ (i : ℤ) := by
      have h1 : (i : ℝ) - (i₀ : ℝ) = ρ * (h : ℝ) + (ρ * (m : ℝ) - (i₀ : ℝ)) := by
        rw [← hcenter_eq, hvel_s]; ring
      have h2 : δ_end * (h : ℝ) ≤ ρ * (h : ℝ) := mul_le_mul_of_nonneg_right hρ_ge (Nat.cast_nonneg h)
      have h3 : (i₀ : ℝ) ≤ (i : ℝ) := by linarith [(abs_le.mp hpin_half).2]
      exact_mod_cast h3
    have hi_sub_le : (i : ℤ) - i₀ ≤ (h : ℤ) := by
      have h1 : (h : ℝ) - ((i : ℝ) - (i₀ : ℝ)) = (1 - ρ) * (h : ℝ) - (ρ * (m : ℝ) - (i₀ : ℝ)) := by
        rw [← hcenter_eq, hvel_s]; ring
      have h2 : δ_end * (h : ℝ) ≤ (1 - ρ) * (h : ℝ) := mul_le_mul_of_nonneg_right h1ρ_ge (Nat.cast_nonneg h)
      have h3 : (i : ℝ) - (i₀ : ℝ) ≤ (h : ℝ) := by linarith [(abs_le.mp hpin_half).1]
      exact_mod_cast h3
    let i' : ℕ := ((i : ℤ) - i₀).toNat
    have hi'_cast : (i' : ℤ) = (i : ℤ) - i₀ := Int.toNat_of_nonneg (sub_nonneg.mpr hi₀_le)
    have hi'_le_h : i' ≤ h := by omega
    let j' : ℕ := h - i'
    have hj'_sum : i' + j' = h := Nat.add_sub_of_le hi'_le_h
    have hchar : |(i' : ℝ) - b.velocity s * ((i' : ℝ) + (j' : ℝ))| ≤ 2 := by
      have hi'_R : (i' : ℝ) = (i : ℝ) - (i₀ : ℝ) := by exact_mod_cast hi'_cast
      have hj'_R : (i' : ℝ) + (j' : ℝ) = (h : ℝ) := by exact_mod_cast hj'_sum
      rw [hj'_R, hi'_R, show (i : ℝ) - (i₀ : ℝ) - b.velocity s * (h : ℝ) =
        -((i₀ : ℝ) - ((i : ℝ) - b.velocity s * (h : ℝ))) by ring, abs_neg]
      linarith
    -- Define the product probability space `P` and the four nonnegative terms on `P`.
    let P : Measure (Stationary.Layer × Noise) :=
      (Stationary.iid ℤ (b.tilt hs_dom).diffLaw).prod (e.law : Measure Noise)
    have hP_prob : IsProbabilityMeasure P := by dsimp [P, Stationary.iid]; infer_instance
    let κ := LAT02.stationaryLayerKernel b r J.pc (m : ℤ) h (i : ℤ)
    let Pjoint := P.compProd κ
    let F1 : Stationary.Layer × Noise → ℝ := fun q =>
      |LAT01.quadrant r i₀ ((m : ℤ) - i₀) q i' j' - LAT04.stationaryPlane b s i' j'|
    let F2 : Stationary.Layer × Noise → ℝ := fun q =>
      ∫ π, |centeredWalk J s i₀ q.1 (π.landing (i : ℤ))| ∂κ q
    let F3 : Stationary.Layer × Noise → ℝ := fun q =>
      ∫ π, Ctan * ((π.landing (i : ℤ) : ℝ) - ρ * (m : ℝ)) ^ 2 / (m : ℝ) ∂κ q
    let F4 : Stationary.Layer × Noise → ℝ := fun q =>
      ∫ π, lowerExcess J (π.landing (i : ℤ)).toNat (m - (π.landing (i : ℤ)).toNat) q.2 ∂κ q
    -- Pointwise a.e. domination on `P`.
    have hdom_ae : ∀ᵐ q ∂P,
        ‖(lowerExcess J i j ∘ Prod.snd) q‖ ≤ (((F1 + F2) + F3) + F4) q := by
      have hgrad : ∀ᵐ q ∂P, Gradients b r q.2 :=
        Measure.quasiMeasurePreserving_snd.ae (valid_of_PC b r e J.pc)
      have hmarks : ∀ᵐ q ∂P, Marks b r q.2 :=
        Measure.quasiMeasurePreserving_snd.ae (marks_ae b r e J.pc)
      have hvl : ∀ᵐ q ∂P, Stationary.ValidLayer (b.tilt hs_dom) r q :=
        Stationary.valid_layer e (J.pc.tilt hs_dom)
      filter_upwards [hgrad, hmarks, hvl] with q hqg hqm hqv
      rw [Function.comp_apply, Real.norm_of_nonneg (lowerExcess_nonneg J i j q.2)]
      exact pointwise_restart_bound J hCtan htan hh_ge1 hhi hhj rfl hs_dom hi'_cast hj'_sum hqg hqm hqv
    -- Bound each of the four `eLpNorm` terms on `P`.
    have hB1 : eLpNorm F1 (ENNReal.ofReal p) P ≤ ENNReal.ofReal (Cstat * p * (n : ℝ) ^ (1 / 3 : ℝ)) := by
      have hst_all := hstat s hs_dom hs_mem e i₀ ((m : ℤ) - i₀) i' j' (by omega) hchar p hp
      have hF1_eq : eLpNorm F1 (ENNReal.ofReal p) P =
          eLpNorm (fun q => LAT01.quadrant r i₀ ((m : ℤ) - i₀) q i' j' - LAT04.stationaryPlane b s i' j')
            (ENNReal.ofReal p) P := by
        simpa only [F1, Real.norm_eq_abs] using
          eLpNorm_norm (μ := P) (p := ENNReal.ofReal p)
            (fun q => LAT01.quadrant r i₀ ((m : ℤ) - i₀) q i' j' - LAT04.stationaryPlane b s i' j')
            hst_all.1.aestronglyMeasurable
      rw [hF1_eq]
      refine hst_all.2.1.trans (ENNReal.ofReal_le_ofReal ?_)
      have hj'_R : (i' : ℝ) + (j' : ℝ) = (h : ℝ) := by exact_mod_cast hj'_sum
      rw [hj'_R]
      have hh13 : (h : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg h) (Nat.cast_le.mpr hhn) (by norm_num)
      exact mul_le_mul_of_nonneg_left hh13 (by positivity)
    have hB2 : eLpNorm F2 (ENNReal.ofReal p) P ≤ ENNReal.ofReal (Cwalk * p * (n : ℝ) ^ (1 / 3 : ℝ)) := by
      have hmeas_g2 : Measurable (fun q : (Stationary.Layer × Noise) × LAT02.LayerPath h =>
          |centeredWalk J s i₀ q.1.1 (q.2.landing (i : ℤ))|) :=
        measurable_of_fintype_snd fun π =>
          continuous_abs.measurable.comp ((measurable_centeredWalk J s i₀ (π.landing (i : ℤ))).comp measurable_fst)
      exact (eLpNorm_integral_kernel_le_compProd κ hmeas_g2 (fun _ => abs_nonneg _) hp).trans
        (hwalk s hs_mem e (m : ℤ) (i : ℤ) i₀ h n hh_ge1 hhn hpin_1 p hp)
    have hB3 : eLpNorm F3 (ENNReal.ofReal p) P ≤
        ENNReal.ofReal ((2 * Ctan * Cquad) * p * (n : ℝ) ^ (1 / 3 : ℝ)) := by
      have hmeas_g3 : Measurable (fun q : (Stationary.Layer × Noise) × LAT02.LayerPath h =>
          Ctan * ((q.2.landing (i : ℤ) : ℝ) - ρ * (m : ℝ)) ^ 2 / (m : ℝ)) :=
        (Measurable.of_discrete (f := fun π : LAT02.LayerPath h =>
          Ctan * ((π.landing (i : ℤ) : ℝ) - ρ * (m : ℝ)) ^ 2 / (m : ℝ))).comp measurable_snd
      have hjen3 := eLpNorm_integral_kernel_le_compProd (P := P) κ hmeas_g3
        (fun _ => by positivity) hp
      have hsmul : (fun q : (Stationary.Layer × Noise) × LAT02.LayerPath h =>
          Ctan * ((q.2.landing (i : ℤ) : ℝ) - ρ * (m : ℝ)) ^ 2 / (m : ℝ)) =
          (Ctan / (m : ℝ)) • (fun q => ((q.2.landing (i : ℤ) : ℝ) - ((i : ℝ) - b.velocity s * (h : ℝ))) ^ 2) := by
        funext q; simp only [Pi.smul_apply, smul_eq_mul, hcenter_eq]; ring
      rw [hsmul, eLpNorm_const_smul] at hjen3
      have hq3 := hquad s hs_mem e (m : ℤ) (i : ℤ) h hh_ge1 p hp
      have hm_Rpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hm_ge1)
      have hsc : ‖Ctan / (m : ℝ)‖ₑ = ENNReal.ofReal (Ctan / (m : ℝ)) := by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (div_pos hCtan hm_Rpos)]
      refine hjen3.trans ?_
      rw [hsc]
      refine (mul_le_mul_of_nonneg_left hq3 zero_le).trans ?_
      rw [← ENNReal.ofReal_mul (div_pos hCtan hm_Rpos).le]
      apply ENNReal.ofReal_le_ofReal
      have hh43 : (h : ℝ) ^ (4 / 3 : ℝ) ≤ (n : ℝ) ^ (4 / 3 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg h) (Nat.cast_le.mpr hhn) (by norm_num)
      have hn43 : (n : ℝ) ^ (4 / 3 : ℝ) / (n : ℝ) = (n : ℝ) ^ (1 / 3 : ℝ) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hn_pos]; norm_num
      calc
        Ctan / (m : ℝ) * (Cquad * p * (h : ℝ) ^ (4 / 3 : ℝ))
          ≤ Ctan / ((n : ℝ) / 2) * (Cquad * p * (n : ℝ) ^ (4 / 3 : ℝ)) :=
            mul_le_mul (div_le_div_of_nonneg_left hCtan.le (half_pos hn_pos) hm_ge_half)
              (mul_le_mul_of_nonneg_left hh43 (by positivity)) (by positivity) (by positivity)
        _ = (2 * Ctan * Cquad) * p * ((n : ℝ) ^ (4 / 3 : ℝ) / (n : ℝ)) := by ring
        _ = (2 * Ctan * Cquad) * p * (n : ℝ) ^ (1 / 3 : ℝ) := by rw [hn43]
    have hB4 : eLpNorm F4 (ENNReal.ofReal p) P ≤
        ENNReal.ofReal ((∫ w, (lowerMoment J e p w) ^ p ∂μ) ^ (1 / p)) :=
      lower_recursive_term_lp J lam e hact hp
    -- Assemble via Minkowski on `P` and pull back `eLpNorm` to `e.law`.
    have hmp_snd : MeasurePreserving Prod.snd P (e.law : Measure Noise) := measurePreserving_snd
    have hpull : eLpNorm (lowerExcess J i j) (ENNReal.ofReal p) (e.law : Measure Noise) =
        eLpNorm (lowerExcess J i j ∘ Prod.snd) (ENNReal.ofReal p) P :=
      (eLpNorm_comp_measurePreserving (measurable_lowerExcess J i j).aestronglyMeasurable hmp_snd).symm
    have htot : eLpNorm (lowerExcess J i j) (ENNReal.ofReal p) (e.law : Measure Noise) ≤
        ENNReal.ofReal (C * p * (n : ℝ) ^ (1 / 3 : ℝ) +
          (∫ w, (lowerMoment J e p w) ^ p ∂μ) ^ (1 / p)) := by
      rw [hpull]
      have h1 := eLpNorm_mono_ae_real (p := ENNReal.ofReal p)
        ((measurable_lowerExcess J i j).comp measurable_snd).aestronglyMeasurable hdom_ae
      have h2 : eLpNorm (((F1 + F2) + F3) + F4) (ENNReal.ofReal p) P ≤
          ((eLpNorm F1 (ENNReal.ofReal p) P + eLpNorm F2 (ENNReal.ofReal p) P) +
            eLpNorm F3 (ENNReal.ofReal p) P) + eLpNorm F4 (ENNReal.ofReal p) P :=
        (eLpNorm_add_le (μ := P) (f := (F1 + F2) + F3) (g := F4) hp_enn).trans
          (add_le_add
            ((eLpNorm_add_le (μ := P) (f := F1 + F2) (g := F3) hp_enn).trans
              (add_le_add (eLpNorm_add_le (μ := P) (f := F1) (g := F2) hp_enn) le_rfl))
            le_rfl)
      have h3 := add_le_add (add_le_add (add_le_add hB1 hB2) hB3) hB4
      refine ((h1.trans h2).trans h3).trans_eq ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity)
          (Real.rpow_nonneg (integral_nonneg fun w => Real.rpow_nonneg (lowerMoment_nonneg J e p w) p) _)]
      congr 1
      dsimp [C]
      ring
    rw [hmem_z.2.2] at htot
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (by positivity)
      (Real.rpow_nonneg (integral_nonneg fun w => Real.rpow_nonneg (lowerMoment_nonneg J e p w) p) _))).mp htot

end KSZ.Work.LAT07

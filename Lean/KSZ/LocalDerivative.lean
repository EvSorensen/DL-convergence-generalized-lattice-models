import KSZ.LocalTransform
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Differentiation of the finite one-site transform

Exponential moments of the sum of the three absolute observations give
a common integrable majorant on each bounded set of slopes. The formulas
below hold before passage to a limit and allow the site law to depend on
the localization radius.
-/

open MeasureTheory Metric Filter
open scoped Topology
noncomputable section
namespace KSZ

def SlopeMoments (P : ProbabilityMeasure SlopeSample) : Prop :=
  ∀ c : ℝ, Integrable (fun s : SlopeSample =>
    Real.exp (c * (|s.1| + |s.2.1| + |s.2.2|))) (P : Measure SlopeSample)

namespace SlopeMoments
variable {P : ProbabilityMeasure SlopeSample}

private def size (s : SlopeSample) := |s.1| + |s.2.1| + |s.2.2|

private theorem exp_bound {p q : ℂ} {A : ℝ} (hp : ‖p‖ ≤ A) (hq : ‖q‖ ≤ A)
    (R : ℝ) (s : SlopeSample) :
    ‖tiltWeight R p q s‖ ≤ Real.exp (A * size s + |R| * A^2) := by
  have hA := (norm_nonneg p).trans hp
  unfold tiltWeight
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  apply (Complex.re_le_norm _).trans
  apply (norm_add_le _ _).trans
  have h₁ : ‖(p*s.1 + q*s.2.1)/2‖ ≤ (A*|s.1| + A*|s.2.1|)/2 := by
    rw [norm_div,Complex.norm_ofNat]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
    gcongr
  have h₂ : ‖(R:ℂ)*(p^2 + q^2)/4‖ ≤ |R| * (A^2 + A^2)/4 := by
    rw [norm_div,Complex.norm_ofNat,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply (norm_add_le _ _).trans
    rw [norm_pow,norm_pow]
    gcongr
  have h₃ : ‖(p-q)*s.2.2/2‖ ≤ (A+A)*|s.2.2| / 2 := by
    rw [norm_div,Complex.norm_ofNat,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have ht := (norm_sub_le p q).trans (add_le_add hp hq)
    gcongr
  apply (add_le_add ((norm_sub_le _ _).trans (add_le_add h₁ h₂)) h₃).trans
  unfold size
  linarith [mul_nonneg hA (abs_nonneg s.1),mul_nonneg hA (abs_nonneg s.2.1),
    mul_nonneg (abs_nonneg R) (sq_nonneg A)]

private theorem exp_int (h : SlopeMoments P) (a b : ℝ) :
    Integrable (fun s => Real.exp (a * size s + b)) (P : Measure SlopeSample) := by
  simp_rw [Real.exp_add]
  exact (h a).mul_const _

theorem integrable (h : SlopeMoments P) (R : ℝ) (p q : ℂ) :
    Integrable (tiltWeight R p q) (P : Measure SlopeSample) := by
  let A := max ‖p‖ ‖q‖
  exact (h.exp_int A (|R| * A^2)).mono' (tiltWeight_meas _ _ _).aestronglyMeasurable
    (ae_of_all _ (exp_bound (le_max_left _ _) (le_max_right _ _) R))

private theorem derivative_bound {p q : ℂ} {A : ℝ} (hp : ‖p‖ ≤ A) (hq : ‖q‖ ≤ A)
    (R : ℝ) (s : SlopeSample) (v : ℂ) (hv : ‖v‖ ≤ size s + |R| * A) :
    ‖tiltWeight R p q s * v‖ ≤
      Real.exp ((A+1) * size s + (|R| * A^2 + |R| * A)) := by
  rw [norm_mul,show (A+1) * size s + (|R| * A^2 + |R| * A) =
    A * size s + |R| * A^2 + (size s + |R| * A) by ring, Real.exp_add]
  exact mul_le_mul (exp_bound hp hq R s)
    (hv.trans (by linarith [Real.add_one_le_exp (size s + |R| * A)]))
    (norm_nonneg _) (Real.exp_pos _).le

private theorem factor_bound {z : ℂ} {A : ℝ} (hz : ‖z‖ ≤ A) (R a b : ℝ) :
    ‖((a:ℂ) - (R:ℂ)*z + (b:ℂ))/2‖ ≤ |a| + |b| + |R| * A := by
  have hA := (norm_nonneg z).trans hz
  rw [norm_div,Complex.norm_ofNat]
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_sub_le _ _) le_rfl).trans
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs]
  linarith [mul_le_mul_of_nonneg_left hz (abs_nonneg R),abs_nonneg a,abs_nonneg b,
    mul_nonneg (abs_nonneg R) hA]

private theorem partial₁ (R : ℝ) (p q : ℂ) (s : SlopeSample) :
    HasDerivAt (fun z => tiltWeight R z q s)
      (tiltWeight R p q s * ((s.1 - (R:ℂ)*p + s.2.2)/2)) p := by
  unfold tiltWeight
  apply HasDerivAt.cexp
  have hd := hasDerivAt_id' p
  convert ((((hd.mul_const (s.1:ℂ)).add_const (q*s.2.1)).div_const 2).sub
    ((((hd.fun_pow 2).add_const (q^2)).const_mul (R:ℂ)).div_const 4)).add
    (((hd.sub_const q).mul_const (s.2.2:ℂ)).div_const 2) using 1
  norm_num
  ring

private theorem partial₂ (R : ℝ) (p q : ℂ) (s : SlopeSample) :
    HasDerivAt (fun z => tiltWeight R p z s)
      (tiltWeight R p q s * ((s.2.1 - (R:ℂ)*q - s.2.2)/2)) q := by
  unfold tiltWeight
  apply HasDerivAt.cexp
  have hd := hasDerivAt_id' q
  convert ((((hd.mul_const (s.2.1:ℂ)).const_add (p*s.1)).div_const 2).sub
    ((((hd.fun_pow 2).const_add (p^2)).const_mul (R:ℂ)).div_const 4)).add
    (((hd.const_sub p).mul_const (s.2.2:ℂ)).div_const 2) using 1
  norm_num
  ring

theorem first_deriv (h : SlopeMoments P) (R : ℝ) (p q : ℂ) :
    Integrable (fun s => tiltWeight R p q s * ((s.1 - (R:ℂ)*p + s.2.2)/2))
      (P : Measure SlopeSample) ∧
    HasDerivAt (fun z => localTransform R P z q)
      (∫ s, tiltWeight R p q s * ((s.1 - (R:ℂ)*p + s.2.2)/2) ∂(P : Measure SlopeSample)) p := by
  let A := ‖p‖ + ‖q‖ + 1
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z => tiltWeight R z q)
    (F' := fun z s => tiltWeight R z q s * ((s.1 - (R:ℂ)*z + s.2.2)/2))
    (ball_mem_nhds p (by norm_num : (0:ℝ) < 1))
    (Eventually.of_forall (fun _ => (tiltWeight_meas _ _ _).aestronglyMeasurable))
    (h.integrable R p q) ?_ ?_ (h.exp_int (A+1) (|R| * A^2 + |R| * A))
    (ae_of_all _ (fun s z _ => partial₁ R z q s))
  · exact ((tiltWeight_meas _ _ _).mul (by fun_prop)).aestronglyMeasurable
  · apply ae_of_all
    intro s z hz
    have hp : ‖z‖ ≤ A := by
      unfold A
      have he := dist_triangle z p 0
      rw [dist_zero_right,dist_zero_right] at he
      linarith [mem_ball.mp hz,norm_nonneg q]
    have hq : ‖q‖ ≤ A := by unfold A; linarith [norm_nonneg p]
    apply derivative_bound hp hq
    apply (factor_bound hp R s.1 s.2.2).trans
    unfold size
    linarith [abs_nonneg s.2.1]

theorem second_deriv (h : SlopeMoments P) (R : ℝ) (p q : ℂ) :
    Integrable (fun s => tiltWeight R p q s * ((s.2.1 - (R:ℂ)*q - s.2.2)/2))
      (P : Measure SlopeSample) ∧
    HasDerivAt (localTransform R P p)
      (∫ s, tiltWeight R p q s * ((s.2.1 - (R:ℂ)*q - s.2.2)/2) ∂(P : Measure SlopeSample)) q := by
  let A := ‖p‖ + ‖q‖ + 1
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := tiltWeight R p)
    (F' := fun z s => tiltWeight R p z s * ((s.2.1 - (R:ℂ)*z - s.2.2)/2))
    (ball_mem_nhds q (by norm_num : (0:ℝ) < 1))
    (Eventually.of_forall (fun _ => (tiltWeight_meas _ _ _).aestronglyMeasurable))
    (h.integrable R p q) ?_ ?_ (h.exp_int (A+1) (|R| * A^2 + |R| * A))
    (ae_of_all _ (fun s z _ => partial₂ R p z s))
  · exact ((tiltWeight_meas _ _ _).mul (by fun_prop)).aestronglyMeasurable
  · apply ae_of_all
    intro s z hz
    have hq : ‖z‖ ≤ A := by
      unfold A
      have he := dist_triangle z q 0
      rw [dist_zero_right,dist_zero_right] at he
      linarith [mem_ball.mp hz,norm_nonneg p]
    have hp : ‖p‖ ≤ A := by unfold A; linarith [norm_nonneg q]
    apply derivative_bound hp hq
    have hb := factor_bound hq R s.2.1 (-s.2.2)
    rw [Complex.ofReal_neg,← sub_eq_add_neg,abs_neg] at hb
    apply hb.trans
    unfold size
    linarith [abs_nonneg s.1]

theorem first (h : SlopeMoments P) (R : ℝ) (q : ℂ) :
    Differentiable ℂ (fun p => localTransform R P p q) :=
  fun p => (h.first_deriv R p q).2.differentiableAt

theorem second (h : SlopeMoments P) (R : ℝ) (p : ℂ) :
    Differentiable ℂ (localTransform R P p) :=
  fun q => (h.second_deriv R p q).2.differentiableAt

theorem diagonal (h : SlopeMoments P) (R m : ℝ) :
    deriv (fun z => localTransform R P z m) (m:ℂ) =
      ∫ s, tiltWeight R m m s * ((s.1 - (R:ℂ)*m + s.2.2)/2) ∂(P : Measure SlopeSample) :=
  (h.first_deriv R m m).2.deriv

/-- For two independent centered Gaussian increments of variance `2*R`,
the real normalizing exponential has expectation one. Differentiating
this identity with the height change set to zero removes the contribution
from the first increment. -/
theorem diagonal_cancel (h : SlopeMoments P) (R m : ℝ)
    (hn : ∀ p q : ℝ, (∫ s, tiltWeight R p q (s.1,s.2.1,0)
      ∂(P : Measure SlopeSample)) = 1) :
    deriv (fun z => localTransform R P z m) (m:ℂ) =
      (∫ s, tiltWeight R m m s * (s.2.2:ℂ) ∂(P : Measure SlopeSample)) / 2 := by
  let f : SlopeSample → SlopeSample := fun s => (s.1,s.2.1,0)
  have hf : Measurable f := by unfold f; fun_prop
  have hm : SlopeMoments (P.map f) := by
    intro c
    rw [ProbabilityMeasure.toMeasure_map]
    apply (integrable_map_measure (by fun_prop) hf.aemeasurable).mpr
    apply (h |c|).mono' (by unfold f; fun_prop)
    apply ae_of_all
    intro s
    simp only [Function.comp_apply,f,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
      abs_zero,add_zero,Real.exp_le_exp]
    exact (mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) (abs_nonneg _))
  have hn' (p : ℝ) : localTransform R (P.map f) p m = 1 := by
    rw [localTransform,ProbabilityMeasure.toMeasure_map,
      integral_map hf.aemeasurable (tiltWeight_meas _ _ _).aestronglyMeasurable]
    exact hn p m
  let D : SlopeSample → ℂ := fun s =>
    tiltWeight R m m s * ((s.1 - (R:ℂ)*m + s.2.2)/2)
  have hd : Integrable D (P : Measure SlopeSample) := (h.first_deriv R m m).1
  obtain ⟨hi,hd'⟩ := hm.first_deriv R m m
  have hzero : (∫ s, D s ∂((P.map f) : Measure SlopeSample)) = 0 := by
    have H := hd'.comp_ofReal
    have he : (fun x : ℝ => localTransform R (P.map f) x m) = fun _ => 1 := funext hn'
    rw [he] at H
    exact H.unique (hasDerivAt_const m (1:ℂ))
  change Integrable D ((P : Measure SlopeSample).map f) at hi
  rw [ProbabilityMeasure.toMeasure_map,integral_map hf.aemeasurable
    hi.aestronglyMeasurable] at hzero
  change (∫ s, (D ∘ f) s ∂(P : Measure SlopeSample)) = 0 at hzero
  have hid : Integrable (D ∘ f) (P : Measure SlopeSample) := hi.comp_measurable hf
  rw [h.diagonal]
  change (∫ s, D s ∂(P : Measure SlopeSample)) = _
  rw [← sub_zero (∫ s, D s ∂(P : Measure SlopeSample)),← hzero,
    ← integral_sub hd hid,← integral_div]
  apply integral_congr_ae
  filter_upwards with s
  simp only [D,f,Function.comp_apply,tiltWeight,sub_self,zero_mul,zero_div,add_zero,
    Complex.ofReal_zero]
  ring

end SlopeMoments
end KSZ


import KSZ.Scales
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# The exponential point-source rule

A fresh uniform mark supplies one exponential of rate one, also on
both edges. The starting vertex has weight zero.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace KSZ.Model.Exponential

/-- Exponential law with rate parameter `r` on the positive half-line. -/
def expMeasure (r : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity (fun x => ENNReal.ofReal (r * Real.exp (-r*x)))

private theorem density_integral {r : ℝ} (hr : 0 < r) (t : ℝ) :
    (∫⁻ x : ℝ in Ioi t, ENNReal.ofReal (r * Real.exp (-r*x))) =
      ENNReal.ofReal (Real.exp (-(r*t))) := by
  have hi := Integrable.const_mul (exp_neg_integrableOn_Ioi t hr) r
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun x => (mul_pos hr (Real.exp_pos _)).le),
    integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr hr),
    neg_div_neg_eq,mul_div_cancel₀ _ hr.ne',neg_mul]

theorem exp_probability {r : ℝ} (hr : 0 < r) : IsProbabilityMeasure (expMeasure r) where
  measure_univ := by
    rw [expMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      density_integral hr,mul_zero,neg_zero,Real.exp_zero,ENNReal.ofReal_one]

theorem exp_Ioi {r : ℝ} (hr : 0 < r) (t : ℝ) :
    expMeasure r (Ioi t) = ENNReal.ofReal (Real.exp (-(r * max t 0))) := by
  rw [expMeasure,withDensity_apply _ measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
    Ioi_inter_Ioi]
  exact density_integral hr _

theorem exp_Iic {r : ℝ} (hr : 0 < r) (t : ℝ) :
    expMeasure r (Iic t) = ENNReal.ofReal (1 - Real.exp (-(r*t))) := by
  let := exp_probability hr
  rw [← compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top _ _),
    measure_univ,exp_Ioi hr]
  rcases le_total t 0 with h | h
  · rw [max_eq_right h, mul_zero, neg_zero, Real.exp_zero, ENNReal.ofReal_one,
      tsub_self,eq_comm,ENNReal.ofReal_eq_zero,sub_nonpos,Real.one_le_exp_iff]
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hr.le h)
  · rw [max_eq_left h, ENNReal.ofReal_sub _ (Real.exp_pos _).le, ENNReal.ofReal_one]

def mark (u : ℝ) : ℝ := -Real.log (1-u)

theorem mark_meas : Measurable mark :=
  (measurable_const.sub measurable_id).log.neg

theorem mark_mono : MonotoneOn mark (Ioo 0 1) := by
  intro u hu v hv huv
  exact neg_le_neg (Real.log_le_log (sub_pos.mpr hv.2) (sub_le_sub_left huv _))

theorem mark_nonneg {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) : 0 ≤ mark u :=
  neg_nonneg.mpr (Real.log_nonpos (sub_nonneg.mpr hu.2.le) (sub_le_self _ hu.1.le))

theorem mark_law : Boundary.uniform.map mark = expMeasure 1 := by
  have : IsFiniteMeasure Boundary.uniform := by unfold Boundary.uniform; infer_instance
  apply Measure.ext_of_Iic
  intro t
  rw [Measure.map_apply mark_meas measurableSet_Iic, Boundary.uniform,
    Measure.restrict_apply (measurableSet_Iic.preimage mark_meas), exp_Iic one_pos,one_mul]
  have he : mark ⁻¹' Iic t ∩ Ioo 0 1 = Ioc 0 (1 - Real.exp (-t)) := by
    ext x
    change (-Real.log (1-x) ≤ t ∧ 0 < x ∧ x < 1) ↔ 0 < x ∧ x ≤ 1 - Real.exp (-t)
    constructor
    · rintro ⟨h,hx,hx'⟩
      have hh := (Real.le_log_iff_exp_le (sub_pos.mpr hx')).mp (show -t ≤ Real.log (1-x) by linarith)
      exact ⟨hx,by linarith⟩
    · rintro ⟨hx,h⟩
      have hx' : 0 < 1-x := by linarith [Real.exp_pos (-t)]
      have hh := (Real.le_log_iff_exp_le hx').mpr (show Real.exp (-t) ≤ 1-x by linarith)
      exact ⟨by linarith,hx,by linarith⟩
  rw [he, Real.volume_Ioc,sub_zero]

theorem bulk_independent (e : Environment) :
    iIndepFun (fun p : Site => fun ω : Noise => mark (ω p)) (e.law : Measure Noise) :=
  e.independent.comp (fun _ => mark) (fun _ => mark_meas)

theorem bulk_law (e : Environment) (p : Site) :
    (e.law : Measure Noise).map (fun ω => mark (ω p)) = expMeasure 1 := by
  rw [← Function.comp_def, ← Measure.map_map mark_meas (measurable_pi_apply p),
    e.uniform, ← mark_law]
  rfl

def rule : Rule where
  θ := fun u v => mark u + max v 0
  a := mark
  b := mark
  hθ := (mark_meas.comp measurable_fst).add (measurable_snd.max measurable_const)
  ha := mark_meas
  hb := mark_meas

theorem update (u h g : ℝ) : h + rule.θ u (g-h) = max h g + mark u := by
  change h + (mark u + max (g-h) 0) = _
  rcases le_total g h with hl | hl
  · rw [max_eq_left hl,max_eq_right (sub_nonpos.mpr hl),add_zero]
  · rw [max_eq_right hl,max_eq_left (sub_nonneg.mpr hl)]
    ring

/-- Exact LPP recursion with the fresh site included at each positive step. -/
theorem step (ω : Noise) (p : Site) (n i : ℕ) :
    height rule ω p (n+1) i =
      (if i = 0 then height rule ω p n 0
       else if i = n+1 then height rule ω p n n
       else max (height rule ω p n (i-1)) (height rule ω p n i)) +
      mark (ω (p.1 + i,p.2 + ((n+1 : ℕ) : ℤ) - i)) := by
  rw [height]
  dsimp only
  split_ifs
  · rfl
  · rfl
  · exact update _ _ _

end KSZ.Model.Exponential


import KSZ.Quantile
import KSZ.Residual

/-!
# Averaging the quantiles

Integrability on the full support allows the bound on the slope and
the convexity inequality to pass through the average over the mark.
Both conclusions therefore hold at the endpoints of the support as well.
-/

open MeasureTheory
noncomputable section
namespace KSZ.Model.Boundary

variable {b : Boundary} {r : Rule} {v w : ℝ}

local instance : IsProbabilityMeasure uniform where
  measure_univ := by
    rw [uniform, Measure.restrict_apply_univ, Real.volume_Ioo]
    simp

private theorem mark_mem : ∀ᵐ u ∂uniform, u ∈ Set.Ioo (0 : ℝ) 1 :=
  ae_restrict_mem measurableSet_Ioo

/-- Average conditional first coordinate at a given difference. -/
def average (r : Rule) (v : ℝ) : ℝ := ∫ u, r.θ u v ∂uniform

theorem PC.residual_eq (h : b.PC r) {v : ℝ} (hv : v ∈ b.I) :
    b.residual r v = (average r v - meanOf b.μ) / b.A +
      (average r v - v - meanOf b.ν) / b.B := by
  have hi := b.theta_integrable h v hv
  have hj : Integrable (fun u => r.θ u v - v) uniform := hi.sub (integrable_const v)
  have hμ : Integrable (fun u => r.θ u v - meanOf b.μ) uniform :=
    hi.sub (integrable_const _)
  have hν : Integrable (fun u => r.θ u v - v - meanOf b.ν) uniform :=
    hj.sub (integrable_const _)
  unfold residual average
  rw [integral_add (hμ.div_const _) (hν.div_const _), integral_div, integral_div,
    integral_sub hi (integrable_const _), integral_sub hj (integrable_const _),
    integral_sub hi (integrable_const _)]
  simp

theorem PC.average_monoLip (h : b.PC r) (hv : v ∈ b.I) (hw : w ∈ b.I) (hvw : v ≤ w) :
    0 ≤ average r w - average r v ∧ average r w - average r v ≤ w - v := by
  have hi := b.theta_integrable h v hv
  have hj := b.theta_integrable h w hw
  unfold average
  rw [← integral_sub hj hi]
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [mark_mem] with u hu using (h.monoLip u hu v hv w hw hvw).1
  · have hle : (∫ u, r.θ u w - r.θ u v ∂uniform) ≤ ∫ _u, w - v ∂uniform := by
      apply integral_mono_ae (hj.sub hi) (integrable_const _)
      filter_upwards [mark_mem] with u hu using (h.monoLip u hu v hv w hw hvw).2
    simpa using hle

theorem PC.average_lipschitz (h : b.PC r) : LipschitzOnWith 1 (average r) b.I := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  rcases le_total x y with hle | hle
  · obtain ⟨ha, hd⟩ := h.average_monoLip hx hy hle
    rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg ha, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hd
  · obtain ⟨ha, hd⟩ := h.average_monoLip hy hx hle
    rw [abs_of_nonneg ha, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hd

theorem PC.average_convex (h : b.PC r) : ConvexOn ℝ b.I (average r) := by
  have hc : Convex ℝ b.I := h.interval.convex
  refine ⟨hc, ?_⟩
  intro x hx y hy a d ha hd had
  have hm := hc hx hy ha hd had
  have hi := (b.theta_integrable h x hx).const_mul a
  have hj := (b.theta_integrable h y hy).const_mul d
  simp only [smul_eq_mul, average]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add hi hj]
  apply integral_mono_ae (b.theta_integrable h _ hm) (hi.add hj)
  filter_upwards [mark_mem] with u hu using (h.convexOn hu).2 hx hy ha hd had

theorem PC.residual_continuous (h : b.PC r) : ContinuousOn (b.residual r) b.I := by
  have ha := h.average_lipschitz.continuousOn
  have hc : ContinuousOn (fun v => (average r v - meanOf b.μ) / b.A +
      (average r v - v - meanOf b.ν) / b.B) b.I :=
    ((ha.sub continuousOn_const).div_const _).add
      (((ha.sub continuousOn_id).sub continuousOn_const).div_const _)
  exact hc.congr (fun _ hv => h.residual_eq hv)

theorem PC.residual_convex (h : b.PC r) : ConvexOn ℝ b.I (b.residual r) := by
  have hc := h.average_convex
  refine ⟨hc.1, ?_⟩
  intro x hx y hy a d ha hd had
  rw [h.residual_eq (hc.1 hx hy ha hd had), h.residual_eq hx, h.residual_eq hy]
  have hle := hc.2 hx hy ha hd had
  simp only [smul_eq_mul] at hle ⊢
  have hA : 0 ≤ b.A := b.hA.le
  have hB : 0 ≤ b.B := b.hB.le
  refine (add_le_add (div_le_div_of_nonneg_right (sub_le_sub_right hle _) hA)
    (div_le_div_of_nonneg_right (sub_le_sub_right (sub_le_sub_right hle _) _)
      hB)).trans_eq ?_
  linear_combination (meanOf b.μ / b.A + meanOf b.ν / b.B) * had

end KSZ.Model.Boundary


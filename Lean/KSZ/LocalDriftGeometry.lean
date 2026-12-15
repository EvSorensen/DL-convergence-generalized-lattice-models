import KSZ.BrownianIncrements
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Localizing the wedge drift

The perturbation is the drift −|y| on [x−a,x+a], continued constantly
to the two complementary rays and pinned at the origin. Its covariance
representation needs only the two end values and the projection of the
origin onto the interval.
-/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace KSZ.LocalDrift

variable {x a y z : ℝ} {W : ProfileLaw}

def clip (x a y : ℝ) := min (max y (x-a)) (x+a)

theorem clip_mem (x : ℝ) (ha : 0 ≤ a) (y : ℝ) : clip x a y ∈ Icc (x-a) (x+a) :=
  ⟨le_min (le_max_right _ _) (by linarith), min_le_right _ _⟩

theorem clip_eq (hy : y ∈ Icc (x-a) (x+a)) : clip x a y = y := by
  rw [clip, max_eq_left hy.1, min_eq_left hy.2]

def g (x a : ℝ) : Profile :=
  ⟨fun y => |clip x a 0| - |clip x a y|, by unfold clip; fun_prop⟩

@[simp] theorem g_zero (x a : ℝ) : g x a 0 = 0 := sub_self _

theorem g_eq (hy : y ∈ Icc (x-a) (x+a)) : g x a y = |clip x a 0| - |y| := by
  simp only [g, ContinuousMap.coe_mk, clip_eq hy]

theorem g_increment (x a y z : ℝ) : g x a y - g x a z ≤ |y-z| := by
  have hl : LipschitzWith 1 (clip x a) := (LipschitzWith.id.max_const _).min_const _
  have he := hl.dist_le_mul z y
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, abs_sub_comm z y] at he
  change |clip x a 0| - |clip x a y| - (|clip x a 0| - |clip x a z|) ≤ _
  rw [sub_sub_sub_cancel_left]
  exact (abs_sub_abs_le_abs_sub _ _).trans he

def shift (x a : ℝ) (B : Profile) : Profile := B + g x a

theorem shift_meas (x a : ℝ) : Measurable (shift x a) :=
  ContinuousMap.measurable_iff_eval.mpr fun y =>
    (ContinuousMap.measurable_eval y).add measurable_const

/-- Replace a global wedge and its additive constant by the local pinned wedge. -/
def remove (x a c : ℝ) (f : Profile) : Profile :=
  ⟨fun y => f y + |y| - c + g x a y, by fun_prop⟩

theorem remove_meas (x a c : ℝ) : Measurable (remove x a c) :=
  ContinuousMap.measurable_iff_eval.mpr fun y =>
    (((ContinuousMap.measurable_eval y).add measurable_const).sub measurable_const).add
      measurable_const

theorem remove_drift (x a c : ℝ) (B : Profile) : remove x a c (drift c B) = shift x a B := by
  ext y
  change B y - |y| + c + |y| - c + g x a y = B y + g x a y
  ring

theorem remove_eq (c : ℝ) (f : Profile) (hy : y ∈ Icc (x-a) (x+a)) :
    remove x a c f y = f y + (|clip x a 0| - c) := by
  change f y + |y| - c + g x a y = _
  rw [g_eq hy]
  ring

theorem remove_increment (c : ℝ) (f : Profile)
    (hy : y ∈ Icc (x-a) (x+a)) (hz : z ∈ Icc (x-a) (x+a)) :
    remove x a c f y - remove x a c f z = f y - f z := by
  rw [remove_eq _ _ hy, remove_eq _ _ hz, add_sub_add_right_eq_sub]

/-- The difference of the two increments on the pieces where the wedge
has slopes +1 and −1, divided by the Brownian variance rate. -/
def Z (x a : ℝ) (B : Profile) : ℝ :=
  (2:ℝ)⁻¹ * ((B (clip x a 0) - B (x-a)) - (B (x+a) - B (clip x a 0)))

theorem Z_meas (x a : ℝ) : Measurable (Z x a) :=
  measurable_const.mul (((ContinuousMap.measurable_eval _).sub
    (ContinuousMap.measurable_eval _)).sub
    ((ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)))

private theorem clip_abs (hy : y ∈ Icc (x-a) (x+a)) :
    |clip x a 0 - y| = |y| - |clip x a 0| := by
  rcases le_total 0 (x-a) with hl | hl
  · have h : clip x a 0 = x-a := by
      rw [clip, max_eq_right hl, min_eq_left (hy.1.trans hy.2)]
    rw [h, abs_of_nonpos (sub_nonpos.mpr hy.1), abs_of_nonneg (hl.trans hy.1),
      abs_of_nonneg hl]
    ring
  · rcases le_total (x+a) 0 with hr | hr
    · have h : clip x a 0 = x+a := by rw [clip, max_eq_left hl, min_eq_right hr]
      rw [h, abs_of_nonneg (sub_nonneg.mpr hy.2), abs_of_nonpos (hy.2.trans hr),
        abs_of_nonpos hr]
      ring
    · rw [clip_eq (show (0:ℝ) ∈ Icc (x-a) (x+a) from ⟨hl,hr⟩)]
      simp

private theorem identity (x : ℝ) (ha : 0 ≤ a) (y : ℝ) :
    (|(x-a)-y| + |(x+a)-y|)/2 - |clip x a 0-y| = a + g x a y := by
  have hc := clip_mem x ha 0
  have hl : x-a ≤ x+a := by linarith
  rcases le_total y (x-a) with hy | hy
  · have h : clip x a y = x-a := by rw [clip,max_eq_right hy,min_eq_left hl]
    rw [abs_of_nonneg (sub_nonneg.mpr hy), abs_of_nonneg (sub_nonneg.mpr (hy.trans hl)),
      abs_of_nonneg (sub_nonneg.mpr (hy.trans hc.1))]
    have hh := clip_abs (left_mem_Icc.mpr hl)
    rw [abs_of_nonneg (sub_nonneg.mpr hc.1)] at hh
    simp only [g, ContinuousMap.coe_mk, h]
    linarith
  · rcases le_total (x+a) y with hz | hz
    · have h : clip x a y = x+a := by rw [clip,max_eq_left hy,min_eq_right hz]
      rw [abs_of_nonpos (sub_nonpos.mpr hy), abs_of_nonpos (sub_nonpos.mpr hz),
        abs_of_nonpos (sub_nonpos.mpr (hc.2.trans hz))]
      have hh := clip_abs (right_mem_Icc.mpr hl)
      rw [abs_of_nonpos (sub_nonpos.mpr hc.2)] at hh
      simp only [g, ContinuousMap.coe_mk, h]
      linarith
    · have h : y ∈ Icc (x-a) (x+a) := ⟨hy,hz⟩
      rw [abs_of_nonpos (sub_nonpos.mpr hy), abs_of_nonneg (sub_nonneg.mpr hz),
        clip_abs h, g_eq h]
      ring

theorem cov (hw : TwoSided W) (x : ℝ) (ha : 0 ≤ a) (y : ℝ) :
    covariance (Z x a) (fun w : Profile => w y) (W : Measure Profile) = g x a y := by
  have h (t : ℝ) := (hw.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have hi (s t : ℝ) : MemLp (fun w : Profile => w s - w t) 2 (W : Measure Profile) :=
    (h s).sub (h t)
  unfold Z
  rw [covariance_const_mul_left, covariance_fun_sub_left (hi _ _) (hi _ _) (h y),
    covariance_fun_sub_left (h _) (h _) (h _), covariance_fun_sub_left (h _) (h _) (h _)]
  simp only [hw.covariance_eval]
  have hz := identity x ha 0
  simp only [sub_zero, g_zero, add_zero] at hz
  linarith only [hz, identity x ha y]

theorem Z_var (hw : TwoSided W) (x : ℝ) (ha : 0 ≤ a) :
    variance (Z x a) (W : Measure Profile) = a := by
  have h (t : ℝ) := (hw.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have hi (s t : ℝ) : MemLp (fun w : Profile => w s - w t) 2 (W : Measure Profile) :=
    (h s).sub (h t)
  have hX : MemLp (Z x a) 2 (W : Measure Profile) :=
    ((hi _ _).sub (hi _ _)).const_mul _
  rw [← covariance_self (Z_meas x a).aemeasurable]
  change covariance (Z x a) (fun B : Profile =>
    (2:ℝ)⁻¹ * ((B (clip x a 0) - B (x-a)) - (B (x+a) - B (clip x a 0)))) _ = _
  rw [covariance_const_mul_right, covariance_fun_sub_right hX (hi _ _) (hi _ _),
    covariance_fun_sub_right hX (h _) (h _), covariance_fun_sub_right hX (h _) (h _)]
  have hl : x-a ≤ x+a := by linarith
  simp only [cov hw x ha, g_eq (left_mem_Icc.mpr hl), g_eq (right_mem_Icc.mpr hl),
    g_eq (clip_mem x ha 0), sub_self]
  have hz := identity x ha 0
  simp only [sub_zero, g_zero, add_zero] at hz
  linarith

end KSZ.LocalDrift


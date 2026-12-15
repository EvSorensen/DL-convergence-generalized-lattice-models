import KSZ.FourierGaussian
import KSZ.StripLaw

/-!
# Gaussian smoothing of the two connectors

The middle vector may have an arbitrary distribution. At fixed endpoint
values the joint test becomes a measurable test of just that vector.
The same transform bound will be used for every such test.
-/
open MeasureTheory Set
noncomputable section
namespace KSZ.Endpoints
open Window

abbrev Middle := ℝ → ℝ
abbrev Residual := ProbabilityMeasure OutputVector

def ends (w : OutputVector) : Plane := (w.1,w.2.2)
def middle (w : OutputVector) : Middle := w.2.1
def join (p : Plane) (z : Middle) : OutputVector := (p.1,z,p.2)

theorem ends_meas : Measurable ends := measurable_fst.prodMk measurable_snd.snd
theorem middle_meas : Measurable middle := measurable_snd.fst
theorem join_meas : Measurable (Function.uncurry join) :=
  measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd)

def sectionTest (g : OutputVector → ℝ) (p : Plane) (z : Middle) := g (join p z)

theorem section_unit {g : OutputVector → ℝ} (hg : UnitTest g) (p : Plane) :
    UnitTest (sectionTest g p) :=
  ⟨hg.meas.comp (join_meas.comp (measurable_const.prodMk measurable_id)),fun _ => hg.range _⟩

def weighted (M : Residual) (v : ℝ) (ψ : Middle → ℝ) (p : Plane) : ℝ :=
  ∫ w, ψ (middle w) * density v (p - ends w) ∂(M : Measure OutputVector)

def smooth (M : Residual) (v : ℝ) (g : OutputVector → ℝ) (p : Plane) : ℝ :=
  weighted M v (sectionTest g p) p

variable {v : ℝ} {g : OutputVector → ℝ}

theorem joint_int (M : Residual) (v : ℝ) (hg : UnitTest g) :
    Integrable (fun a : Plane × OutputVector =>
      g (join a.1 (middle a.2)) * density v (a.1 - ends a.2))
      (volume.prod (M : Measure OutputVector)) := by
  have hm := (measurable_density v).comp (measurable_fst.sub
    (ends_meas.comp (measurable_snd : Measurable (Prod.snd : Plane × OutputVector → _))))
  have hi : Integrable (fun a : Plane × OutputVector => density v (a.1 - ends a.2))
      (volume.prod (M : Measure OutputVector)) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun w => (integrable_density v).comp_sub_right (ends w),?_⟩
    change Integrable (fun w : OutputVector => ∫ p : Plane, ‖density v (p - ends w)‖)
      (M : Measure OutputVector)
    simp only [Real.norm_eq_abs,abs_of_nonneg (density_nonneg _ _),integral_sub_right_eq_self]
    exact integrable_const _
  have hm' := hg.meas.comp (join_meas.comp
    (measurable_fst.prodMk (middle_meas.comp
      (measurable_snd : Measurable (Prod.snd : Plane × OutputVector → _)))))
  refine hi.mono' (hm'.mul hm).aestronglyMeasurable (ae_of_all _ fun a => ?_)
  have h := hg.range (join a.1 (middle a.2))
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg h.1 (density_nonneg _ _))]
  exact mul_le_of_le_one_left (density_nonneg _ _) h.2

theorem smooth_integrable (M : Residual) (v : ℝ) (hg : UnitTest g) :
    Integrable (smooth M v g) := (joint_int M v hg).integral_prod_left

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → OutputVector}

/-- The two endpoint coordinates are obtained by adding independent
centered Gaussians of variance v to the two residual coordinates. -/
def Smooth (P : Measure Ω) (f : Ω → OutputVector) (v : ℝ) (M : Residual) : Prop :=
  ∀ g : OutputVector → ℝ, UnitTest g →
    (∫ w, g (f w) ∂P) =
      ∫ z, ∫ q : Plane, g (join (q + ends z) (middle z)) * density v q
        ∂volume ∂(M : Measure OutputVector)

theorem Smooth.integral {M : Residual} (h : Smooth P f v M) (hg : UnitTest g) :
    (∫ w, g (f w) ∂P) = ∫ p, smooth M v g p := by
  rw [h g hg]
  unfold smooth weighted sectionTest
  rw [integral_integral_swap (f := fun p z =>
    g (join p (middle z)) * density v (p - ends z)) (joint_int M v hg)]
  apply integral_congr_ae
  filter_upwards with z
  rw [← integral_add_right_eq_self
    (fun p => g (join p (middle z)) * density v (p - ends z)) (ends z)]
  simp only [add_sub_cancel_right]

end KSZ.Endpoints

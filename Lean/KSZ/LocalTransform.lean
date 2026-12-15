import KSZ.Ratios
import KSZ.PaperWindow

/-!
# The local transform of the exterior ratios

The three observations at a site are the two adjacent input increments
and the local height change. Each is divided by the height scale. The
left connector uses the right increment and the right connector uses
the left increment.
-/
open MeasureTheory
noncomputable section
namespace KSZ

abbrev SlopeSample := ℝ × ℝ × ℝ

def tiltWeight (R : ℝ) (p q : ℂ) (s : SlopeSample) : ℂ :=
  Complex.exp ((p*s.1 + q*s.2.1)/2 - (R:ℂ)*(p^2+q^2)/4 + (p-q)*s.2.2/2)

def localTransform (R : ℝ) (P : ProbabilityMeasure SlopeSample) (p q : ℂ) :=
  ∫ s, tiltWeight R p q s ∂(P : Measure SlopeSample)

def slopeRadius (δ : ℝ) := (Real.log (1/δ))^2/2

theorem tiltWeight_meas (R : ℝ) (p q : ℂ) : Measurable (tiltWeight R p q) := by
  unfold tiltWeight
  fun_prop

namespace Window
open Endpoints
variable {W : ProfileLaw} {σ : ProbabilityMeasure ℝ} {μ : Law}
variable (d : Window W σ)

def slopeSample (δ x : ℝ) (w : LocalizedSample) : SlopeSample :=
  let ρ := δ ^ (1/3:ℝ)
  ((w.1.1 (d.physical x) - w.1.1 (d.physical (x - d.η/2))) / ρ,
   (w.1.1 (d.physical (x + d.η/2)) - w.1.1 (d.physical x)) / ρ,
   (w.2 (d.physical x) - w.1.1 (d.physical x)) / ρ)

theorem slopeSample_meas (δ x : ℝ) : Measurable (d.slopeSample δ x) := by
  have hm (y : ℝ) : Measurable (fun w : LocalizedSample => w.1.1 (d.physical y)) :=
    (ContinuousMap.measurable_eval _).comp measurable_fst.fst
  have hy : Measurable (fun w : LocalizedSample => w.2 (d.physical x)) :=
    (measurable_pi_apply _).comp measurable_snd
  exact (((hm x).sub (hm _)).div_const _).prodMk
    ((((hm _).sub (hm x)).div_const _).prodMk ((hy.sub (hm x)).div_const _))

def sampleLaw (c : Copies W μ) (δ x : ℝ) : ProbabilityMeasure SlopeSample :=
  c.law.map (d.slopeSample δ x)

theorem localTransform_sample (c : Copies W μ) (δ x R : ℝ) (p q : ℂ) :
    localTransform R (d.sampleLaw c δ x) p q =
      ∫ w, tiltWeight R p q (d.slopeSample δ x w) ∂(c.law : Measure LocalizedSample) := by
  unfold localTransform sampleLaw
  rw [ProbabilityMeasure.toMeasure_map]
  exact integral_map (d.slopeSample_meas δ x).aemeasurable
    (tiltWeight_meas R p q).aestronglyMeasurable

private theorem left_eval {ρ : ℝ} (hρ : 0 < ρ) (R ξ l x y z : ℝ) :
    wave1 (z-y) ξ / Complex.exp (↑(-(R*ρ^2)*ξ^2 : ℝ)) =
      tiltWeight R 0 ((↑(-2*ρ*ξ : ℝ) : ℂ)*Complex.I) (l,(z-x)/ρ,(y-x)/ρ) := by
  have hn : (ρ:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  unfold wave1 tiltWeight
  rw [← Complex.exp_sub]
  congr 1
  push_cast
  simp only [mul_pow,Complex.I_sq]
  field_simp
  ring

private theorem right_eval {ρ : ℝ} (hρ : 0 < ρ) (R ξ l x y z : ℝ) :
    wave1 (y-l) ξ / Complex.exp (↑(-(R*ρ^2)*ξ^2 : ℝ)) =
      tiltWeight R ((↑(-2*ρ*ξ : ℝ) : ℂ)*Complex.I) 0 ((x-l)/ρ,z,(y-x)/ρ) := by
  have hn : (ρ:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  unfold wave1 tiltWeight
  rw [← Complex.exp_sub]
  congr 1
  push_cast
  simp only [mul_pow,Complex.I_sq]
  field_simp
  ring

variable {d} {δ C : ℝ}

theorem Paper.block_scale (hd : d.Paper δ C) :
    d.step/8 = slopeRadius δ * (δ ^ (1/3:ℝ))^2 := by
  rw [hd.step,slopeRadius]
  ring

theorem Paper.left_transform (hd : d.Paper δ C) (hδ : 0 < δ) (c : Copies W μ)
    (a ξ : ℝ) :
    d.leftRatio c a ξ = localTransform (slopeRadius δ) (d.sampleLaw c δ (d.outerLeft a))
      0 ((Endpoints.slope δ ξ : ℂ)*Complex.I) := by
  rw [leftRatio,hd.block_scale,← integral_div,localTransform_sample]
  apply integral_congr_ae
  filter_upwards with w
  exact left_eval (Real.rpow_pos_of_pos hδ (1/3:ℝ)) (slopeRadius δ) ξ
    (d.slopeSample δ (d.outerLeft a) w).1 (w.1.1 (d.physical (d.outerLeft a)))
    (w.2 (d.physical (d.outerLeft a))) (w.1.1 (d.physical (d.innerLeft a)))

theorem Paper.right_transform (hd : d.Paper δ C) (hδ : 0 < δ) (c : Copies W μ)
    (b ξ : ℝ) :
    d.rightRatio c b ξ = localTransform (slopeRadius δ) (d.sampleLaw c δ (d.outerRight b))
      ((Endpoints.slope δ ξ : ℂ)*Complex.I) 0 := by
  rw [rightRatio,hd.block_scale,← integral_div,localTransform_sample]
  apply integral_congr_ae
  filter_upwards with w
  exact right_eval (Real.rpow_pos_of_pos hδ (1/3:ℝ)) (slopeRadius δ) ξ
    (w.1.1 (d.physical (d.innerRight b))) (w.1.1 (d.physical (d.outerRight b)))
    (w.2 (d.physical (d.outerRight b))) (d.slopeSample δ (d.outerRight b) w).2.1

end Window
end KSZ

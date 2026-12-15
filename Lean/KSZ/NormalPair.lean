import KSZ.LocalTransform

/-!
# Normalized Brownian weights at a single radius
-/
open MeasureTheory ProbabilityTheory
noncomputable section
namespace KSZ

abbrev SlopeLaw := ProbabilityMeasure SlopeSample

def adjacent (s : SlopeSample) : ℝ × ℝ := (s.1,s.2.1)

theorem measurable_adjacent : Measurable adjacent := measurable_fst.prodMk measurable_snd.fst

def incrementPair (R : ℝ) : Measure (ℝ × ℝ) :=
  (gaussianReal 0 (2*R).toNNReal).prod (gaussianReal 0 (2*R).toNNReal)

def brownTilt (R : ℝ) (p q : ℂ) (s : ℝ × ℝ) : ℂ :=
  Complex.exp ((p*s.1 + q*s.2)/2 - (R:ℂ)*(p^2+q^2)/4)

def responseTilt (p q : ℂ) (s : SlopeSample) : ℂ := Complex.exp ((p-q)*s.2.2/2)

theorem brownTilt_meas (R : ℝ) (p q : ℂ) : Measurable (brownTilt R p q) := by
  unfold brownTilt
  fun_prop

theorem responseTilt_meas (p q : ℂ) : Measurable (responseTilt p q) := by
  unfold responseTilt
  fun_prop

theorem tiltWeight_eq (R : ℝ) (p q : ℂ) (s : SlopeSample) :
    tiltWeight R p q s = brownTilt R p q (adjacent s) * responseTilt p q s :=
  Complex.exp_add _ _

def AdjacentNormal (R : ℝ) (P : SlopeLaw) : Prop :=
  MeasurePreserving adjacent (P : Measure SlopeSample) (incrementPair R)

end KSZ

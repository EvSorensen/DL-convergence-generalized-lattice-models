import KSZ.WindowFamily
import KSZ.Transfer

/-!
# A cell ensemble obtained from the two barriers

Localization and a sixth-moment change of law are needed only for the
lower barrier. The upper barrier may have any law on continuous paths.
-/
open MeasureTheory
noncomputable section
namespace KSZ.Window
variable {W : ProfileLaw} {σ : ProbabilityMeasure ℝ} {μ : Law} {δ m : ℝ}
variable (d : Window W σ)

/-- Transfer of increments on a unit neighborhood of each cell center. -/
def Localized (m : ℝ) : Prop :=
  ∃ H e : ℝ, (∀ i, Transfer W d.L (d.P.center i) H e) ∧
    m^19 * (e + H * (reflectionConstant * d.η^2 + e) ^ (5/6:ℝ)) ≤ 1

variable (t : Trial W μ δ)

theorem lower_small (h : d.Localized m) (hm : 0 ≤ m) (i : Fin d.P.n) :
    m^19 * (d.data t i).lower ≤ 1 := by
  obtain ⟨H,e,htr,hs⟩ := h
  rw [(d.data t i).lower_eq (first W μ)]
  exact (mul_le_mul_of_nonneg_left ((htr i).low d.brownian d.pos.le)
    (pow_nonneg hm 19)).trans hs

def family (h : d.Scaled m) (hl : d.Localized m) : MeasuredFamily m where
  n := d.P.n
  count := h.count
  data := d.data t
  regular := d.regular t
  hits := d.hitCount t h
  small := d.lower_small t hl (bumpNorm_pos.le.trans h.norm)
  width _ := h.width

theorem total_bound (h : d.Scaled m) (hl : d.Localized m) (hm : 1 ≤ m) :
    m^38 * (∫ p, d.total t p ∂d.law μ) ≤ 3 := by
  rw [d.total_cost t]
  exact (d.family t h hl).bound hm

end KSZ.Window

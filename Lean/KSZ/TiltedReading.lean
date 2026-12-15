import KSZ.NormalPair

/-!
# A local response under two real slopes

The slope change is a density on the entire three-coordinate sample.
Its exponent uses only the input increments. The response is then
read by projection onto the last coordinate.
-/
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace KSZ

def slopeDensity (R p q : ℝ) (s : SlopeSample) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp ((p*s.1 + q*s.2.1)/2 - R*(p^2 + q^2)/4))

theorem slopeDensity_meas (R p q : ℝ) : Measurable (slopeDensity R p q) := by
  unfold slopeDensity
  fun_prop

theorem slopeDensity_eq (R p q : ℝ) (s : SlopeSample) :
    ((slopeDensity R p q s).toReal : ℂ) = brownTilt R p q (adjacent s) := by
  rw [slopeDensity,ENNReal.toReal_ofReal (Real.exp_pos _).le,Complex.ofReal_exp]
  unfold brownTilt adjacent
  push_cast
  rfl

def cycleWeight (p q x : ℝ) : ℂ := Complex.exp (((p:ℂ)-q)*x/2)

theorem cycleWeight_meas (p q : ℝ) : Measurable (cycleWeight p q) := by
  unfold cycleWeight
  fun_prop

variable {Ω : Type} [MeasurableSpace Ω]

def AtSlopes (P : Measure Ω) (Z : Ω → ℝ) (R : ℝ) (A : SlopeLaw) (p q : ℝ) : Prop :=
  P.map Z = ((A : Measure SlopeSample).withDensity (slopeDensity R p q)).map
    (fun s => s.2.2)

namespace AtSlopes
variable {P : Measure Ω} {Z : Ω → ℝ} {R p q : ℝ} {A : SlopeLaw}

theorem integral (h : AtSlopes P Z R A p q) (hz : Measurable Z)
    {g : ℝ → ℂ} (hg : Measurable g) :
    (∫ w, g (Z w) ∂P) =
      ∫ s, brownTilt R p q (adjacent s) * g s.2.2 ∂(A : Measure SlopeSample) := by
  have ht : ∀ᵐ s ∂(A : Measure SlopeSample), slopeDensity R p q s < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  unfold AtSlopes at h
  rw [← integral_map hz.aemeasurable hg.aestronglyMeasurable,h,
    integral_map measurable_snd.snd.aemeasurable hg.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (slopeDensity_meas R p q) ht]
  apply integral_congr_ae
  filter_upwards with s
  rw [Complex.real_smul,slopeDensity_eq]

theorem transform (h : AtSlopes P Z R A p q) (hz : Measurable Z) :
    (∫ w, cycleWeight p q (Z w) ∂P) = localTransform R A p q := by
  rw [h.integral hz (cycleWeight_meas p q),localTransform]
  apply integral_congr_ae
  filter_upwards with s
  exact (tiltWeight_eq R p q s).symm

theorem mean (h : AtSlopes P Z R A p p) (hz : Measurable Z) :
    (∫ w, (Z w : ℂ) ∂P) =
      ∫ s, tiltWeight R p p s * (s.2.2 : ℂ) ∂(A : Measure SlopeSample) := by
  rw [h.integral hz Complex.measurable_ofReal]
  simp [tiltWeight_eq,responseTilt]

end AtSlopes
end KSZ

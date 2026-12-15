import KSZ.Trial
import KSZ.PinLength
import KSZ.PinIntegral

/-!
# Admissible pin length at the actual endpoint

With a common version of the flow at every spatial point, the full-line
constraints cut out a single closed interval. Its length gives the
positive gap even when the constraints are incompatible.
-/
open MeasureTheory Set Filter
noncomputable section
namespace KSZ

/-- Only finiteness of the two endpoints is needed. Neither extremum
needs to be attained. -/
theorem Passes.length_univ (L U B Y : Profile) (s : ℝ)
    (hl : BddAbove (range fun x => L x - B x))
    (hu : BddBelow (range fun y => U y - Y y)) :
    pinLength univ L U B Y s =
      max ((⨅ y, U y - Y y) - (⨆ x, L x - B x) - s) 0 := by
  have eq : passes univ L U B Y s =
      Icc ((⨆ x, L x - B x) + s) (⨅ y, U y - Y y) := by
    ext c
    constructor
    · intro hc
      refine ⟨le_sub_iff_add_le.mp (ciSup_le fun x => ?_), le_ciInf fun y => ?_⟩
      · linarith [(hc x (mem_univ x)).1]
      · linarith [(hc y (mem_univ y)).2]
    · intro hc z _
      have hz := (le_ciSup hl z).trans (le_sub_iff_add_le.mpr hc.1)
      have hy := hc.2.trans (ciInf_le hu z)
      constructor <;> linarith
  rw [pinLength, eq, Real.volume_real_Icc, sub_add_eq_sub_sub]

namespace Trial
variable {W : ProfileLaw} {μ : Law} {d : Test W}

private def reorder (p : (Profile × Profile) × LocalSample) : Sample :=
  (p.2.2, p.2.1, p.1)

private theorem reorder_preserving (μ : Law) (d : Test W) :
    MeasurePreserving reorder
      (((d.L : Measure Profile).prod (d.V : Measure Profile)).prod (Window.inputLaw W μ))
      (sampleLaw μ d) := by
  let P := (d.L : Measure Profile).prod (d.V : Measure Profile)
  let B := (W : Measure Profile)
  let K := (μ : Measure Kernel)
  have h₁ := Measure.measurePreserving_swap (μ := P) (ν := B.prod K)
  have h₂ := ((Measure.measurePreserving_swap (μ := B) (ν := K)).prod
    (MeasurePreserving.id P)).comp h₁
  exact (measurePreserving_prodAssoc K B P).comp h₂

private theorem length_ae (t : Trial W μ d.t) (h : RegularPair μ d) (s : ℝ) :
    (fun p => max (pinGap d (reorder p) - s) 0) =ᵐ[
      ((d.L : Measure Profile).prod (d.V : Measure Profile)).prod (Window.inputLaw W μ)]
    (fun p => pinLength univ p.1.1 (-p.1.2) p.2.1 (t.Y p.2) s) := by
  have ht := (Measure.quasiMeasurePreserving_snd
    (μ := (d.L : Measure Profile).prod (d.V : Measure Profile))).ae t.eq
  filter_upwards [(reorder_preserving μ d).quasiMeasurePreserving.ae h.finite, ht]
    with p hp he
  have hy : ⇑(t.Y p.2) = evolution p.2.2 p.2.1 d.t d.positive :=
    (funext he).trans (flowAt_profile _ _ d.positive)
  have hu : BddBelow (range fun y => (-p.1.2) y - t.Y p.2 y) := by
    rw [hy]
    exact hp.2.1
  rw [Passes.length_univ p.1.1 (-p.1.2) p.2.1 (t.Y p.2) s hp.2.2 hu, hy]
  rfl

/-- The full-line pin length inherits the integrability of the gap. -/
theorem integrable (t : Trial W μ d.t) (h : RegularPair μ d) (s : ℝ) :
    Integrable (fun p : (Profile × Profile) × LocalSample =>
      pinLength univ p.1.1 (-p.1.2) p.2.1 (t.Y p.2) s)
      (((d.L : Measure Profile).prod (d.V : Measure Profile)).prod (Window.inputLaw W μ)) := by
  have hi := h.integrable s
  exact (((reorder_preserving μ d).integrable_comp hi.aestronglyMeasurable).mpr hi).congr
    (t.length_ae h s)

/-- At positive duration, sample the two barriers first, followed by the
independent Brownian input and kernel. The upper barrier is minus V. -/
theorem pairing (t : Trial W μ d.t) (h : RegularPair μ d) (s : ℝ) :
    KSZ.pairing μ d s =
      ∫ p : (Profile × Profile) × LocalSample,
        pinLength univ p.1.1 (-p.1.2) p.2.1 (t.Y p.2) s
        ∂(((d.L : Measure Profile).prod (d.V : Measure Profile)).prod (Window.inputLaw W μ)) := by
  have hr := reorder_preserving μ d
  unfold KSZ.pairing
  rw [← hr.map_eq, integral_map hr.measurable.aemeasurable]
  · exact integral_congr_ae (t.length_ae h s)
  · rw [hr.map_eq]
    exact (h.integrable s).aestronglyMeasurable

end Trial
end KSZ


import KSZ.Limit

/-!
# Hybrid expectations with a deterministic switching time

The source is a Brownian profile, with its absolute pin integrated out.
The reference kernel acts first and the candidate kernel second. The
two kernels and the three profiles are sampled independently, including
at the endpoints where one of the two kernels is unused.
-/

open MeasureTheory
noncomputable section
namespace KSZ

/-- The action is defined on functions so that two kernels can be
composed before establishing regularity of the intermediate profile.
Only nonnegative durations are used. -/
def flowAt (K : Kernel) (t : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  if ht : 0 < t then ⨆ x : ℝ, f x + K ⟨((0,x),(t,y)),ht⟩ else f y

theorem flowAt_zero (K : Kernel) (f : ℝ → ℝ) : flowAt K 0 f = f := by
  funext y
  simp [flowAt]

theorem flowAt_profile (K : Kernel) (B : Profile) {t : ℝ} (ht : 0 < t) :
    flowAt K t B = evolution K B t ht := by
  funext y
  simp [flowAt, ht, evolution]

abbrev HybridSample := (Kernel × Kernel) × Profile × Profile × Profile

variable {W : ProfileLaw}

/-- Coordinates in order are candidate, reference, initial profile,
lower barrier and negative upper barrier. -/
def hybridLaw (μ ν : Law) (d : Test W) : Measure HybridSample :=
  ((μ : Measure Kernel).prod (ν : Measure Kernel)).prod
    ((W : Measure Profile).prod ((d.L : Measure Profile).prod (d.V : Measure Profile)))

instance (μ ν : Law) (d : Test W) : IsProbabilityMeasure (hybridLaw μ ν d) := by
  unfold hybridLaw
  infer_instance

/-- Switch at time u in the interval [0,d.t]. -/
def hybridOutput (d : Test W) (u : ℝ) (ω : HybridSample) : ℝ → ℝ :=
  flowAt ω.1.1 (d.t - u) (flowAt ω.1.2 u ω.2.1)

def hybridGap (d : Test W) (u : ℝ) (ω : HybridSample) : ℝ :=
  (⨅ y : ℝ, -ω.2.2.2 y - hybridOutput d u ω y) - (⨆ x : ℝ, ω.2.2.1 x - ω.2.1 x)

/-- Expected admissible pin length at lower-barrier shift s. As for
pairing, finiteness of the extrema and integrability are separate
analytic assertions. The endpoint reductions use only RegularPair. -/
def hybridPair (μ ν : Law) (d : Test W) (u s : ℝ) : ℝ :=
  ∫ ω, max (hybridGap d u ω - s) 0 ∂hybridLaw μ ν d

theorem hybridGap_zero (d : Test W) (ω : HybridSample) :
    hybridGap d 0 ω = pinGap d (ω.1.1,ω.2) := by
  simp only [hybridGap, hybridOutput, sub_zero, flowAt_zero, flowAt_profile _ _ d.positive, pinGap]

theorem hybridGap_end (d : Test W) (ω : HybridSample) :
    hybridGap d d.t ω = pinGap d (ω.1.2,ω.2) := by
  simp only [hybridGap, hybridOutput, sub_self, flowAt_zero, flowAt_profile _ _ d.positive, pinGap]

variable {μ ν : Law} {d : Test W}

private theorem hybridPair_projection {π : Law} {u : ℝ} (h : RegularPair π d)
    {proj : Kernel × Kernel → Kernel}
    (hp : MeasurePreserving proj ((μ : Measure Kernel).prod (ν : Measure Kernel))
      (π : Measure Kernel))
    (he : ∀ ω, hybridGap d u ω = pinGap d (proj ω.1,ω.2)) (s : ℝ) :
    hybridPair μ ν d u s = pairing π d s := by
  let F (ω : HybridSample) : Sample := (proj ω.1,ω.2)
  have hF : MeasurePreserving F (hybridLaw μ ν d) (sampleLaw π d) :=
    hp.prod (MeasurePreserving.id ((W : Measure Profile).prod
      ((d.L : Measure Profile).prod (d.V : Measure Profile))))
  let f := fun z => max (pinGap d z - s) 0
  have hm : AEStronglyMeasurable f ((hybridLaw μ ν d).map F) := by
    rw [hF.map_eq]
    exact (h.integrable s).aestronglyMeasurable
  calc
    _ = ∫ ω, f (F ω) ∂hybridLaw μ ν d := by
      unfold hybridPair
      simp only [he, f, F]
    _ = ∫ z, f z ∂(hybridLaw μ ν d).map F :=
      (integral_map hF.measurable.aemeasurable hm).symm
    _ = _ := by rw [hF.map_eq]; rfl

/-- At the initial switching time only the candidate acts. -/
theorem hybridPair_zero (h : RegularPair μ d) (s : ℝ) :
    hybridPair μ ν d 0 s = pairing μ d s :=
  hybridPair_projection h measurePreserving_fst (hybridGap_zero d) s

/-- At the final switching time only the reference acts. -/
theorem hybridPair_end (h : RegularPair ν d) (s : ℝ) :
    hybridPair μ ν d d.t s = pairing ν d s :=
  hybridPair_projection h measurePreserving_snd (hybridGap_end d) s

end KSZ


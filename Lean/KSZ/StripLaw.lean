import KSZ.SwitchLaw
import KSZ.Strip

/-!
# From the three output observations to a switching strip

The common vertical translation cancels when the procedure is read
relative to its starting height. For an input stretch only the Brownian
marginal is involved. For an output stretch the two connectors and the
centered output vector recover every read coordinate.
-/
open MeasureTheory Set
noncomputable section
namespace KSZ.Window
open Switch

variable {W : ProfileLaw} {σ : ProbabilityMeasure ℝ} {μ ν : Law}
variable (d : Window W σ)

/-- Left connector, centered output, right connector. -/
abbrev OutputVector := ℝ × (ℝ → ℝ) × ℝ

def outputVector (F : Finset ℝ) (a b : ℝ) (w : LocalizedSample) : OutputVector :=
  (w.2 (d.physical a) - w.1.1 (d.physical (a-2*d.η)),
   fun x => if x ∈ F ∧ x ∈ Icc a b then w.2 (d.physical x) - w.2 (d.physical a) else 0,
   w.1.1 (d.physical (b+2*d.η)) - w.2 (d.physical b))

theorem outputVector_meas (F : Finset ℝ) (a b : ℝ) :
    Measurable (d.outputVector F a b) := by
  have hB (x : ℝ) : Measurable fun w : LocalizedSample => w.1.1 (d.physical x) :=
    (ContinuousMap.measurable_eval _).comp measurable_fst.fst
  have hY (x : ℝ) : Measurable fun w : LocalizedSample => w.2 (d.physical x) :=
    (measurable_pi_apply _).comp measurable_snd
  refine ((hY a).sub (hB _)).prodMk (Measurable.prodMk ?_ ((hB _).sub (hY b)))
  apply Measurable.of_eval
  intro x
  by_cases h : x ∈ F ∧ x ∈ Icc a b
  · simp only [ite_eq_left h]
    exact (hY x).sub (hY a)
  · simp only [ite_eq_right h]
    exact measurable_const

/-- Recover the height relative to the input anchor on the observed sites.
Values off the observed set remain zero. -/
def fromOutput (F : Finset ℝ) (a b : ℝ) (p : OutputVector) : Strip :=
  (fun x => if x ∈ F ∧ x ∈ Icc a b then p.1 + p.2.1 x else 0,
    p.1 + p.2.1 b + p.2.2)

theorem fromOutput_meas (F : Finset ℝ) (a b : ℝ) :
    Measurable (fromOutput F a b) := by
  have hv (x : ℝ) : Measurable fun p : OutputVector => p.2.1 x :=
    (measurable_pi_apply _).comp measurable_snd.fst
  refine Measurable.prodMk ?_ ((measurable_fst.add (hv b)).add measurable_snd.snd)
  apply Measurable.of_eval
  intro x
  by_cases h : x ∈ F ∧ x ∈ Icc a b
  · simp only [ite_eq_left h]
    exact measurable_fst.add (hv x)
  · simp only [ite_eq_right h]
    exact measurable_const

def inputStrip (F : Finset ℝ) (a b : ℝ) (B : Profile) : Strip :=
  (fun x => if x ∈ F ∧ x ∈ Icc a b then B (d.physical x) - B (d.physical a) else 0,
    B (d.physical b) - B (d.physical a))

theorem inputStrip_meas (F : Finset ℝ) (a b : ℝ) :
    Measurable (d.inputStrip F a b) := by
  have hv (x : ℝ) : Measurable fun B : Profile => B (d.physical x) :=
    ContinuousMap.measurable_eval _
  refine Measurable.prodMk ?_ ((hv b).sub (hv a))
  apply Measurable.of_eval
  intro x
  by_cases h : x ∈ F ∧ x ∈ Icc a b
  · simp only [ite_eq_left h]
    exact (hv x).sub (hv a)
  · simp only [ite_eq_right h]
    exact measurable_const

theorem strip_input (c : Copies W μ) (S F : Finset ℝ) (L U : Profile) (s z a b : ℝ)
    (w : LocalizedSample) :
    ((d.procedure c S L U s z).read w).strip F .input a b = d.inputStrip F a b w.1.1 := by
  simp only [Switch.Data.strip,Switch.Data.readAt,procedure,source,splitAt,inputStrip,
    ite_true,add_sub_add_right_eq_sub]

theorem strip_output (c : Copies W μ) (S F : Finset ℝ) (L U : Profile) (s z : ℝ)
    {a b : ℝ} (hb : b ∈ F) (hab : a ≤ b) (w : LocalizedSample) :
    ((d.procedure c S L U s z).read w).strip F .output a b =
      fromOutput F a b (d.outputVector F a b w) := by
  have he : b ∈ F ∧ b ∈ Icc a b := ⟨hb,hab,le_rfl⟩
  apply Prod.ext
  · funext x
    simp only [Switch.Data.strip,Switch.Data.readAt,procedure,source,fromOutput,outputVector,
      ite_eq_right (by decide : Mode.output ≠ Mode.input)]
    by_cases h : x ∈ F ∧ x ∈ Icc a b
    · simp only [ite_eq_left h]
      ring
    · simp only [ite_eq_right h]
  · simp only [Switch.Data.strip,procedure,source,splitAt,fromOutput,outputVector,
      ite_eq_left he,ite_eq_right (by decide : Mode.output ≠ Mode.input)]
    ring

/-- Total variation tested against all measurable functions in [0,1].
The middle component of each vector is zero outside F ∩ [a,b]. -/
structure Observation (c : Copies W μ) (c' : Copies W ν) (F : Finset ℝ) (ε : ℝ) : Prop where
  nonneg : 0 ≤ ε
  bound : ∀ a ∈ F, ∀ b ∈ F, a ≤ b → ∀ g : OutputVector → ℝ, UnitTest g →
    |(∫ w, g (d.outputVector F a b w) ∂(c.law : Measure LocalizedSample)) -
      (∫ w, g (d.outputVector F a b w) ∂(c'.law : Measure LocalizedSample))| ≤ ε

theorem Copies.input_preserving (c : Copies W μ) :
    MeasurePreserving (fun w : LocalizedSample => w.1.1)
      (c.law : Measure LocalizedSample) (W : Measure Profile) :=
  measurePreserving_fst.comp c.base

private theorem input_integral (c : Copies W μ) (F : Finset ℝ) (a b : ℝ)
    {g : Switch.Strip → ℝ} (hg : UnitTest g) :
    (∫ w : LocalizedSample, g (d.inputStrip F a b w.1.1) ∂(c.law : Measure LocalizedSample)) =
      ∫ B, g (d.inputStrip F a b B) ∂(W : Measure Profile) := by
  rw [← c.input_preserving.map_eq]
  exact (integral_map c.input_preserving.measurable.aemeasurable
    (hg.meas.comp (d.inputStrip_meas F a b)).aestronglyMeasurable).symm

variable {d} {c : Copies W μ} {c' : Copies W ν} {F : Finset ℝ} {ε : ℝ}

theorem Observation.strip (h : d.Observation c c' F ε) (S : Finset ℝ) (L U : Profile)
    (s z : ℝ) (m : Switch.Mode) {a b : ℝ} (ha : a ∈ F) (hb : b ∈ F) (hab : a ≤ b)
    (g : Switch.Strip → ℝ) (hg : UnitTest g) :
    |(∫ w, g (((d.procedure c S L U s z).read w).strip F m a b)
        ∂(c.law : Measure LocalizedSample)) -
      (∫ w, g (((d.procedure c' S L U s z).read w).strip F m a b)
        ∂(c'.law : Measure LocalizedSample))| ≤ ε := by
  cases m with
  | input =>
    simp_rw [strip_input]
    rw [d.input_integral c F a b hg,d.input_integral c' F a b hg,sub_self,abs_zero]
    exact h.nonneg
  | output =>
    simp_rw [d.strip_output c S F L U s z hb hab,d.strip_output c' S F L U s z hb hab]
    exact h.bound a ha b hb hab (g ∘ fromOutput F a b)
      ⟨hg.meas.comp (fromOutput_meas F a b),fun p => hg.range _⟩

end KSZ.Window

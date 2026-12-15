import KSZ.Trial
import KSZ.PinIntegral
import KSZ.BrownianDifference

/-!
# The reference adjoint at the level of pin lengths

A law on a Brownian input and its output suffices. Only the reference
will be required to satisfy the symmetry exchanging these two profiles.
-/
open MeasureTheory Set
noncomputable section
namespace KSZ
open Window

theorem TwoSided.sign {W : ProfileLaw} (hw : TwoSided W) :
    MeasurePreserving (fun b : Profile => -b) (W : Measure Profile) (W : Measure Profile) := by
  have hd := hw.difference
  refine ⟨measurable_id.neg,?_⟩
  calc
    _ = (((W : Measure Profile).prod (W : Measure Profile)).map scaledDifference).map
        (fun b : Profile => -b) := by rw [hd.map_eq]
    _ = ((W : Measure Profile).prod (W : Measure Profile)).map
        (scaledDifference ∘ Prod.swap) := by
      rw [Measure.map_map (show Measurable (fun b : Profile => -b) from measurable_id.neg) hd.measurable]
      congr 1
      funext p
      ext x
      change -((p.1 x - p.2 x) / Real.sqrt 2) = (p.2 x - p.1 x) / Real.sqrt 2
      ring
    _ = _ := (hd.comp Measure.measurePreserving_swap).map_eq

namespace Bridge

theorem transport {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {f : X → Y} {P : Measure X} {Q : Measure Y} (h : MeasurePreserving f P Q)
    {g : Y → ℝ} (hg : Measurable g) :
    (∫ x, g (f x) ∂P) = ∫ y, g y ∂Q := by
  rw [← h.map_eq,integral_map h.measurable.aemeasurable hg.aestronglyMeasurable]

def reflect (a : ℝ) (f : Profile) := (ContinuousMap.const ℝ a) - f

def score (s : ℝ) (p : (Profile × Profile) × Profile × Profile) : ℝ :=
  pinLength univ p.1.1 (-p.1.2) p.2.1 p.2.2 s

theorem score_meas (s : ℝ) : Measurable (score s) :=
  Passes.measurable_length univ measurable_fst.fst measurable_fst.snd.neg
    measurable_snd.fst measurable_snd.snd measurable_const

theorem reflect_score (L V B Y : Profile) (s a : ℝ) :
    score s ((L,V),B,Y) = score s ((V,L),reflect a Y,reflect a B) := by
  let f := fun c : ℝ => (s-a)-c
  have he : passes univ L (-V) B Y s =
      f ⁻¹' passes univ V (-L) (reflect a Y) (reflect a B) s := by
    ext c
    change (∀ x ∈ (univ : Set ℝ), L x + s ≤ B x + c ∧ Y x + c ≤ -V x) ↔
      ∀ x ∈ (univ : Set ℝ), V x + s ≤ a - Y x + (s-a-c) ∧ a - B x + (s-a-c) ≤ -L x
    constructor <;> intro h x hx <;> obtain ⟨h₁,h₂⟩ := h x hx <;> constructor <;> linarith
  have hf : MeasurePreserving f volume volume := by
    unfold f
    simp only [sub_eq_add_neg]
    exact (measurePreserving_add_left volume (s + -a)).comp (Measure.measurePreserving_neg volume)
  unfold score pinLength Measure.real
  simp only
  rw [he,hf.measure_preimage (Passes.closed _ _ _ _ _ _).measurableSet.nullMeasurableSet]

variable (W L V : ProfileLaw)

def stationary (s : ℝ) :=
  ∫ p : (Profile × Profile) × Profile, score s (p.1,p.2,p.2)
    ∂(((L : Measure Profile).prod (V : Measure Profile)).prod (W : Measure Profile))

theorem swap (hw : TwoSided W) (s : ℝ) : stationary W L V s = stationary W V L s := by
  have h := (Measure.measurePreserving_swap (μ := (L : Measure Profile))
    (ν := (V : Measure Profile))).prod hw.sign
  have hm : Measurable (fun p : (Profile × Profile) × Profile => score s (p.1,p.2,p.2)) :=
    (score_meas s).comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_snd))
  refine Eq.trans ?_ (transport h hm)
  apply integral_congr_ae
  filter_upwards with p
  have he : reflect 0 p.2 = -p.2 := by ext x; exact zero_sub _
  change score s ((p.1.1,p.1.2),p.2,p.2) = score s ((p.1.2,p.1.1),-p.2,-p.2)
  rw [← he]
  exact reflect_score p.1.1 p.1.2 p.2 p.2 s 0

end Bridge

namespace Trial
open Bridge
variable {W : ProfileLaw} {μ : Law} {δ : ℝ} (t : Trial W μ δ)
def chain (ω : LocalSample) := (ω.1,t.Y ω)

def reverse (ω : LocalSample) :=
  (reflect (t.Y ω 0) (t.Y ω),reflect (t.Y ω 0) ω.1)

theorem chain_meas : Measurable t.chain := measurable_fst.prodMk t.meas

theorem reverse_meas : Measurable t.reverse := by
  have ha := (ContinuousMap.measurable_eval 0).comp t.meas
  have h (f : LocalSample → Profile) (hf : Measurable f) :
      Measurable (fun ω => reflect (t.Y ω 0) (f ω)) :=
    ContinuousMap.measurable_iff_eval.mpr fun x =>
      ha.sub ((ContinuousMap.measurable_eval x).comp hf)
  exact (h _ t.meas).prodMk (h _ measurable_fst)

/-- Detailed balance of the *reference* two-profile distribution,
with the height fixed at the left end of the reversed step. -/
def Balance : Prop := (inputLaw W μ).map t.reverse = (inputLaw W μ).map t.chain

def test (L V : ProfileLaw) (s : ℝ) :=
  ∫ p : (Profile × Profile) × LocalSample, score s (p.1,t.chain p.2)
    ∂(((L : Measure Profile).prod (V : Measure Profile)).prod (inputLaw W μ))

theorem balance_test (hb : t.Balance) (L V : ProfileLaw) (s : ℝ) :
    t.test L V s = t.test V L s := by
  let Q := (inputLaw W μ).map t.chain
  have hr : MeasurePreserving t.reverse (inputLaw W μ) Q := ⟨t.reverse_meas,hb⟩
  have hc : MeasurePreserving t.chain (inputLaw W μ) Q := ⟨t.chain_meas,rfl⟩
  have hl := (Measure.measurePreserving_swap (μ := (L : Measure Profile))
    (ν := (V : Measure Profile))).prod hr
  have hh := (MeasurePreserving.id ((V : Measure Profile).prod (L : Measure Profile))).prod hc
  refine Eq.trans ?_ ((transport hl (score_meas s)).trans (transport hh (score_meas s)).symm)
  apply integral_congr_ae
  filter_upwards with p
  exact reflect_score p.1.1 p.1.2 p.2.1 (t.Y p.2) s (t.Y p.2 0)

end Trial
end KSZ

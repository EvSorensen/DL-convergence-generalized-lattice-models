import KSZ.StripIndep
import KSZ.StripLaw
import KSZ.ResumeTail
import KSZ.Resample

/-!
# Resampling the first input height

At an input start the observed height at zero comes from the exterior
Brownian increment. The remainder is independent of this increment.
Resampling the remainder therefore gives the same success probability.
-/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace KSZ.Window.LocalCopies
open Switch

variable {W : ProfileLaw} {σ : ProbabilityMeasure ℝ} {μ : Law}
  {c : Copies W μ} {d : Window W σ} {S : Finset ℝ} {ts : List ℝ}

private theorem begin_input (D : Data) (z : ℝ) (ts : List ℝ)
    (hz : z - D.L 0 < 5*D.r) :
    D.success 0 z ts ↔ D.resume ts ts.length (.input,D.f 0) := by
  have hi : D.initial 0 z = ⟨.input, True⟩ := by simp [Data.initial, hz.not_ge]
  have he : D.recenter 0 (.input,D.f 0) = D := by simp [Data.recenter]
  simp only [Data.success, hi, Data.resume, startAt_length, he, Nat.sub_self, List.drop_zero]

private theorem read_family (d : Window W σ) (c : Copies W μ) (S : Finset ℝ)
    (L U : Profile) (s z : ℝ) :
    Data.Family (d.procedure c S L U s z).read := by
  have hp : Measurable (fun w : LocalizedSample => z - w.1.1 d.pin) :=
    measurable_const.sub ((ContinuousMap.measurable_eval _).comp measurable_fst.fst)
  refine ⟨⟨d.η,fun _ => rfl⟩,⟨fun x => L (d.physical x) + s,fun _ => rfl⟩,
    ⟨fun x => U (d.physical x),fun _ => rfl⟩,⟨S.image d.normalized,fun _ => rfl⟩,?_,?_⟩
  · exact fun _ => ((ContinuousMap.measurable_eval _).comp measurable_fst.fst).add hp
  · exact fun _ => ((measurable_pi_apply _).comp measurable_snd).add hp

private theorem sample_continuation (p : Process LocalizedSample) (hf : p.Fresh ts)
    {X : LocalizedSample → ℝ} (hx : Measurable X) :
    (p.P.prod p.P).real {w | (p.read w.2).resume ts ts.length (.input,X w.1)} =
      ∫ w, p.value ts ts.length (.input,X w) ∂p.P := by
  have hm : MeasurableSet {w : LocalizedSample × LocalizedSample |
      (p.read w.2).resume ts ts.length (.input,X w.1)} :=
    (hf.resume_meas _ le_rfl).preimage
      ((measurable_const.prodMk (hx.comp measurable_fst)).prodMk measurable_snd)
  rw [measureReal_def, Measure.prod_apply hm, ← integral_toReal
    (measurable_measure_prodMk_left hm).aemeasurable (ae_of_all _ fun _ => measure_lt_top _ _)]
  rfl

/-- The exterior pin is exactly one normalized input strip before zero.
The conditional continuation can be integrated against an independent
Brownian marginal without changing the switching probability. -/
theorem startFresh (h : d.LocalCopies c (sites (S.image d.normalized) ts))
    (L U : Profile) (s z : ℝ) (hp : d.pin = d.P.a - d.step/2)
    (hs : Schedule d.η (d.normalized d.P.b) 0 ts)
    (hf : (d.procedure c S L U s z).Fresh ts) :
    d.StartFresh c S L U s z ts := by
  intro hz
  let p := d.procedure c S L U s z
  let e := p.read ((0,0),fun _ => 0)
  let F := sites (S.image d.normalized) ts
  let height := fun B : Profile => B d.P.a + (z - B d.pin)
  let X := fun w : LocalizedSample => height w.1.1
  let R := fun w : LocalizedSample => (p.read w).remainder F 0
  let E : Set (ℝ × Remainder) :=
    {q | (e.fromRemainder q.2).resume ts ts.length (.input,q.1)}
  have hh : Measurable height := (ContinuousMap.measurable_eval _).add
    (measurable_const.sub (ContinuousMap.measurable_eval _))
  have hx : Measurable X := hh.comp c.input_preserving.measurable
  have hr : Measurable R := (read_family d c S L U s z).remainder F 0
  have he : MeasurableSet E := ((Data.family_remainder e).comp measurable_snd).resume
    ts ts.length (measurable_const.prodMk measurable_fst)
  have hi : IndepFun X R p.P := h.initial S L U s z hp
  have tail (w : LocalizedSample) (x : ℝ) :
      (p.read w).resume ts ts.length (.input,x) ↔ (x,R w) ∈ E := by
    have same : (p.read w).Same e := ⟨rfl,rfl,rfl,rfl⟩
    have r := (p.read w).resume_tail e same hs d.pos le_rfl (.input,x)
    rw [startAt_length] at r
    exact r
  have start (w : LocalizedSample) : (p.read w).success 0 z ts ↔ (X w,R w) ∈ E := by
    have hl : (p.read w).L 0 = L d.P.a + s := by simp [p,procedure]
    have h0 : (p.read w).f 0 = X w := by simp [p,procedure,X,height]
    rw [begin_input (p.read w) z ts (by rw [hl]; exact hz), h0]
    exact tail w _
  calc
    _ = p.P.real {w | (X w,R w) ∈ E} :=
      congrArg p.P.real (Set.ext start)
    _ = (p.P.prod p.P).real {w | (X w.1,R w.2) ∈ E} := resample hi hx hr he
    _ = (p.P.prod p.P).real {w | (p.read w.2).resume ts ts.length (.input,X w.1)} :=
      congrArg (p.P.prod p.P).real (Set.ext fun w => (tail w.2 (X w.1)).symm)
    _ = ∫ w, p.value ts ts.length (.input,X w) ∂p.P := sample_continuation p hf hx
    _ = ∫ B, p.value ts ts.length (.input,height B) ∂(W : Measure Profile) := by
      have hm : Measurable (fun B : Profile => p.value ts ts.length (.input,height B)) :=
        (hf.unit le_rfl).meas.comp (measurable_const.prodMk hh)
      rw [← c.input_preserving.map_eq]
      exact (integral_map c.input_preserving.measurable.aemeasurable
        hm.aestronglyMeasurable).symm

end KSZ.Window.LocalCopies


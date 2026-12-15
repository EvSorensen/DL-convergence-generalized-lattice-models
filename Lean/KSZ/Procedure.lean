import KSZ.Renewal
import KSZ.StripStart
import KSZ.StripMatch
import KSZ.SwitchSizes
import KSZ.SwitchExceptions
import KSZ.WindowRate

/-!
# Comparison from observations on deterministic intervals

There is no hypothesis about the law of an adaptive endpoint. One pair
of localized couplings per finite set suffices for all barriers, starts,
pins and shifts.
-/
open MeasureTheory Set Filter
noncomputable section
namespace KSZ.Window
open Switch

variable {W : ProfileLaw} {σ : ProbabilityMeasure ℝ} {μ ν : Law} {δ : ℝ}
variable {d : Window W σ} {t : Trial W μ δ} {u : Trial W ν δ}
variable {c : Copies W μ} {c' : Copies W ν} {S : Finset ℝ} {ts : List ℝ} {m : ℕ}

theorem procedure_family (d : Window W σ) (c : Copies W μ) (S : Finset ℝ)
    (L U : Profile) (s z : ℝ) : Data.Family (d.procedure c S L U s z).read := by
  refine ⟨⟨d.η,fun _ => rfl⟩,⟨fun x => L (d.physical x)+s,fun _ => rfl⟩,
    ⟨fun x => U (d.physical x),fun _ => rfl⟩,⟨S.image d.normalized,fun _ => rfl⟩,?_,?_⟩
  · intro y
    exact ((ContinuousMap.measurable_eval _).comp measurable_fst.fst).add
      (measurable_const.sub ((ContinuousMap.measurable_eval _).comp measurable_fst.fst))
  · intro y
    exact ((measurable_pi_apply _).comp measurable_snd).add
      (measurable_const.sub ((ContinuousMap.measurable_eval _).comp measurable_fst.fst))

theorem LocalCopies.fresh (h : d.LocalCopies c (sites (S.image d.normalized) ts))
    (L U : Profile) (s z : ℝ) (hs : Schedule d.η (d.normalized d.P.b) 0 ts) :
    (d.procedure c S L U s z).Fresh ts :=
  Process.fresh_of_indep _ (d.template S L U s) (d.procedure_family c S L U s z)
    (d.same_template c S L U s z) d.pos hs (h.indep S L U s z)

theorem Observation.control
    (ho : d.Observation c c' (sites (S.image d.normalized) ts) (((m:ℝ)^140)⁻¹))
    (hl : d.LocalCopies c (sites (S.image d.normalized) ts))
    (hl' : d.LocalCopies c' (sites (S.image d.normalized) ts))
    (he : d.Exceptions t c (sites (S.image d.normalized) ts) m)
    (he' : d.Exceptions u c' (sites (S.image d.normalized) ts) m)
    (hm : 4 ≤ m) (hp : d.pin = d.P.a - d.step/2)
    (hs : Schedule d.η (d.normalized d.P.b) 0 ts) (hn : ts.length ≤ m^26)
    (hc : (sites (S.image d.normalized) ts).card ≤ m^370)
    (L U : Profile) (s z : ℝ) : d.SwitchControl t u S L U s z (((m:ℝ)^80)⁻¹) := by
  have hf := hl.fresh L U s z hs
  have hf' := hl'.fresh L U s z hs
  refine ⟨hp,ts,c,c',_,hs,hl.startFresh L U s z hp hs hf,hl'.startFresh L U s z hp hs hf',
    hf,hf',ho.matching L U s z hs,ho.nonneg,?_⟩
  exact (add_le_add (add_le_add (he.bound hm hc) (he'.bound hm hc)) le_rfl).trans
    (switch_budget hm hn)

end KSZ.Window

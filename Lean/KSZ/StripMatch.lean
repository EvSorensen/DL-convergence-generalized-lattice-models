import KSZ.Resample
import KSZ.StripLaw

/-!
# Candidate selection without conditioning

For each possible end, the actual branch integrand agrees pointwise
with the indicator test reconstructed from that fixed strip. The two
models therefore use exactly the same measurable test on their
respective observations.
-/

open MeasureTheory Set
noncomputable section
namespace KSZ.Switch

variable {ts : List ℝ} {n j : ℕ} {b : ℝ}

/-- A strip suffices to decide selection and survival, even if the
predicted and actual paths differ after this candidate. -/
theorem Data.Same.chosen_view {d e : Data} (he : d.Same e)
    (hr : 0 < d.r) (hs : Schedule d.r b 0 ts) (hn : n ≤ ts.length)
    (hj : j ≤ n) (x : Carry) :
    (d.first ts n x).tag = j ∧ (d.first ts n x).live ↔
      d.viewStrip ts n j x ∈ e.chosenStrip ts n j x := by
  change _ ↔ (e.predict ts n j x (d.viewStrip ts n j x)).tag = j ∧
    (e.predict ts n j x (d.viewStrip ts n j x)).live
  constructor
  · intro h
    rw [← Data.predict_eq he hr hs hn hj x (Or.inl h.1)]
    exact h
  · intro h
    rw [Data.predict_eq he hr hs hn hj x (Or.inr h.1)]
    exact h

/-- The branch integral is an unnormalized test of the fixed strip.
No division by its selection probability is involved. -/
theorem Process.branch_strip {Ω : Type*} [MeasurableSpace Ω] {p : Process Ω} {e : Data}
    (he : ∀ w, (p.read w).Same e) (hr : 0 < e.r) (hs : Schedule e.r b 0 ts)
    (hn : n ≤ ts.length) (hj : j ≤ n) (x : Carry) (g : Carry → ℝ) :
    p.branch ts n x j g =
      ∫ w, e.testStrip ts n j x g ((p.read w).viewStrip ts n j x) ∂p.P := by
  unfold branch Data.testStrip
  apply integral_congr_ae
  filter_upwards with w
  have h := he w
  rw [← h.radius] at hr hs
  have hc : w ∈ p.chosen ts n x j ↔
      (p.read w).viewStrip ts n j x ∈ e.chosenStrip ts n j x :=
    h.chosen_view hr hs hn hj x
  by_cases hw : w ∈ p.chosen ts n x j
  · rw [indicator_of_mem hw, indicator_of_mem (hc.mp hw)]
    exact congrArg (fun a : EndPoint => g a.carry)
      (Data.predict_eq h hr hs hn hj x (Or.inl hw.1))
  · rw [indicator_of_notMem hw, indicator_of_notMem (mt hc.mpr hw)]

end KSZ.Switch

namespace KSZ.Window
open Switch

variable {W : ProfileLaw} {σ : ProbabilityMeasure ℝ} {μ ν : Law}

/-- The barriers, threshold scale and test sites are deterministic.
Both observed profiles will be supplied by the strip. -/
def template (d : Window W σ) (S : Finset ℝ) (L U : Profile) (s : ℝ) : Data where
  r := d.η
  L x := L (d.physical x) + s
  U x := U (d.physical x)
  f _ := 0
  Y _ := 0
  tests := S.image d.normalized

theorem same_template (d : Window W σ) (c : Copies W μ) (S : Finset ℝ)
    (L U : Profile) (s z : ℝ) (w : LocalizedSample) :
    ((d.procedure c S L U s z).read w).Same (d.template S L U s) :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem Observation.matching {d : Window W σ} {c : Copies W μ} {c' : Copies W ν}
    {S : Finset ℝ} {ts : List ℝ} {ε : ℝ}
    (h : d.Observation c c' (Switch.sites (S.image d.normalized) ts) ε)
    (L U : Profile) (s z : ℝ) (hs : Schedule d.η (d.normalized d.P.b) 0 ts) :
    (d.procedure c S L U s z).Match (d.procedure c' S L U s z) ts ε := by
  intro n hn _ x j hj g hg
  rw [Process.branch_strip (d.same_template c S L U s z) d.pos hs hn hj x g,
    Process.branch_strip (d.same_template c' S L U s z) d.pos hs hn hj x g]
  exact h.strip S L U s z x.1 (start_mem _ ts n) (start_mem _ ts j)
    (hs.startAt_le d.pos hn hj) _ ((d.template S L U s).testStrip_unit ts n j x hg)

end KSZ.Window


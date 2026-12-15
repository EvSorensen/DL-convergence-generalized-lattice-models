import KSZ.Switch
import KSZ.Harris
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Comparison by stretches of the switching procedure

At a switch only the mode and one input height are needed to continue.
Failed branches are killed, since they make no contribution to success.
Each candidate contributes a subprobability without conditioning on
selection. In particular the two last candidates (skip and no skip)
have distinct tags, even when the last step is short.
-/

open MeasureTheory Set
noncomputable section
open scoped Classical
namespace KSZ.Switch

instance : MeasurableSpace Mode := ⊤
abbrev Carry := Mode × ℝ

/-- Tag zero denotes no skip. A positive tag counts the steps remaining
*including* the skipped step. -/
structure EndPoint where
  tag : ℕ
  carry : Carry
  live : Prop

/-- From an input stretch retain the left height of the skipped step.
From an output stretch retain its right height. No connecting height
is read if the skipped step ends the procedure. -/
def Data.stretch (d : Data) : ℝ → List ℝ → State → EndPoint
  | _, [], s => ⟨0, (.input, 0), s.passed⟩
  | a, b :: tail, s =>
    if 4*d.r < d.margin s.mode a then d.stretch b tail (d.advance a b s)
    else ⟨tail.length + 1,
      if tail.isEmpty then (.input, 0)
      else (s.mode.other, d.f (if s.mode = .input then a else b)), s.passed⟩

theorem Data.stretch_le (d : Data) (a : ℝ) (ts : List ℝ) (s : State) :
    (d.stretch a ts s).tag ≤ ts.length := by
  induction ts generalizing a s with
  | nil => exact le_rfl
  | cons b tail ih =>
    rw [stretch, List.length_cons]
    split
    · exact (ih _ _).trans (Nat.le_succ _)
    · exact le_rfl

/-- The fresh data are vertically translated to match the retained
height, at the stretch start for input and two radii earlier for output. -/
def Data.recenter (d : Data) (a : ℝ) (x : Carry) : Data :=
  let c := x.2 - d.f (if x.1 = .input then a else a - 2*d.r)
  {d with f := fun y => d.f y + c, Y := fun y => d.Y y + c}

def startAt (ts : List ℝ) (n : ℕ) : ℝ := ((0 :: ts)[ts.length - n]?).getD 0

/-- Continue on the last n decisions. -/
def Data.resume (d : Data) (ts : List ℝ) (n : ℕ) (x : Carry) : Prop :=
  let a := startAt ts n
  ((d.recenter a x).run a (ts.drop (ts.length - n)) ⟨x.1, True⟩).passed

def Data.first (d : Data) (ts : List ℝ) (n : ℕ) (x : Carry) : EndPoint :=
  let a := startAt ts n
  (d.recenter a x).stretch a (ts.drop (ts.length - n)) ⟨x.1, True⟩

theorem Data.first_le (d : Data) (ts : List ℝ) (n : ℕ) (x : Carry) :
    (d.first ts n x).tag ≤ n := by
  unfold first
  exact (Data.stretch_le _ _ _ _).trans (by rw [List.length_drop]; omega)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A law of localized samples and the data read from each sample. -/
structure Process (Ω : Type*) [MeasurableSpace Ω] where
  law : ProbabilityMeasure Ω
  read : Ω → Data

namespace Process
variable (p : Process Ω) (ts : List ℝ)

abbrev P : Measure Ω := (p.law : Measure Ω)

def value (n : ℕ) (x : Carry) : ℝ := p.P.real {ω | (p.read ω).resume ts n x}

def sel (n : ℕ) (x : Carry) (ω : Ω) : EndPoint := (p.read ω).first ts n x

def chosen (n : ℕ) (x : Carry) (j : ℕ) : Set Ω :=
  {ω | (p.sel ts n x ω).tag = j ∧ (p.sel ts n x ω).live}

def next (n : ℕ) (x : Carry) (ω : Ω) : Carry := (p.sel ts n x ω).carry

/-- The unnormalized contribution of one candidate. -/
def branch (n : ℕ) (x : Carry) (j : ℕ) (g : Carry → ℝ) : ℝ :=
  ∫ ω, (p.chosen ts n x j).indicator (fun y => g (p.next ts n x y)) ω ∂p.P

def renewed (n : ℕ) (x : Carry) : Set (Ω × Ω) :=
  {w | (p.sel ts n x w.1).live ∧
    (p.read w.2).resume ts ((p.sel ts n x w.1).tag - 1) (p.next ts n x w.1)}

/-- The probabilistic input on a *single* law. From any fixed retained
data one may use an independent sample for the unused suffix after the
first stretch. The identity is unconditional, including the failure flag. -/
structure Fresh : Prop where
  resume_meas : ∀ n ≤ ts.length,
    MeasurableSet {w : Carry × Ω | (p.read w.2).resume ts n w.1}
  next_meas : ∀ n ≤ ts.length, ∀ x, Measurable (p.next ts n x)
  chosen_meas : ∀ n ≤ ts.length, ∀ x j, MeasurableSet (p.chosen ts n x j)
  renew_meas : ∀ n ≤ ts.length, ∀ x, MeasurableSet (p.renewed ts n x)
  renew : ∀ n ≤ ts.length, 0 < n → ∀ x, p.value ts n x = (p.P.prod p.P).real (p.renewed ts n x)

variable {p ts} {n : ℕ}

theorem Fresh.unit (h : p.Fresh ts) (hn : n ≤ ts.length) : UnitTest (p.value ts n) :=
  ⟨(measurable_measure_prodMk_left (ν := p.P) (h.resume_meas _ hn)).ennreal_toReal,
   fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩⟩

theorem value_zero (p : Process Ω) (ts : List ℝ) (x : Carry) : p.value ts 0 x = 1 := by
  simp [value,Data.resume,Data.run]

/-- Integrating over the second independent sample gives the continuation
probability, killed on failed stretches. -/
def cont (p : Process Ω) (ts : List ℝ) (n : ℕ) (x : Carry) (f : ℕ → Carry → ℝ) (ω : Ω) : ℝ :=
  if (p.sel ts n x ω).live then f ((p.sel ts n x ω).tag-1) (p.next ts n x ω) else 0

theorem Fresh.val_eq (h : p.Fresh ts) (hn : n ≤ ts.length) (h0 : 0 < n) (x : Carry) :
    p.value ts n x = ∫ ω, p.cont ts n x (p.value ts) ω ∂p.P := by
  classical
  rw [h.renew _ hn h0 x, measureReal_def, Measure.prod_apply (h.renew_meas _ hn x),
    ← integral_toReal (measurable_measure_prodMk_left (h.renew_meas _ hn x)).aemeasurable
      (ae_of_all _ fun _ => measure_lt_top _ _)]
  apply integral_congr_ae
  filter_upwards with ω
  by_cases hl : (p.sel ts n x ω).live
  · simp only [cont,hl,ite_true,value,measureReal_def]
    congr 2
    ext y
    exact and_iff_right hl
  · have he : Prod.mk ω ⁻¹' p.renewed ts n x = ∅ := by
      ext y
      simp [renewed,hl]
    simp [cont,hl,he]

def part (p : Process Ω) (ts : List ℝ) (n : ℕ) (x : Carry) (f : ℕ → Carry → ℝ) (j : ℕ) :=
  (p.chosen ts n x j).indicator (fun y => f (j-1) (p.next ts n x y))

theorem cont_sum (p : Process Ω) (ts : List ℝ) (n : ℕ) (x : Carry) (f : ℕ → Carry → ℝ) :
    p.cont ts n x f = fun ω => ∑ j ∈ Finset.range (n+1), p.part ts n x f j ω := by
  classical
  funext ω
  have hj := (p.read ω).first_le ts n x
  have hm : (p.sel ts n x ω).tag ∈ Finset.range (n+1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  rw [Finset.sum_eq_single_of_mem _ hm]
  · by_cases hl : (p.sel ts n x ω).live <;> simp [cont,part,chosen,indicator,hl]
  · intro j _ hne
    simp [part,chosen,indicator,Ne.symm hne]

theorem Fresh.part_int (h : p.Fresh ts) (hn : n ≤ ts.length) (x : Carry)
    {f : ℕ → Carry → ℝ} (hf : ∀ k ≤ ts.length, UnitTest (f k)) {j : ℕ}
    (hj : j ∈ Finset.range (n+1)) : Integrable (p.part ts n x f j) p.P := by
  have hj' := Finset.mem_range.mp hj
  have hg := hf (j-1) (by omega)
  have hu : UnitTest (fun y => f (j-1) (p.next ts n x y)) :=
    ⟨hg.meas.comp (h.next_meas _ hn x),fun y => hg.range _⟩
  exact (hu.int p.P).indicator (h.chosen_meas _ hn x j)

theorem Fresh.cont_int (h : p.Fresh ts) (hn : n ≤ ts.length) (x : Carry)
    {f : ℕ → Carry → ℝ} (hf : ∀ k ≤ ts.length, UnitTest (f k)) :
    Integrable (p.cont ts n x f) p.P := by
  rw [cont_sum]
  exact integrable_finsetSum _ fun _ hj => h.part_int hn x hf hj

theorem Fresh.expand (h : p.Fresh ts) (hn : n ≤ ts.length) (x : Carry)
    {f : ℕ → Carry → ℝ} (hf : ∀ k ≤ ts.length, UnitTest (f k)) :
    (∫ ω, p.cont ts n x f ω ∂p.P) = ∑ j ∈ Finset.range (n+1), p.branch ts n x j (f (j-1)) := by
  rw [cont_sum, integral_finsetSum _ fun _ hj => h.part_int hn x hf hj]
  rfl

theorem average_bound {α : Type*} [MeasurableSpace α] {M : Measure α} [IsProbabilityMeasure M]
    {f g : α → ℝ} {e : ℝ} (hf : Integrable f M) (hg : Integrable g M)
    (he : ∀ a, |f a - g a| ≤ e) :
    |(∫ a, f a ∂M) - ∫ a, g a ∂M| ≤ e := by
  rw [← integral_sub hf hg]
  refine abs_integral_le_integral_abs.trans ?_
  simpa only [integral_const,probReal_univ,one_smul,Pi.sub_apply] using
    (integral_mono (hf.sub hg).abs (integrable_const e) he)

variable {q : Process Ω} {ε : ℝ}

/-- A comparison on each possible end, tested against arbitrary bounded
measurable functions of the retained data, before any conditioning. -/
def Match (p q : Process Ω) (ts : List ℝ) (ε : ℝ) : Prop :=
  ∀ n ≤ ts.length, 0 < n → ∀ x, ∀ j ≤ n, ∀ g : Carry → ℝ, UnitTest g →
    |p.branch ts n x j g - q.branch ts n x j g| ≤ ε

theorem Match.one (h : p.Match q ts ε) (hp : p.Fresh ts) (hq : q.Fresh ts)
    (hn : n ≤ ts.length) (h0 : 0 < n) (x : Carry) :
    |(∫ ω, p.cont ts n x (q.value ts) ω ∂p.P) -
     (∫ ω, q.cont ts n x (q.value ts) ω ∂q.P)| ≤ ((n:ℝ)+1)*ε := by
  have hu : ∀ k ≤ ts.length, UnitTest (q.value ts k) := fun _ hk => hq.unit hk
  rw [hp.expand hn x hu,hq.expand hn x hu,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ Finset.range (n+1), ε := by
      refine Finset.sum_le_sum ?_
      intro j hj
      have hj' := Finset.mem_range.mp hj
      exact h n hn h0 x j (by omega) _ (hu _ (by omega))
    _ = _ := by simp

/-- At most N stretches with at most N+1 candidates each. The error on
the future contracts before the errors on the current candidates are added. -/
theorem Match.bound (h : p.Match q ts ε) (hp : p.Fresh ts) (hq : q.Fresh ts)
    (he : 0 ≤ ε) (hn : n ≤ ts.length) (x : Carry) :
    |p.value ts n x - q.value ts n x| ≤ (n:ℝ) * ((ts.length:ℝ)+1) * ε := by
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    cases n with
    | zero => simp [value_zero]
    | succ n =>
      have h0 : 0 < n+1 := Nat.succ_pos _
      rw [hp.val_eq hn h0 x,hq.val_eq hn h0 x]
      refine (abs_sub_le _ (∫ ω, p.cont ts (n+1) x (q.value ts) ω ∂p.P) _).trans ?_
      have hstep :
          |(∫ ω, p.cont ts (n+1) x (p.value ts) ω ∂p.P) -
           (∫ ω, p.cont ts (n+1) x (q.value ts) ω ∂p.P)| ≤
            (n:ℝ) * ((ts.length:ℝ)+1) * ε := by
        refine average_bound (hp.cont_int hn x fun _ hk => hp.unit hk)
          (hp.cont_int hn x fun _ hk => hq.unit hk) ?_
        intro ω
        have hj : (p.sel ts (n+1) x ω).tag ≤ n+1 := (p.read ω).first_le ts _ x
        unfold cont
        split
        · refine (ih _ (by omega) (by omega) _).trans ?_
          gcongr
          omega
        · rw [sub_self,abs_zero]
          positivity
      refine (add_le_add hstep (h.one hp hq hn h0 x)).trans ?_
      have hm : (((n+1:ℕ):ℝ)+1)*ε ≤ ((ts.length:ℝ)+1)*ε := by gcongr
      rw [Nat.cast_succ] at hm ⊢
      linarith

end Process
end KSZ.Switch


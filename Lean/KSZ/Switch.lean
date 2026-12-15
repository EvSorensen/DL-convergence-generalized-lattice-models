import KSZ.Contact

/-!
# Deterministic switching on a finite schedule

A list records the right endpoint of each block. Tests are read only
from the designated finite set, including an endpoint when it belongs
to that set. A failed test clears the success flag permanently, but
the same switching rule is followed down the rest of the list.
-/

open Set
noncomputable section
namespace KSZ.Switch

/-- The last block may be short. In particular a singleton interval
has the one-block schedule consisting of its only point. -/
inductive Schedule (r b : ℝ) : ℝ → List ℝ → Prop
  | last {a : ℝ} (lo : a ≤ b) (hi : b ≤ a + 2*r) : Schedule r b a [b]
  | next {a : ℝ} {ts : List ℝ} (tail : Schedule r b (a + 2*r) ts) :
      Schedule r b a ((a + 2*r) :: ts)

variable {r a b : ℝ} {ts : List ℝ}

theorem Schedule.ordered (h : Schedule r b a ts) (hr : 0 < r) : a ≤ b := by
  induction h with
  | last lo _ => exact lo
  | next _ ih => linarith

theorem Schedule.singleton (hr : 0 < r) (a : ℝ) : Schedule r a a [a] :=
  .last le_rfl (by linarith)

private theorem bounded_schedule (hr : 0 < r) (hab : a ≤ b) (n : ℕ)
    (hn : b ≤ a + (n:ℝ)*(2*r)) : ∃ ts, Schedule r b a ts ∧ ts.length ≤ n+1 := by
  induction n generalizing a with
  | zero =>
    rw [Nat.cast_zero, zero_mul] at hn
    exact ⟨[b], .last hab (by linarith), by simp⟩
  | succ n ih =>
    by_cases hi : b ≤ a + 2*r
    · exact ⟨[b], .last hab hi, by simp⟩
    rw [Nat.cast_succ] at hn
    obtain ⟨us,hu,hl⟩ := ih (le_of_not_ge hi) (by linarith)
    exact ⟨_,.next hu,by rw [List.length_cons]; omega⟩

/-- A deterministic schedule with a bound on the number of decisions. -/
theorem schedule_exists (hr : 0 < r) (hab : a ≤ b) :
    ∃ ts, Schedule r b a ts ∧ ts.length ≤ ⌈(b-a)/(2*r)⌉₊ + 1 := by
  apply bounded_schedule hr hab
  have h := (div_le_iff₀ (by positivity : 0 < 2*r)).mp (Nat.le_ceil ((b-a)/(2*r)))
  linarith

inductive Mode
  | input
  | output
  deriving DecidableEq

def Mode.other : Mode → Mode
  | .input => .output
  | .output => .input

theorem Mode.twice (m : Mode) : m.other.other = m := by cases m <;> rfl

structure State where
  mode : Mode
  passed : Prop

/-- The short evolution is observed through Y. There is no regularity
condition on the upper barrier U. -/
structure Data where
  r : ℝ
  L : ℝ → ℝ
  U : ℝ → ℝ
  f : ℝ → ℝ
  Y : ℝ → ℝ
  tests : Finset ℝ

namespace Data
variable (d : Data)

/-- All positions used by the decisions and the scheduled tests. -/
def sites (a : ℝ) (ts : List ℝ) : Set ℝ :=
  {x | x = a ∨ x ∈ ts ∨ x ∈ d.tests}

def margin (m : Mode) (x : ℝ) : ℝ :=
  match m with
  | .input => d.L x + 10*d.r - d.f x
  | .output => d.Y x - d.L x

def test (m : Mode) (x : ℝ) : Prop :=
  match m with
  | .input => d.L x ≤ d.f x
  | .output => d.Y x ≤ d.U x

def direct (a b : ℝ) : Prop :=
  ∀ x ∈ d.tests, x ∈ Icc a b → d.L x ≤ d.f x ∧ d.Y x ≤ d.U x

def initial (a z : ℝ) : State :=
  ⟨if 5*d.r ≤ z - d.L a then .output else .input, True⟩

/-- A decision uses only the current mode and its margin at the left
endpoint. The success flag does not influence any later decision. -/
def advance (a b : ℝ) (s : State) : State :=
  if 4*d.r < d.margin s.mode a then
    ⟨s.mode, s.passed ∧ ∀ x ∈ d.tests, x ∈ Icc a b → d.test s.mode x⟩
  else ⟨s.mode.other, s.passed⟩

def run : ℝ → List ℝ → State → State
  | _, [], s => s
  | a, b :: tail, s => run b tail (d.advance a b s)

def success (a z : ℝ) (ts : List ℝ) : Prop :=
  (d.run a ts (d.initial a z)).passed

/-- Good-event assumptions on only the observed finite set. -/
structure Good (S : Set ℝ) : Prop where
  pos : 0 < d.r
  included : ∀ x ∈ d.tests, x ∈ S
  separated : ∀ x ∈ d.tests, d.L x + 10*d.r ≤ d.U x
  change : ∀ x ∈ S, |d.Y x - d.f x| ≤ d.r/10
  osc : ∀ a ∈ S, ∀ x ∈ S, |x-a| ≤ 4*d.r →
    |d.L x - d.L a| ≤ d.r ∧ |d.f x - d.f a| ≤ d.r/10 ∧ |d.Y x - d.Y a| ≤ d.r/10

def safe (a : ℝ) (s : State) : Prop := 29*d.r < 10*d.margin s.mode a

private theorem direct_split {c : ℝ} (hac : a ≤ c) (hcb : c ≤ b) :
    d.direct a b ↔ d.direct a c ∧ d.direct c b := by
  constructor
  · intro h
    exact ⟨fun x hx hh => h x hx ⟨hh.1,hh.2.trans hcb⟩,
      fun x hx hh => h x hx ⟨hac.trans hh.1,hh.2⟩⟩
  · rintro ⟨hl,hr⟩ x hx hx'
    rcases le_total x c with h | h
    · exact hl x hx ⟨hx'.1,h⟩
    · exact hr x hx ⟨h,hx'.2⟩

variable {d : Data} {S : Set ℝ} {x z : ℝ}

theorem Good.start (h : d.Good S) (ha : a ∈ S) (hz : |d.f a - z| ≤ d.r/10) :
    d.safe a (d.initial a z) := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (h.change a ha)
  obtain ⟨h₃,h₄⟩ := abs_le.mp hz
  unfold safe initial
  split <;> simp only [margin] <;> linarith [h.pos]

private theorem Good.total (h : d.Good S) (m : Mode) (hx : x ∈ S) :
    99*d.r/10 ≤ d.margin m x + d.margin m.other x := by
  have hh := (abs_le.mp (h.change x hx)).1
  cases m <;> simp only [Mode.other,margin] <;> linarith

private theorem Good.variation (h : d.Good S) (m : Mode) (ha : a ∈ S) (hx : x ∈ S)
    (hd : |x-a| ≤ 4*d.r) : |d.margin m x - d.margin m a| ≤ 11*d.r/10 := by
  obtain ⟨hL,hf,hY⟩ := h.osc a ha x hx hd
  obtain ⟨l₁,l₂⟩ := abs_le.mp hL
  obtain ⟨f₁,f₂⟩ := abs_le.mp hf
  obtain ⟨y₁,y₂⟩ := abs_le.mp hY
  cases m <;> simp only [margin, abs_le] <;> constructor <;> linarith

/-- A sufficiently high margin guarantees the inequality of the other mode. -/
private theorem Good.automatic (h : d.Good S) (m : Mode) (hx : x ∈ d.tests)
    (hh : d.r/10 ≤ d.margin m x) : d.test m.other x := by
  have hY := (abs_le.mp (h.change x (h.included x hx))).2
  cases m <;> simp only [margin,Mode.other,test] at hh ⊢ <;> linarith [h.separated x hx]

private theorem together (d : Data) (m : Mode) (x : ℝ) :
    d.test m x ∧ d.test m.other x ↔ d.L x ≤ d.f x ∧ d.Y x ≤ d.U x := by
  cases m
  · exact Iff.rfl
  · exact and_comm

/-- The invariant at a decision point is a margin strictly above 2.9r.
A tested step preserves it. A skipped step restores the stronger 4.8r
margin in the new mode and satisfies both direct inequalities. -/
theorem Good.step (h : d.Good S) (ha : a ∈ S) (hb : b ∈ S)
    (hab : a ≤ b) (hlen : b ≤ a+2*d.r) (s : State) (hs : d.safe a s) :
    d.safe b (d.advance a b s) ∧
    ((d.advance a b s).passed ↔ s.passed ∧ d.direct a b) := by
  have hv (x : ℝ) (hx : x ∈ S) (hx' : x ∈ Icc a b) :
      |d.margin s.mode x - d.margin s.mode a| ≤ 11*d.r/10 := by
    apply h.variation _ ha hx
    rw [abs_le]
    constructor <;> linarith [h.pos,hx'.1,hx'.2]
  have hend : b ∈ Icc a b := ⟨hab,le_rfl⟩
  unfold advance
  split
  · rename_i hm
    have large (x : ℝ) (hx : x ∈ S) (hx' : x ∈ Icc a b) :
        29*d.r < 10*d.margin s.mode x := by
      linarith [(abs_le.mp (hv x hx hx')).1]
    refine ⟨large b hb hend, and_congr_right fun _ => ?_⟩
    constructor
    · intro ht x hx hx'
      refine (together d s.mode x).mp ⟨ht x hx hx',h.automatic _ hx ?_⟩
      linarith [large x (h.included x hx) hx',h.pos]
    · intro ht x hx hx'
      exact ((together d s.mode x).mpr (ht x hx hx')).1
  · rename_i hm
    have skipped (x : ℝ) (hx : x ∈ S) (hx' : x ∈ Icc a b) :=
      skipSwitch h.pos hs (le_of_not_gt hm) (hv x hx hx') (h.total _ hx)
    have hnew : 4*d.r < d.margin s.mode.other b := (skipped b hb hend).2.2.2
    have hs' : 29*d.r < 10*d.margin s.mode.other b := by linarith [h.pos]
    refine ⟨hs', ⟨fun hpass => ⟨hpass,?_⟩,fun hp => hp.1⟩⟩
    intro x hx hx'
    obtain ⟨h₁,_,_,h₂⟩ := skipped x (h.included x hx) hx'
    apply (together d s.mode x).mp
    constructor
    · rw [← Mode.twice s.mode]
      exact h.automatic _ hx (by linarith [h.pos])
    · exact h.automatic _ hx (by linarith [h.pos])

/-- The flag at the end equals the incoming flag conjoined with
every direct test on the scheduled interval. -/
theorem Good.run_iff (h : d.Good S) (sched : Schedule d.r b a ts)
    (ha : a ∈ S) (ht : ∀ x ∈ ts, x ∈ S) (s : State) (hs : d.safe a s) :
    (d.run a ts s).passed ↔ s.passed ∧ d.direct a b := by
  induction sched generalizing s with
  | last hlo hhi =>
    exact (h.step ha (ht _ (by simp)) hlo hhi s hs).2
  | @next a us tail ih =>
    have hc : a + 2*d.r ∈ S := ht _ (by simp)
    have htail : ∀ x ∈ us, x ∈ S := fun x hx => ht x (List.mem_cons_of_mem _ hx)
    have hleft : a ≤ a+2*d.r := by linarith [h.pos]
    obtain ⟨hsafe,hpass⟩ := h.step ha hc hleft le_rfl s hs
    rw [run, ih hc htail _ hsafe, hpass, and_assoc, ← d.direct_split hleft (tail.ordered h.pos)]

/-- Equivalence with the original profile inequalities. Only the
agreement of Y with the true output at the test sites is required.
The pin z is the input value at the external anchor a−2r. -/
theorem success_iff (sched : Schedule d.r b a ts) (h : d.Good (d.sites a ts))
    (hz : |d.f a - z| ≤ d.r/10) (ht : ∀ x ∈ d.tests, x ∈ Icc a b)
    (A : ℝ → ℝ) (hA : ∀ x ∈ d.tests, d.Y x = A x) :
    d.success a z ts ↔ ∀ x ∈ d.tests, d.L x ≤ d.f x ∧ A x ≤ d.U x := by
  have ha : a ∈ d.sites a ts := Or.inl rfl
  have hs : ∀ x ∈ ts, x ∈ d.sites a ts := fun _ hx => Or.inr (Or.inl hx)
  unfold success
  rw [h.run_iff sched ha hs _ (h.start ha hz)]
  constructor
  · intro hp x hx
    rw [← hA x hx]
    exact hp.2 x hx (ht _ hx)
  · intro hp
    refine ⟨trivial,?_⟩
    intro x hx _
    rw [hA x hx]
    exact hp x hx

end Data
end KSZ.Switch


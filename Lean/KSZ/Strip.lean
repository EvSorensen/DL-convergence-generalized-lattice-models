import KSZ.Stretch

/-!
# Coordinates read by a stretch

All coordinates use the caller's deterministic space normalization.
A cut between two stretches is marked by an input height. The next
sample is read relative to that height.
-/
open Set MeasureTheory
noncomputable section
namespace KSZ.Switch

abbrev Strip := (ℝ → ℝ) × ℝ
abbrev Remainder := (ℝ → ℝ) × (ℝ → ℝ)

def sites (S : Finset ℝ) (ts : List ℝ) : Finset ℝ := insert 0 (ts.toFinset ∪ S)

def source (r a : ℝ) (m : Mode) := if m = .input then a else a-2*r
def splitAt (r b : ℝ) (m : Mode) := if m = .input then b else b+2*r

namespace Data
variable (d : Data)

/-- The observations of the current mode include only finitely many
sites and the connecting height at the deterministic candidate end. -/
def readAt (m : Mode) (x : ℝ) := if m = .input then d.f x else d.Y x

def strip (F : Finset ℝ) (m : Mode) (a b : ℝ) : Strip :=
  (fun x => if x ∈ F ∧ x ∈ Icc a b then d.readAt m x - d.f (source d.r a m) else 0,
    d.f (splitAt d.r b m) - d.f (source d.r a m))

/-- At an input start there is a full block before any output can be
read. At an output start the input anchor is a full block to its left. -/
def remainder (F : Finset ℝ) (v : ℝ) : Remainder :=
  (fun x => if v ≤ x then d.f x - d.f v else 0,
   fun x => if x ∈ F ∧ v + 2*d.r ≤ x then d.Y x - d.f v else 0)

def fromStrip (m : Mode) (b : ℝ) (p : Strip) : Data :=
  {d with f := if m = .input then p.1 else fun x => if x = b+2*d.r then p.2 else 0,
          Y := p.1}

def fromRemainder (p : Remainder) : Data := {d with f := p.1, Y := p.2}

structure Same (e : Data) : Prop where
  radius : d.r = e.r
  lower : d.L = e.L
  upper : d.U = e.U
  tests : d.tests = e.tests

variable {d} {e : Data} {m : Mode} {x : ℝ}

theorem Same.symm (h : d.Same e) : e.Same d :=
  ⟨h.radius.symm,h.lower.symm,h.upper.symm,h.tests.symm⟩

theorem Same.recenter (h : d.Same e) (a : ℝ) (y : Carry) :
    (d.recenter a y).Same (e.recenter a y) := ⟨h.radius,h.lower,h.upper,h.tests⟩

theorem Same.margin (h : d.Same e) (hr : d.readAt m x = e.readAt m x) :
    d.margin m x = e.margin m x := by
  cases m <;> simp [readAt] at hr <;> simp [Data.margin,hr,h.lower,h.radius]

theorem Same.test (h : d.Same e) (hr : d.readAt m x = e.readAt m x) :
    d.test m x ↔ e.test m x := by
  cases m <;> simp [readAt] at hr <;> simp [Data.test,hr,h.lower,h.upper]

theorem Same.advance (h : d.Same e) {a b : ℝ} {s : State}
    (hr : d.readAt s.mode a = e.readAt s.mode a)
    (ht : ∀ x ∈ d.tests, x ∈ Icc a b → d.readAt s.mode x = e.readAt s.mode x) :
    d.advance a b s = e.advance a b s := by
  have he : (∀ x ∈ d.tests, x ∈ Icc a b → d.test s.mode x) =
      (∀ x ∈ e.tests, x ∈ Icc a b → e.test s.mode x) := by
    rw [← h.tests]
    exact propext (forall_congr' fun x => forall_congr' fun hx =>
      forall_congr' fun hij => h.test (ht x hx hij))
  rw [Data.advance,Data.advance,he,h.margin hr,h.radius]

theorem read_recenter (d : Data) (a : ℝ) (x : Carry) (z : ℝ) (m : Mode) :
    (d.recenter a x).readAt m z = d.readAt m z + (x.2 - d.f (source d.r a x.1)) := by
  cases m <;> simp [recenter,readAt,source]

end Data
end KSZ.Switch

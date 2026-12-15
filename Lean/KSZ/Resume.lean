import KSZ.Stretch

/-!
# Restarting exactly at the first switch

The schedule is indexed by the number of decisions still to be made.
The last decision may be short. Every skip with a nonempty suffix
covers exactly two radii, so the retained height reproduces the old
vertical translation for either new mode.
-/

noncomputable section
namespace KSZ.Switch

variable {r a b : ℝ} {ts : List ℝ} {n : ℕ}

/-- Peel off one decision from a suffix. The endpoint of that decision
is the starting point of the next suffix, including the empty one. -/
theorem drop_startAt (hn : n+1 ≤ ts.length) :
    ts.drop (ts.length-(n+1)) = startAt ts n :: ts.drop (ts.length-n) := by
  have hi : ts.length - (n+1) < ts.length := by omega
  have he : ts.length - n = ts.length - (n+1) + 1 := by omega
  rw [startAt, he, List.getElem?_cons_succ, List.getElem?_eq_getElem hi]
  exact List.drop_eq_getElem_cons hi

@[simp] theorem startAt_length (ts : List ℝ) : startAt ts ts.length = 0 := by
  simp [startAt]

namespace Schedule

private theorem drop (hs : Schedule r b a ts) {i : ℕ} (hi : i < ts.length) :
    Schedule r b (((a :: ts)[i]?).getD 0) (ts.drop i) := by
  induction hs generalizing i with
  | last lo hi' =>
    have : i = 0 := by simp at hi; omega
    subst i
    exact .last lo hi'
  | next tail ih =>
    cases i with
    | zero => exact .next tail
    | succ j =>
      rw [List.getElem?_cons_succ,List.drop_succ_cons]
      exact ih (by simpa using hi)

private theorem endpoint (hs : Schedule r b a ts) :
    ((a :: ts)[ts.length]?).getD 0 = b := by
  induction hs with
  | last => rfl
  | next _ ih => rw [List.length_cons,List.getElem?_cons_succ]; exact ih

theorem startAt_zero (hs : Schedule r b 0 ts) : startAt ts 0 = b := hs.endpoint

theorem suffix (hs : Schedule r b 0 ts) (hp : 0 < n) (hn : n ≤ ts.length) :
    Schedule r b (startAt ts n) (ts.drop (ts.length - n)) :=
  hs.drop (by omega)

private theorem full {c : ℝ} (hs : Schedule r b a (c :: ts)) (hp : 0 < ts.length) :
    c = a + 2*r := by
  cases hs with
  | last => simp at hp
  | next => rfl

theorem startAt_next (hs : Schedule r b 0 ts) (hp : 0 < n) (hn : n+1 ≤ ts.length) :
    startAt ts n = startAt ts (n+1) + 2*r := by
  have h := hs.suffix (Nat.succ_pos _) hn
  rw [drop_startAt hn] at h
  exact h.full (by rw [List.length_drop]; omega)

/-- The last decision need not have full length. -/
theorem startAt_step (hs : Schedule r b 0 ts) (hr : 0 < r) (hn : n+1 ≤ ts.length) :
    startAt ts (n+1) ≤ startAt ts n ∧ startAt ts n ≤ startAt ts (n+1) + 2*r := by
  cases n with
  | succ n =>
    rw [hs.startAt_next (Nat.succ_pos n) hn]
    exact ⟨by linarith,le_rfl⟩
  | zero =>
    have h := hs.suffix (Nat.succ_pos _) hn
    rw [drop_startAt hn,hs.startAt_zero,Nat.sub_zero,List.drop_length] at h
    rw [hs.startAt_zero]
    have last {x : ℝ} (he : Schedule r b x [b]) : x ≤ b ∧ b ≤ x + 2*r := by
      cases he with
      | last hlo hhi => exact ⟨hlo,hhi⟩
      | next hu => cases hu
    exact last h

theorem startAt_le (hs : Schedule r b 0 ts) (hr : 0 < r) {j n : ℕ}
    (hn : n ≤ ts.length) (hj : j ≤ n) : startAt ts n ≤ startAt ts j := by
  induction hj with
  | refl => exact le_rfl
  | step _ ih => exact (hs.startAt_step hr hn).1.trans (ih (by omega))

theorem startAt_bounds (hs : Schedule r b 0 ts) (hr : 0 < r) {j n : ℕ}
    (hn : n ≤ ts.length) (hj : j ≤ n) :
    0 ≤ startAt ts n ∧ startAt ts n ≤ startAt ts j ∧ startAt ts j ≤ b :=
  ⟨(startAt_length ts).symm.le.trans (hs.startAt_le hr le_rfl hn),
    hs.startAt_le hr hn hj,
    (hs.startAt_le hr (hj.trans hn) (Nat.zero_le _)).trans hs.startAt_zero.le⟩

end Schedule

namespace Data
variable (d : Data)

/-- An incoming failure cannot be repaired by a later success. The mode
decisions themselves are independent of the incoming flag. -/
theorem run_passed (a : ℝ) (ts : List ℝ) (m : Mode) (P : Prop) :
    (d.run a ts ⟨m,P⟩).passed ↔ P ∧ (d.run a ts ⟨m,True⟩).passed := by
  induction ts generalizing a m P with
  | nil => simp [run]
  | cons b us ih =>
    rw [run,run]
    by_cases h : 4*d.r < d.margin m a
    · simp only [advance,h,ite_true,true_and]
      let T := ∀ x ∈ d.tests, x ∈ Set.Icc a b → d.test m x
      rw [ih b m (P ∧ T),ih b m T,and_assoc]
    · simp only [advance,h,ite_false]
      exact ih b m.other P

/-- Reading a new pin from a translated input and restarting there
reproduces the same translation of both observations. -/
theorem recenter_again (a : ℝ) (x : Carry) (b : ℝ) (m : Mode) :
    d.recenter b (m, (d.recenter a x).f (if m = .input then b else b - 2*d.r)) =
      d.recenter a x := by
  simp [recenter]

@[simp] theorem resume_zero (ts : List ℝ) (x : Carry) : d.resume ts 0 x := by
  simp [resume,run]

/-- Keep the translation fixed throughout the initial stretch, while
allowing the current state to carry the result of earlier tests. -/
private theorem run_first (hs : Schedule d.r b 0 ts) (D : Data)
    (hD : ∀ c m, d.recenter c (m, D.f (if m = .input then c else c - 2*d.r)) = D)
    (hn : n ≤ ts.length) (s : State) :
    let a := startAt ts n
    let us := ts.drop (ts.length - n)
    let e := D.stretch a us s
    (D.run a us s).passed ↔ e.live ∧ d.resume ts (e.tag - 1) e.carry := by
  induction n generalizing s with
  | zero => simp [run,stretch]
  | succ n ih =>
    dsimp only
    rw [drop_startAt hn,run,stretch]
    split
    · exact ih (by omega) _
    · rename_i hskip
      rw [advance,ite_eq_right hskip]
      by_cases hp : n = 0
      · subst n
        simp [run]
      have hl : (ts.drop (ts.length-n)).length = n := by rw [List.length_drop]; omega
      have hne : (ts.drop (ts.length-n)).isEmpty = false := by
        simp
        omega
      have hpin : d.recenter (startAt ts n) (s.mode.other,
          D.f (if s.mode = .input then startAt ts (n+1) else startAt ts n)) = D := by
        have he : (if s.mode = .input then startAt ts (n+1) else startAt ts n) =
            (if s.mode.other = .input then startAt ts n else startAt ts n - 2*d.r) := by
          cases s.mode <;> simp [Mode.other,hs.startAt_next (by omega : 0 < n) hn]
        rw [he,hD]
      simp only [hne,Bool.false_eq_true,ite_false,hl,Nat.add_sub_cancel]
      rw [run_passed]
      simp only [resume,hpin]

/-- Split the deterministic test at the first skipped decision. With
no skip, or a skip on the last decision, the suffix is empty and
carries no extra constraint. -/
theorem resume_first {ts : List ℝ} {b : ℝ} (hs : Schedule d.r b 0 ts)
    {n : ℕ} (hn : n ≤ ts.length) (x : Carry) :
    d.resume ts n x ↔ (d.first ts n x).live ∧
      d.resume ts ((d.first ts n x).tag-1) (d.first ts n x).carry :=
  d.run_first hs (d.recenter (startAt ts n) x) (d.recenter_again _ x) hn ⟨x.1,True⟩

end Data
end KSZ.Switch


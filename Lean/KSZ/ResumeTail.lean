import KSZ.StretchTag

/-!
# Sufficiency of the observations after a stretch

Only input values from the source onward are needed. Output values are
needed two radii later, at finitely many specified sites. If an input
start has a shortened initial step, that step ends the procedure.
-/

open Set
noncomputable section
namespace KSZ.Switch.Data

variable {ts : List ℝ} {b r : ℝ} {n : ℕ} {d e : Data}

/-- Reads of one input and one output, with their different left
cutoffs, suffice to determine the entire state at the right endpoint. -/
theorem Same.run_tail (he : d.Same e) (hs : Schedule d.r b 0 ts) (hr : 0 < d.r)
    {v : ℝ} (hf : ∀ z, v ≤ z → d.f z = e.f z)
    (hy : ∀ z ∈ Switch.sites d.tests ts, v + 2*d.r ≤ z → d.Y z = e.Y z)
    (hn : n ≤ ts.length) (s : State) (hv : v ≤ startAt ts n)
    (ho : s.mode = .output → v + 2*d.r ≤ startAt ts n) :
    d.run (startAt ts n) (ts.drop (ts.length-n)) s =
      e.run (startAt ts n) (ts.drop (ts.length-n)) s := by
  induction n generalizing s with
  | zero => simp [run]
  | succ n ih =>
    have read (z : ℝ) (hz : z ∈ Switch.sites d.tests ts) (hle : startAt ts (n+1) ≤ z) :
        d.readAt s.mode z = e.readAt s.mode z := by
      cases hm : s.mode with
      | input => exact hf z (hv.trans hle)
      | output => exact hy z hz ((ho hm).trans hle)
    have ha := start_mem d.tests ts (n+1)
    have ha' := he.advance (s := s) (b := startAt ts n) (read _ ha le_rfl)
      (fun z hz h => read z (test_mem ts hz) h.1)
    rw [drop_startAt hn,run,run,← ha']
    by_cases h0 : n = 0
    · subst n
      simp [run]
    have heq := hs.startAt_next (Nat.pos_of_ne_zero h0) hn
    exact ih (by omega) _ (by linarith) (fun _ => by linarith)

/-- The full suffix test is a function of the remainder, with no
reference to the incoming vertical translation except through x. -/
theorem resume_tail (d e : Data) (he : d.Same e) {ts : List ℝ} {b : ℝ}
    (hs : Schedule d.r b 0 ts) (hr : 0 < d.r) {n : ℕ} (hn : n ≤ ts.length) (x : Carry) :
    d.resume ts n x ↔
      (e.fromRemainder (d.remainder (Switch.sites d.tests ts)
        (source d.r (startAt ts n) x.1))).resume ts n x := by
  let a := startAt ts n
  let v := source d.r a x.1
  let F := Switch.sites d.tests ts
  let g := e.fromRemainder (d.remainder F v)
  have hg : d.Same g := ⟨he.radius,he.lower,he.upper,he.tests⟩
  have hzero : g.f (source g.r a x.1) = 0 := by
    rw [← hg.radius]
    change (if v ≤ v then d.f v - d.f v else 0) = 0
    simp
  have hf (z : ℝ) (hz : v ≤ z) : (d.recenter a x).f z = (g.recenter a x).f z := by
    change d.f z + (x.2 - d.f v) = g.f z + (x.2 - g.f (source g.r a x.1))
    have heq : g.f z = d.f z - d.f v := ite_eq_left hz
    rw [heq,hzero]
    ring
  have hy (z : ℝ) (hz : z ∈ F) (h : v + 2*d.r ≤ z) :
      (d.recenter a x).Y z = (g.recenter a x).Y z := by
    change d.Y z + (x.2 - d.f v) = g.Y z + (x.2 - g.f (source g.r a x.1))
    have heq : g.Y z = d.Y z - d.f v := ite_eq_left (And.intro hz h)
    rw [heq,hzero]
    ring
  have hv : v ≤ a := by unfold v source; split <;> linarith
  have ho (h : x.1 = .output) : v + 2*d.r ≤ a := by simp [v,source,h]
  have eq := (hg.recenter a x).run_tail hs hr hf hy hn ⟨x.1,True⟩ hv ho
  change ((d.recenter a x).run a _ _).passed ↔ ((g.recenter a x).run a _ _).passed
  rw [eq]

/-- A skip with a nonempty suffix determines its new input anchor from
the tag and the *incoming* mode, before any branch is sampled. -/
private theorem anchor_stretch (D : Data) (hs : Schedule r b 0 ts)
    (hn : n ≤ ts.length) (s : State)
    (h : 1 < (D.stretch (startAt ts n) (ts.drop (ts.length-n)) s).tag) :
    let u := D.stretch (startAt ts n) (ts.drop (ts.length-n)) s
    source r (startAt ts (u.tag-1)) u.carry.1 = splitAt r (startAt ts u.tag) s.mode := by
  induction n generalizing s with
  | zero => simp [stretch] at h
  | succ n ih =>
    dsimp only
    rw [drop_startAt hn,stretch] at h ⊢
    split
    · rename_i hkeep
      rw [ite_eq_left hkeep] at h
      have hm : (D.advance (startAt ts (n+1)) (startAt ts n) s).mode = s.mode := by
        simp [advance,hkeep]
      rw [← hm]
      exact ih (by omega) _ h
    · rename_i hskip
      rw [ite_eq_right hskip] at h
      have hl : (ts.drop (ts.length-n)).length = n := drop_len (by omega)
      change 1 < (ts.drop (ts.length-n)).length + 1 at h
      have hp : 0 < n := by omega
      have hne : (ts.drop (ts.length-n)).isEmpty = false := by simp; omega
      simp only [hne,Bool.false_eq_true,ite_false,hl,Nat.add_sub_cancel]
      cases s.mode <;> simp [source,splitAt,Mode.other,hs.startAt_next hp hn]

theorem anchor_first (d : Data) {ts : List ℝ} {b : ℝ} (hs : Schedule d.r b 0 ts)
    {n : ℕ} (hn : n ≤ ts.length) (x : Carry) (h : 1 < (d.first ts n x).tag) :
    source d.r (startAt ts ((d.first ts n x).tag - 1)) (d.first ts n x).carry.1 =
      splitAt d.r (startAt ts (d.first ts n x).tag) x.1 :=
  anchor_stretch (d.recenter (startAt ts n) x) hs hn ⟨x.1,True⟩ h

end KSZ.Switch.Data


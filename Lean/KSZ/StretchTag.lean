import KSZ.Strip
import KSZ.Resume

/-!
# Which coordinates decide a first stretch

Fix the candidate end before observing the sample. Agreement on the
observations up to that end implies agreement on its selection, on the
failure flag and on the height carried into the next stretch.
-/
open Set
noncomputable section
namespace KSZ.Switch

variable {ts : List ℝ} {j n : ℕ} {b : ℝ}

theorem start_mem (S : Finset ℝ) (ts : List ℝ) (n : ℕ) :
    startAt ts n ∈ sites S ts := by
  unfold startAt
  generalize he : (0 :: ts)[ts.length - n]? = q
  cases q with
  | none => simp [sites]
  | some a =>
    have ha : a ∈ 0 :: ts := List.mem_of_getElem? he
    simp only [List.mem_cons] at ha
    simp [sites]
    tauto

theorem test_mem {S : Finset ℝ} {x : ℝ} (ts : List ℝ) (hx : x ∈ S) :
    x ∈ sites S ts := Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)

theorem drop_len (hn : n ≤ ts.length) : (ts.drop (ts.length-n)).length = n := by
  rw [List.length_drop]
  omega

namespace Data

variable {d e : Data}

theorem Same.stretch_tag (h : d.Same e) (hr : 0 < d.r)
    (hs : Schedule d.r b 0 ts) (hn : n ≤ ts.length) {s : State}
    (ho : ∀ z ∈ Switch.sites d.tests ts, z ∈ Icc (startAt ts n) (startAt ts j) →
      d.readAt s.mode z = e.readAt s.mode z)
    (hc : d.f (splitAt d.r (startAt ts j) s.mode) = e.f (splitAt d.r (startAt ts j) s.mode))
    (ht : (d.stretch (startAt ts n) (ts.drop (ts.length-n)) s).tag = j) :
    d.stretch (startAt ts n) (ts.drop (ts.length-n)) s =
      e.stretch (startAt ts n) (ts.drop (ts.length-n)) s := by
  induction n generalizing s with
  | zero => simp [stretch]
  | succ n ih =>
    have hj : j ≤ n+1 := by
      rw [← ht]
      exact (stretch_le _ _ _ _).trans_eq (drop_len hn)
    have ha := (hs.startAt_bounds hr hn hj).2.1
    have he := h.margin (ho _ (start_mem _ _ _) ⟨le_rfl,ha⟩)
    have hn' := Nat.le_of_succ_le hn
    rw [drop_startAt hn,stretch] at ht
    rw [drop_startAt hn,stretch,stretch]
    by_cases hw : 4*d.r < d.margin s.mode (startAt ts (n+1))
    · have hw' : 4*e.r < e.margin s.mode (startAt ts (n+1)) := by rwa [← h.radius,← he]
      rw [ite_eq_left hw] at ht
      rw [ite_eq_left hw,ite_eq_left hw']
      have hj' : j ≤ n := by
        rw [← ht]
        exact (stretch_le _ _ _ _).trans_eq (drop_len hn')
      have h₁ := (hs.startAt_bounds hr hn (Nat.le_succ n)).2.1
      have h₂ := (hs.startAt_bounds hr hn' hj').2.1
      have hm : (d.advance (startAt ts (n+1)) (startAt ts n) s).mode = s.mode := by
        simp [Data.advance,hw]
      rw [← h.advance (ho _ (start_mem _ _ _) ⟨le_rfl,ha⟩)
        (fun z hz hz' => ho z (test_mem _ hz) ⟨hz'.1,hz'.2.trans h₂⟩)]
      refine ih hn' ?_ ?_ ht
      · intro z hz hzz
        rw [hm]
        exact ho z hz ⟨h₁.trans hzz.1,hzz.2⟩
      · rw [hm]; exact hc
    · have hw' : ¬ 4*e.r < e.margin s.mode (startAt ts (n+1)) := by rwa [← h.radius,← he]
      rw [ite_eq_right hw] at ht
      rw [ite_eq_right hw,ite_eq_right hw']
      change (ts.drop (ts.length-n)).length + 1 = j at ht
      rw [drop_len hn'] at ht
      subst j
      by_cases h0 : n = 0
      · simp [h0]
      · have hb := hs.startAt_next (Nat.pos_of_ne_zero h0) hn
        unfold splitAt at hc
        rw [← hb] at hc
        rw [hc]

end Data
end KSZ.Switch

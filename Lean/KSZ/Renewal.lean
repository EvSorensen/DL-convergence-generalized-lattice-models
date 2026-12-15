import KSZ.Resample
import KSZ.ResumeTail

/-!
# Restarting at the first selected endpoint

For every deterministic endpoint the event recording selection,
survival and successful continuation is the same measurable test on
the strip and on the remaining increments. We may therefore replace
the latter by an independent copy before summing over the tags.
-/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace KSZ.Switch

variable {ts : List ℝ} {b : ℝ} {n j : ℕ}

theorem Data.paired_iff (d e w : Data) (hd : d.Same e) (hw : w.Same e)
    (hr : 0 < e.r) (hs : Schedule e.r b 0 ts) (hn : n ≤ ts.length) (hj : j ≤ n) (x : Carry) :
    (d.strip (Switch.sites e.tests ts) x.1 (startAt ts n) (startAt ts j),
     w.remainder (Switch.sites e.tests ts) (splitAt e.r (startAt ts j) x.1)) ∈
      e.paired ts n j x ↔
      (d.first ts n x).tag = j ∧ (d.first ts n x).live ∧
        w.resume ts ((d.first ts n x).tag-1) (d.first ts n x).carry := by
  have hsd : Schedule d.r b 0 ts := hd.radius.symm ▸ hs
  have hrd : 0 < d.r := hd.radius.symm ▸ hr
  have hp : d.strip (Switch.sites e.tests ts) x.1 (startAt ts n) (startAt ts j) =
      d.viewStrip ts n j x := by rw [viewStrip,hd.tests]
  rw [hp]
  simp only [paired,chosenStrip,stripCarry,mem_ofPred_eq,and_assoc]
  by_cases ht : (d.first ts n x).tag = j
  · rw [← predict_eq hd hrd hsd hn hj x (Or.inl ht)]
    simp only [ht,true_and]
    refine and_congr_right fun _ => ?_
    by_cases hlast : j ≤ 1
    · simp [show j-1 = 0 by omega]
    have ha := d.anchor_first hsd hn x (by omega)
    rw [ht,hd.radius] at ha
    have hh := w.resume_tail e hw (b := b) (ts := ts) (hw.radius.symm ▸ hs)
      (hw.radius.symm ▸ hr) (n := j-1) (by omega) (d.first ts n x).carry
    rw [hw.tests,hw.radius,ha] at hh
    exact hh.symm
  · have ht' : (e.predict ts n j x (d.viewStrip ts n j x)).tag ≠ j := by
      intro h
      exact ht ((congrArg EndPoint.tag (predict_eq hd hrd hsd hn hj x (Or.inr h))).trans h)
    simp only [ht,ht',false_and]

namespace Process
variable {Ω : Type*} [MeasurableSpace Ω]

theorem fresh_of_indep (p : Process Ω) (e : Data) (h : Data.Family p.read)
    (hd : ∀ w, (p.read w).Same e) (hr : 0 < e.r) (hs : Schedule e.r b 0 ts)
    (hi : ∀ m a v, a ≤ v →
      IndepFun (fun w => (p.read w).strip (sites e.tests ts) m a v)
        (fun w => (p.read w).remainder (sites e.tests ts) (splitAt e.r v m)) p.P) :
    p.Fresh ts := by
  apply p.fresh_of_renew ts h
  intro n hn _ x
  have ht := h.first_tag ts n (x := fun _ => x) measurable_const
  have hrm := h.resume ts n (x := fun _ => x) measurable_const
  rw [value,split_tag _ ht (fun w => (p.read w).first_le ts n x) hrm,
    split_tag (fun w : Ω × Ω => ((p.read w.1).first ts n x).tag) (ht.comp measurable_fst)
      (fun w => (p.read w.1).first_le ts n x) (p.renewed_meas ts h n x)]
  refine Finset.sum_congr rfl ?_
  intro j hj
  have hj' : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hu := resample (hi x.1 _ _ (hs.startAt_le hr hn hj'))
    (h.strip _ _ _ _) (h.remainder _ _) (e.paired_meas ts n j x)
  refine Eq.trans ?_ (hu.trans ?_)
  · apply congrArg p.P.real
    ext w
    have hsd : Schedule (p.read w).r b 0 ts := (hd w).radius.symm ▸ hs
    exact (and_congr_right fun _ => (p.read w).resume_first hsd hn x).trans
      ((p.read w).paired_iff e (p.read w) (hd w) (hd w) hr hs hn hj' x).symm
  · apply congrArg (p.P.prod p.P).real
    ext w
    exact (p.read w.1).paired_iff e (p.read w.2) (hd w.1) (hd w.2) hr hs hn hj' x

end Process
end KSZ.Switch

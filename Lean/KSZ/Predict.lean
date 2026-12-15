import KSZ.StretchTag
import KSZ.SwitchMeas

/-!
# Reconstructing the selection at one deterministic end

Each selected part of the transition law is an ordinary measurable
test of one observation vector. Its probability is never normalized by
the probability of selection.
-/
open MeasureTheory Set
noncomputable section
namespace KSZ.Switch.Data

variable {d e : Data} {ts : List ℝ} {j n : ℕ} {b : ℝ}

theorem Same.first_tag (h : d.Same e) (hr : 0 < d.r)
    (hs : Schedule d.r b 0 ts) (hn : n ≤ ts.length) (x : Carry)
    (ho : ∀ z ∈ Switch.sites d.tests ts, z ∈ Icc (startAt ts n) (startAt ts j) →
      (d.recenter (startAt ts n) x).readAt x.1 z =
        (e.recenter (startAt ts n) x).readAt x.1 z)
    (hc : (d.recenter (startAt ts n) x).f (splitAt d.r (startAt ts j) x.1) =
      (e.recenter (startAt ts n) x).f (splitAt d.r (startAt ts j) x.1))
    (ht : (d.first ts n x).tag = j ∨ (e.first ts n x).tag = j) :
    d.first ts n x = e.first ts n x := by
  rcases ht with ht|ht
  · exact (h.recenter _ _).stretch_tag hr hs hn (s := ⟨x.1,True⟩) ho hc ht
  · rw [h.tests] at ho
    rw [h.radius] at hr hs hc
    exact ((h.symm.recenter _ _).stretch_tag hr hs hn (s := ⟨x.1,True⟩)
      (fun z hz hzz => (ho z hz hzz).symm) hc.symm ht).symm

def viewStrip (d : Data) (ts : List ℝ) (n j : ℕ) (x : Carry) :=
  d.strip (Switch.sites d.tests ts) x.1 (startAt ts n) (startAt ts j)

def predict (e : Data) (ts : List ℝ) (n j : ℕ) (x : Carry) (p : Strip) :=
  (e.fromStrip x.1 (startAt ts j) p).first ts n x

theorem predict_eq (h : d.Same e) (hr : 0 < d.r) (hs : Schedule d.r b 0 ts)
    (hn : n ≤ ts.length) (hj : j ≤ n) (x : Carry)
    (ht : (d.first ts n x).tag = j ∨ (e.predict ts n j x (d.viewStrip ts n j x)).tag = j) :
    d.first ts n x = e.predict ts n j x (d.viewStrip ts n j x) := by
  let P := d.viewStrip ts n j x
  let a := startAt ts n
  let v := startAt ts j
  let E := e.fromStrip x.1 v P
  have ha : a ≤ v := hs.startAt_le hr hn hj
  have hE : d.Same E := ⟨h.radius,h.lower,h.upper,h.tests⟩
  have h0 : E.f (source E.r a x.1) = 0 := by
    cases hm : x.1 with
    | input =>
      change (e.fromStrip x.1 v P).f (source e.r a Mode.input) = 0
      simp [fromStrip,hm,P,viewStrip,strip,readAt,source,a]
    | output =>
      have he : a - 2 * e.r ≠ v + 2 * e.r := by rw [← h.radius]; linarith
      change (e.fromStrip x.1 v P).f (source e.r a Mode.output) = 0
      simp [fromStrip,hm,source,he]
  refine hE.first_tag hr hs hn x ?_ ?_ ht
  · intro z hz hzz
    have ho : E.readAt x.1 z = d.readAt x.1 z - d.f (source d.r a x.1) := by
      have hP : P.1 z = d.readAt x.1 z - d.f (source d.r a x.1) :=
        ite_eq_left (show z ∈ Switch.sites d.tests ts ∧ z ∈ Icc a v from ⟨hz,hzz⟩)
      rw [← hP]
      change (e.fromStrip x.1 v P).readAt x.1 z = _
      cases x.1 <;> simp [readAt,fromStrip]
    change (d.recenter a x).readAt x.1 z = (E.recenter a x).readAt x.1 z
    rw [read_recenter,read_recenter,h0,ho]
    ring
  · have ho : E.f (splitAt d.r v x.1) = d.f (splitAt d.r v x.1) -
        d.f (source d.r a x.1) := by
      cases hm : x.1 with
      | input =>
        have hv := start_mem d.tests ts j
        change (e.fromStrip x.1 v P).f (splitAt d.r v Mode.input) = _
        simp [fromStrip,hm,splitAt,P,viewStrip,strip,readAt,source,v,hv,ha,a]
      | output =>
        have hp : P.2 = d.f (splitAt d.r v x.1) - d.f (source d.r a x.1) := rfl
        rw [hm] at hp
        rw [← hp]
        change (e.fromStrip x.1 v P).f (splitAt d.r v Mode.output) = _
        simp [fromStrip,hm,splitAt,h.radius]
    change d.f (splitAt d.r v x.1) + (x.2 - d.f (source d.r a x.1)) =
      E.f (splitAt d.r v x.1) + (x.2 - E.f (source E.r a x.1))
    rw [ho,h0]
    ring

end KSZ.Switch.Data

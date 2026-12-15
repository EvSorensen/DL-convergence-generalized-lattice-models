import KSZ.HybridBridge
import KSZ.SwitchMarginal

/-!
# Forward Brownian increments from reference balance

Negate the first profile of the reversed pair to recover the centered
output. The same observation on the original pair gives a reflected
Brownian input, which has the original Brownian law.
-/

open MeasureTheory
noncomputable section
namespace KSZ
open Window

variable {W : ProfileLaw} {ν : Law} {δ : ℝ}

/-- This implication only uses balance at the duration in question. -/
theorem Trial.Balance.forward {t : Trial W ν δ} (h : t.Balance) (hw : TwoSided W) :
    t.Forward := by
  let read := fun p : Profile × Profile => -p.1
  have hm : Measurable read := measurable_fst.neg
  have hr : read ∘ t.reverse = t.centered := by
    funext w
    ext x
    change -(t.Y w 0 - t.Y w x) = t.Y w x - t.Y w 0
    exact neg_sub _ _
  have hin : MeasurePreserving Prod.fst (inputLaw W ν) (W : Measure Profile) :=
    measurePreserving_fst
  unfold Trial.Forward
  rw [← hr,← Measure.map_map hm t.reverse_meas,
    show (inputLaw W ν).map t.reverse = (inputLaw W ν).map t.chain from h,
    Measure.map_map hm t.chain_meas]
  exact (hw.sign.comp hin).map_eq

theorem ReferenceBalance.forward (h : ReferenceBalance W ν) (hw : TwoSided W)
    (hd : 0 < δ) (hr : ∃ q : ℚ, δ = (q:ℝ)) (t : Trial W ν δ) : t.Forward :=
  (h δ hd hr t).forward hw

theorem ReferenceBalance.forward_at (h : ReferenceBalance W ν) (hw : TwoSided W)
    (q : Times) (hs : q.s = 0) (t : Trial W ν q.t) : t.Forward := by
  have ht := q.lt
  rw [hs,Rat.cast_zero] at ht
  exact h.forward hw ht ⟨q.t,rfl⟩ t

end KSZ


import KSZUnconditional.Packed
import KSZ.Work.LAT08

/-! # Removing the padding by a common lattice translation -/

open MeasureTheory KSZ.Model KSZ.Model.Exponential KSZ.Work.REF04 KSZ.Work.LAT08
open scoped NNReal Classical
noncomputable section
namespace KSZ.Unconditional.Particles
open KPZDirectedLandscape.TASEP

private theorem charged (ω : Noise) (p q : Site) :
    bothHeight ω p q = rawHeight ω p q + mark (ω p) :=
  sub_eq_iff_eq_add'.mp (bothHeight_sub_rawHeight ω p q)

theorem both_measurable (p q : Site) : Measurable (fun ω => bothHeight ω p q) := by
  simp_rw [charged]
  exact (height_meas rule p _ _).add (mark_meas.comp (measurable_pi_apply p))

theorem both_translate (ω : Noise) (a p q : Site) :
    bothHeight ω p q = bothHeight (shiftNoise a ω) (p-a) (q-a) := by
  have he : shiftNoise (p-a) (shiftNoise a ω) = shiftNoise p ω := by
    funext x
    simp only [shiftNoise,Prod.fst_sub,Prod.snd_sub]
    congr 1
    ext <;> simp <;> ring
  have hw : shiftNoise a ω (p-a) = ω p := by
    simp [shiftNoise]
  rw [charged,charged,hw,rawHeight,rawHeight,height_eq_shiftNoise,
    height_eq_shiftNoise rule (shiftNoise a ω) (p-a), he]
  simp

variable {k m : ℕ} (h : PackedWedge k) (ε : Positive)

def diag : Site := (offset h ε,offset h ε)
def source (i : Fin (k+1)) : Site := start h ε i - diag h ε
def target (t : Positive) (x a : ℝ) : Site := finish h ε t x a - diag h ε

theorem translated_probability (e : Environment) (t : Positive) (ξ a : Fin m → ℝ)
    (j : Fin m → Fin (packedSites h ε).card)
    (hlabel : ∀ l, ((j l).val : ℤ) + 1 = observationLabel h ε t (ξ l) (a l))
    (hf : ∀ i l, source h ε i ≤ target h ε t (ξ l) (a l)) :
    packedCdf h ε t ξ a =
      (e.law : Measure Noise).real {ω | ∀ i l,
        bothHeight ω (source h ε i) (target h ε t (ξ l) (a l)) ≤ elapsed ε t} := by
  have hf' : ∀ i l, start h ε i ≤ finish h ε t (ξ l) (a l) := by
    intro i l
    obtain ⟨h₁,h₂⟩ := hf i l
    simp only [source,target,Prod.fst_sub,Prod.snd_sub] at h₁ h₂
    exact ⟨by omega, by omega⟩
  let A := {ω | ∀ i l, bothHeight ω (source h ε i) (target h ε t (ξ l) (a l)) ≤ elapsed ε t}
  have hm : MeasurableSet A := by
    unfold A
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun l =>
      measurableSet_le (both_measurable _ _) measurable_const
  have hs := measurePreserving_shiftNoise e (diag h ε)
  rw [packed_probability h ε e t ξ a j hlabel hf']
  change _ = (e.law : Measure Noise).real A
  unfold Measure.real
  congr 1
  refine Eq.trans ?_ (hs.measure_preimage hm.nullMeasurableSet)
  congr 1
  ext ω
  exact forall_congr' fun i => forall_congr' fun l =>
    iff_of_eq (congrArg (fun a : ℝ => a ≤ (elapsed ε t : ℝ))
      (both_translate ω (diag h ε) (start h ε i) (finish h ε t (ξ l) (a l))))

end KSZ.Unconditional.Particles

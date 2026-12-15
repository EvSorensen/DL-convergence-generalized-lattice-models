import KSZ.Work.REF01
import KSZ.Work.REF02
import KSZ.Work.REF06
import KSZ.Work.REF08

/-!
# The four reference properties (§6.1, first assertion of the reference lemma)

All four properties use the same full field law. The constants in the two
tail bounds can even be taken equal, including for transposed boxes. This
last observation only exchanges the two intervals in the bad event.
-/

open MeasureTheory
noncomputable section
namespace KSZ.Work.REF80
open KSZ.SectionCopies KSZ.Window KSZ.Model.Stationary.MovingTilt

/-- (T1) uses entire slab restrictions and simultaneous real composition.
(T2) uses arbitrary real lower endpoints. In (T3) the input is independent
of the field. In (T4) one coupling works for all groups of a finite set. -/
structure Properties (μ : Law) : Prop where
  translation : TranslationInvariant μ
  slabs : REF01.SlabRestrictions μ
  composition : REF01.RealComposition μ
  boxes : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ h : ℝ, ∀ hh : 0 < h, ∀ i j a : ℝ, 1 ≤ a →
    (μ : Measure Kernel) (REF02.box (REF02.normalized hh) i j 1 a) ≤ budget C c a
  brownian : ∀ W : ProfileLaw, TwoSided W → REF06.BrownianEvolution W μ
  copies : T4 μ

/-- The DOV witness fixes the law also used as the DV limit. -/
theorem reference {A : IN02.SheetLaw} (dov : IN02.Source A)
    (dv : IN03.Source (REF01.DL dov)) : Properties (REF01.DL dov) := by
  obtain ⟨ht, hs, hc, _⟩ := REF01.reference dov
  exact ⟨ht, hs, hc, REF02.normalized_boxes dov, fun _ hw => REF06.reference hw dov dv,
    REF08.reference dov dv⟩

variable {μ : Law}

/-- Integrability and mean of the actual supremum before repinning. -/
theorem Properties.height (H : Properties μ) {W : ProfileLaw} (hw : TwoSided W)
    {h : ℝ} (hh : 0 < h) (m : ℝ) :
    Integrable (fun p : LocalSample => flowAt p.2 h (addSlope m p.1) 0) (inputLaw W μ) ∧
      (∫ p, flowAt p.2 h (addSlope m p.1) 0 ∂inputLaw W μ) = h * m ^ 2 / 4 :=
  (H.brownian W hw).height hh m

private theorem increase {C c D d a : ℝ} (hC : 0 < C) (hD : C ≤ D) (hd : d ≤ c)
    (ha : 1 ≤ a) : budget C c a ≤ budget D d a :=
  ENNReal.ofReal_le_ofReal <| mul_le_mul hD
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hd) (zero_le_one.trans ha)))
    (Real.exp_pos _).le (hC.le.trans hD)

/-- A common error bound for forward boxes, transposed boxes, and local
copies. Transposition here is entirely deterministic. -/
theorem Properties.uniform (H : Properties μ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      (∀ h : ℝ, ∀ hh : 0 < h, ∀ i j a : ℝ, 1 ≤ a →
        (μ : Measure Kernel) (REF02.box (REF02.normalized hh) i j 1 a) ≤ budget C c a ∧
        (μ : Measure Kernel) (REF02.box (fun K x y => REF02.normalized hh K y x) i j 1 a)
          ≤ budget C c a) ∧
      (∀ (h : Duration) (R : ℝ), 1 ≤ R → ∀ F : Finset ℝ,
        Localized μ h R (fun i : F => (i : ℝ)) (budget C c R)) := by
  obtain ⟨C, c, hC, hc, hb⟩ := H.boxes
  obtain ⟨D, d, hD, hd, hl⟩ := H.copies
  refine ⟨max C D, min c d, lt_max_of_lt_left hC, lt_min hc hd, ?_, ?_⟩
  · intro h hh i j a ha
    have inc := increase hC (le_max_left C D) (min_le_left c d) ha
    refine ⟨(hb h hh i j a ha).trans inc, ?_⟩
    refine (measure_mono ?_).trans ((hb h hh j i a ha).trans inc)
    rintro K ⟨x, hx, y, hy, bad⟩
    exact ⟨y, hy, x, hx, bad⟩
  · intro h R hr F
    exact (hl h R hr F).mono (increase hD (le_max_right C D) (min_le_right c d) hr)

end KSZ.Work.REF80

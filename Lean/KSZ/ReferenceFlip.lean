import KSZ.BrownianMirror
import KSZ.Translate
import KSZ.ReferenceForward

/-!
# Brownian increments for the reference transpose

The flip of DOV, Lemma 10.2(3), reverses both time and space. The
spatial reflection before and after the forward evolution is necessary.
This argument is made for the reference alone.
-/
open MeasureTheory
noncomputable section
namespace KSZ

def flipDomain (p : Domain) : Domain :=
  ⟨((-p.val.2.1,-p.val.2.2),(-p.val.1.1,-p.val.1.2)),neg_lt_neg (show p.val.1.1 < p.val.2.1 from p.property)⟩

def flipKernel (K : Kernel) : Kernel :=
  ⟨fun p => K (flipDomain p), K.continuous.comp (by unfold flipDomain; fun_prop)⟩

def FlipInvariant (ν : Law) : Prop :=
  MeasurePreserving flipKernel (ν : Measure Kernel) (ν : Measure Kernel)

variable {ν : Law} {W : ProfileLaw} {u : ℝ}

/-- A centered transpose evolution whose output law is Brownian. -/
def TransposeEquilibrium (W : ProfileLaw) (ν : Law) : Prop :=
  ∀ u : ℝ, 0 ≤ u → (∃ q : ℚ, u = (q:ℝ)) →
    ∃ R : LocalSample → Profile, MeasurePreserving R
      ((W : Measure Profile).prod (ν : Measure Kernel)) (W : Measure Profile) ∧
      ∀ᵐ p ∂((W : Measure Profile).prod (ν : Measure Kernel)), ∀ x y,
        R p x - R p y = transposeAt p.2 u p.1 x - transposeAt p.2 u p.1 y

private theorem flip_flow (hu : 0 < u) (K : Kernel) (B : Profile) (x : ℝ) :
    flowAt (flipKernel (translate (u,0) K)) u (mirror B) (-x) = transposeAt K u B x := by
  simp only [flowAt, transposeAt, dite_eq_left hu]
  apply congrArg sSup
  ext z
  constructor
  · rintro ⟨v,rfl⟩
    refine ⟨-v,?_⟩
    simp [flipKernel,translate,moveBy,flipDomain,mirror]
  · rintro ⟨v,rfl⟩
    refine ⟨-v,?_⟩
    simp [flipKernel,translate,moveBy,flipDomain,mirror]

theorem ReferenceBalance.transpose (hb : ReferenceBalance W ν) (hw : TwoSided W)
    (ht : TranslationInvariant ν) (hf : FlipInvariant ν) (hupp : UpperLaw ν) :
    TransposeEquilibrium W ν := by
  rintro u hu ⟨q,rfl⟩
  rcases hu.eq_or_lt with hz|hp
  · refine ⟨Prod.fst, measurePreserving_fst, ae_of_all _ fun p x y => ?_⟩
    simp [transposeAt,hz.symm]
  let p : Times := ⟨0,q,by rw [Rat.cast_zero]; exact hp⟩
  obtain ⟨T⟩ := Trial.exists_of_upper hw hupp p rfl
  let S := Prod.map mirror (flipKernel ∘ translate ((q:ℝ),0))
  have hS : MeasurePreserving S ((W : Measure Profile).prod (ν : Measure Kernel))
      ((W : Measure Profile).prod (ν : Measure Kernel)) :=
    hw.mirror.prod (MeasurePreserving.comp hf ⟨translate_meas _, ht _⟩)
  refine ⟨mirror ∘ T.centered ∘ S, hw.mirror.comp
    ((hb.forward_at hw p rfl T).preserving.comp hS),?_⟩
  filter_upwards [hS.quasiMeasurePreserving.ae T.eq] with w he x y
  change (T.Y (S w) (-x) - T.Y (S w) 0) - (T.Y (S w) (-y) - T.Y (S w) 0) = _
  rw [sub_sub_sub_cancel_right, he, he]
  exact congrArg₂ (· - ·) (flip_flow hp w.2 w.1 x) (flip_flow hp w.2 w.1 y)

end KSZ

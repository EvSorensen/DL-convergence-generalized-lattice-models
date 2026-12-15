import KSZ.SwitchMarginal
import KSZ.StripIndep

/-!
# Adding both exterior observation sites

Take one coupling at the expanded finite set. Restriction forgets
observations and preserves the very same law of localized samples,
including its dependence on the input and on the original kernel.
-/

open MeasureTheory
noncomputable section
namespace KSZ.Window

variable {W : ProfileLaw} {σ : ProbabilityMeasure ℝ} {μ : Law}
  {δ : ℝ} {t : Trial W μ δ} {m : ℕ}

def expanded (d : Window W σ) (F : Finset ℝ) :=
  F ∪ ((F.image (fun x => x-2*d.η)) ∪ (F.image (fun x => x+2*d.η)))

theorem subset_expanded (d : Window W σ) (F : Finset ℝ) : F ⊆ d.expanded F :=
  Finset.subset_union_left

theorem card_expanded (d : Window W σ) (F : Finset ℝ) :
    (d.expanded F).card ≤ 3 * F.card := by
  unfold expanded
  refine (Finset.card_union_le _ _).trans ?_
  calc
    _ ≤ F.card + (F.card + F.card) :=
      Nat.add_le_add_left ((Finset.card_union_le _ _).trans
        (Nat.add_le_add Finset.card_image_le Finset.card_image_le)) _
    _ = _ := by omega

variable {d : Window W σ} {F G : Finset ℝ} {c : Copies W μ}

theorem LocalErrors.restrict (h : d.LocalErrors t c F m) (hsub : G ⊆ F) :
    d.LocalErrors t c G m :=
  ⟨fun _ hx => h.agree _ (hsub hx), fun _ hx => h.change _ (hsub hx)⟩

theorem LocalCopies.restrict (h : d.LocalCopies c F) (hsub : G ⊆ F) :
    d.LocalCopies c G := by
  obtain ⟨Ω,inst,P,⟨M⟩⟩ := h
  refine ⟨Ω,inst,P,⟨{
    kernel := M.kernel
    copy := M.copy
    output := M.output
    response := M.response
    copy_meas := fun _ hx => M.copy_meas _ (hsub hx)
    response_meas := fun _ hx => M.response_meas _ (hsub hx)
    groups := fun A B hA hB => M.groups A B (hA.trans hsub) (hB.trans hsub)
    law := M.law
    local_eq := M.local_eq.mono fun _ he x hx => he x (hsub hx)
  }⟩⟩

end KSZ.Window


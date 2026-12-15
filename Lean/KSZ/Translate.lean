import KSZ.Limit

/-!
# Simultaneous translation of both endpoints

The translation vector consists of time and space, in that order.
-/
open MeasureTheory
noncomputable section
namespace KSZ

def moveBy (d : ℝ × ℝ) (p : Domain) : Domain :=
  ⟨((p.val.1.1 + d.1, p.val.1.2 + d.2),(p.val.2.1 + d.1,p.val.2.2 + d.2)),
    add_lt_add_left (show p.val.1.1 < p.val.2.1 from p.property) d.1⟩

theorem moveBy_cont : Continuous (fun p : (ℝ × ℝ) × Domain => moveBy p.1 p.2) := by
  unfold moveBy
  fun_prop

def translate (d : ℝ × ℝ) (K : Kernel) : Kernel :=
  ⟨fun p => K (moveBy d p),
    K.continuous.comp (moveBy_cont.comp (continuous_const.prodMk continuous_id))⟩

theorem translate_cont : Continuous (fun p : (ℝ × ℝ) × Kernel => translate p.1 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_fst.snd.eval (moveBy_cont.comp (continuous_fst.fst.prodMk continuous_snd))

theorem translate_meas (d : ℝ × ℝ) : Measurable (translate d) :=
  (translate_cont.comp (continuous_const.prodMk continuous_id)).measurable

def TranslationInvariant (μ : Law) : Prop :=
  ∀ d, (μ : Measure Kernel).map (translate d) = (μ : Measure Kernel)

end KSZ

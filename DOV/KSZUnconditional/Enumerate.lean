import KSZUnconditional.Tests
import KSZUnconditional.Field
import KSZ.Translate
import Mathlib.Data.Finset.Sort

/-!
# From the rightmost particle frame to an arbitrary wedge

The common translation of the field restores both the starting time
and the spatial origin. Enumerating the sites from the right changes
only the indexing of the finite family of inequalities.
-/

open MeasureTheory Filter Topology Set
open KPZDirectedLandscape (FiniteWedge evolveWedge)
open scoped Classical
noncomputable section
namespace KSZ.Unconditional.Particles
open KPZDirectedLandscape.TASEP

variable (H : FiniteWedge)

def right : ℝ := H.sites.max' H.nonempty
def rankSize := H.sites.card - 1

def ordered : Fin (rankSize H + 1) ≃ ↥H.sites :=
  Fin.revPerm.trans (H.sites.orderIsoOfFin
    (Nat.sub_add_cancel (Finset.card_pos.mpr H.nonempty)).symm).toEquiv

def pack : PackedWedge (rankSize H) where
  time i := right H - (ordered H i).val
  time_nonneg i := sub_nonneg.mpr (Finset.le_max' _ _ (ordered H i).property)
  time_strictMono := by
    intro i j hij
    apply sub_lt_sub_left
    exact (H.sites.orderEmbOfFin
      (Nat.sub_add_cancel (Finset.card_pos.mpr H.nonempty)).symm).strictMono (Fin.rev_strictAnti hij)
  height i := H.height (ordered H i)

def recenter {m : ℕ} (ξ : Fin m → ℝ) (l : Fin m) : ℝ := ξ l - right H

theorem strict_recenter {m : ℕ} {ξ : Fin m → ℝ} (hξ : StrictMono ξ) :
    StrictMono (recenter H ξ) := fun _ _ h => sub_lt_sub_right (hξ h) _

def restore (s : ℝ) := (s,right H - (pack H).time 0)

theorem restore_point {s t : ℝ} (hst : s < t) (i : Fin (rankSize H + 1)) (y : ℝ) :
    moveBy (restore H s)
      (testPoint (pack H) ⟨t-s,sub_pos.mpr hst⟩ i (y - right H)) =
    (⟨((s,(ordered H i).val),(t,y)),hst⟩ : Domain) := by
  apply Subtype.ext
  simp only [moveBy,restore,testPoint,pack]
  ext <;> simp

theorem in_frame {s t : ℝ} (hst : s < t) {m : ℕ} (ξ b : Fin m → ℝ)
    {μ : Law} (ht : TranslationInvariant μ) :
    (fieldLaw μ).toMeasure.real {K | ∀ i, evolveWedge K H s t hst (ξ i) ≤ b i} =
    μ.toMeasure.real (observed (pack H) ⟨t-s,sub_pos.mpr hst⟩ (recenter H ξ) b) := by
  let _ : Nonempty ↥H.sites := H.nonempty.to_subtype
  have hp : MeasurePreserving (translate (restore H s)) μ.toMeasure μ.toMeasure :=
    ⟨translate_meas _, ht _⟩
  rw [wedge_cdf hst H ξ b μ]
  unfold Measure.real
  rw [Measure.map_apply (wedge_cont hst Subtype.val H.height ξ).measurable measurableSet_Iic,
    ← hp.measure_preimage (observed_measurable _ _ _ _).nullMeasurableSet]
  refine congrArg ENNReal.toReal (congrArg (fun A => μ.toMeasure A) ?_)
  ext K
  change (∀ l, wedge hst Subtype.val H.height ξ K l ≤ b l) ↔
    ∀ i l, (pack H).height i + K (moveBy (restore H s)
      (testPoint (pack H) ⟨t-s,sub_pos.mpr hst⟩ i (ξ l - right H))) ≤ b l
  simp only [restore_point H hst, wedge, Finset.sup'_le_iff, Finset.mem_univ, forall_const]
  constructor
  · exact fun h i l => h l (ordered H i)
  · intro h l x
    obtain ⟨i,rfl⟩ := (ordered H).surjective x
    exact h i l

end KSZ.Unconditional.Particles

import KSZUnconditional.Translate
import KSZUnconditional.Scaling
import KPZDirectedLandscape.TASEP.Pack.Wedge2
import KPZDirectedLandscape.TASEP.Height.Bounds
import KPZDirectedLandscape.TASEP.Height.Labels

/-!
# Rounding the sources and observations

The ceiling for the number of particles counts the observed particle
itself. Its zero-based label is one less. Consequently the two height
corrections approach their limits from opposite sides.
-/

open Filter Topology KSZ.Model KSZ.Work.REF04
noncomputable section
namespace KSZ.Unconditional.Particles
open KPZDirectedLandscape.TASEP

def spacing (n : ℕ) : Positive := ⟨width n, width_pos n⟩

theorem spacing_limit : Tendsto spacing atTop (comap Subtype.val (𝓝[>] (0 : ℝ))) := by
  rw [tendsto_comap_iff]
  exact tendsto_nhdsWithin_iff.mpr ⟨width_zero,Eventually.of_forall fun n => width_pos n⟩

theorem physical_time (n : ℕ) (t : Positive) :
    (elapsed (spacing n) t : ℝ) = 2 * N n * t.val := by
  change 2 * t.val / (width n * Real.sqrt (width n)) = _
  rw [width_time,div_inv_eq_mul]
  ring

variable {k : ℕ} (h : PackedWedge k)

def fromPeak (n : ℕ) (i : Fin (k+1)) := source h (spacing n) i
def toObservation (n : ℕ) (t : Positive) (x a : ℝ) := target h (spacing n) t x a

theorem peak_layer (n : ℕ) (i : Fin (k+1)) :
    layer (fromPeak h n i) = -(latticePeakHeight h (spacing n) i : ℝ) := by
  unfold layer
  have hsum := start_time h (spacing n) i
  simp only [fromPeak,source,diag,Prod.fst_sub,Prod.snd_sub]
  rw [← Int.cast_neg]
  congr 1
  omega

theorem arrival_layer (n : ℕ) (t : Positive) (x a : ℝ) :
    layer (toObservation h n t x a) =
      (latticeObservation h (spacing n) x : ℝ) + 2 * observationLabel h (spacing n) t x a -
        2 - ((packedHeightOffset h (spacing n) : ℝ) + 2 * (packedSites h (spacing n)).card) := by
  have hoff : 2 * (offset h (spacing n) : ℝ) =
      (packedHeightOffset h (spacing n) : ℝ) + 2 * (packedSites h (spacing n)).card := by
    exact_mod_cast offset_count h (spacing n)
  rw [← hoff]
  simp only [layer,toObservation,target,diag,finish,Prod.fst_sub,Prod.snd_sub]
  push_cast
  ring

theorem peak_bounds (n : ℕ) (i : Fin (k+1)) :
    h.height i - 2 / unitHeight n ≤ adjustment n 0 (fromPeak h n i) ∧
    adjustment n 0 (fromPeak h n i) ≤ h.height i := by
  obtain ⟨h₁,h₂⟩ := latticePeakHeight_bounds h (spacing n) i
  change _ ≤ _ / Real.sqrt (width n) at h₁
  change _ / Real.sqrt (width n) < _ at h₂
  rw [root_width,div_inv_eq_mul] at h₁ h₂
  rw [adjustment,peak_layer,mul_zero,zero_sub,neg_neg]
  have hp := unit_pos n
  constructor <;> field_simp <;> linarith only [h₁,h₂]

theorem arrival_bounds (n : ℕ) (t : Positive) (x a : ℝ) :
    a ≤ adjustment n t.val (toObservation h n t x a) ∧
    adjustment n t.val (toObservation h n t x a) ≤ a + 2 / unitHeight n := by
  let ε := spacing n
  let z := latticeObservation h ε x
  let c := (packedHeightOffset h ε : ℝ) + 2 * (packedSites h ε).card
  let r : ℝ := (c - z + t.val / (ε.val * Real.sqrt ε.val) - a / Real.sqrt ε.val) / 2
  have hb : (observationLabel h ε t x a : ℝ) - 1 < r ∧ r ≤ observationLabel h ε t x a :=
    (Int.ceil_eq_iff (a := r) (z := observationLabel h ε t x a)).mp rfl
  have he : r = (c - z + t.val * N n - a * unitHeight n) / 2 := by
    unfold r
    change (c - z + t.val / (width n * Real.sqrt (width n)) - a / Real.sqrt (width n)) / 2 = _
    rw [width_time,root_width,div_inv_eq_mul,div_inv_eq_mul]
  rw [he] at hb
  rw [adjustment,arrival_layer]
  change a ≤ (N n * t.val - ((z:ℝ) + 2 * observationLabel h ε t x a - 2 - c)) / unitHeight n ∧
    (N n * t.val - ((z:ℝ) + 2 * observationLabel h ε t x a - 2 - c)) / unitHeight n ≤ _
  have hp := unit_pos n
  constructor <;> field_simp <;> linarith only [hb.1,hb.2]

end KSZ.Unconditional.Particles

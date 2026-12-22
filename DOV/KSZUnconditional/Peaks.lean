import KSZUnconditional.Frontier
import KPZDirectedLandscape.TASEP.Height.Counts
import KPZDirectedLandscape.TASEP.Height.Defs2

/-!
# Coordinates of the lower corners

The additive constant in the initial envelope is even. It is convenient
to translate both lattice coordinates by half that constant. Before
translation all lower corners lie in nonnegative rows. Even the leftmost
column is far enough to the right that no relevant row sees the cutoff.
-/

open KSZ.Model
open scoped Classical
noncomputable section
namespace KSZ.Unconditional.Particles
open KPZDirectedLandscape.TASEP

variable {k : ℕ} (h : PackedWedge k) (ε : Positive)

def offset : ℤ := packedInitialHeight h ε 0 / 2

theorem double_offset : 2 * offset h ε = packedInitialHeight h ε 0 := by
  have ha := packedInitialHeight_mod_two h ε 0
  unfold offset
  omega

theorem offset_count :
    2 * offset h ε = packedHeightOffset h ε + 2 * (packedSites h ε).card := by
  have hm : (packedSites h ε).filter (fun w => w < 0) = packedSites h ε :=
    Finset.filter_true_of_mem fun w hw => ((mem_packedSites h ε w).mp hw).1.2
  rw [double_offset, packedInitialHeight_eq_count _ _ _ (packedLeft_lt_zero h ε).le,
    hm,sub_zero]

def start (i : Fin (k+1)) : Site :=
  let x := latticePeak h ε i
  let a := latticePeakHeight h ε i
  (offset h ε + (x-a)/2,offset h ε - (x+a)/2)

theorem start_space (i : Fin (k+1)) :
    (start h ε i).1 - (start h ε i).2 = latticePeak h ε i := by
  simp only [start,latticePeakHeight]
  omega

theorem start_time (i : Fin (k+1)) :
    (start h ε i).1 + (start h ε i).2 = 2 * offset h ε - latticePeakHeight h ε i := by
  simp only [start,latticePeakHeight]
  omega

theorem start_nonneg (i : Fin (k+1)) : 0 ≤ (start h ε i).2 := by
  have hu := packed_cone_le_initialHeight h ε 0 i
  rw [← double_offset,abs_of_nonneg (sub_nonneg.mpr (latticePeak_nonpos h ε i))] at hu
  have := start_space h ε i
  have := start_time h ε i
  omega

theorem start_column (i : Fin (k+1)) :
    packedLeft h ε + (packedSites h ε).card ≤ (start h ε i).1 := by
  have hl := (packedLeft_lt_last h ε).le.trans (latticePeak_last_le h ε i)
  have hu := packed_cone_le_initialHeight h ε (packedLeft h ε) i
  rw [abs_of_nonpos (sub_nonpos.mpr hl)] at hu
  have hc := offset_count h ε
  unfold packedHeightOffset at hc
  have := start_space h ε i
  have := start_time h ε i
  omega

private theorem cone (i : Fin (k+1)) {n : ℕ} (r : Fin n) (z : ℤ) :
    start h ε i ≤ goalSite r z ↔
      2 * offset h ε - (z + 2 * (r.val : ℤ)) ≤
        latticePeakHeight h ε i - |z - latticePeak h ε i| := by
  change ((start h ε i).1 ≤ z + r.val ∧ (start h ε i).2 ≤ (r.val : ℤ)) ↔ _
  have := start_space h ε i
  have := start_time h ε i
  rw [le_sub_comm,abs_le]
  omega

theorem envelope {n : ℕ} (r : Fin n) (z : ℤ) :
    (∃ i, start h ε i ≤ goalSite r z) ↔
      2 * offset h ε - (z + 2 * (r.val : ℤ)) ≤ packedInitialHeight h ε z := by
  constructor
  · rintro ⟨i,hi⟩
    exact ((cone h ε i r z).mp hi).trans (packed_cone_le_initialHeight h ε z i)
  intro hu
  obtain ⟨i,hi⟩ := packedInitialHeight_exists_cone h ε z
  exact ⟨i, (cone h ε i r z).mpr (hu.trans_eq hi)⟩

end KSZ.Unconditional.Particles

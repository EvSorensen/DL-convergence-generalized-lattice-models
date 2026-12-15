import KSZ.Minimizer
import KSZ.Overlap

/-!
# A uniform partition and a mesh adapted to the upper barrier

Closed cells include both endpoints, so the right endpoint of the
window and points shared by two cells require no half-open convention.
One minimizer in each cell provides a nearby sample with no larger
upper-barrier value. The origin is included as a separate pin test.
-/

open Set
noncomputable section
namespace KSZ

structure Partition where
  a : ℝ
  n : ℕ
  w : ℝ
  pos : 0 < n
  hw : 0 < w

namespace Partition
variable (P : Partition)

def b := P.a + (P.n:ℝ)*P.w
def J := Icc P.a P.b
def D := Icc (P.a-1) (P.b+1)
def lo (i : Fin P.n) := P.a + (i.val:ℝ)*P.w
def hi (i : Fin P.n) := P.a + ((i.val:ℝ)+1)*P.w
def cell (i : Fin P.n) := Icc (P.lo i) (P.hi i)
def center (i : Fin P.n) := (P.lo i + P.hi i)/2
def neighborhood (i : Fin P.n) := Icc (P.center i-1) (P.center i+1)

theorem ab : P.a ≤ P.b :=
  le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) P.hw.le)

theorem width (i : Fin P.n) : P.hi i - P.lo i = P.w := by
  unfold lo hi
  ring

theorem ordered (i : Fin P.n) : P.lo i ≤ P.hi i :=
  sub_nonneg.mp ((P.width i).symm ▸ P.hw.le : 0 ≤ P.hi i - P.lo i)

theorem center_mem (i : Fin P.n) : P.center i ∈ P.cell i := by
  unfold center
  constructor <;> linarith [P.ordered i]

theorem subset (i : Fin P.n) : P.cell i ⊆ P.J := by
  have hi : (i.val:ℝ) + 1 ≤ P.n := by exact_mod_cast i.isLt
  exact Icc_subset_Icc
    (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) P.hw.le))
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hi P.hw.le))

theorem inner : P.J ⊆ P.D :=
  Icc_subset_Icc (sub_le_self _ zero_le_one) (le_add_of_nonneg_right zero_le_one)

theorem neigh (i : Fin P.n) : P.neighborhood i ⊆ P.D := by
  have h := P.subset i (P.center_mem i)
  exact Icc_subset_Icc (sub_le_sub_right h.1 _) (add_le_add h.2 le_rfl)

theorem close (i : Fin P.n) {x y : ℝ} (hx : x ∈ P.cell i) (hy : y ∈ P.cell i) :
    |x-y| ≤ P.w := by
  rw [abs_le]
  constructor <;> linarith [P.width i, hx.1, hx.2, hy.1, hy.2]

/-- Choose the least index with right endpoint at least x. The last
index is always a candidate, including when the partition has one cell. -/
theorem cover {x : ℝ} (hx : x ∈ P.J) : ∃ i, x ∈ P.cell i := by
  classical
  have hn : 1 ≤ P.n := P.pos
  have hlast : x ≤ P.a + (((P.n-1:ℕ):ℝ)+1)*P.w := by
    rw [Nat.cast_sub hn, Nat.cast_one, sub_add_cancel]
    exact hx.2
  have hex : ∃ k : ℕ, x ≤ P.a + ((k:ℝ)+1)*P.w := ⟨P.n-1,hlast⟩
  let k := Nat.find hex
  have hk : k ≤ P.n-1 := Nat.find_min' hex hlast
  refine ⟨⟨k, by omega⟩, ?_, Nat.find_spec hex⟩
  change P.a + (k:ℝ)*P.w ≤ x
  by_cases h₀ : k = 0
  · rw [h₀, Nat.cast_zero, zero_mul, add_zero]
    exact hx.1
  have hp : ¬ x ≤ P.a + (((k-1:ℕ):ℝ)+1)*P.w :=
    Nat.find_min hex (show k-1 < k by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one, sub_add_cancel] at hp
  exact (lt_of_not_ge hp).le

theorem overlap (η z : ℝ) :
    ∑ i : Fin P.n, (Icc (P.lo i - η^2) (P.hi i + η^2)).indicator (fun _ => (1:ℝ)) z ≤
      2 + 2 * η^2 / P.w :=
  cover_cells P.n P.a P.w η P.hw z

/-- The upper-barrier mesh does not require a modulus of continuity
for the upper barrier. Repeated samples are represented once. -/
def net (U : Profile) : Finset ℝ :=
  insert 0 (Finset.univ.image fun i : Fin P.n => leftmost (P.ordered i) U)

theorem net_zero (U : Profile) : 0 ∈ P.net U := Finset.mem_insert_self _ _

theorem net_leftmost (U : Profile) (i : Fin P.n) : leftmost (P.ordered i) U ∈ P.net U :=
  Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))

theorem net_sub (U : Profile) (h0 : 0 ∈ P.J) : (↑(P.net U) : Set ℝ) ⊆ P.J := by
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | h
  · exact h0
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
  exact P.subset i (leftmost_spec (P.ordered i) U).1

theorem net_card (U : Profile) : (P.net U).card ≤ P.n+1 := by
  unfold net
  refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ _)
  exact Finset.card_image_le.trans (by simp)

theorem net_close (U : Profile) {x : ℝ} (hx : x ∈ P.J) :
    ∃ y ∈ P.net U, |x-y| ≤ P.w ∧ U y ≤ U x := by
  obtain ⟨i,hi⟩ := P.cover hx
  obtain ⟨hy,hm⟩ := leftmost_spec (P.ordered i) U
  exact ⟨_,P.net_leftmost U i,P.close i hi hy,hm x hi⟩

end Partition
end KSZ


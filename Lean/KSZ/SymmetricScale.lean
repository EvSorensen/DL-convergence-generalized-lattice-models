import KSZ.WalkForward

/-!
# Aligning the reference grids

Equal boundary laws give velocity one half and zero spatial centering
slope. For each fixed positive rational time there is an increasing
sequence of scales with an even number of updates and the output pin on
a station. No error estimate at a moving, off-lattice pin is needed.
-/
open MeasureTheory Filter Topology
noncomputable section
namespace KSZ.Model.Stationary

variable {b : Boundary} {r : Rule}

theorem symmetric_velocity (h : b.PC r) (hs : b.μ = b.ν) :
    (b.pcScales h).v = 1/2 := by
  have he : b.A = b.B := congrArg varOf hs
  change b.B / (b.A+b.B) = _
  have hb : 0 < b.B := b.hB
  rw [he,div_eq_div_iff (add_pos hb hb).ne' (by norm_num : (2:ℝ) ≠ 0)]
  ring

theorem symmetric_mean (h : b.PC r) (hs : b.μ = b.ν) :
    (b.pcScales h).mx = (b.pcScales h).my := congrArg meanOf hs

theorem walk_neg {c : Scales} (he : c.mx = c.my) (n : ℕ) (A : Layer) :
    walk c n (-A) = -walk c n A := by
  have hn (i : ℤ) : pinned (-A) i = -(pinned A i) := by
    simp only [pinned, Pi.neg_apply, Finset.sum_neg_distrib]
    ring
  ext x
  simp only [walk, ContinuousMap.coe_mk, ContinuousMap.neg_apply, lin, hn, he]
  ring

def aligned (q : ℚ) (n : ℕ) : ℕ := 2*q.den*(n+1)-1

def halfCount (q : ℚ) (n : ℕ) : ℕ := q.num.toNat*(n+1)

theorem aligned_mono (q : ℚ) : StrictMono (aligned q) := by
  intro i j hij
  have hp : 0 < 2*q.den := by have := q.den_pos; omega
  have hh : 2*q.den*(i+1) < 2*q.den*(j+1) := Nat.mul_lt_mul_of_pos_left (Nat.succ_lt_succ hij) hp
  have hi : 0 < 2*q.den*(i+1) := Nat.mul_pos hp (Nat.succ_pos _)
  unfold aligned
  omega

theorem even_layer (q : ℚ) (hq : 0 ≤ (q:ℝ)) (n : ℕ) :
    rk (aligned q n) q = ((2*halfCount q n : ℕ) : ℤ) := by
  have hd := q.den_pos
  have he : aligned q n + 1 = 2*q.den*(n+1) :=
    Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity))
  have hN : N (aligned q n) = (2:ℝ)*q.den*(n+1) := by
    unfold N
    exact_mod_cast he
  have hnum : (q.num.toNat:ℝ) = q.num := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr (Rat.cast_nonneg.mp hq))
  have hl : N (aligned q n) * q = (((2*halfCount q n : ℕ):ℤ):ℝ) := by
    rw [hN,Rat.cast_def]
    unfold halfCount
    push_cast
    rw [hnum]
    field_simp
  rw [rk,hl,Int.floor_intCast]

theorem aligned_station {c : Scales} (hv : c.v = 1/2)
    (q : ℚ) (hq : 0 ≤ (q:ℝ)) (n : ℕ) :
    ri c (aligned q n) q 0 = (halfCount q n:ℤ) := by
  unfold ri station
  rw [hv,even_layer _ hq]
  rw [show 1 / 2 * (((2 * halfCount q n : ℕ) : ℤ) : ℝ) + space c (aligned q n) * 0 =
      ((halfCount q n : ℤ) : ℝ) by push_cast; ring, Int.floor_intCast]

end KSZ.Model.Stationary

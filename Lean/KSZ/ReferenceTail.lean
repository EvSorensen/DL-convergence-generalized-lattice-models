import KSZ.Sharp

/-!
# From unit-box reference estimates to the required tails

At each fixed time pair the same probability bound applies to every
integer translate of a closed unit square. A logarithmic increase in
the threshold absorbs the number of boxes in a bounded window.
-/

open Filter Topology MeasureTheory
open scoped ENNReal
noncomputable section
namespace KSZ

/-- The fixed-duration unit-box estimate used for the reference law.
The two constants may depend on the time pair. -/
def ReferenceBoxes (DL : Law) : Prop :=
  ∀ q : Times, ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (i j : ℤ) (a : ℝ), 1 ≤ a →
      (DL : Measure Kernel) {K | ∃ x ∈ Set.Icc (i : ℝ) (i + 1),
        ∃ y ∈ Set.Icc (j : ℝ) (j + 1),
          C * a < |q.sectionAt K x y + (x-y)^2 / ((q.t : ℝ) - q.s)|} ≤
        ENNReal.ofReal (C * Real.exp (-c * a))

namespace ReferenceBoxes

private def stations (R : ℝ) : Finset ℤ := Finset.Icc (-⌈R⌉) ⌈R⌉

private theorem cover {R x : ℝ} (hx : |x| ≤ R) :
    ⌊x⌋ ∈ stations R ∧ x ∈ Set.Icc (⌊x⌋ : ℝ) ((⌊x⌋ : ℝ) + 1) := by
  refine ⟨Finset.mem_Icc.mpr ⟨Int.le_floor.mpr ?_, Int.cast_le (R := ℝ) |>.mp ?_⟩,
    Int.floor_le x, (Int.lt_floor_add_one x).le⟩
  · rw [Int.cast_neg]
    exact (neg_le_neg (Int.le_ceil R)).trans (abs_le.mp hx).1
  · exact (Int.floor_le x).trans ((abs_le.mp hx).2.trans (Int.le_ceil R))

private theorem station_count {R : ℝ} (hR : 1 ≤ R) :
    ((stations R).card : ℝ) ≤ 2 * (2+R) := by
  have hk : (0 : ℤ) ≤ ⌈R⌉ := Int.ceil_nonneg (by linarith)
  have h : 0 ≤ ⌈R⌉ + 1 - -⌈R⌉ := by omega
  rw [stations, Int.card_Icc]
  have he : ((⌈R⌉ + 1 - -⌈R⌉).toNat : ℝ) = ((⌈R⌉ + 1 - -⌈R⌉ : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg h
  rw [he]
  push_cast
  linarith [Int.ceil_lt_add_one R]

variable {DL : Law}

/-- At radius R we pay for at most 4(2+R)² unit squares. Increasing a
by 2 log(2+R)/c cancels the entire radius-dependent factor. -/
theorem sharp (h : ReferenceBoxes DL) : GridSharp (fun _ => DL) := by
  intro q
  obtain ⟨C,c,hC,hc,hbox⟩ := h q
  let M := C * (4 + 2/c)
  have hM : 0 < M := by unfold M; positivity
  refine ⟨M,c,hM,hc,?_⟩
  intro a R ha hR
  have hr : 0 < 2 + R := by linarith
  have hl : 0 ≤ Real.log (2 + R) := Real.log_nonneg (by linarith)
  let t := a + 2/c * Real.log (2 + R)
  have ht : 1 ≤ t := ha.trans (le_add_of_nonneg_right (by positivity))
  have hthreshold : C*t ≤ M*(a + Real.log (2 + R)) := by
    unfold t M
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hC.le
    nlinarith [mul_nonneg (by positivity : 0 ≤ 2/c) (by linarith : 0 ≤ a)]
  let S := (stations R) ×ˢ (stations R)
  let E (z : ℤ × ℤ) : Set Kernel := {K | ∃ x ∈ Set.Icc (z.1 : ℝ) (z.1 + 1),
    ∃ y ∈ Set.Icc (z.2 : ℝ) (z.2 + 1),
      C*t < |q.sectionAt K x y + (x-y)^2 / ((q.t : ℝ) - q.s)|}
  have he (z : ℤ × ℤ) : (DL : Measure Kernel) (E z) ≤ ENNReal.ofReal (C * Real.exp (-c*t)) :=
    hbox z.1 z.2 t ht
  have hsize : (S.card : ℝ) ≤ 4 * (2+R)^2 := by
    rw [show S = (stations R) ×ˢ (stations R) from rfl, Finset.card_product, Nat.cast_mul,
      ← sq]
    exact (pow_le_pow_left₀ (by positivity) (station_count hR) 2).trans_eq (by ring)
  have heq : Real.exp (-c*t) = Real.exp (-c*a) / (2+R)^2 := by
    have hv : -c*t = -c*a - Real.log ((2+R)^2) := by
      rw [Real.log_pow]
      unfold t
      push_cast
      field_simp
      ring
    rw [hv, Real.exp_sub, Real.exp_log (by positivity)]
  refine Eventually.of_forall fun _ => ?_
  refine le_trans (measure_mono ?_) ((measure_biUnion_finset_le S E).trans ?_)
  · rintro K ⟨x,y,hx,hy,hval⟩
    exact Set.mem_biUnion (Finset.mem_product.mpr ⟨(cover hx).1, (cover hy).1⟩)
      (show K ∈ E (⌊x⌋,⌊y⌋) from ⟨x,(cover hx).2,y,(cover hy).2,hthreshold.trans_lt hval⟩)
  · refine (Finset.sum_le_sum (fun z _ => he z)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    refine (mul_le_mul_of_nonneg_right hsize (by positivity)).trans ?_
    rw [heq, show 4 * (2+R)^2 * (C * (Real.exp (-c*a) / (2+R)^2)) =
      4*C * Real.exp (-c*a) by field_simp]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    unfold M
    nlinarith [mul_nonneg hC.le (by positivity : 0 ≤ 2/c)]

theorem dyadic (h : ReferenceBoxes DL) : DyadicTail DL :=
  h.sharp.dyadic.limit (φ := id) strictMono_id tendsto_const_nhds

theorem origin (h : ReferenceBoxes DL) : OriginMoment DL :=
  h.sharp.origin.limit (φ := id) strictMono_id tendsto_const_nhds

end ReferenceBoxes
end KSZ

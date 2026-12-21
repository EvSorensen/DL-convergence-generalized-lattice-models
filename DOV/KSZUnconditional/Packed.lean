import KSZUnconditional.Peaks
import KPZDirectedLandscape.TASEP.Height.Counts2

/-! # Exact finite-dimensional distributions for packed initial wedges -/

open MeasureTheory KSZ.Model KSZ.Work.REF04
open scoped NNReal Classical
noncomputable section
namespace KSZ.Unconditional.Particles
open KPZDirectedLandscape.TASEP

variable {k m : ℕ} (h : PackedWedge k) (ε : Positive)

private theorem left_count (s : Finset ℤ) (z : ℤ) :
    (Finset.univ.filter (fun i => (configOfSites s).val i < z)).card =
      (s.filter (fun w => w < z)).card := by
  have he : Finset.univ.image (configOfSites s).val = s := by
    ext w
    simpa using Set.ext_iff.mp (range_configOfSites s) w
  rw [← Finset.card_image_of_injective _ (configOfSites s).property.injective]
  conv_rhs => rw [← he, Finset.filter_image]

theorem frontier (j : Fin (packedSites h ε).card) (z : ℤ) :
    (configOfSites (packedSites h ε)).val j < z ↔ ∃ i, start h ε i ≤ goalSite j z := by
  rcases lt_or_ge z (packedLeft h ε) with hl | hl
  · constructor
    · intro hy
      have hh := ((mem_packedSites h ε _).mp (configOfSites_mem (packedSites h ε) j)).1.1
      omega
    · rintro ⟨i,hi⟩
      have hh : (start h ε i).1 ≤ z + j.val := hi.1
      have := start_column h ε i
      omega
  rw [envelope, packedInitialHeight_eq_count h ε z hl, offset_count]
  have hs := packed_particle_prefix_card_add_left (configOfSites (packedSites h ε)) z
  rw [left_count] at hs
  have hp := packed_particle_prefix_card_ge_iff (configOfSites (packedSites h ε)) z j
  omega

def finish (t : Positive) (x a : ℝ) : Site :=
  let j := observationLabel h ε t x a - 1
  (latticeObservation h ε x + j, j)

def elapsed (t : Positive) : ℝ≥0 :=
  ⟨2 * t.val / (ε.val * Real.sqrt ε.val),
    div_nonneg (mul_nonneg (by norm_num) t.property.le)
      (mul_nonneg ε.property.le (Real.sqrt_nonneg _))⟩

theorem packed_probability (e : Environment) (t : Positive) (ξ a : Fin m → ℝ)
    (j : Fin m → Fin (packedSites h ε).card)
    (hlabel : ∀ l, ((j l).val : ℤ) + 1 = observationLabel h ε t (ξ l) (a l))
    (hf : ∀ i l, start h ε i ≤ finish h ε t (ξ l) (a l)) :
    packedCdf h ε t ξ a =
      (e.law : Measure Noise).real {ω | ∀ i l,
        bothHeight ω (start h ε i) (finish h ε t (ξ l) (a l)) ≤ elapsed ε t} := by
  let z := fun l => latticeObservation h ε (ξ l)
  have hc : 0 < (packedSites h ε).card := by
    have he : 0 < ε.val := ε.property
    have hp : 0 < ⌈ε.val⁻¹ ^ 2⌉ := Int.ceil_pos.mpr (by positivity)
    have := packedSites_card_lower h ε
    omega
  have ht (l) : goalSite (j l) (z l) = finish h ε t (ξ l) (a l) := by
    simp [goalSite,finish,← hlabel l,z]
  have ha : {y | ∀ l, packedHeight h ε t y (ξ l) ≤ a l} =
      {y | ∀ l, z l ≤ y.val (j l)} := by
    exact Set.ext fun y => forall_congr' fun l =>
      packed_height_le_iff h ε t (ξ l) (a l) y (j l) (hlabel l)
  have hv := frontier_probability e (elapsed ε t) (configOfSites (packedSites h ε)) j z
    (start h ε) hc (start_nonneg h ε) (frontier h ε) (fun i l => by rw [ht]; exact hf i l)
  simp only [ht] at hv
  unfold packedCdf Measure.real
  rw [ha]
  exact congrArg ENNReal.toReal hv

end KSZ.Unconditional.Particles

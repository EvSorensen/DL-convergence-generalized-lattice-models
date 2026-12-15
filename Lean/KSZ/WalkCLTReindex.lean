import KSZ.WalkCLTScale

/-!
# Reindexing a rounded walk increment

A deterministic integer shift of the i.i.d. input produces i.i.d. data on
the natural numbers. The formula also holds when rounding collapses the
two endpoints to the same station.
-/

open MeasureTheory ProbabilityTheory
noncomputable section
namespace KSZ.Model.Stationary

attribute [local instance] diff_probability

/-- The sum centered by its expectation and divided by the square root
of the number of summands. -/
def cltSum (b : Boundary) (m : ℕ) (w : ℕ → ℝ) : ℝ :=
  (Real.sqrt m)⁻¹ * ((∑ k ∈ Finset.range m, w k) - m * (meanOf b.μ - meanOf b.ν))

theorem cltSum_meas (b : Boundary) (m : ℕ) : Measurable (cltSum b m) := by
  unfold cltSum
  fun_prop

private def fromStation (i : ℤ) (A : Layer) (k : ℕ) : ℝ := A (i + 1 + k)

private theorem fromStation_law (b : Boundary) (i : ℤ) :
    MeasurePreserving (fromStation i) (iid ℤ b.diffLaw) (iid ℕ b.diffLaw) := by
  have hi : Function.Injective (fun k : ℕ => i + 1 + (k : ℤ)) :=
    fun _ _ h => Int.ofNat_inj.mp (add_left_cancel h)
  exact ⟨Measurable.of_eval fun k => measurable_pi_apply (i + 1 + k),
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ => b.diffLaw) hi⟩

private theorem sum_fromStation (A : Layer) (i j : ℤ) (u : ℝ) :
    (∑ k ∈ Finset.Ioc i j, (A k - u)) =
      (∑ k ∈ Finset.range (j-i).toNat, fromStation i A k) - (j-i).toNat * u := by
  calc
    _ = ∑ k ∈ Finset.range (j-i).toNat, (fromStation i A k - u) := by
      symm
      refine Finset.sum_bij' (fun k _ => i + 1 + (k : ℤ))
        (fun k _ => (k - i - 1).toNat) ?_ ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_range, Finset.mem_Ioc] at *
        omega
      · intro k hk
        simp only [Finset.mem_range, Finset.mem_Ioc] at *
        omega
      · intro k _
        omega
      · intro k hk
        simp only [Finset.mem_Ioc] at hk
        omega
      · intro k _
        rfl
    _ = _ := by simp [Finset.sum_sub_distrib]

variable {b : Boundary} {r : Rule}

/-- Equality of pushforwards for the actual interpolated walk observed
at two vertices, including intervals straddling station zero. -/
theorem increment_reindex (h : b.PC r) {x y : ℝ} (hxy : x ≤ y) (n : ℕ) :
    let c := b.pcScales h
    let m := steps c x y n
    (iid ℕ b.diffLaw).map (fun w => Real.sqrt m / vertical c n * cltSum b m w) =
      (walkLaw b c n : Measure Profile).map (fun f =>
        f (coord c n 0 (ri c n 0 y)) - f (coord c n 0 (ri c n 0 x))) := by
  let c := b.pcScales h
  let i := ri c n 0 x
  let j := ri c n 0 y
  let m := steps c x y n
  have hF : Measurable (fun f : Profile =>
      f (coord c n 0 j) - f (coord c n 0 i)) :=
    (continuous_eval_const _).measurable.sub (continuous_eval_const _).measurable
  have hG : Measurable (fun w => Real.sqrt m / vertical c n * cltSum b m w) :=
    measurable_const.mul (cltSum_meas b m)
  dsimp only
  rw [← (fromStation_law b i).map_eq, ← (walk_law b c n).map_eq,
    Measure.map_map hG (fromStation_law b i).measurable, Measure.map_map hF (walk_meas c n)]
  congr 1
  funext A
  change Real.sqrt m / vertical c n * cltSum b m (fromStation i A) =
    walk c n A (coord c n 0 j) - walk c n A (coord c n 0 i)
  have hij : i ≤ j := ri_mono c n 0 hxy
  rw [zero_coord, zero_coord, walk_sub c n A hij, sum_fromStation]
  change Real.sqrt m / vertical c n * ((Real.sqrt m)⁻¹ *
    ((∑ k ∈ Finset.range m, fromStation i A k) - m * (meanOf b.μ - meanOf b.ν))) =
    ((∑ k ∈ Finset.range m, fromStation i A k) - m * (meanOf b.μ - meanOf b.ν)) / vertical c n
  by_cases hm : m = 0
  · simp [hm]
  have hpos : 0 < Real.sqrt m := by positivity
  field_simp

end KSZ.Model.Stationary

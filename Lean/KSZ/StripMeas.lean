import KSZ.Strip
import KSZ.SwitchMeas

/-!
# Measurability of the masked observation vectors
-/
open MeasureTheory Set
noncomputable section
namespace KSZ.Switch.Data

variable {Ω : Type*} [MeasurableSpace Ω] {d : Ω → Data}

theorem family_strip (e : Data) (m : Mode) (b : ℝ) : Family (e.fromStrip m b) := by
  refine ⟨⟨e.r,fun _ => rfl⟩,⟨e.L,fun _ => rfl⟩,
    ⟨e.U,fun _ => rfl⟩,⟨e.tests,fun _ => rfl⟩,?_,?_⟩
  · intro y
    cases m with
    | input => exact (measurable_pi_apply y).comp measurable_fst
    | output =>
      by_cases hy : y = b+2*e.r
      · simpa only [fromStrip,hy,ite_true,ite_false,reduceCtorEq] using
          (measurable_snd : Measurable (fun p : Strip => p.2))
      · simp only [fromStrip,hy,ite_false,reduceCtorEq]
        exact measurable_const
  · exact fun y => (measurable_pi_apply y).comp measurable_fst

theorem family_remainder (e : Data) : Family e.fromRemainder :=
  ⟨⟨e.r,fun _ => rfl⟩,⟨e.L,fun _ => rfl⟩,⟨e.U,fun _ => rfl⟩,⟨e.tests,fun _ => rfl⟩,
    fun y => (measurable_pi_apply y).comp measurable_fst,
    fun y => (measurable_pi_apply y).comp measurable_snd⟩

theorem Family.strip (h : Family d) (F : Finset ℝ) (m : Mode) (a b : ℝ) :
    Measurable (fun w => (d w).strip F m a b) := by
  obtain ⟨r,hr⟩ := h.radius
  simp only [Data.strip,hr]
  apply Measurable.prodMk
  · apply Measurable.of_eval
    intro x
    by_cases hx : x ∈ F ∧ x ∈ Icc a b
    · simp only [ite_eq_left hx]
      apply Measurable.sub _ (h.f _)
      cases m with
      | input => exact h.f x
      | output => exact h.Y x
    · simp only [ite_eq_right hx]
      exact measurable_const
  · exact (h.f _).sub (h.f _)

theorem Family.remainder (h : Family d) (F : Finset ℝ) (v : ℝ) :
    Measurable (fun w => (d w).remainder F v) := by
  obtain ⟨r,hr⟩ := h.radius
  simp only [Data.remainder,hr]
  apply Measurable.prodMk
  · apply Measurable.of_eval
    intro x
    by_cases hx : v ≤ x
    · simp only [ite_eq_left hx]
      exact (h.f x).sub (h.f v)
    · simp only [ite_eq_right hx]
      exact measurable_const
  · apply Measurable.of_eval
    intro x
    by_cases hx : x ∈ F ∧ v + 2*r ≤ x
    · simp only [ite_eq_left hx]
      exact (h.Y x).sub (h.f v)
    · simp only [ite_eq_right hx]
      exact measurable_const

end KSZ.Switch.Data

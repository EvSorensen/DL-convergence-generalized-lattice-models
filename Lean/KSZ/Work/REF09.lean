import KSZ.Work.REF03
import KSZ.Curvature
import KSZ.Stationary

/-!
# Exponential environment, scaling constants and feasible-grid centering

Constructs the full-lattice i.i.d. uniform environment `Environment.iidUniform`,
evaluates the KSZ scaling parameters for the symmetric rate-1/2 exponential
boundary from `REF-03`, and simplifies `Model.grid` on every feasible pair.
-/

open MeasureTheory ProbabilityTheory
noncomputable section
namespace KSZ.Model

section

private theorem uniform_isProbabilityMeasure : IsProbabilityMeasure Boundary.uniform where
  measure_univ := by
    rw [Boundary.uniform, Measure.restrict_apply_univ, Real.volume_Ioo]
    simp

attribute [local instance] uniform_isProbabilityMeasure

/-- Full-lattice environment of i.i.d. uniform marks on `(0, 1)`. -/
def Environment.iidUniform : Environment where
  law := ⟨Stationary.iid Site Boundary.uniform, inferInstance⟩
  independent :=
    iIndepFun_infinitePi (P := fun _ : Site => Boundary.uniform)
      (X := fun _ => (id : ℝ → ℝ)) (fun _ => measurable_id)
  uniform := fun p => Measure.infinitePi_map_eval (fun _ : Site => Boundary.uniform) p

end

namespace Exponential

/-- KSZ scaling constants for the symmetric rate-`1/2` exponential boundary. -/
theorem parameters :
    (let c := boundary.pcScales pc
    boundary.S = 8 ∧ boundary.D = 16 ∧ c.v = 1 / 2 ∧
    c.α = 2 ∧ c.β = 1 ∧ c.mx = 2 ∧ c.my = 2) := by
  have hA : boundary.A = 4 := edge_variance
  have hB : boundary.B = 4 := by
    change varOf boundary.ν = 4
    rw [← symmetric]
    exact edge_variance
  have hS : boundary.S = 8 := by
    unfold Boundary.S
    rw [hA, hB]
    norm_num
  have hv : boundary.v = 1 / 2 := by
    unfold Boundary.v
    rw [hB, hS]
    norm_num
  have hD : boundary.D = 16 := by
    unfold Boundary.D
    have hμ3 : thirdOf boundary.μ = 16 := edge_third
    have hν3 : thirdOf boundary.ν = 16 := by
      rw [← symmetric]
      exact edge_third
    rw [hv, hμ3, hν3]
    norm_num
  have hα : boundary.α = 2 := by
    have hcube : boundary.α ^ 3 = 2 ^ 3 := by
      rw [boundary.α_cube pc.C3_pos, hD]
      norm_num
    exact (Odd.pow_inj (by decide : Odd 3)).mp hcube
  have hβ : boundary.β = 1 := by
    unfold Boundary.β
    rw [hα, hS]
    norm_num
  have hmx : meanOf boundary.μ = 2 := edge_mean
  have hmy : meanOf boundary.ν = 2 := by
    rw [← symmetric]
    exact edge_mean
  exact ⟨hS, hD, hv, hα, hβ, hmx, hmy⟩

/-- Deterministic centered and rescaled score on every feasible lattice pair. -/
theorem grid_of_feasible :
    (∀ (n : ℕ) (ω : Noise) (k i l j : ℤ), i ≤ j ∧ k - i ≤ l - j →
      grid rule (boundary.pcScales pc) n ω k i l j =
        (height rule ω (i, k - i) (l - k).toNat (j - i).toNat -
          2 * ((l - k : ℤ) : ℝ)) / (2 * (N n) ^ (1 / 3 : ℝ))) := by
  intro n ω k i l j h
  obtain ⟨_, _, _, hα, _, hmx, hmy⟩ := parameters
  simp only [grid, vertical, ite_eq_left h, hα, hmx, hmy]
  congr 1
  congr 1
  push_cast
  ring

end Exponential
end KSZ.Model

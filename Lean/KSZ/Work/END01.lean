import KSZ.Work.REF05
import KSZ.Work.REF80
import KSZ.Work.REF91

/-!
# Reference parameters for kernel convergence (§§6.1 and 6.8)

The DOV witness selects the law once. The rotated exponential limit and the
DZ characterization both refer to it. The former supplies the symmetric
model needed for the adjoint, independently of the candidate convergence.
-/

open Filter Topology
namespace KSZ.Work.END01
open KSZ.Model

variable {A : IN02.SheetLaw}

/-- The reference properties for comparison and the six fields needed
by the existing identification reduction hold for the same law. -/
theorem reference (dov : IN02.Source A) (dv : IN03.Source (REF01.DL dov))
    (dz : IN04.Source (REF01.DL dov)) :
    REF80.Properties (REF01.DL dov) ∧ LandscapeInputs (REF01.DL dov) :=
  ⟨REF80.reference dov dv, REF91.landscapeInputs_of_rotated dov dz (REF05.reference dov dv)⟩

/-- The internal estimates remain explicit for END-02. Neither the pair
identity nor any symmetry of a subsequential limit is an input. -/
theorem convergence (dov : IN02.Source A) (dv : IN03.Source (REF01.DL dov))
    (dz : IN04.Source (REF01.DL dov)) (b : Boundary) (r : Rule) (e : Environment) (pc : b.PC r)
    (mid : Midpoints (laws r (b.pcScales pc) e))
    (sharp : VertexSharp r (b.pcScales pc) e)
    (tests : ∀ μ : Law, (∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (laws r (b.pcScales pc) e ∘ φ) atTop (𝓝 μ)) →
        BarrierInputs μ (REF01.DL dov)) :
    Tendsto (laws r (b.pcScales pc) e) atTop (𝓝 (REF01.DL dov)) :=
  kszConvergence_of_landscape (reference dov dv dz).2 b r e pc mid sharp tests

end KSZ.Work.END01

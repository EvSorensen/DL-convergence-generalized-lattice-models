import KSZUnconditional.Comparison
import KSZUnconditional.Composition
import KSZUnconditional.Field

/-!
# Reduction of Theorem 1.1 to the finite-wedge criterion

Use the criterion on the law of the whole continuous field. The candidate
has independent increments and simultaneous composition by the lattice
estimates. The switching argument identifies the finite-wedge marginals.
-/

open MeasureTheory Filter Topology KSZ.Work KSZ.Model
open KPZDirectedLandscape (IsDLLaw)
noncomputable section
namespace KSZ.Unconditional

variable {S : IN02.SheetLaw} (dov : IN02.Source S)
    (hL : ExponentialLimit (REF01.DL dov))
    (criterion : ∀ μ : Law, IsDLLaw (fieldLaw μ) ↔ μ = REF01.DL dov)

include hL criterion in
theorem kernel_limit {b : Boundary} {r : Rule} (pc : b.PC r) (e : Environment) :
    Tendsto (laws r (b.pcScales pc) e) atTop (𝓝 (REF01.DL dov)) := by
  have src := LAT16.rains_ejs
  have sharp := LAT90.vertexSharp src pc e
  have mid := LAT91.midpoints src pc e
  refine directedLandscapeConvergence _ _ (KernelControls.of_midpoints mid).tight ?_ ?_
  · rintro μ ⟨φ,hφ,hl⟩
    obtain ⟨C,a,hC,ha,compact⟩ := END02.compactSharp src pc e
    obtain ⟨M,d,hM,hd,boxes⟩ := END02.gridBoxes src pc e
    have copies := CMP03.copies pc hC ha compact hφ.tendsto_atTop hl
    have hw := BrownianGrid.profileLaw_twoSided
    have he := CMP06.evolution src pc sharp hφ hl hw
    have tests := comparison dov hL boxes hM hd hφ hl copies hw he
    have bounds := sharp.interpolate
    have ref := REF02.boxes dov
    exact tests.steps (forwardEquilibrium pc sharp hφ hl) (sectionLaw pc sharp hφ hl)
      (reference_inputs dov hL) (bounds.dyadic.limit hφ hl).upperLaw ref.dyadic.upperLaw
      (bounds.origin.limit hφ hl) ref.origin
      (translationInvariant _ _ _ hφ hl) (REF01.reference dov).1
  · rintro μ ⟨φ,hφ,hl⟩ same
    exact (criterion μ).mp (transfer_criterion (slabIndependent _ _ _ hφ hl)
      (composition pc sharp hφ hl) same ((criterion _).mpr rfl))

include hL criterion in
theorem joint_limit {b : Boundary} {r : Rule} (pc : b.PC r) (e : Environment) :
    END04.Joint b r (b.pcScales pc) e (REF01.DL dov) := by
  have h := kernel_limit dov hL criterion pc e
  refine ⟨h,pc.rate,?_⟩
  intro γ hg J _ ι _ _ d t x a hd
  exact FIN04.joint_tendsto pc hg hd h

include hL criterion in
theorem reduction {b : Boundary} {r : Rule} (pc : b.PC r) (e : Environment) :
    (0 < Paper.curvature b 0 ∧ Paper.Matches b 0 (b.pcScales pc) ∧
      END04.Joint b r (b.pcScales pc) e (REF01.DL dov)) ∧
    ∀ (s : ℝ) (hs : b.TiltDomain s),
      let c := (b.tilt hs).pcScales (pc.tilt hs)
      0 < Paper.curvature b s ∧ Paper.Matches b s c ∧
        END04.Joint (b.tilt hs) r c e (REF01.DL dov) := by
  obtain ⟨hp,hm⟩ := Paper.base_constants pc
  refine ⟨⟨hp,hm,joint_limit dov hL criterion pc e⟩,?_⟩
  intro s hs
  obtain ⟨hp',hm'⟩ := Paper.tilt_constants pc hs
  exact ⟨hp',hm',joint_limit dov hL criterion (pc.tilt hs) e⟩

end KSZ.Unconditional

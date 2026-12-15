import KSZ.Work.END02
import KSZ.Work.IN05

/-!
# Theorem 1.1 at a fixed interior tilt

The opposite tilts of the two boundary laws preserve the update and
both edge scores. The new plane, velocity and scales are computed at the
chosen tilt. Convergence is asserted separately at each fixed tilt.
-/

open Filter Topology
namespace KSZ.Work.END03
open KSZ.Model

/-- The canonical scales of the newly tilted boundary realize the
derivatives of the original cumulants at s and −s. The field still
uses the original rule and the original environment. -/
theorem tilt (src : IN01.Source) {S : IN02.SheetLaw} (dov : IN02.Source S)
    (dv : IN03.Source (REF01.DL dov)) (dz : IN04.Source (REF01.DL dov))
    {b : Boundary} {r : Rule} (pc : b.PC r) (e : Environment)
    {s : ℝ} (hs : b.TiltDomain s) :
    let c := (b.tilt hs).pcScales (pc.tilt hs)
    0 < Paper.curvature b s ∧ Paper.Matches b s c ∧
      Tendsto (laws r c e) atTop (𝓝 (REF01.DL dov)) := by
  obtain ⟨hpos,hm⟩ := Paper.tilt_constants pc hs
  exact ⟨hpos,hm,END02.convergence src dov dv dz (pc.tilt hs) e⟩

end KSZ.Work.END03

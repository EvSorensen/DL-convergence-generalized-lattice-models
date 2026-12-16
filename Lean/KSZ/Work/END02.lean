import KSZ.Work.CMP03
import KSZ.Work.CMP06
import KSZ.Work.CMP90
import KSZ.Work.END01
import KSZ.Work.LAT90
import KSZ.Work.LAT91
import KSZ.BrownianLaw

/-!
# Joint convergence of the rescaled point field (Theorem 1.1)

One reference law is used throughout. The only external inputs are the
mixed transform, the directed landscape, the rotated exponential limit
and the characterization by rational transition operators. All comparison
estimates below are proved for the actual environment at the PC scales.
-/

open Filter MeasureTheory Topology
namespace KSZ.Work.END02
open KSZ.Model KSZ.SectionCopies KSZ.StripResampling

/-- The extra slab for exterior localization is in the origin window.
In its own units the time index is exactly H = n+1. -/
theorem compactSharp (src : IN01.Source) {b : Boundary} {r : Rule} (pc : b.PC r)
    (e : Environment) :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧ CMP02.CompactSharp r (b.pcScales pc) e C d := by
  obtain ⟨C,hC,d,hd,h⟩ := LAT80.compact_sharp_origin src pc
  refine ⟨C,d,hC,hd,?_⟩
  intro L a hL ha
  filter_upwards [h e L a hL ha] with n hn
  simpa only [CMP02.Good, CMP02.X, coord_vertex, sub_zero, slabSpace, budget] using hn

/-- The interval centers are arbitrary. Both the vertical rescaling and
the parabolic correction use the actual rounded slab. -/
theorem gridBoxes (src : IN01.Source) {b : Boundary} {r : Rule} (pc : b.PC r)
    (e : Environment) :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧ CMP07.GridBoxes r (b.pcScales pc) e C d := by
  obtain ⟨C,hC,d,hd,h⟩ := LAT80.fixed_cut_slab_unit src pc
  refine ⟨C,d,hC,hd,?_⟩
  intro s u v a ha δ hδ
  filter_upwards [h e s u v a s.property ha δ hδ, rounded_eventually s] with n hn hr
  simpa only [CMP07.gridBox, coord_vertex, Int.cast_zero, mul_zero, sub_zero,
    slabSpace, hr.2, neg_div] using hn

/-- Weak convergence in the compact-open topology on continuous functions
of both space-time endpoints. -/
theorem convergence (src : IN01.Source) {S : IN02.SheetLaw} (dov : IN02.Source S)
    (dv : IN03.Source (REF01.DL dov)) (dz : IN04.Source (REF01.DL dov))
    {b : Boundary} {r : Rule} (pc : b.PC r) (e : Environment) :
    Tendsto (laws r (b.pcScales pc) e) atTop (𝓝 (REF01.DL dov)) := by
  obtain ⟨C,a,hC,ha,compact⟩ := compactSharp src pc e
  obtain ⟨M,d,hM,hd,boxes⟩ := gridBoxes src pc e
  have sharp := LAT90.vertexSharp src pc e
  have brownian := BrownianGrid.profileLaw_twoSided
  exact END01.convergence dov dv dz b r e pc (LAT91.midpoints src pc e) sharp
    (CMP90.subsequential boxes hM hd dov dv
      (fun hφ hl => CMP03.copies pc hC ha compact hφ.tendsto_atTop hl)
      (fun hφ hl => ⟨BrownianGrid.profileLaw, brownian,
        CMP06.evolution src pc sharp hφ hl brownian⟩))

end KSZ.Work.END02

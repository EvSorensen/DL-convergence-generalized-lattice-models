import KSZ.Work.END03
import KSZ.Work.FIN04
import KSZ.Work.LAT16

/-!
# Theorem 1.1 relative to three directed landscape results

Import `KSZ.Work.END04` and use `KSZ.Work.END04.theorem_1_1`.
The model hypotheses are `Boundary`, `Boundary.PC` and `Environment`.
For the formulation with a conditional quantile see `Paper.pc_of_quantile`.
`Paper.Matches` identifies both coefficients of the centering plane, the
velocity and the two scaling constants at the indicated tilt.

`Joint` records weak convergence in the compact-open kernel space and
jointly with the outputs from any fixed finite family on the same marks.
`FIN04.limit_fst` and `FIN04.limit_apply` identify the limit as one field
and the maxima of the prescribed centered heights plus that same field.
-/

open Filter Topology
namespace KSZ.Work.END04
open KSZ.Model KSZ.Work.FIN01 KSZ.Work.FIN01.Input

/-- At one working boundary, the extension rate exists and every admissible
choice works. The family index and each nonempty set of source labels are
finite. Each member can have a different limiting start time. -/
def Joint (b : Boundary) (r : Rule) (c : Scales) (e : Environment) (DL : Law) : Prop :=
  Tendsto (laws r c e) atTop (𝓝 DL) ∧
  (∃ γ, Rate b r γ) ∧
  ∀ {γ : ℝ}, Rate b r γ →
    ∀ {J : Type} [Finite J] {ι : J → Type} [∀ j, Fintype (ι j)] [∀ j, Nonempty (ι j)]
      {d : ℕ → ∀ j, Input (ι j)} {t : J → ℝ} {x a : ∀ j, ι j → ℝ},
      Converges c d t x a →
      Tendsto (FIN04.outputLaw b r γ c e t d) atTop (𝓝 (FIN04.limitLaw DL t x a))

private theorem joint_of_kernel {b : Boundary} {r : Rule} {c : Scales}
    {e : Environment} {DL : Law} (pc : b.PC r)
    (hk : Tendsto (laws r c e) atTop (𝓝 DL)) : Joint b r c e DL := by
  refine ⟨hk,pc.rate,?_⟩
  intro γ hg J _ ι _ _ d t x a hd
  exact FIN04.joint_tendsto pc hg hd hk

/-- Theorem 1.1. The base law and each fixed interior opposite tilt
converge to the same directed landscape. Each assertion includes the
simultaneous finite-source conclusion at that normalization. -/
theorem theorem_1_1 {S : IN02.SheetLaw} (dov : IN02.Source S)
    (dv : IN03.Source (REF01.DL dov)) (dz : IN04.Source (REF01.DL dov))
    {b : Boundary} {r : Rule} (pc : b.PC r) (e : Environment) :
    (0 < Paper.curvature b 0 ∧ Paper.Matches b 0 (b.pcScales pc) ∧
      Joint b r (b.pcScales pc) e (REF01.DL dov)) ∧
    ∀ (s : ℝ) (hs : b.TiltDomain s),
      let c := (b.tilt hs).pcScales (pc.tilt hs)
      0 < Paper.curvature b s ∧ Paper.Matches b s c ∧
        Joint (b.tilt hs) r c e (REF01.DL dov) := by
  have src : IN01.Source := LAT16.rains_ejs
  obtain ⟨hp,hm⟩ := Paper.base_constants pc
  refine ⟨⟨hp,hm,joint_of_kernel pc (END02.convergence src dov dv dz pc e)⟩,?_⟩
  intro s hs
  obtain ⟨hp',hm',hk⟩ := END03.tilt src dov dv dz pc e hs
  exact ⟨hp',hm',joint_of_kernel (pc.tilt hs) hk⟩

end KSZ.Work.END04

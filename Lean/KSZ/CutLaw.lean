import KSZ.CutAttain
import KSZ.Monge
import KSZ.MongeTail
import KSZ.ApproximateLaw
import KSZ.SectionLaw
import KSZ.Slabs
import KSZ.Invariance

/-!
# Variational composition in every subsequential limit

A two-sided estimate on each fixed window suffices. Two comparisons
between sources trap a cut witness, even though the finite fields have
no assumed control at growing distances.
-/
open MeasureTheory Filter Topology Set
noncomputable section
namespace KSZ.Model
variable {b : Boundary} {r : Rule} {e : Environment} {μ : Law} {φ : ℕ → ℕ}

theorem upperAtCuts (h : b.PC r) (hd : VertexSharp r (b.pcScales h) e)
    (hp : StrictMono φ) (hw : Tendsto (laws r (b.pcScales h) e ∘ φ) atTop (𝓝 μ)) :
    ∀ᵐ K ∂(μ : Measure Kernel), UpperAtCuts K := by
  have ht := hd.interpolate.squareTail hp hw
  obtain ⟨γ,hγ,hcuts⟩ := grid_cuts h e
  have good : ∀ᵐ ω ∂(e.law : Measure Noise), CutSample r (b.pcScales h) γ ω := by
    filter_upwards [hcuts,grid_monge b r e h] with ω hc hm
    exact ⟨hc,hm⟩
  have hs := (gridLower_of_super r (b.pcScales h) e
    (grid_super b r e h h.C3_pos)).limit hp hw
  unfold UpperAtCuts
  simp only [ae_all_iff]
  intro p q a h₁ h₂ h₃ x y
  filter_upwards [approximate_law hp hw good,hs,mongeTail ht p a x y]
    with K hK hlow htail
  have hb : BddAbove (range fun z : ℝ => p.sectionAt K x z + q.sectionAt K z y) := by
    refine ⟨a.sectionAt K x y,?_⟩
    rintro _ ⟨z,rfl⟩
    have hc := ((p.continuous K).comp (continuous_const (y := (x:ℝ)).prodMk continuous_id)).add
      ((q.continuous K).comp (continuous_id.prodMk (continuous_const (y := (y:ℝ)))))
    exact Rat.denseRange_cast.induction_on
      (p := fun w => p.sectionAt K x w + q.sectionAt K w y ≤ a.sectionAt K x y) z
      (isClosed_le hc continuous_const) (fun w => hlow p q a h₁ h₂ h₃ x w y)
  obtain ⟨ψ,ω,hn,hc,hlim⟩ := hK
  obtain ⟨R,_,hpos,hneg⟩ := htail
  rcases p with ⟨s,u,hl⟩
  rcases q with ⟨u',t,hr⟩
  rcases a with ⟨s',t',ha⟩
  simp only at h₁ h₂ h₃
  subst u' s' t'
  let p : Times := ⟨s,u,hl⟩
  have htrap := trapped (x := x) (y := y) (R := R) hn hlim hc hγ p rfl rfl hl hr hneg hpos
  obtain ⟨z,hz⟩ := cut_witness hn hlim p rfl rfl hγ hl hr htrap
  exact hz.trans (le_ciSup hb z)

theorem sectionLaw (h : b.PC r) (hd : VertexSharp r (b.pcScales h) e)
    (hp : StrictMono φ) (hw : Tendsto (laws r (b.pcScales h) e ∘ φ) atTop (𝓝 μ)) :
    SectionSemigroup μ := by
  have hl := gridLower_of_super r (b.pcScales h) e (grid_super b r e h h.C3_pos)
  exact sectionSemigroup (translationInvariant _ _ _ hp hw) (slabIndependent _ _ _ hp hw)
    (hl.limit hp hw) (upperAtCuts h hd hp hw)

end KSZ.Model

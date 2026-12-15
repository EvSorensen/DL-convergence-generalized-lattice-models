import KSZ.Translate
import KSZ.TentProfiles
import KSZ.TestBounds
import KSZ.PinGap
import KSZ.Polygon
import KSZ.BrownianDifference

/-!
# Deterministic barrier tests from Brownian tests

Translate the time interval to start at zero, integrate over the pin,
and choose a single sequence of pairs of barrier laws for both kernels.
-/
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace KSZ

theorem TwoSided.smallBall {W : ProfileLaw} (hw : TwoSided W) : SmallBall W :=
  SmallBall.of_path_laws hw.sublinear hw.difference hw.polygon

def Times.restart (q : Times) : Times :=
  ⟨0,q.t-q.s,by rw [Rat.cast_zero,Rat.cast_sub]; exact sub_pos.mpr q.lt⟩

theorem Times.rebase (q : Times) (K : Kernel) :
    q.restart.sectionAt (translate (q.s,0) K) = q.sectionAt K := by
  funext x y
  change K (moveBy _ _) = K _
  apply congrArg K
  ext <;> simp [moveBy,Times.restart]

namespace Probe

variable {W : ProfileLaw} {μ ν : Law}

theorem restart_free (h : TranslationInvariant μ) (q : Times) :
    free W μ q.restart = free W μ q := by
  have hm := record_measurable.comp (jointOutput_measurable q.restart)
  have ht := translate_meas ((q.s:ℝ),0)
  have he : ((pinnedLaw W).prod (μ : Measure Kernel)).map
      (Prod.map id (translate ((q.s:ℝ),0))) = (pinnedLaw W).prod (μ : Measure Kernel) := by
    rw [← Measure.map_prod_map _ _ measurable_id ht,Measure.map_id,h]
  unfold free
  conv_lhs => arg 2; rw [← he]
  rw [Measure.map_map hm (measurable_id.prodMap ht)]
  congr 1
  funext z
  simp only [Function.comp_apply,Prod.map, id_eq,jointOutput]
  apply congrArg record
  refine Prod.ext rfl ?_
  funext y
  change atRationals q.restart (input z.1) (translate (q.s,0) z.2) y = atRationals q (input z.1) z.2 y
  simp only [atRationals,q.rebase]

private theorem approximate_single (hw : TwoSided W) (hu : UpperLaw μ)
    (ho : OriginMoment μ) (ht : TranslationInvariant μ)
    (q : Times) (p : Profile × Profile)
    (h₁ : bounded (fun x => p.1 x + |x|)) (h₂ : bounded (fun x => p.2 x + |x|))
    (d : ℕ → Test W) (hd : ∀ k, (d k).t = (q.t:ℝ) - q.s)
    (hc : ∀ k, ∀ᵐ z ∂(((d k).L : Measure Profile).prod ((d k).V : Measure Profile)),
      confined p (eps k) (radius k) z)
    (hr : ∀ d : Test W, RegularPair μ d) :
    Tendsto (fun k => ENNReal.ofReal (pairing μ (d k) 0)) atTop
      (𝓝 (free W μ q (order p))) := by
  rw [← restart_free ht]
  apply (mixture_limit hw hu ho q.restart p h₁ h₂ d hc).congr'
  apply Eventually.of_forall
  intro k
  exact mixture_pairing hw hu _ rfl _ (by simp [Times.restart, hd]) (hr (d k))

theorem testApproximation (hw : TwoSided W) (hu : UpperLaw μ) (hv : UpperLaw ν)
    (ho : OriginMoment μ) (ho' : OriginMoment ν)
    (ht : TranslationInvariant μ) (ht' : TranslationInvariant ν)
    (hr : ∀ d : Test W, RegularPair μ d) (hr' : ∀ d : Test W, RegularPair ν d) :
    TestApproximation W μ ν := by
  intro q s _ _ a n
  obtain ⟨p,h₁,h₂,he⟩ := tent_profiles s a n
  choose d hd hc using fun k : ℕ =>
    random_test hw.smallBall q p h₁ h₂ (eps k) (radius k) (by unfold radius eps; positivity)
  unfold Approximates
  rw [he]
  exact ⟨d,approximate_single hw hu ho ht q p h₁ h₂ d hd hc hr,
    approximate_single hw hv ho' ht' q p h₁ h₂ d hd hc hr'⟩

end Probe
end KSZ

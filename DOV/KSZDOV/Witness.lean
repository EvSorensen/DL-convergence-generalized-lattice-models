import PathLaws.Frozen.DL.Headline.AirySheetExistsUniqueAndCoupling
import PathLaws.Provider.DL.Headline.DirectedLandscapeExistsUnique

/-!
# A single Airy sheet, landscape, and quantitative bound

Adapted from the DirectedLandscapeDOV contribution by Christopher Janjigian,
scottnarmstrong/KPZ-directed-landscape at 48c6307aa2e2bf69ff05e8c5f919656dcc924e3f,
PathLaws/Provider/DL/Headline/DirectedLandscapeExistsUnique.lean (Apache-2.0).
The construction below keeps the box estimates for the actual law on continuous
fields. This yields a measurable global envelope for the very same law, as in
Dauvergne–Ortmann–Virág, Corollary 10.7.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ProbabilityTheory
open PathLaws PathLaws.BrownianBridgeGibbs PathLaws.DL

noncomputable section
namespace KSZ.Work.DOV

/-- A duration-`d` sheet is invariant under the two endpoint shifts with
the parabolic correction appropriate to `d`. -/
def SheetShifts (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)) : Prop :=
  ∀ (d : ℝ) (hd : 0 < d) (a b : ℝ),
    (σ.toMeasure.map (continuumLandscapeScaleSheet d hd)).map (landscapeSheetShift d hd a b) =
      σ.toMeasure.map (continuumLandscapeScaleSheet d hd)

/-- Reflected transposition of any duration-`d` sheet. -/
def SheetReflections (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)) : Prop :=
  ∀ (d : ℝ) (hd : 0 < d),
    (σ.toMeasure.map (continuumLandscapeScaleSheet d hd)).map airySheetReflection =
      σ.toMeasure.map (continuumLandscapeScaleSheet d hd)

/-- The same random constant bounds every strict-time point simultaneously. -/
def ParabolicBound (P : ProbabilityMeasure C(Draft.DirectedLandscapeDomain, ℝ)) : Prop :=
  ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧
    ∃ C : C(Draft.DirectedLandscapeDomain, ℝ) → ℝ, Measurable C ∧ (∀ g, 0 ≤ C g) ∧
      (∀ m : ℝ, 0 < m → P.toMeasure.real {g | m < C g} ≤
        c * Real.exp (-δ * m ^ ((3 : ℝ) / 2))) ∧
      ∀ᵐ g ∂P.toMeasure, ∀ p : Draft.DirectedLandscapeDomain,
        let d := p.1 3 - p.1 2
        let N := 2 + Real.sqrt (∑ j, (p.1 j)^2)
        |g p + (p.1 0 - p.1 1)^2 / d| ≤
          C g * d ^ ((1 : ℝ) / 3) * (Real.log (2 * N / d)) ^ ((4 : ℝ) / 3) *
            (Real.log N) ^ ((2 : ℝ) / 3)

/-- The dyadic construction and all sheet symmetries use the same unit law. -/
theorem witness :
    ∃ (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ))
      (P : ProbabilityMeasure C(Draft.DirectedLandscapeDomain, ℝ)),
      Draft.IsAirySheet σ ∧ IsContinuumLandscapeLaw σ P ∧
        SheetShifts σ ∧ SheetReflections σ ∧ ParabolicBound P := by
  obtain ⟨σ, hsheet, _, _⟩ := Draft.airySheet_exists_unique_and_coupling
  obtain ⟨L, hL, _⟩ := rescaledMelon_actual_padded_path_limit
    (fun n : ℕ => (rescaledBrownianMelonLaw ⟨n + 1, Nat.succ_pos n⟩).map
      (fun f i => if h : i < n + 1 then f ⟨i, h⟩ else 0)) (fun _ => rfl)
  have hσ := (isAirySheet_iff_actual L hL σ).1 hsheet
  have hcomp := (airySheet_actual_metric_law_of_deps
    airySheet_actual_exists_and_tendsto L hL σ hσ).1
  obtain ⟨P, hP, _⟩ := existsUnique_dyadicLandscapeLaw σ hcomp
  have edges := airySheet_actual_dyadic_edge_bounds L hL σ hσ P hP
  obtain ⟨G, hG, agree⟩ := exists_continuumDyadicExtension_of_edge_bounds P edges
  have box := continuumDyadicExtension_zero_decay L hL σ hσ P hP G hG agree edges
  have seam := continuumLandscape_ae_distant_seam_of_box (P.map G) box
  have law := (continuumLandscapeLaw_of_dyadicExtension σ P hP G hG agree seam).1
  obtain ⟨hterm, hflip⟩ := airySheet_actual_symmetries_of_deps
    airySheet_brownian_environment_exists airySheet_actual_exists_and_tendsto L hL σ hσ
  refine ⟨σ, P.map G, hsheet, law, landscapeSheetShift_scaled_law σ hσ.1 hterm,
    landscapeSheet_reflection_scaled_law σ hflip, ?_⟩
  obtain ⟨A, a, hA, ha, hbox⟩ := box
  obtain ⟨c, δ, hc, hδ, hglobal⟩ := continuum_landscape_global_parabolic_bound A a hA ha
  exact ⟨c, δ, hc, hδ, hglobal (P.map G).toMeasure
    (fun g : C(Draft.DirectedLandscapeDomain, ℝ) => g) hbox⟩

end KSZ.Work.DOV
end

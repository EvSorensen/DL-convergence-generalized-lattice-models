import KSZUnconditional.ParticleTargets
import KSZUnconditional.Rectangle

/-! # Finite particle probabilities as joint exponential last-passage events

The same field is used for all pairs of corners. A different independent
exponential environment for each pair would give the wrong joint law.
-/

open MeasureTheory ProbabilityTheory KSZ.Model KSZ.Model.Exponential KSZ.Work.REF04
open scoped ENNReal NNReal Classical
noncomputable section
namespace KSZ.Unconditional

namespace Tasks

private theorem marks (e : Environment) :
    MeasurePreserving (fun ω : Noise => fun p : Site => mark (ω p)) (e.law : Measure Noise)
        (Clocks.law Site) := by
  have hm (p : Site) : Measurable (fun ω : Noise => mark (ω p)) :=
    mark_meas.comp (measurable_pi_apply p)
  refine ⟨measurable_pi_iff.mpr hm, ?_⟩
  have h := (iIndepFun_iff_map_fun_eq_infinitePi_map hm).mp (bulk_independent e)
  refine h.trans ?_
  unfold Clocks.law
  congr 1
  funext p
  exact bulk_law e p

theorem cdf_rectangles (e : Environment) {D P Q : Finset Site}
    (hd : ∀ x, x ∈ D ↔ (∃ p ∈ P, p ≤ x) ∧ (∃ q ∈ Q, x ≤ q))
    (hf : ∀ p ∈ P, ∀ q ∈ Q, p ≤ q) {t : ℝ} (ht : 0 ≤ t) :
    cdf D t = (e.law : Measure Noise) {ω | ∀ p ∈ P, ∀ q ∈ Q, bothHeight ω p q ≤ t} := by
  rw [cdf, ← (marks e).map_eq, Measure.map_apply (marks e).measurable (done_meas _ _)]
  apply measure_congr
  filter_upwards [(marks e).quasiMeasurePreserving.ae Clocks.positive_field] with ω hw
  change Done D (fun p => mark (ω p)) t ↔ ∀ p ∈ P, ∀ q ∈ Q, bothHeight ω p q ≤ t
  rw [done_corners hd ht]
  exact forall_congr' fun p => forall_congr' fun hp => forall_congr' fun q =>
    forall_congr' fun hq => done_rectangle ω (fun x => (hw x).le) (hf p hp q hq) _

end Tasks

namespace Particles
open KPZDirectedLandscape.TASEP
variable {N : ℕ} {J : Type} [Fintype J]

theorem joint_last_passage (e : Environment) (t : ℝ≥0) (y : Config (N+1))
    (j : J → Fin (N+1)) (z : J → ℤ) (P : Finset Site)
    (hd : ∀ x, x ∈ tasks (targets j z) y ↔ (∃ p ∈ P, p ≤ x) ∧
        (∃ q ∈ targets j z, x ≤ q))
    (hf : ∀ p ∈ P, ∀ q ∈ targets j z, p ≤ q) :
    law t y {u | ∀ k, z k ≤ u.val (j k)} =
      (e.law : Measure Noise) {ω | ∀ p ∈ P, ∀ q ∈ targets j z, bothHeight ω p q ≤ t} :=
  (joint_probability t y j z).trans (Tasks.cdf_rectangles e hd hf t.property)

end Particles
end KSZ.Unconditional

import KSZUnconditional.Causal
import KSZUnconditional.Moving

/-! # Evaluation on a finite array with moving points and thresholds -/

open Filter Topology MeasureTheory KSZ.Model KSZ.Work.REF04
open scoped Classical
noncomputable section
namespace KSZ.Unconditional.Particles
open KPZDirectedLandscape.TASEP

variable {k m : ℕ} (h : PackedWedge k) (t : Positive) (ξ a : Fin m → ℝ)

def testPoint (i : Fin (k+1)) (x : ℝ) : Domain :=
  ⟨((0,h.time 0 - h.time i),(t.val,x + h.time 0)), t.property⟩

def success (n : ℕ) : Set Noise := {ω | ∀ i l,
  bothHeight ω (fromPeak h n i) (toObservation h n t (ξ l) (a l)) ≤ 2 * N n * t.val}

theorem success_measurable (n : ℕ) : MeasurableSet (success h t ξ a n) := by
  simp only [success,Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun l =>
    measurableSet_le (both_measurable _ _) measurable_const

def observed : Set Kernel := {K | ∀ i l, h.height i + K (testPoint h t i (ξ l)) ≤ a l}

theorem observed_measurable : MeasurableSet (observed h t ξ a) := by
  simp only [observed,Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun l =>
    measurableSet_le (measurable_const.add (ContinuousMap.measurable_eval _)) measurable_const

variable {φ : ℕ → ℕ} {ω : ℕ → Noise} {K : Kernel}

theorem value_limit (hφ : Tendsto φ atTop atTop)
    (hl : Tendsto (fun r => kernel (φ r) (ω r)) atTop (𝓝 K))
    (i : Fin (k+1)) (x b : ℝ) :
    Tendsto (fun r => value (φ r) (ω r) (fromPeak h (φ r) i)
        (toObservation h (φ r) t x b)) atTop (𝓝 (K (testPoint h t i x))) := by
  let d := testPoint h t i x
  let z := fun n => ((mesh n (fromPeak h n i)).swap,(mesh n (toObservation h n t x b)).swap)
  have hz : Tendsto z atTop (𝓝 d.val) :=
    (peak_limit h i).prodMk_nhds (observation_limit h t x b)
  have hm : ∀ᶠ n in atTop, z n ∈ slab := hz.eventually
    ((isOpen_lt continuous_fst.fst continuous_snd.fst).mem_nhds d.property)
  let u : ℕ → Domain := fun n => if he : z n ∈ slab then ⟨z n,he⟩ else d
  have hu : Tendsto u atTop (𝓝 d) := by
    rw [tendsto_subtype_rng]
    exact hz.congr' (hm.mono fun n hn => by simp [u, hn])
  have hc : Continuous (fun p : Kernel × Domain => p.1 p.2) := continuous_eval
  refine ((hc.tendsto (K,d)).comp (hl.prodMk_nhds (hu.comp hφ))).congr' ?_
  filter_upwards [hφ.eventually hm] with r hr
  change kernel (φ r) (ω r) (u (φ r)) = _
  rw [show u (φ r) = ⟨z (φ r),hr⟩ from dite_eq_left hr]
  rfl

def discrepancy (i : Fin (k+1)) (l : Fin m) (n : ℕ) (w : Noise) : ℝ :=
  adjustment n 0 (fromPeak h n i) +
    value n w (fromPeak h n i) (toObservation h n t (ξ l) (a l)) -
    adjustment n t.val (toObservation h n t (ξ l) (a l))

theorem discrepancy_limit (hφ : Tendsto φ atTop atTop)
    (hl : Tendsto (fun r => kernel (φ r) (ω r)) atTop (𝓝 K))
    (i : Fin (k+1)) (l : Fin m) :
    Tendsto (fun r => discrepancy h t ξ a i l (φ r) (ω r)) atTop
      (𝓝 (h.height i + K (testPoint h t i (ξ l)) - a l)) :=
  (((peak_height_limit h i).comp hφ).add (value_limit h t hφ hl i (ξ l) (a l))).sub
    ((observation_height_limit h t (ξ l) (a l)).comp hφ)

end KSZ.Unconditional.Particles

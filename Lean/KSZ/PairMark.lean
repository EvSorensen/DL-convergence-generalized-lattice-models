import KSZ.BarrierBalance
import KSZ.WalkPinData

/-!
# Passing the discrete involution through a weak limit

The involution swaps and negates the two recentered profiles and
keeps the absolute pin change. The last coordinate must be retained
when reconstructing the pair in the reference balance identity.
-/
open MeasureTheory Filter Topology
noncomputable section
namespace KSZ.Model.Stationary

abbrev PairMark := (Profile × Profile) × EReal

def exchange (z : PairMark) : PairMark := ((-z.1.2,-z.1.1),z.2)

theorem exchange_cont : Continuous exchange :=
  (continuous_fst.snd.neg.prodMk continuous_fst.fst.neg).prodMk continuous_snd

def restore (z : PairMark) : Profile × Profile :=
  (z.1.1, z.1.2 + ContinuousMap.const ℝ z.2.toReal)

theorem restore_meas : Measurable restore := by
  have h : Measurable (fun z : PairMark => ContinuousMap.const ℝ z.2.toReal) :=
    ContinuousMap.measurable_iff_eval.mpr fun _ => measurable_snd.ereal_toReal
  exact measurable_fst.fst.prodMk (measurable_fst.snd.add h)

variable {W : ProfileLaw} {μ : Law} {δ : ℝ}

theorem exchange_balance (T : Trial W μ δ)
    (h : ((W.prod μ).map (trialPair T)).map exchange = (W.prod μ).map (trialPair T)) :
    T.Balance := by
  have hr : restore ∘ exchange ∘ trialPair T = T.reverse := by
    funext z
    ext <;> simp [restore, exchange, trialPair, Trial.centered,
      Trial.reverse, Bridge.reflect]
    ring
  have hc : restore ∘ trialPair T = T.chain := by
    funext z
    ext <;> simp [restore, trialPair, Trial.centered, Trial.chain]
  have hm : ((Window.inputLaw W μ).map (trialPair T)).map exchange =
      (Window.inputLaw W μ).map (trialPair T) := congrArg ProbabilityMeasure.toMeasure h
  unfold Trial.Balance
  rw [← hr,← hc,← Measure.map_map restore_meas
    (exchange_cont.measurable.comp (trialPair_meas T)),← Measure.map_map
    exchange_cont.measurable (trialPair_meas T),hm,Measure.map_map restore_meas (trialPair_meas T)]

theorem balance_at_limit (T : Trial W μ δ)
    {J : ℕ → ProbabilityMeasure PairMark}
    (hk : Tendsto J atTop (𝓝 ((W.prod μ).map (trialPair T))))
    (hJ : ∀ n, (J n).map exchange = J n) : T.Balance := by
  have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hk exchange_cont
  exact exchange_balance T
    (tendsto_nhds_unique_of_eventuallyEq hm hk (Eventually.of_forall hJ))

end KSZ.Model.Stationary

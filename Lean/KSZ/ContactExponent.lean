import KSZ.ContactCost
import KSZ.SharpHits
import KSZ.SharpScale
import KSZ.SharpLow

/-!
# A uniform form of the near-contact estimate

The upper profile has any probability law on continuous functions.
Only the lower profile enters the increment-transfer hypothesis. The
small power allowed for the sixth moment depends on the desired slack.
-/
open MeasureTheory Filter
noncomputable section
namespace KSZ.Window

theorem contact_exponent (T C κ : ℝ) (hT : 0 < T) (hk : 0 < κ) :
    ∀ᶠ m : ℕ in atTop, ∀ {W : ProfileLaw} {σ : ProbabilityMeasure ℝ} {μ : Law}
      (d : Window W σ) (t : Trial W μ (T/(m:ℝ)^36)),
      d.Paper (T/(m:ℝ)^36) C → d.Regularity t m →
      (∀ i, Transfer W d.L (d.P.center i) ((m:ℝ) ^ (min κ 1)) (((m:ℝ)^24)⁻¹)) →
      d.contactCost t ≤ (T/(m:ℝ)^36) ^ (7/6-κ:ℝ) := by
  filter_upwards [sharp_scale T C (min κ 1) hT (lt_min hk zero_lt_one) (min_le_right _ _),
      exponent_slack T κ hT hk,eventually_ge_atTop 16] with m hs he hm
  intro W σ μ d t hp hr ht
  obtain ⟨hm',ha,hb,_,hn,ho,hg,hη,hc,hR⟩ := hs d hp
  obtain ⟨h⟩ := Regularity.sharp_control d t hr hm
  have hl := d.sharp_low t hm' ha hη hR ht
  have hu := d.sharp_hits t hm' ha hb hn ho hg
  have hpos : 0 < (m:ℝ) := zero_lt_one.trans_le hm'
  exact le_of_mul_le_mul_left ((d.sharp_contact_cost t hm' ha hη hc h hl hu).trans he)
    (by positivity)

end KSZ.Window

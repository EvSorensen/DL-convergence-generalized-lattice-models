import KSZ.WeightedFourier
import KSZ.FourierLow
import KSZ.SmoothCompare
import KSZ.FrequencyScale

/-!
# Total variation from the external corrections

The transform convention here uses negative frequencies. At duration δ,
a physical frequency q therefore gives the normalized slope −2δ^(1/3)q.
The estimates need the corrected transforms only on a low-frequency square.
-/
open MeasureTheory Set Filter
noncomputable section
namespace KSZ.Endpoints
open Window

def slope (δ x : ℝ) := -2 * δ ^ (1/3:ℝ) * x

structure FrequencyBounds (δ k : ℝ) (m : ℕ) : Prop where
  variance_pos : 0 < variance δ
  radius_pos : 0 < cutoff δ k
  area : (2*cutoff δ k)^2 ≤ (m:ℝ)^40
  tail : 2 * Real.exp (-(variance δ/4)*(cutoff δ k)^2) *
    (2*Real.pi/(variance δ/2)) ≤ ((m:ℝ)^200)⁻¹

theorem eventually_frequency {t k : ℝ} (ht : 0 < t) (hk : 0 < k) :
    ∀ᶠ m : ℕ in atTop, FrequencyBounds (t/(m:ℝ)^36) k m := by
  filter_upwards [frequency_scale ht hk] with m h
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩

variable {m : ℕ} {δ k : ℝ} {M N : Residual}

theorem FrequencyBounds.compare (h : FrequencyBounds δ k m) (hm : 4 ≤ m)
    {ψ : Middle → ℝ} (hψ : UnitTest ψ)
    (hlo : ∀ q ∈ square (cutoff δ k), ∃ B : ℂ,
      Corrected (slope δ q.1) (slope δ q.2) (coeff M (variance δ) ψ q) B (((m:ℝ)^260)⁻¹) ∧
      Corrected (slope δ q.1) (slope δ q.2) (coeff N (variance δ) ψ q) B (((m:ℝ)^260)⁻¹))
    (p : Plane) :
    |weighted M (variance δ) ψ p - weighted N (variance δ) ψ p| ≤ ((m:ℝ)^190)⁻¹ := by
  have hv := h.variance_pos
  refine (weighted_bound M N hv hψ p).trans
    (frequency_split hm hv h.radius_pos h.area h.tail
      (coeff_integrable M hv hψ) (coeff_integrable N hv hψ)
      (coeff_bound M _ hψ) (coeff_bound N _ hψ) ?_)
  intro q hq
  obtain ⟨B,h₁,h₂⟩ := hlo q hq
  have h1 : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  exact h₁.compare h₂ (inv_le_one_of_one_le₀ (one_le_pow₀ h1))
    ((coeff_bound M _ hψ q).trans (weight_le hv q))
    ((coeff_bound N _ hψ q).trans (weight_le hv q))

end KSZ.Endpoints

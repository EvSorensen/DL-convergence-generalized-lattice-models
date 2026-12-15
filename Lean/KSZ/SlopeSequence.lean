import KSZ.TwoSlope
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Passing from finite radii to the two-slope transform

The n-th radius is twice the preceding radius. A summable geometric
bound on adjacent changes suffices. The complex derivatives converge
by local uniform convergence on each open disc.
-/
open Filter Topology Metric Set
noncomputable section
namespace KSZ

structure SlopeSequence (J : ℕ → ℂ → ℂ → ℂ) (r ε : ℝ) : Prop where
  pos : 0 < r
  first : ∀ n, ∀ q : ℂ, ‖q‖ < r → DifferentiableOn ℂ (fun p => J n p q) (ball 0 r)
  second : ∀ n, ∀ p : ℂ, ‖p‖ < r → DifferentiableOn ℂ (J n p) (ball 0 r)
  step : ∀ n, ∀ p q : ℂ, ‖p‖ < r → ‖q‖ < r →
    ‖J n p q - J (n+1) p q‖ ≤ (ε/2) * (1/2:ℝ)^n
  cycle₂ : ∀ p q : ℝ, |p| < r → |q| < r →
    Tendsto (fun n => J n p q * J n q p) atTop (𝓝 1)
  cycle₃ : ∀ p q u : ℝ, |p| < r → |q| < r → |u| < r →
    Tendsto (fun n => J n p q * J n q u * J n u p) atTop (𝓝 1)
  diagonal : ∀ m : ℝ, |m| < r →
    Tendsto (fun n => deriv (fun z : ℂ => J n z m) (m:ℂ)) atTop (𝓝 ((m:ℂ)^2/8))

namespace SlopeSequence

variable {J : ℕ → ℂ → ℂ → ℂ} {r ε : ℝ}

def limit (J : ℕ → ℂ → ℂ → ℂ) (p q : ℂ) := limUnder atTop (fun n => J n p q)

private theorem increments (h : SlopeSequence J r ε) {p q : ℂ} (hp : ‖p‖ < r)
    (hq : ‖q‖ < r) (n : ℕ) :
    dist (J n p q) (J (n+1) p q) ≤ (ε/2) * (1/2:ℝ)^n := by
  rw [dist_eq_norm]
  exact h.step n p q hp hq

theorem tendsto (h : SlopeSequence J r ε) {p q : ℂ} (hp : ‖p‖ < r) (hq : ‖q‖ < r) :
    Tendsto (fun n => J n p q) atTop (𝓝 (limit J p q)) := by
  have hc : CauchySeq (fun n => J n p q) :=
    cauchySeq_of_le_geometric _ _ (by norm_num : (1/2:ℝ) < 1) (h.increments hp hq)
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete hc
  rw [limit,hz.limUnder_eq]
  exact hz

theorem error (h : SlopeSequence J r ε) {p q : ℂ} (hp : ‖p‖ < r) (hq : ‖q‖ < r)
    (n : ℕ) : ‖J n p q - limit J p q‖ ≤ ε * (1/2:ℝ)^n := by
  rw [← dist_eq_norm]
  refine (dist_le_of_le_geometric_of_tendsto _ _ (by norm_num : (1/2:ℝ) < 1)
    (h.increments hp hq) (h.tendsto hp hq) n).trans_eq ?_
  ring

private theorem uniform {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (h : ∀ x : ℂ, ‖x‖ < r → ∀ n, ‖f n x - g x‖ ≤ ε * (1/2:ℝ)^n) :
    TendstoLocallyUniformlyOn f g atTop (ball 0 r) := by
  have ht : Tendsto (fun n : ℕ => ε * (1/2:ℝ)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ) < 1)).const_mul ε
  apply TendstoUniformlyOn.tendstoLocallyUniformlyOn
  rw [Metric.tendstoUniformlyOn_iff]
  intro e he
  filter_upwards [ht.eventually (gt_mem_nhds he)] with n hn x hx
  rw [dist_comm,dist_eq_norm]
  exact (h x (by simpa [mem_ball] using hx) n).trans_lt hn

private theorem real_point {x : ℝ} (h : |x| < r) : ‖(x:ℂ)‖ < r := by
  rwa [Complex.norm_real,Real.norm_eq_abs]

theorem analytic (h : SlopeSequence J r ε) : TwoSlope (limit J) r := by
  have h₁ (q : ℂ) (hq : ‖q‖ < r) :
      TendstoLocallyUniformlyOn (fun n p => J n p q) (fun p => limit J p q) atTop (ball 0 r) :=
    uniform fun _ hp => h.error hp hq
  have h₂ (p : ℂ) (hp : ‖p‖ < r) :
      TendstoLocallyUniformlyOn (fun n => J n p) (limit J p) atTop (ball 0 r) :=
    uniform fun _ hq => h.error hp hq
  refine ⟨h.pos,fun q hq => (h₁ q hq).differentiableOn
    (Eventually.of_forall fun n => h.first n q hq) isOpen_ball,
    fun p hp => (h₂ p hp).differentiableOn
      (Eventually.of_forall fun n => h.second n p hp) isOpen_ball,?_,?_,?_⟩
  · intro p q hp hq
    exact tendsto_nhds_unique ((h.tendsto (real_point hp) (real_point hq)).mul
      (h.tendsto (real_point hq) (real_point hp))) (h.cycle₂ p q hp hq)
  · intro p q u hp hq hu
    exact tendsto_nhds_unique (((h.tendsto (real_point hp) (real_point hq)).mul
      (h.tendsto (real_point hq) (real_point hu))).mul
        (h.tendsto (real_point hu) (real_point hp))) (h.cycle₃ p q u hp hq hu)
  · intro m hm
    have he := (h₁ m (real_point hm)).deriv
      (Eventually.of_forall fun n => h.first n m (real_point hm)) isOpen_ball
    have hm' : (m:ℂ) ∈ ball (0:ℂ) r := by
      rw [mem_ball,dist_zero_right]
      exact real_point hm
    exact tendsto_nhds_unique (he.tendsto_at hm') (h.diagonal m hm)

theorem transform (h : SlopeSequence J r ε) {p q : ℂ} (hp : ‖p‖ < r) (hq : ‖q‖ < r) :
    ‖J 0 p q - Complex.exp ((p^3-q^3)/24)‖ ≤ ε := by
  rw [← h.analytic.transform hp hq]
  simpa using h.error hp hq 0

end SlopeSequence
end KSZ

import KSZ.Curvature
import KSZ.Evaluate
import KSZ.Upper
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Two-sided cut bounds in the moving frame

At every feasible lattice cut, the best two-leg score differs from
the one-piece score by at most the logarithmic error. The bound and
the witness are on the same realization for all sources and cuts.
-/
open MeasureTheory Filter Topology
noncomputable section
namespace KSZ.Model

variable {b : Boundary} {r : Rule} {ω : Noise} {γ : ℝ}

/-- The number of layers before the cut bounds the number of summands. -/
def cutError (c : Scales) (γ : ℝ) (n : ℕ) (t : ℕ) : ℝ :=
  (Real.log ((t:ℝ)+1) / γ) / vertical c n

theorem grid_upper_pointwise (h : b.PC r) (hg : Rate b r γ)
    (hv : Gradients b r ω) (hm : Marks b r ω) (c : Scales) (n : ℕ)
    (k i l m d : ℤ) (ht : k ≤ l ∧ l ≤ m) (hf : i ≤ d ∧ k-i ≤ m-d) :
    ∃ j : ℤ, (i ≤ j ∧ k-i ≤ l-j) ∧ (j ≤ d ∧ l-j ≤ m-d) ∧
      grid r c n ω k i m d ≤ grid r c n ω k i l j +
        grid r c n ω l j m d + cutError c γ n (l-k).toNat := by
  obtain ⟨a,ha,h₁,h₂,hu⟩ := height_upper (evaluation h hg hv hm) hg.pos (i,k-i)
    (l-k).toNat (m-l).toNat (d-i).toNat (by omega)
  let j := i + (a:ℤ)
  have hl : i ≤ j ∧ k-i ≤ l-j := by dsimp [j]; omega
  have hr : j ≤ d ∧ l-j ≤ m-d := by dsimp [j]; omega
  refine ⟨j,hl,hr,?_⟩
  have he : point (i,k-i) (l-k).toNat a = (j,l-j) := by
    ext <;> simp only [point,j]
    omega
  rw [he, show (l-k).toNat + (m-l).toNat = (m-k).toNat by omega,
      show (d-i).toNat - a = (d-j).toNat by dsimp [j]; omega] at hu
  have hn : 0 < N n := by unfold N; positivity
  have hd : 0 < vertical c n := mul_pos c.ha (Real.rpow_pos_of_pos hn _)
  simp only [grid, ite_eq_left hl, ite_eq_left hr, ite_eq_left hf,cutError]
  rw [← add_div,← add_div,show (j-i).toNat = a by dsimp [j]; omega]
  apply div_le_div_of_nonneg_right _ hd.le
  push_cast
  linarith

def TwoSidedCuts (r : Rule) (c : Scales) (γ : ℝ) (ω : Noise) : Prop :=
  ∀ (n : ℕ) (k i l m d : ℤ), (k ≤ l ∧ l ≤ m) → (i ≤ d ∧ k-i ≤ m-d) →
    (∀ j : ℤ, (i ≤ j ∧ k-i ≤ l-j) → (j ≤ d ∧ l-j ≤ m-d) →
      grid r c n ω k i l j + grid r c n ω l j m d ≤ grid r c n ω k i m d) ∧
    ∃ j : ℤ, (i ≤ j ∧ k-i ≤ l-j) ∧ (j ≤ d ∧ l-j ≤ m-d) ∧
      grid r c n ω k i m d ≤ grid r c n ω k i l j +
        grid r c n ω l j m d + cutError c γ n (l-k).toNat

theorem grid_cuts (h : b.PC r) (e : Environment) :
    ∃ γ, 0 < γ ∧ ∀ᵐ ω ∂(e.law : Measure Noise), TwoSidedCuts r (b.pcScales h) γ ω := by
  obtain ⟨γ,hg⟩ := h.rate
  refine ⟨γ,hg.pos,?_⟩
  have hl : ∀ᵐ ω ∂(e.law : Measure Noise), ∀ (n : ℕ) (k i l j m d : ℤ),
      (i ≤ j ∧ k-i ≤ l-j) → (j ≤ d ∧ l-j ≤ m-d) →
      grid r (b.pcScales h) n ω k i l j + grid r (b.pcScales h) n ω l j m d ≤
        grid r (b.pcScales h) n ω k i m d := by
    simp only [ae_all_iff]
    exact grid_super b r e h h.C3_pos
  filter_upwards [valid_of_PC b r e h,marks_ae b r e h,hl] with ω hv hm hlo
  intro n k i l m d ht hf
  exact ⟨fun j => hlo n k i l j m d,grid_upper_pointwise h hg hv hm _ _ _ _ _ _ _ ht hf⟩

/-- The loss vanishes for any moving cut at most a fixed multiple of
the macroscopic time scale away from its source. -/
theorem cutError_lim (c : Scales) (hg : 0 < γ) (t : ℕ → ℕ)
    (C : ℝ) (ht : ∀ᶠ n in atTop, (t n:ℝ) ≤ C * N n) :
    Tendsto (fun n => cutError c γ n (t n)) atTop (𝓝 0) := by
  have hN : Tendsto N atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have htend := ((isLittleO_log_rpow_atTop (show (0:ℝ) < 1/3 by norm_num)).tendsto_div_nhds_zero.comp hN)
  have hu : Tendsto (fun n => (2 * Real.log (N n) / γ) / vertical c n) atTop (𝓝 0) := by
    have hs := htend.const_mul (2 / γ / c.α)
    rw [mul_zero] at hs
    apply hs.congr'
    filter_upwards with n
    simp only [Function.comp_apply,vertical,div_eq_mul_inv,mul_inv]
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards with n
    have hp : 0 < vertical c n :=
      mul_pos c.ha (Real.rpow_pos_of_pos (by unfold N; positivity) _)
    exact div_nonneg (div_nonneg (Real.log_nonneg (by simp)) hg.le) hp.le
  filter_upwards [ht,hN.eventually (eventually_ge_atTop (C+1))] with n hn hn'
  have ha : 1 ≤ N n := by unfold N; simp
  have hp : 0 < vertical c n :=
    mul_pos c.ha (Real.rpow_pos_of_pos (by linarith) _)
  have he : (t n:ℝ) + 1 ≤ (N n)^2 := by nlinarith
  apply div_le_div_of_nonneg_right _ hp.le
  apply div_le_div_of_nonneg_right _ hg.le
  have hlog := Real.log_le_log (by positivity) he
  simpa only [Real.log_pow,Nat.cast_ofNat] using hlog

end KSZ.Model

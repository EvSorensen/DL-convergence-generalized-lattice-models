import KSZ.GridCut
import KSZ.RoundedCut

/-!
# Trapping the cut station by two source comparisons

Neither an estimate at unbounded lattice distances nor a coupling of
the full sequence is needed. The quadrangle inequality transports a
strict inequality on a fixed window to every more distant cut station.
-/
open MeasureTheory Filter Topology
noncomputable section
namespace KSZ.Model

structure CutSample (r : Rule) (c : Scales) (γ : ℝ) (ω : Noise) : Prop where
  cuts : TwoSidedCuts r c γ ω
  monge : ∀ (n : ℕ) (k i i' l j j' : ℤ), i ≤ i' → j ≤ j' → i' ≤ j → k-i ≤ l-j' →
    grid r c n ω k i l j' + grid r c n ω k i' l j ≤
    grid r c n ω k i l j + grid r c n ω k i' l j'

variable {r : Rule} {c : Scales} {γ : ℝ} {ω : Noise}

theorem CutSample.trap (h : CutSample r c γ ω) (n : ℕ) (k l m i d a b u v : ℤ)
    (ht : k ≤ l ∧ l ≤ m) (hf : i ≤ d ∧ k-i ≤ m-d)
    (hai : a ≤ i) (hib : i ≤ b) (hau : k-a ≤ l-u) (hbv : b ≤ v)
    (hu : grid r c n ω k a m d + grid r c n ω k i l u - grid r c n ω k a l u +
      cutError c γ n (l-k).toNat < grid r c n ω k i m d)
    (hv : grid r c n ω k b m d + grid r c n ω k i l v - grid r c n ω k b l v +
      cutError c γ n (l-k).toNat < grid r c n ω k i m d) :
    ∃ j : ℤ, u ≤ j ∧ j ≤ v ∧ grid r c n ω k i m d ≤
      grid r c n ω k i l j + grid r c n ω l j m d + cutError c γ n (l-k).toNat := by
  obtain ⟨j,hij,hjd,hcut⟩ := (h.cuts n k i l m d ht hf).2
  refine ⟨j,?_,?_,hcut⟩
  · by_contra! hj
    have h₁ := h.monge n k a i l j u hai hj.le hij.1 hau
    have h₂ := (h.cuts n k a l m d ht (by omega)).1 j (by omega) hjd
    linarith only [h₁,h₂,hcut,hu]
  · by_contra! hj
    have h₁ := h.monge n k i b l v j hib hj.le hbv hij.2
    have h₂ := (h.cuts n k b l m d ht (by omega)).1 j (by omega) hjd
    linarith only [h₁,h₂,hcut,hv]

theorem ri_mono (c : Scales) (n : ℕ) (t : ℝ) : Monotone (ri c n t) := by
  intro x y h
  have hp : 0 < space c n := mul_pos c.hb (Real.rpow_pos_of_pos (by unfold N; positivity) _)
  exact Int.floor_mono (add_le_add le_rfl (mul_le_mul_of_nonneg_left h hp.le))

theorem cutError_rounded (c : Scales) (hg : 0 < γ) (p : Times) :
    Tendsto (fun n => cutError c γ n (rk n p.t - rk n p.s).toNat) atTop (𝓝 0) := by
  apply cutError_lim c hg _ ((p.t:ℝ)-p.s+1)
  filter_upwards [feasible c p.lt 0 0] with n h
  rw [← Int.cast_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr h.1.le),Int.cast_sub]
  unfold rk
  have hN : 1 ≤ N n := by simp [N]
  linarith [Int.floor_le (N n * p.t),Int.lt_floor_add_one (N n * p.s)]

end KSZ.Model

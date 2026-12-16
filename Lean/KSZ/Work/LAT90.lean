import KSZ.Work.LAT80
import KSZ.VertexSharp

/-!
# Sharp bounds at the vertices used by interpolation (§4.3)

For fixed time cuts, every neighboring layer pair eventually belongs to
one compact time window separated from zero duration. Apply (sharp) on
this window with each station in its own moving frame. Only the error
bound uses the window endpoints. The parabola keeps the true layer gap.
-/

open Filter MeasureTheory KSZ.Model
open scoped ENNReal

namespace KSZ.Work.LAT90

/-- After rescaling, the layer error is at most one mesh step. -/
private theorem layer_error {n : ℕ} {k : ℤ} {s : ℝ} (hk : |(k : ℝ) - N n * s| ≤ 1) :
    |(k : ℝ) / N n - s| ≤ 1 / N n := by
  have hN : 0 < N n := by unfold N; positivity
  rw [show (k : ℝ) / N n - s = (k - N n * s) / N n by
    rw [sub_div, mul_div_cancel_left₀ _ hN.ne'], abs_div, abs_of_pos hN]
  exact div_le_div_of_nonneg_right hk hN.le

/-- A common window and a strictly positive lower bound for all the
durations that occur at the two cuts, independent of the spatial radius. -/
private theorem layer_window (q : Times) :
    ∃ T ≥ (1 : ℝ), ∃ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ k l : ℤ,
      |(k : ℝ) - N n * q.s| ≤ 1 → |(l : ℝ) - N n * q.t| ≤ 1 →
      -T ≤ (k : ℝ) / N n ∧ (l : ℝ) / N n ≤ T ∧
        ε ≤ ((l : ℝ) / N n - (k : ℝ) / N n) ∧ ((l : ℝ) / N n - (k : ℝ) / N n) ≤ 2 * T := by
  let T := |(q.s : ℝ)| + |(q.t : ℝ)| + 1
  let ε := ((q.t : ℝ) - q.s) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr q.lt)
  refine ⟨T, le_add_of_nonneg_left (by positivity), ε, hε, ?_⟩
  have hN : Tendsto N atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hmesh : Tendsto (fun n => 1 / N n) atTop (nhds 0) := by
    simp only [one_div]
    exact hN.inv_tendsto_atTop
  filter_upwards [hmesh.eventually_lt_const zero_lt_one,
    hmesh.eventually_lt_const (half_pos hε)] with n h1 h2 k l hk hl
  have hs : -T ≤ (k : ℝ) / N n := by
    dsimp [T]
    linarith only [(abs_le.mp (layer_error hk)).1, h1, neg_le_abs (q.s : ℝ), abs_nonneg (q.t : ℝ)]
  have ht : (l : ℝ) / N n ≤ T := by
    dsimp [T]
    linarith only [(abs_le.mp (layer_error hl)).2, h1, le_abs_self (q.t : ℝ), abs_nonneg (q.s : ℝ)]
  refine ⟨hs, ht, ?_, by linarith only [hs, ht]⟩
  dsimp [ε] at h2 ⊢
  linarith only [(abs_le.mp (layer_error hk)).2, (abs_le.mp (layer_error hl)).1, h2]

/-- Absorb the duration factors and one unit of slack into a prefactor
chosen before the tail parameter and spatial radius. -/
private theorem fixed_cost {C T ε : ℝ} (hC : 0 < C) (hT : 1 ≤ T) (hε : 0 < ε) :
    ∃ D ≥ C, ∀ h a R ρ : ℝ, ε ≤ h → h ≤ 2 * T → 1 ≤ a → 1 ≤ R → ρ ≤ 1 →
      C * h ^ (1 / 3 : ℝ) * (a + max (Real.log (1 / h)) 0 + Real.log (2 + R)) + ρ ≤
        D * (a + Real.log (2 + R)) := by
  let L := max (Real.log (1 / ε)) 0
  let B := C * (2 * T) ^ (1 / 3 : ℝ)
  refine ⟨max C (B * (1 + L) + 1), le_max_left _ _, ?_⟩
  intro h a R ρ hlo hhi ha hR hρ
  have hh : 0 < h := hε.trans_le hlo
  have hL : 0 ≤ L := le_max_right _ _
  have hB : 0 ≤ B := by unfold B; positivity
  have hlog : max (Real.log (1 / h)) 0 ≤ L :=
    max_le_max_right _ (Real.log_le_log (by positivity) (one_div_le_one_div_of_le hε hlo))
  have hRlog : 0 ≤ Real.log (2 + R) := Real.log_nonneg (by linarith only [hR])
  have hA : 1 ≤ a + Real.log (2 + R) := ha.trans (le_add_of_nonneg_right hRlog)
  have hfac : a + max (Real.log (1 / h)) 0 + Real.log (2 + R) ≤
      (1 + L) * (a + Real.log (2 + R)) := by
    linarith only [hlog, le_mul_of_one_le_right hL hA]
  have hpow : C * h ^ (1 / 3 : ℝ) ≤ B :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hh.le hhi (by norm_num)) hC.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hA))
  rw [add_mul, mul_assoc B, one_mul]
  exact add_le_add (mul_le_mul hpow hfac (by positivity) hB) (hρ.trans hA)

/-- The simultaneous compact estimate gives the sharp vertex bound for
the actual environment law and the canonical scales. -/
theorem vertexSharp (src : IN01.Source) {b : Boundary} {r : Rule} (pc : b.PC r)
    (e : Environment) : VertexSharp r (b.pcScales pc) e := by
  intro q
  obtain ⟨T, hT, ε, hε, hwindow⟩ := layer_window q
  obtain ⟨d, hd, hcompact⟩ := LAT80.compact src pc
  obtain ⟨C, hC, hbound⟩ := hcompact T hT
  obtain ⟨D, hD, hcost⟩ := fixed_cost hC hT hε
  refine ⟨D, d, hC.trans_le hD, hd, ?_⟩
  intro a R ha hR
  obtain ⟨rem, hrem, hev⟩ := hbound R ε hR hε
  filter_upwards [hwindow, hev, hrem.eventually_lt_const zero_lt_one] with n hw hn hsmall
  refine (measure_mono ?_).trans ((hn e a ha).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hD (Real.exp_pos _).le)))
  rintro ω ⟨k, l, i, j, hk, hl, _, _, _, hi, hj, hbad⟩ hsharp
  obtain ⟨hs, ht, hlo, hhi⟩ := hw k l hk hl
  have hgrid := (hsharp k i l j hs ht hlo hi hj).2
  rw [sub_sq_comm] at hbad
  exact hbad.not_ge (hgrid.trans (hcost _ a R (rem n) hlo hhi ha hR hsmall.le))

/-- Interpolation preserves the sharp estimate at fixed time cuts. -/
theorem gridSharp (src : IN01.Source) {b : Boundary} {r : Rule} (pc : b.PC r)
    (e : Environment) : GridSharp (laws r (b.pcScales pc) e) :=
  VertexSharp.interpolate (vertexSharp src pc e)

end KSZ.Work.LAT90

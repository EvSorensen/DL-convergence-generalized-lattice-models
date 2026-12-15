import KSZ.Deletion
import KSZ.Work.CMP02

/-!
# Localized section copies of every candidate limit (§5.1)

A single compact sharp bound gives a simultaneous loss at every
exterior split by CMP-02. Delete the exterior marks and compare both
arrays to the same truncated recursion. It suffices that the relative
deletion loss eventually be at most one half, since the height divisor
diverges. CMP-01 handles interpolation, independent resampling and the
passage to exact agreement in law using CMP-80.
-/

open MeasureTheory Filter Topology Set
noncomputable section
namespace KSZ.Work.CMP03
open KSZ.Model KSZ.StripResampling KSZ.SectionCopies

/-! ### Deleting the exterior of a retained set -/

private theorem truncated_zero {b : Boundary} {r : Rule} {γ : ℝ} (h : b.PC r) (hg : Rate b r γ)
    {ω : Noise} (hv : Gradients b r ω) (hm : Marks b r ω)
    (p : Site) (D : Finset (ℕ × ℤ)) {t : ℕ} {i : ℤ} (hi : ¬ (0 ≤ i ∧ i ≤ t)) :
    truncatedZ b r γ ω p D t i = 0 := by
  have ev := evaluation h hg hv hm
  exact le_antisymm ((truncatedZ_le ev p D t i).trans_eq (ite_eq_right hi))
    ((truncatedZ_supersolution ev p D).nonneg t i)

/-- The deleted fields read only the common marks in the forward cone.
At either edge of a layer the missing parent contributes zero in both arrays. -/
private theorem truncated_agree {b : Boundary} {r : Rule} {γ : ℝ} (h : b.PC r) (hg : Rate b r γ)
    {ω ω' : Noise} (hv : Gradients b r ω) (hm : Marks b r ω)
    (hv' : Gradients b r ω') (hm' : Marks b r ω') {p : Site} {H : ℕ}
    (D : Finset (ℕ × ℤ)) (he : ∀ (k : ℕ) (i : ℤ), k ≤ H → 0 ≤ i → i ≤ k →
      (k,i) ∉ D → ω' (point p k i) = ω (point p k i))
    (t : ℕ) (ht : t ≤ H) (i : ℤ) :
    truncatedZ b r γ ω p D t i = truncatedZ b r γ ω' p D t i := by
  induction t generalizing i with
  | zero => simp [truncatedZ, Z_zero]
  | succ t ih =>
    by_cases hi : 0 ≤ i ∧ i ≤ ↑(t+1 : ℕ)
    · rw [truncatedZ, truncatedZ]
      by_cases hd : (t+1,i) ∈ D
      · rw [ite_eq_left hd, ite_eq_left hd]
      · rw [ite_eq_right hd, ite_eq_right hd, he _ _ ht hi.1 hi.2 hd,
          ih (by omega) (i-1), ih (by omega) i]
    · rw [truncated_zero h hg hv hm p D hi, truncated_zero h hg hv' hm' p D hi]

private theorem height_diff_le {x y γ : ℝ} (hg : 0 < γ)
    (h : Real.exp (γ*x) ≤ 2 * Real.exp (γ*y)) :
    x-y ≤ Real.log 2 / γ := by
  rw [le_div_iff₀ hg, mul_comm, mul_sub, sub_le_iff_le_add, ← Real.exp_le_exp,
    Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  exact h

/-- Deleting all sites outside S costs at most half the exponential output
in each array. Comparison with their common deleted output gives a factor
of two between the two full outputs. -/
theorem compare_heights {b : Boundary} {r : Rule} {γ : ℝ} (h : b.PC r) (hg : Rate b r γ)
    {ω ω' : Noise} (hv : Gradients b r ω) (hm : Marks b r ω)
    (hv' : Gradients b r ω') (hm' : Marks b r ω') {p : Site} {H : ℕ} {j : ℤ}
    (hj : 0 ≤ j ∧ j ≤ (H : ℤ)) {S : Set Site} (heq : EqOn ω' ω S)
    {a : ℝ} (hsmall : ((H:ℝ)+1)^2 * a ≤ 1/2)
    (hd : ∀ ξ ∈ ({ω, ω'} : Set Noise), ∀ (k : ℕ) (i : ℤ), k ≤ H → 0 ≤ i → i ≤ (k:ℤ) →
      0 ≤ j-i → j-i ≤ ((H-k:ℕ):ℤ) → point p k i ∉ S →
      viaSite r γ ξ p (k,i) H j ≤ a * Z r γ ξ p H j) :
    |height r ω p H j.toNat - height r ω' p H j.toNat| ≤ Real.log 2 / γ := by
  classical
  let B := Finset.range (H+1) ×ˢ Finset.Icc (0:ℤ) (H:ℤ)
  let D := B.filter fun q => point p q.1 q.2 ∉ S
  have hcard : (D.card : ℝ) ≤ ((H:ℝ)+1)^2 := by
    have hc : (Finset.Icc (0:ℤ) (H:ℤ)).card = H+1 := by rw [Int.card_Icc]; omega
    refine le_trans (Nat.cast_le.mpr (Finset.card_filter_le _ _)) ?_
    unfold B
    rw [Finset.card_product, Finset.card_range, hc, sq]
    push_cast
    exact le_rfl
  have hcommon : truncatedZ b r γ ω p D H j = truncatedZ b r γ ω' p D H j := by
    apply truncated_agree h hg hv hm hv' hm' D _ H le_rfl j
    intro k i hk hi hik hn
    apply heq
    by_contra hout
    exact hn (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
      Finset.mem_Icc.mpr ⟨hi, by omega⟩⟩, hout⟩)
  have hc : (D.card : ℝ) * max a 0 ≤ 1/2 := by
    by_cases ha : 0 ≤ a
    · rw [max_eq_left ha]
      exact (mul_le_mul_of_nonneg_right hcard ha).trans hsmall
    · rw [max_eq_right (le_of_not_ge ha), mul_zero]
      norm_num
  have loss (ξ : Noise) (hξ : ξ ∈ ({ω, ω'} : Set Noise)) :
      ∑ q ∈ D, viaSite r γ ξ p q H j ≤ 1/2 * Z r γ ξ p H j := by
    have hz := Z_nonneg r γ ξ p H j
    have hq (q : ℕ × ℤ) (hq : q ∈ D) :
        viaSite r γ ξ p q H j ≤ max a 0 * Z r γ ξ p H j := by
      obtain ⟨k,i⟩ := q
      obtain ⟨hB,hout⟩ := Finset.mem_filter.mp hq
      have hk : k ≤ H := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hB).1)
      have hn := mul_nonneg (le_max_right a 0) hz
      by_cases h₁ : 0 ≤ i ∧ i ≤ k
      · by_cases h₂ : 0 ≤ j-i ∧ j-i ≤ ((H-k:ℕ):ℤ)
        · exact (hd ξ hξ k i hk h₁.1 h₁.2 h₂.1 h₂.2 hout).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) hz)
        · simpa only [viaSite, ite_eq_left hk, Z, ite_eq_right h₂, mul_zero] using hn
      · simpa only [viaSite, ite_eq_left hk, Z, ite_eq_right h₁, zero_mul] using hn
    refine (Finset.sum_le_card_nsmul _ _ _ hq).trans ?_
    rw [nsmul_eq_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hc hz
  obtain ⟨hl,hu⟩ := deletion_bound h hg hv hm p D H j
  obtain ⟨hl',hu'⟩ := deletion_bound h hg hv' hm' p D H j
  have hm₁ := hu.trans (loss ω (by simp))
  have hm₂ := hu'.trans (loss ω' (by simp))
  simp only [Z, ite_eq_left hj] at hl hl' hm₁ hm₂
  rw [abs_sub_le_iff]
  exact ⟨height_diff_le hg.pos (by linarith only [hm₁, hl', hcommon]),
    height_diff_le hg.pos (by linarith only [hm₂, hl, hcommon])⟩

/-! ### From a split deficit to the grid estimate -/

/-- On feasible legs the centering plane cancels. A deficit in slab units
therefore bounds the two-leg exponential contribution relative to the full one. -/
theorem via_le {r : Rule} {c : Scales} {ω : Noise} {m : ℕ} {H i j : ℤ} {γ R : ℝ}
    (hg : 0 < γ) (hH : 0 < H) (hN : N m = (H : ℝ)) {k : ℕ} {d : ℤ}
    (hk : k ≤ H.toNat) (hd : 0 ≤ d) (hd' : d ≤ (k:ℤ))
    (ht : 0 ≤ j-i-d) (ht' : j-i-d ≤ ((H.toNat-k:ℕ):ℤ))
    (hgap : grid r c m ω 0 i k (i+d) + grid r c m ω k (i+d) H j ≤
      grid r c m ω 0 i H j - R^2/20) :
    viaSite r γ ω (vertex 0 i) (k,d) H.toNat (j-i) ≤
      Real.exp (-(γ * (R^2/20) * c.α * (H:ℝ)^(1/3:ℝ))) * Z r γ ω (vertex 0 i) H.toNat (j-i) := by
  have ha : i ≤ i+d ∧ 0-i ≤ (k:ℤ)-(i+d) := by omega
  have hb : i+d ≤ j ∧ (k:ℤ)-(i+d) ≤ H-j := by omega
  have hc : i ≤ j ∧ 0-i ≤ H-j := by omega
  have hv : 0 < vertical c m := by
    rw [vertical, hN]
    exact mul_pos c.ha (Real.rpow_pos_of_pos (by exact_mod_cast hH) _)
  simp only [grid, ite_eq_left ha, ite_eq_left hb, ite_eq_left hc, sub_zero, Int.toNat_natCast,
    add_sub_cancel_left, show (H - (k:ℤ)).toNat = H.toNat-k by omega,
    show j-(i+d) = j-i-d by omega] at hgap
  rw [← add_div, le_sub_comm, ← sub_div, le_div_iff₀ hv, vertical, hN] at hgap
  push_cast at hgap
  have hp : point (vertex 0 i) k d = (i+d, (k:ℤ)-(i+d)) := by
    ext <;> simp only [point, vertex]
    omega
  have hj : 0 ≤ j-i ∧ j-i ≤ (H.toNat:ℤ) := by omega
  simp only [viaSite, ite_eq_left hk, Z, ite_eq_left (And.intro hd hd'),
    ite_eq_left (And.intro ht ht'), ite_eq_left hj, hp]
  unfold vertex
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hgap hg.le]

private theorem layers (h : Duration) : Tendsto (fun n => (rk n h : ℝ)) atTop atTop := by
  have hn : Tendsto N atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  exact tendsto_intCast_atTop_atTop.comp (tendsto_floor_atTop.comp (hn.atTop_mul_const h.property))

/-- The exponential loss dominates the number of sites in a slab. -/
theorem eventually_small {A : ℝ} (hA : 0 < A) (h : Duration) :
    ∀ᶠ n in atTop, (((rk n h).toNat : ℝ) + 1)^2 *
      Real.exp (-(A * (rk n h : ℝ)^(1/3 : ℝ))) ≤ 1/2 := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 6 A hA).comp
    ((tendsto_rpow_atTop (show (0 : ℝ) < 1/3 by norm_num)).comp (layers h))
  filter_upwards [(layers h).eventually (eventually_ge_atTop 1),
    ht.eventually_lt_const (show (0 : ℝ) < 1/8 by norm_num)] with n hn hm
  have hp : (0 : ℝ) ≤ rk n h := zero_le_one.trans hn
  dsimp only [Function.comp_apply] at hm
  rw [← Real.rpow_mul hp, show (1/3 : ℝ) * 6 = ((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, neg_mul] at hm
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (by exact_mod_cast hp)]
  have hs : ((rk n h : ℝ) + 1)^2 ≤ 4 * (rk n h : ℝ)^2 := by
    nlinarith [sq_nonneg ((rk n h : ℝ) - 1)]
  linarith only [hm, mul_le_mul_of_nonneg_right hs
    (Real.exp_pos (-(A * (rk n h : ℝ)^(1/3 : ℝ)))).le]

/-- At a feasible pair, the common centering cancels in slab units. -/
theorem grid_error {r : Rule} {c : Scales} {ω ω' : Noise} {n : ℕ} {h : Duration} {i j : ℤ}
    (hH : 0 < rk n h) (he : (rounded h n : ℝ) = (rk n h : ℝ) / N n)
    (hf : i ≤ j ∧ -i ≤ rk n h - j) {B : ℝ}
    (hb : |height r ω (vertex 0 i) (rk n h).toNat (j-i).toNat -
      height r ω' (vertex 0 i) (rk n h).toNat (j-i).toNat| ≤ B) :
    (rounded h n : ℝ)^(-1/3 : ℝ) *
      |grid r c n ω 0 i (rk n h) j - grid r c n ω' 0 i (rk n h) j| ≤
      B / (c.α * (rk n h : ℝ)^(1/3 : ℝ)) := by
  have hv : 0 < vertical c n := mul_pos c.ha (Real.rpow_pos_of_pos (by unfold N; positivity) _)
  have hp : (0 : ℝ) < rk n h := by exact_mod_cast hH
  simp only [vertex, zero_sub] at hb
  simp only [grid, zero_sub, ite_eq_left hf, sub_zero]
  rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hv, he,
    mul_div_left_comm, vertical_eq_slab c n hH, ← mul_div_assoc, mul_one]
  exact div_le_div_of_nonneg_right hb (mul_pos c.ha (Real.rpow_pos_of_pos hp _)).le

variable {b : Boundary} {r : Rule} {e : Environment} {c : Scales} {R z : ℝ}

/-- The two arrays agree on the strip. Only sites in the reachable
diamond can contribute to the deleted sum. -/
theorem strip_height (pc : b.PC r) {γ : ℝ} (hg : Rate b r γ) {H : ℤ}
    (hH : 0 < H) (hsmall : ((H.toNat:ℝ)+1)^2 *
      Real.exp (-(γ * (R^2/20) * c.α * (H:ℝ)^(1/3:ℝ))) ≤ 1/2)
    {ω ω' : Noise} (hv : Gradients b r ω) (hm : Marks b r ω)
    (hv' : Gradients b r ω') (hm' : Marks b r ω')
    (ho : CMP02.Exterior r c H R z ω) (hr : CMP02.Exterior r c H R z ω')
    (heq : EqOn ω' ω (strip c H R z)) (u : Segment R) {i j : ℤ}
    (hi : Neighbor (slabStation c H 0 (z+u)) i) (hj : Neighbor (slabStation c H H z) j)
    (hf : i ≤ j ∧ -i ≤ H-j) :
    |height r ω (vertex 0 i) H.toNat (j-i).toNat -
      height r ω' (vertex 0 i) H.toNat (j-i).toNat| ≤ Real.log 2 / γ := by
  apply compare_heights pc hg hv hm hv' hm' (by omega) heq hsmall
  intro ξ hξ k d hk hd hd' ht ht' hout
  have hex : CMP02.Exterior r c H R z ξ := by
    rcases hξ with rfl | hξ
    · exact ho
    · rw [Set.mem_singleton_iff.mp hξ]
      exact hr
  apply via_le hg.pos hH (CMP02.index_eq hH) hk hd hd' ht ht'
  apply hex u i j hi hj k (i+d) (by omega) (by omega)
  have he : vertex k (i+d) = point (vertex 0 i) k d := by
    ext <;> simp only [vertex, point]
    omega
  rwa [he]

/-- At fixed radius and duration, the per-center failure budget is
unchanged when we impose the almost sure mark and gradient conditions. -/
theorem grid_estimate (pc : b.PC r) (h : Duration) (hR : 1 ≤ R) {ε : ENNReal}
    (he : ∀ᶠ n : ℕ in atTop, (e.law : Measure Noise)
      {ω | ¬ CMP02.Exterior r c (rk n h) R z ω} ≤ ε) :
    GridEstimate r c e h R z ε := by
  obtain ⟨γ, hg⟩ := pc.rate
  let good (n : ℕ) := {ω | Gradients b r ω ∧ Marks b r ω ∧ CMP02.Exterior r c (rk n h) R z ω}
  refine ⟨good, fun n => (Real.log 2 / γ) / (c.α * (rk n h : ℝ)^(1/3:ℝ)), ?_, ?_, ?_⟩
  · have ht := Tendsto.const_mul_atTop c.ha
      ((tendsto_rpow_atTop (show (0:ℝ) < 1/3 by norm_num)).comp (layers h))
    exact tendsto_const_nhds.div_atTop ht
  · filter_upwards [he] with n hn
    refine le_trans (measure_mono_ae ?_) hn
    filter_upwards [valid_of_PC b r e pc, marks_ae b r e pc] with ω hv hm
    exact fun hbad hh => hbad ⟨hv, hm, hh⟩
  · have hA : 0 < γ * (R^2/20) * c.α :=
      mul_pos (mul_pos hg.pos (by have := zero_lt_one.trans_le hR; positivity)) c.ha
    filter_upwards [rounded_eventually h, neighbors_feasible c h R,
      eventually_small hA h] with n hn hf hs ω hω ω' hω' heq u i j hi hj
    have hfeas := hf z u i j hi hj
    exact grid_error hn.1 hn.2 hfeas
      (strip_height pc hg hn.1 hs hω.1 hω.2.1 hω'.1 hω'.2.1 hω.2.2 hω'.2.2 heq u hi hj hfeas)

/-- Proposition on localized sections, conditional on the compact
sharp estimate at the origin. No scaling symmetry of μ is used. -/
theorem copies (pc : b.PC r) {C a : ℝ} (hC : 0 < C) (ha : 0 < a)
    (hs : CMP02.CompactSharp r (b.pcScales pc) e C a) {μ : Law} {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop)
    (hl : Tendsto (laws r (b.pcScales pc) e ∘ φ) atTop (𝓝 μ)) :
    T4 μ := by
  apply t4_of_grid r (b.pcScales pc) e hl hφ (R₀ := 500*C + 100) hC ha
  intro h R hr hR z
  exact grid_estimate pc h hr ((CMP02.exterior pc hs hC h hR).mono fun _ hn => hn z)

end KSZ.Work.CMP03

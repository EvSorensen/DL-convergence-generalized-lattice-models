import KSZ.Lower
import KSZ.Work.LAT05
import KSZ.Work.LAT06
import KSZ.Work.LAT08

/-!
# Simultaneous lower bound in a moving box (§4.2, `LAT-10`)

Establishes the lower half of equation `(box)` in Lemma `lem:boxes` (`ksz.tex:818-872`) for
general `J : TiltWindow b r` and `IN01.Source`:

For any closed `K ⊆ Ioo (b.velocity J.hi) (b.velocity J.lo)`, compact `K₀ ⊆ interior K`, and
`c₀ > 0, C₀ > 0`, there exist uniform `C > 0, c > 0` such that for every `s ∈ Icc J.lo J.hi`
with `b.velocity s ∈ K₀`, every `e : Environment`, every box origin `(k₀, w₀) : ℝ × ℝ`, every
real scale `m ≥ 1`, and every real threshold `a ≥ 1`, outside an event of probability at most
`C * exp (-c * a)`, EVERY feasible pair `(k, i), (l, j)` in the moving box
`k, l ∈ [k₀, k₀ + C₀ m]`, `i - v_s k, j - v_s l ∈ [w₀, w₀ + C₀ m^(2/3)]` with gap `l - k ≥ c₀ m`
simultaneously satisfies
`height r ω (i, k - i) (l - k).toNat (j - i).toNat - J.plane s (j - i) (l - j - (k - i)) ≥ -C a m^(1/3)`.

Proof structure (dyadic multi-scale chaining with geometric moment orders):
1. **Reusable geometry & superadditivity (`Feasible`, `movingPos`, `InBox`, `centeredHeight`,
   `centeredHeight_super`, `centeredHeight_zero_eq_grid_mul`)**: exact plane additivity plus
   `Model.height_super` on the common a.s. event `Gradients b r ω ∧ Marks b r ω`.
2. **Single-link lower tail (`link_lower_tail`)**: combines `LAT08.point_moment_from`,
   `TiltWindow.shape_tangent_bound`, `TiltWindow.tilt_velocity`, and `L^p` Markov at threshold
   `e` times the `L^p` norm to bound `Pr(centeredHeight < -C_link * p * b^(1/3)) ≤ exp(-p)`
   for every link with scale `b ≥ B`, time gap `∈ [b, C_gap b]`, and moving displacement
   `≤ C_w b^(2/3)`.
3. **Small-`m` regime (`c₀ m < 32 B`)**: finite union bound over the bounded box `boxFinset`
   using `LAT06.point_lower_excess_exp_tail` (which covers all directions including both axes).
4. **Large-`m` dyadic chaining (`32 B ≤ c₀ m`)**: take maximal `J_* : ℕ` with
   `32 B 2^{J_*} ≤ c₀ m`, put `b_j = B 2^{J_* - j}`, round layers down via `Int.ediv` (valid at
   negative layers too) with `+3 b_j` for starts and `-2 b_j` for ends, and divide moving space
   into `2^j` cells (`u_j = min (2^j) ⌊(w - w₀) / (L_w / 2^j)⌋₊`). Each `(j+1)`-level node
   connects to its unique parent `(q.ediv 2, u / 2)`, giving `O(4^j)` links at every scale `j`.
   Choosing moment orders `p_j = 20 a (6/5)^j` gives `e^{-p_j} ≤ e^{-20a} e^{-4j}`, where
   `4 e^{-4} ≤ 4/5 < 1` (by `1 + 4 ≤ e^4`) and `(6/5) 2^{-1/3} < 1`, summing both failure
   probabilities and deterministic costs cleanly.
5. **Specialization around tilt zero (`exists_tiltWindow_with_K₀`, `box_lower_around_zero`)**
   via `TiltWindow.exists_around_zero`.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal Classical
open KSZ.Model

noncomputable section

namespace KSZ.Work.LAT10

/-! ## Section 1: Reusable box geometry, feasibility, and superadditivity -/

/-- Reachability between layer-station vertices `(k, i)` and `(l, j)` in `KSZ.Model.grid`. -/
def Feasible (k i l j : ℤ) : Prop :=
  i ≤ j ∧ k - i ≤ l - j

theorem Feasible.layer_le {k i l j : ℤ} (h : Feasible k i l j) : k ≤ l := by
  have := h.1; have := h.2; omega

theorem Feasible.refl (k i : ℤ) : Feasible k i k i :=
  ⟨le_rfl, le_rfl⟩

theorem Feasible.trans {k₁ i₁ k₂ i₂ k₃ i₃ : ℤ}
    (h₁ : Feasible k₁ i₁ k₂ i₂) (h₂ : Feasible k₂ i₂ k₃ i₃) : Feasible k₁ i₁ k₃ i₃ :=
  ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

/-- Moving-frame spatial coordinate `w = i - v k` at velocity `v`. -/
def movingPos (v : ℝ) (k i : ℤ) : ℝ :=
  (i : ℝ) - v * (k : ℝ)

/-- Closed moving-frame box `[k₀, k₀ + Wk]` in time and `[w₀, w₀ + Ww]` in moving position. -/
def InBox (v k₀ w₀ Wk Ww : ℝ) (k i : ℤ) : Prop :=
  (k : ℝ) ∈ Icc k₀ (k₀ + Wk) ∧ movingPos v k i ∈ Icc w₀ (w₀ + Ww)

/-- Centered point-to-point height `F_s(p, q) = G(p, q) - ℓ_s(q - p)` between layer-station
vertices `(k, i)` and `(l, j)` at tilt `s`. -/
def centeredHeight {b : Boundary} {r : Rule} (J : TiltWindow b r) (s : ℝ) (ω : Noise)
    (k i l j : ℤ) : ℝ :=
  height r ω (i, k - i) (l - k).toNat (j - i).toNat -
    J.plane s ((j - i : ℤ) : ℝ) ((l - j - (k - i) : ℤ) : ℝ)

/-- Exact additivity of the tilted plane `J.plane s` along two consecutive steps. -/
theorem plane_add_steps {b : Boundary} {r : Rule} (J : TiltWindow b r) (s : ℝ)
    (k₁ i₁ k₂ i₂ k₃ i₃ : ℤ) :
    J.plane s ((i₂ - i₁ : ℤ) : ℝ) ((k₂ - i₂ - (k₁ - i₁) : ℤ) : ℝ) +
      J.plane s ((i₃ - i₂ : ℤ) : ℝ) ((k₃ - i₃ - (k₂ - i₂) : ℤ) : ℝ) =
    J.plane s ((i₃ - i₁ : ℤ) : ℝ) ((k₃ - i₃ - (k₁ - i₁) : ℤ) : ℝ) := by
  simp only [TiltWindow.plane, Int.cast_sub]
  ring

/-- Superadditivity of `centeredHeight` on the common gradient and mark event (`Model.height_super`
plus exact plane additivity). -/
theorem centeredHeight_super {b : Boundary} {r : Rule} (J : TiltWindow b r) (s : ℝ) {ω : Noise}
    (hg : Gradients b r ω) (hm : Marks b r ω)
    {k₁ i₁ k₂ i₂ k₃ i₃ : ℤ}
    (h₁ : Feasible k₁ i₁ k₂ i₂) (h₂ : Feasible k₂ i₂ k₃ i₃) :
    centeredHeight J s ω k₁ i₁ k₂ i₂ + centeredHeight J s ω k₂ i₂ k₃ i₃ ≤
      centeredHeight J s ω k₁ i₁ k₃ i₃ := by
  have h1a := h₁.1; have h1b := h₁.2
  have h2a := h₂.1; have h2b := h₂.2
  have hsup := height_super J.pc hg hm (i₁, k₁ - i₁)
    (k₂ - k₁).toNat (i₂ - i₁).toNat (k₃ - k₂).toNat (i₃ - i₂).toNat (by omega) (by omega)
  have harr : arrive (i₁, k₁ - i₁) (k₂ - k₁).toNat (i₂ - i₁).toNat = (i₂, k₂ - i₂) := by
    ext <;> simp only [arrive] <;> omega
  have hdt : (k₂ - k₁).toNat + (k₃ - k₂).toNat = (k₃ - k₁).toNat := by omega
  have hdi : (i₂ - i₁).toNat + (i₃ - i₂).toNat = (i₃ - i₁).toNat := by omega
  rw [harr, hdt, hdi] at hsup
  unfold centeredHeight
  linarith [plane_add_steps J s k₁ i₁ k₂ i₂ k₃ i₃]

/-- At tilt `s = 0`, `centeredHeight J 0` matches `vertical (b.pcScales J.pc) n * grid` on every
feasible pair. -/
theorem centeredHeight_zero_eq_grid_mul {b : Boundary} {r : Rule} (J : TiltWindow b r)
    (n : ℕ) (ω : Noise) {k i l j : ℤ} (hf : Feasible k i l j) :
    centeredHeight J 0 ω k i l j =
      vertical (b.pcScales J.pc) n * grid r (b.pcScales J.pc) n ω k i l j := by
  have hN : 0 < N n := by unfold N; positivity
  have hv : 0 < vertical (b.pcScales J.pc) n :=
    mul_pos (b.pcScales J.pc).ha (Real.rpow_pos_of_pos hN _)
  have hplane : J.plane 0 ((j - i : ℤ) : ℝ) ((l - j - (k - i) : ℤ) : ℝ) =
      (b.pcScales J.pc).mx * ((j - i : ℤ) : ℝ) +
        (b.pcScales J.pc).my * ((l - j - (k - i) : ℤ) : ℝ) := by
    have hdom0 : b.TiltDomain 0 := b.tiltDomain_zero
    rw [J.plane_eq_means hdom0]
    have hμ : meanOf (b.tilt hdom0).μ = meanOf b.μ := by
      simp [Boundary.tilt, meanOf, expTilt_zero]
    have hν : meanOf (b.tilt hdom0).ν = meanOf b.ν := by
      simp [Boundary.tilt, meanOf, expTilt_zero]
    rw [hμ, hν]
    simp [Boundary.pcScales, Boundary.scales]
    ring
  have hf' : i ≤ j ∧ k - i ≤ l - j := hf
  unfold centeredHeight grid
  rw [ite_eq_left hf', mul_div_cancel₀ _ hv.ne', hplane]

/-- Construct a `TiltWindow` around `0` together with closed `K ⊆ Ioo (v_{hi}, v_{lo})` and
compact `K₀ ⊆ interior K` containing a symmetric tilt neighborhood `[-δ, δ]` of `0`. -/
theorem exists_tiltWindow_with_K₀ {b : Boundary} {r : Rule} (h : b.PC r) :
    ∃ (J : TiltWindow b r) (K K₀ : Set ℝ) (δ : ℝ),
      0 ∈ Ioo J.lo J.hi ∧
      0 < δ ∧
      Icc (-δ) δ ⊆ Ioo J.lo J.hi ∧
      IsClosed K ∧
      K ⊆ Ioo (b.velocity J.hi) (b.velocity J.lo) ∧
      IsCompact K₀ ∧
      K₀ ⊆ interior K ∧
      ∀ s ∈ Icc (-δ) δ, s ∈ Icc J.lo J.hi ∧ b.velocity s ∈ K₀ := by
  obtain ⟨J, h0, _⟩ := TiltWindow.exists_around_zero h
  let ε : ℝ := min (-J.lo) J.hi
  have hε : 0 < ε := lt_min (neg_pos.mpr h0.1) h0.2
  let δ : ℝ := ε / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hε2_sub : Icc (-(ε / 2)) (ε / 2) ⊆ Ioo J.lo J.hi := fun s hs =>
    ⟨by have := min_le_left (-J.lo) J.hi; linarith [hs.1],
     by have := min_le_right (-J.lo) J.hi; linarith [hs.2]⟩
  have hδ_sub : Icc (-δ) δ ⊆ Ioo J.lo J.hi := fun s hs =>
    hε2_sub ⟨by dsimp [δ] at hs; linarith [hs.1], by dsimp [δ] at hs; linarith [hs.2]⟩
  let K : Set ℝ := Icc (b.velocity (ε / 2)) (b.velocity (-(ε / 2)))
  let K₀ : Set ℝ := Icc (b.velocity δ) (b.velocity (-δ))
  have hanti := J.pc.velocity_strictAntiOn
  have hdom (t : ℝ) (ht : t ∈ Icc J.lo J.hi) : b.TiltDomain t := J.inside t ht
  have hK_sub : K ⊆ Ioo (b.velocity J.hi) (b.velocity J.lo) := fun x hx => by
    have hhi : b.velocity J.hi < b.velocity (ε / 2) :=
      hanti (hdom _ (Ioo_subset_Icc_self (hε2_sub (right_mem_Icc.mpr (by linarith)))))
        (hdom _ (right_mem_Icc.mpr J.ordered)) (hε2_sub (right_mem_Icc.mpr (by linarith))).2
    have hlo : b.velocity (-(ε / 2)) < b.velocity J.lo :=
      hanti (hdom _ (left_mem_Icc.mpr J.ordered))
        (hdom _ (Ioo_subset_Icc_self (hε2_sub (left_mem_Icc.mpr (by linarith)))))
        (hε2_sub (left_mem_Icc.mpr (by linarith))).1
    exact ⟨hhi.trans_le hx.1, hx.2.trans_lt hlo⟩
  have hK₀_sub : K₀ ⊆ interior K := by
    rw [show interior K = Ioo (b.velocity (ε / 2)) (b.velocity (-(ε / 2))) from interior_Icc]
    intro x hx
    have hlo : b.velocity (ε / 2) < b.velocity δ :=
      hanti (hdom _ (Ioo_subset_Icc_self (hδ_sub (right_mem_Icc.mpr (by linarith)))))
        (hdom _ (Ioo_subset_Icc_self (hε2_sub (right_mem_Icc.mpr (by linarith)))))
        (by dsimp [δ]; linarith)
    have hhi : b.velocity (-δ) < b.velocity (-(ε / 2)) :=
      hanti (hdom _ (Ioo_subset_Icc_self (hε2_sub (left_mem_Icc.mpr (by linarith)))))
        (hdom _ (Ioo_subset_Icc_self (hδ_sub (left_mem_Icc.mpr (by linarith)))))
        (by dsimp [δ]; linarith)
    exact ⟨hlo.trans_le hx.1, hx.2.trans_lt hhi⟩
  refine ⟨J, K, K₀, δ, h0, hδ, hδ_sub, isClosed_Icc, hK_sub, isCompact_Icc, hK₀_sub,
    fun s hs => ⟨Ioo_subset_Icc_self (hδ_sub hs), ?_⟩⟩
  exact ⟨hanti.antitoneOn (hdom s (Ioo_subset_Icc_self (hδ_sub hs)))
      (hdom δ (Ioo_subset_Icc_self (hδ_sub (right_mem_Icc.mpr (by linarith))))) hs.2,
    hanti.antitoneOn (hdom (-δ) (Ioo_subset_Icc_self (hδ_sub (left_mem_Icc.mpr (by linarith)))))
      (hdom s (Ioo_subset_Icc_self (hδ_sub hs))) hs.1⟩

/-- Finite grid covering all integer vertices in a moving box of widths `Wk, Ww ≥ 0`. -/
def boxFinset (v k₀ w₀ Wk Ww : ℝ) : Finset (ℤ × ℤ) :=
  (Finset.Icc ⌊k₀⌋ (⌊k₀⌋ + (Nat.floor Wk : ℤ) + 1)).biUnion fun k =>
    (Finset.Icc ⌊w₀ + v * (k : ℝ)⌋ (⌊w₀ + v * (k : ℝ)⌋ + (Nat.floor Ww : ℤ) + 1)).image fun i =>
      (k, i)

private theorem mem_Icc_floor_of_mem {x W : ℝ} (_hW : 0 ≤ W) {k : ℤ}
    (hk : (k : ℝ) ∈ Icc x (x + W)) :
    k ∈ Finset.Icc ⌊x⌋ (⌊x⌋ + (Nat.floor W : ℤ) + 1) := by
  rw [Finset.mem_Icc]
  refine ⟨by exact_mod_cast (Int.floor_le x).trans hk.1, ?_⟩
  have h1 : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
  have h2 : W < (Nat.floor W : ℝ) + 1 := Nat.lt_floor_add_one W
  have hlt : (k : ℝ) < ((⌊x⌋ + (Nat.floor W : ℤ) + 2 : ℤ) : ℝ) := by
    push_cast; linarith [hk.2]
  have hltZ : k < ⌊x⌋ + (Nat.floor W : ℤ) + 2 := by exact_mod_cast hlt
  omega

theorem mem_boxFinset_of_inBox {v k₀ w₀ Wk Ww : ℝ} (hWk : 0 ≤ Wk) (hWw : 0 ≤ Ww)
    {k i : ℤ} (h : InBox v k₀ w₀ Wk Ww k i) :
    (k, i) ∈ boxFinset v k₀ w₀ Wk Ww := by
  unfold boxFinset
  rw [Finset.mem_biUnion]
  refine ⟨k, mem_Icc_floor_of_mem hWk h.1, ?_⟩
  rw [Finset.mem_image]
  refine ⟨i, mem_Icc_floor_of_mem hWw ?_, rfl⟩
  unfold InBox movingPos at h
  exact ⟨by linarith [h.2.1], by linarith [h.2.2]⟩

theorem card_boxFinset_le (v k₀ w₀ Wk Ww : ℝ) :
    (boxFinset v k₀ w₀ Wk Ww).card ≤ (Nat.floor Wk + 2) * (Nat.floor Ww + 2) := by
  unfold boxFinset
  refine Finset.card_biUnion_le.trans ?_
  have hinner : ∀ k : ℤ,
      ((Finset.Icc ⌊w₀ + v * (k : ℝ)⌋ (⌊w₀ + v * (k : ℝ)⌋ + (Nat.floor Ww : ℤ) + 1)).image
        fun i => (k, i)).card ≤ Nat.floor Ww + 2 := fun k => by
    refine Finset.card_image_le.trans ?_
    rw [Int.card_Icc]
    have hcard : (⌊w₀ + v * (k : ℝ)⌋ + (Nat.floor Ww : ℤ) + 1 + 1 - ⌊w₀ + v * (k : ℝ)⌋).toNat =
        Nat.floor Ww + 2 := by omega
    rw [hcard]
  refine (Finset.sum_le_sum fun k _ => hinner k).trans ?_
  rw [Finset.sum_const, smul_eq_mul, Int.card_Icc]
  have hcard : (⌊k₀⌋ + (Nat.floor Wk : ℤ) + 1 + 1 - ⌊k₀⌋).toNat = Nat.floor Wk + 2 := by omega
  rw [hcard]

/-! ## Section 2: Compact separation and single-link lower tail -/

private theorem compact_subset_interior_sep {K K₀ : Set ℝ} (hK₀_comp : IsCompact K₀)
    (hK₀_sub : K₀ ⊆ interior K) (hK₀_ne : K₀.Nonempty) :
    ∃ δ > 0, ∀ x ∈ K₀, ∀ y : ℝ, |y - x| ≤ δ → y ∈ K := by
  have hrad : ∀ x : ℝ, x ∈ K₀ → ∃ r > 0, Metric.ball x r ⊆ interior K := fun x hx =>
    Metric.isOpen_iff.mp isOpen_interior x (hK₀_sub hx)
  choose r hr_pos hr_sub using fun x (hx : x ∈ K₀) => hrad x hx
  let rad : ℝ → ℝ := fun x => if hx : x ∈ K₀ then r x hx else 1
  have hrad_pos : ∀ x, 0 < rad x := fun x => by
    dsimp [rad]; split_ifs with hx
    · exact hr_pos x hx
    · exact zero_lt_one
  have hcover : K₀ ⊆ ⋃ x ∈ K₀, Metric.ball x (rad x / 2) := fun x hx =>
    Set.mem_biUnion hx (Metric.mem_ball_self (half_pos (hrad_pos x)))
  obtain ⟨F, hFK₀, hFfin, hFcov⟩ := hK₀_comp.elim_finite_subcover_image
    (fun x _ => Metric.isOpen_ball) hcover
  let Ffs : Finset ℝ := hFfin.toFinset
  have hFne : Ffs.Nonempty := by
    rcases hK₀_ne with ⟨x, hx⟩
    have hxF := hFcov hx
    simp only [Set.mem_iUnion] at hxF
    rcases hxF with ⟨x₀, hx₀F, _⟩
    exact ⟨x₀, hFfin.mem_toFinset.mpr hx₀F⟩
  let δ : ℝ := (Finset.inf' Ffs hFne (fun x => rad x / 2)) / 2
  have hδ_pos : 0 < δ := half_pos ((Finset.lt_inf'_iff hFne).mpr fun x _ => half_pos (hrad_pos x))
  refine ⟨δ, hδ_pos, fun x hx y hyx => ?_⟩
  have hxF := hFcov hx
  simp only [Set.mem_iUnion] at hxF
  rcases hxF with ⟨x₀, hx₀F, hxx₀⟩
  have hx₀K₀ : x₀ ∈ K₀ := hFK₀ hx₀F
  have hrad_eq : rad x₀ = r x₀ hx₀K₀ := dite_eq_left hx₀K₀
  have hball_sub : Metric.ball x₀ (rad x₀) ⊆ K := by
    rw [hrad_eq]; exact (hr_sub x₀ hx₀K₀).trans interior_subset
  have hδ_le : δ < rad x₀ / 2 := by
    have hinf : Finset.inf' Ffs hFne (fun z => rad z / 2) ≤ rad x₀ / 2 :=
      Finset.inf'_le (f := fun z => rad z / 2) (hFfin.mem_toFinset.mpr hx₀F)
    dsimp [δ]
    linarith [half_pos (hrad_pos x₀)]
  have htri : dist y x₀ ≤ dist y x + dist x x₀ := dist_triangle y x x₀
  have hdyx : dist y x = |y - x| := Real.dist_eq y x
  have hxx₀' : dist x x₀ < rad x₀ / 2 := hxx₀
  exact hball_sub (show dist y x₀ < rad x₀ by linarith)

/-- Uniform upper bound on `|J.plane s dx dy|` and `|J.shape dx dy|` for `s ∈ [J.lo, J.hi]` and
nonnegative `dx, dy`. -/
private theorem plane_and_shape_linear_bound {b : Boundary} {r : Rule} (J : TiltWindow b r) :
    ∃ M ≥ (0 : ℝ), ∀ s ∈ Icc J.lo J.hi, ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      |J.plane s x y| ≤ M * (x + y) ∧ |J.shape x y| ≤ M * (x + y) := by
  have hcontμ : ContinuousOn (fun t => |tiltMoment b.μ 1 t|) (Icc J.lo J.hi) := fun t ht =>
    (tiltMean_hasDerivAt (μ := b.μ) (J.inside t ht).1).continuousAt.abs.continuousWithinAt
  have hcontν : ContinuousOn (fun t => |tiltMoment b.ν 1 (-t)|) (Icc J.lo J.hi) := fun t ht =>
    ((tiltMean_hasDerivAt (μ := b.ν) (J.inside t ht).2).comp t (hasDerivAt_neg' t)).continuousAt.abs.continuousWithinAt
  obtain ⟨tμ, _, hmaxμ⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr J.ordered) hcontμ
  obtain ⟨tν, _, hmaxν⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr J.ordered) hcontν
  let M : ℝ := max |tiltMoment b.μ 1 tμ| |tiltMoment b.ν 1 (-tν)|
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (le_max_left _ _)
  have hpl : ∀ t ∈ Icc J.lo J.hi, ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → |J.plane t x y| ≤ M * (x + y) := by
    intro t ht x y hx hy
    have h1 : |tiltMoment b.μ 1 t| ≤ M := (hmaxμ ht).trans (le_max_left _ _)
    have h2 : |tiltMoment b.ν 1 (-t)| ≤ M := (hmaxν ht).trans (le_max_right _ _)
    calc
      |J.plane t x y|
        = |x * tiltMoment b.μ 1 t + y * tiltMoment b.ν 1 (-t)| := rfl
      _ ≤ |x * tiltMoment b.μ 1 t| + |y * tiltMoment b.ν 1 (-t)| := abs_add_le _ _
      _ = x * |tiltMoment b.μ 1 t| + y * |tiltMoment b.ν 1 (-t)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hx, abs_of_nonneg hy]
      _ ≤ x * M + y * M := add_le_add (mul_le_mul_of_nonneg_left h1 hx) (mul_le_mul_of_nonneg_left h2 hy)
      _ = M * (x + y) := by ring
  refine ⟨M, hM_nn, fun s hs x y hx hy => ⟨hpl s hs x y hx hy, ?_⟩⟩
  exact hpl (J.tilt (x / (x + y))) (J.tilt_mem _) x y hx hy

/-- Single-link feasibility and `L^p` Markov lower tail for any link at scale `b ≥ B` with
time gap `b ≤ l - k ≤ C_gap * b` and moving displacement `|w(l, j) - w(k, i)| ≤ C_w * b^(2/3)`. -/
private theorem link_feasible_and_lower_tail
    {b : Boundary} {r : Rule} (J : TiltWindow b r)
    {K K₀ : Set ℝ} (hK_sub : K ⊆ Ioo (b.velocity J.hi) (b.velocity J.lo))
    {δ C_pt C_tan C_gap C_w : ℝ}
    (_hδ : 0 < δ) (hC_pt : 0 < C_pt) (hC_tan : 0 < C_tan) (hC_gap : 1 ≤ C_gap) (hC_w : 0 ≤ C_w)
    (hsep : ∀ v ∈ K₀, ∀ ρ : ℝ, |ρ - v| ≤ δ → ρ ∈ K)
    (hpt : ∀ (e : Environment) (src : Site) (i j : ℕ), 1 ≤ i + j →
      (i : ℝ) / ((i : ℝ) + (j : ℝ)) ∈ K →
      ∀ p : ℝ, 1 ≤ p →
        Integrable (fun ω => |height r ω src (i + j) i - J.shape (i : ℝ) (j : ℝ)| ^ p)
          (e.law : Measure Noise) ∧
        (∫ ω, |height r ω src (i + j) i - J.shape (i : ℝ) (j : ℝ)| ^ p ∂(e.law : Measure Noise)) ^ (1 / p) ≤
          C_pt * p * ((i : ℝ) + (j : ℝ)) ^ (1 / 3 : ℝ))
    (htan : ∀ x i n : ℝ, 0 < n →
      |J.shape i (n - i) - J.plane (J.tilt x) i (n - i)| ≤ C_tan * (i - x * n) ^ 2 / n)
    {s : ℝ} (hs_mem : s ∈ Icc J.lo J.hi) (hs_K₀ : b.velocity s ∈ K₀)
    {B : ℕ} (hB_pos : 1 ≤ B) (hB_dir : C_w / (B : ℝ) ^ (1 / 3 : ℝ) ≤ δ)
    (e : Environment) {sc : ℕ} (hsc : B ≤ sc)
    {k i l j : ℤ}
    (hgap_lo : (sc : ℤ) ≤ l - k)
    (hgap_hi : ((l - k : ℤ) : ℝ) ≤ C_gap * (sc : ℝ))
    (hdisp : |movingPos (b.velocity s) l j - movingPos (b.velocity s) k i| ≤
      C_w * (sc : ℝ) ^ (2 / 3 : ℝ))
    {p : ℝ} (hp : 1 ≤ p) :
    Feasible k i l j ∧
    (e.law : Measure Noise).real
        {ω | centeredHeight J s ω k i l j <
          -((Real.exp 1 * C_pt * C_gap ^ (1 / 3 : ℝ) + C_tan * C_w ^ 2) * p * (sc : ℝ) ^ (1 / 3 : ℝ))} ≤
      Real.exp (-p) := by
  let C_link : ℝ := Real.exp 1 * C_pt * C_gap ^ (1 / 3 : ℝ) + C_tan * C_w ^ 2
  have hsc_pos : (0 : ℝ) < (sc : ℝ) := by exact_mod_cast (show 0 < sc by omega)
  have hB_posR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  have hgap_pos : (0 : ℝ) < ((l - k : ℤ) : ℝ) := lt_of_lt_of_le hsc_pos (by exact_mod_cast hgap_lo)
  have hsc13_pos : 0 < (sc : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hsc_pos _
  -- Step 1: Direction lies in `K ⊆ (0, 1)`, hence `(k, i) → (l, j)` is feasible.
  let ρ : ℝ := ((j - i : ℤ) : ℝ) / ((l - k : ℤ) : ℝ)
  have hnum_eq : ((j - i : ℤ) : ℝ) - b.velocity s * ((l - k : ℤ) : ℝ) =
      movingPos (b.velocity s) l j - movingPos (b.velocity s) k i := by
    unfold movingPos; push_cast; ring
  have hρ_dist : |ρ - b.velocity s| ≤ δ := by
    have hdiff : ρ - b.velocity s =
        (movingPos (b.velocity s) l j - movingPos (b.velocity s) k i) / ((l - k : ℤ) : ℝ) := by
      dsimp [ρ]; rw [← hnum_eq, sub_div, mul_div_cancel_right₀ _ hgap_pos.ne']
    rw [hdiff, abs_div, abs_of_pos hgap_pos]
    have h1 : |movingPos (b.velocity s) l j - movingPos (b.velocity s) k i| / ((l - k : ℤ) : ℝ) ≤
        C_w * (sc : ℝ) ^ (2 / 3 : ℝ) / (sc : ℝ) :=
      (div_le_div_of_nonneg_right hdisp hgap_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) hsc_pos (by exact_mod_cast hgap_lo))
    have h2 : C_w * (sc : ℝ) ^ (2 / 3 : ℝ) / (sc : ℝ) = C_w / (sc : ℝ) ^ (1 / 3 : ℝ) := by
      rw [mul_div_assoc]
      have hsc_id : (sc : ℝ) ^ (2 / 3 : ℝ) / (sc : ℝ) = ((sc : ℝ) ^ (1 / 3 : ℝ))⁻¹ := by
        rw [div_eq_iff hsc_pos.ne', eq_comm, inv_mul_eq_iff_eq_mul₀ hsc13_pos.ne',
          ← Real.rpow_add hsc_pos]
        norm_num
      rw [hsc_id, ← div_eq_mul_inv]
    have h3 : C_w / (sc : ℝ) ^ (1 / 3 : ℝ) ≤ C_w / (B : ℝ) ^ (1 / 3 : ℝ) :=
      div_le_div_of_nonneg_left hC_w (Real.rpow_pos_of_pos hB_posR _)
        (Real.rpow_le_rpow hB_posR.le (by exact_mod_cast hsc) (by norm_num))
    exact (h1.trans_eq h2).trans (h3.trans hB_dir)
  have hρK : ρ ∈ K := hsep _ hs_K₀ ρ hρ_dist
  have hρ_oo : ρ ∈ Ioo (b.velocity J.hi) (b.velocity J.lo) := hK_sub hρK
  have hv_hi_pos : 0 < b.velocity J.hi := by
    rw [b.velocity_eq (J.inside _ (right_mem_Icc.mpr J.ordered))]
    exact (b.tilt (J.inside _ (right_mem_Icc.mpr J.ordered))).v_interior.1
  have hv_lo_lt1 : b.velocity J.lo < 1 := by
    rw [b.velocity_eq (J.inside _ (left_mem_Icc.mpr J.ordered))]
    exact (b.tilt (J.inside _ (left_mem_Icc.mpr J.ordered))).v_interior.2
  have hρ_01 : 0 < ρ ∧ ρ < 1 := ⟨hv_hi_pos.trans hρ_oo.1, hρ_oo.2.trans hv_lo_lt1⟩
  have hij_pos : (0 : ℝ) < ((j - i : ℤ) : ℝ) := (div_pos_iff_of_pos_right hgap_pos).mp hρ_01.1
  have hij_lt : ((j - i : ℤ) : ℝ) < ((l - k : ℤ) : ℝ) := (div_lt_one hgap_pos).mp hρ_01.2
  have hijZ : i < j := by
    have : (0 : ℤ) < j - i := by exact_mod_cast hij_pos
    omega
  have hkiZ : k - i < l - j := by
    have : j - i < l - k := by exact_mod_cast hij_lt
    omega
  have hfeas : Feasible k i l j := ⟨hijZ.le, hkiZ.le⟩
  refine ⟨hfeas, ?_⟩
  -- Step 2: Deterministic tangent error `|J.shape - J.plane s| ≤ C_tan * C_w^2 * sc^(1/3)`.
  let dx : ℕ := (j - i).toNat
  let dy : ℕ := (l - j - (k - i)).toNat
  have hdx_cast : (dx : ℝ) = ((j - i : ℤ) : ℝ) := by
    dsimp [dx]; exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ j - i)
  have hdy_cast : (dy : ℝ) = ((l - j - (k - i) : ℤ) : ℝ) := by
    dsimp [dy]; exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ l - j - (k - i))
  have hsum_nat : dx + dy = (l - k).toNat := by dsimp [dx, dy]; omega
  have hsum_cast : (dx : ℝ) + (dy : ℝ) = ((l - k : ℤ) : ℝ) := by
    rw [hdx_cast, hdy_cast]; push_cast; ring
  have htan_err : |J.shape (dx : ℝ) (dy : ℝ) - J.plane s (dx : ℝ) (dy : ℝ)| ≤
      C_tan * C_w ^ 2 * (sc : ℝ) ^ (1 / 3 : ℝ) := by
    have h1 := htan (b.velocity s) (dx : ℝ) ((l - k : ℤ) : ℝ) hgap_pos
    have hdx_num : (dx : ℝ) - b.velocity s * ((l - k : ℤ) : ℝ) =
        movingPos (b.velocity s) l j - movingPos (b.velocity s) k i := by
      rw [hdx_cast]; exact hnum_eq
    rw [J.tilt_velocity hs_mem, show ((l - k : ℤ) : ℝ) - (dx : ℝ) = (dy : ℝ) by linarith [hsum_cast],
      hdx_num] at h1
    have hsq : (movingPos (b.velocity s) l j - movingPos (b.velocity s) k i) ^ 2 ≤
        (C_w * (sc : ℝ) ^ (2 / 3 : ℝ)) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hdisp 2
    have h2 : C_tan * (movingPos (b.velocity s) l j - movingPos (b.velocity s) k i) ^ 2 / ((l - k : ℤ) : ℝ) ≤
        C_tan * (C_w * (sc : ℝ) ^ (2 / 3 : ℝ)) ^ 2 / (sc : ℝ) :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hC_tan.le) hgap_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) hsc_pos (by exact_mod_cast hgap_lo))
    refine h1.trans (h2.trans_eq ?_)
    have hsc_pow : ((sc : ℝ) ^ (2 / 3 : ℝ)) ^ 2 / (sc : ℝ) = (sc : ℝ) ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_natCast ((sc : ℝ) ^ (2 / 3 : ℝ)) 2, ← Real.rpow_mul hsc_pos.le,
        div_eq_iff hsc_pos.ne', ← Real.rpow_add_one hsc_pos.ne']
      norm_num
    calc
      C_tan * (C_w * (sc : ℝ) ^ (2 / 3 : ℝ)) ^ 2 / (sc : ℝ)
        = C_tan * C_w ^ 2 * (((sc : ℝ) ^ (2 / 3 : ℝ)) ^ 2 / (sc : ℝ)) := by ring
      _ = C_tan * C_w ^ 2 * (sc : ℝ) ^ (1 / 3 : ℝ) := by rw [hsc_pow]
  -- Step 3: `L^p` Markov at threshold `T = exp(1) * C_pt * p * (dx + dy)^(1/3)`.
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hdirK : (dx : ℝ) / ((dx : ℝ) + (dy : ℝ)) ∈ K := by
    rw [hsum_cast, hdx_cast]; exact hρK
  have h1_le : 1 ≤ dx + dy := by rw [hsum_nat]; omega
  obtain ⟨hX_int, hX_mom⟩ := hpt e (i, k - i) dx dy h1_le hdirK p hp
  let M : ℝ := C_pt * p * ((dx : ℝ) + (dy : ℝ)) ^ (1 / 3 : ℝ)
  have hdxdy_pos : 0 < (dx : ℝ) + (dy : ℝ) := by rw [hsum_cast]; exact hgap_pos
  have hM_pos : 0 < M := by dsimp [M]; positivity
  let T : ℝ := Real.exp 1 * M
  have hT_pos : 0 < T := mul_pos (Real.exp_pos 1) hM_pos
  have hgap13 : ((dx : ℝ) + (dy : ℝ)) ^ (1 / 3 : ℝ) ≤
      C_gap ^ (1 / 3 : ℝ) * (sc : ℝ) ^ (1 / 3 : ℝ) := by
    rw [hsum_cast]
    calc
      ((l - k : ℤ) : ℝ) ^ (1 / 3 : ℝ) ≤ (C_gap * (sc : ℝ)) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow hgap_pos.le hgap_hi (by norm_num)
      _ = C_gap ^ (1 / 3 : ℝ) * (sc : ℝ) ^ (1 / 3 : ℝ) :=
        Real.mul_rpow (by linarith) hsc_pos.le
  have hT_plus_tan : T + C_tan * C_w ^ 2 * (sc : ℝ) ^ (1 / 3 : ℝ) ≤
      C_link * p * (sc : ℝ) ^ (1 / 3 : ℝ) := by
    have hT_le : T ≤ Real.exp 1 * C_pt * C_gap ^ (1 / 3 : ℝ) * p * (sc : ℝ) ^ (1 / 3 : ℝ) := by
      dsimp [T, M]
      calc
        Real.exp 1 * (C_pt * p * ((dx : ℝ) + (dy : ℝ)) ^ (1 / 3 : ℝ))
          ≤ Real.exp 1 * (C_pt * p * (C_gap ^ (1 / 3 : ℝ) * (sc : ℝ) ^ (1 / 3 : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgap13 (by positivity))
              (Real.exp_pos 1).le
        _ = Real.exp 1 * C_pt * C_gap ^ (1 / 3 : ℝ) * p * (sc : ℝ) ^ (1 / 3 : ℝ) := by ring
    have htan_p : C_tan * C_w ^ 2 * (sc : ℝ) ^ (1 / 3 : ℝ) ≤
        C_tan * C_w ^ 2 * p * (sc : ℝ) ^ (1 / 3 : ℝ) := by
      have h1 : (1 : ℝ) * (C_tan * C_w ^ 2 * (sc : ℝ) ^ (1 / 3 : ℝ)) ≤
          p * (C_tan * C_w ^ 2 * (sc : ℝ) ^ (1 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_right hp (by positivity)
      linarith
    dsimp [C_link]; linarith
  have hsub :
      {ω | centeredHeight J s ω k i l j < -(C_link * p * (sc : ℝ) ^ (1 / 3 : ℝ))} ⊆
      {ω | T ^ p ≤ |height r ω (i, k - i) (dx + dy) dx - J.shape (dx : ℝ) (dy : ℝ)| ^ p} := by
    intro ω hω
    change centeredHeight J s ω k i l j < -(C_link * p * (sc : ℝ) ^ (1 / 3 : ℝ)) at hω
    unfold centeredHeight at hω
    rw [← hsum_nat, ← hdx_cast, ← hdy_cast] at hω
    have hdev : T < J.shape (dx : ℝ) (dy : ℝ) - height r ω (i, k - i) (dx + dy) dx := by
      linarith [(abs_le.mp htan_err).1]
    have habs : T ≤ |height r ω (i, k - i) (dx + dy) dx - J.shape (dx : ℝ) (dy : ℝ)| := by
      rw [abs_sub_comm]
      exact hdev.le.trans (le_abs_self _)
    exact Real.rpow_le_rpow hT_pos.le habs hp_pos.le
  have hX_int_bd :
      (∫ ω, |height r ω (i, k - i) (dx + dy) dx - J.shape (dx : ℝ) (dy : ℝ)| ^ p
        ∂(e.law : Measure Noise)) ≤ M ^ p := by
    have h1 := Real.rpow_le_rpow
      (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) p) _)
      hX_mom hp_pos.le
    rwa [← Real.rpow_mul (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) p),
      one_div_mul_cancel hp_pos.ne', Real.rpow_one] at h1
  have hmk := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun _ => Real.rpow_nonneg (abs_nonneg _) p) hX_int (T ^ p)
  have hTp_pos : 0 < T ^ p := Real.rpow_pos_of_pos hT_pos p
  have hmeas_le : (e.law : Measure Noise).real
        {ω | centeredHeight J s ω k i l j < -(C_link * p * (sc : ℝ) ^ (1 / 3 : ℝ))} ≤
      M ^ p / T ^ p := by
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
    rw [le_div_iff₀ hTp_pos, mul_comm]
    exact hmk.trans hX_int_bd
  refine hmeas_le.trans_eq ?_
  rw [← Real.div_rpow hM_pos.le hT_pos.le]
  have hfrac : M / T = Real.exp (-1) := by
    dsimp [T]; rw [Real.exp_neg, mul_comm, div_mul_eq_div_div, div_self hM_pos.ne', one_div]
  rw [hfrac, ← Real.exp_mul]
  congr 1; ring

/-! ## Section 3: Dyadic integer hierarchy and geometric series helpers -/

private theorem ediv_mul_two_eq (k : ℤ) {d : ℕ} (hd : 0 < d) :
    (k / (d : ℤ)) / 2 = k / ((2 * d : ℕ) : ℤ) := by
  have hdZ : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
  have h2dZ : (0 : ℤ) < ((2 * d : ℕ) : ℤ) := by exact_mod_cast (show 0 < 2 * d by omega)
  let q : ℤ := k / ((2 * d : ℕ) : ℤ)
  let r : ℤ := k % ((2 * d : ℕ) : ℤ)
  have hk : ((2 * d : ℕ) : ℤ) * q + r = k := Int.mul_ediv_add_emod k ((2 * d : ℕ) : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg k h2dZ.ne'
  have hr1 : r < ((2 * d : ℕ) : ℤ) := Int.emod_lt_of_pos k h2dZ
  by_cases hlt : r < (d : ℤ)
  · have hkd : k / (d : ℤ) = 2 * q := by
      have hdecomp : k = (d : ℤ) * (2 * q) + r := by push_cast at hk; linarith
      rw [hdecomp, Int.mul_add_ediv_left _ _ hdZ.ne', Int.ediv_eq_zero_of_lt hr0 hlt, add_zero]
    rw [hkd]
    exact Int.mul_ediv_cancel_left q (by norm_num)
  · have hkd : k / (d : ℤ) = 2 * q + 1 := by
      have hdecomp : k = (d : ℤ) * (2 * q + 1) + (r - (d : ℤ)) := by push_cast at hk; linarith
      have hr'0 : 0 ≤ r - (d : ℤ) := by omega
      have hr'1 : r - (d : ℤ) < (d : ℤ) := by push_cast at hr1; omega
      rw [hdecomp, Int.mul_add_ediv_left _ _ hdZ.ne', Int.ediv_eq_zero_of_lt hr'0 hr'1, add_zero]
    rw [hkd, Int.mul_add_ediv_left _ _ (by norm_num : (2 : ℤ) ≠ 0)]
    dsimp [q]; omega

private theorem spaceCell_parent {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (j : ℕ) :
    min (2 ^ (j + 1)) (Nat.floor (t * (2 ^ (j + 1) : ℝ))) / 2 =
      min (2 ^ j) (Nat.floor (t * (2 ^ j : ℝ))) := by
  have h2j_pos : (0 : ℝ) < (2 ^ j : ℝ) := by positivity
  by_cases ht_eq : t = 1
  · subst ht_eq
    rw [one_mul, one_mul, show (2 ^ (j + 1) : ℝ) = ((2 ^ (j + 1) : ℕ) : ℝ) by push_cast; rfl,
      show (2 ^ j : ℝ) = ((2 ^ j : ℕ) : ℝ) by push_cast; rfl,
      Nat.floor_natCast, Nat.floor_natCast, min_self, min_self, pow_succ]
    omega
  · have ht_lt : t < 1 := lt_of_le_of_ne ht1 ht_eq
    let x : ℝ := t * (2 ^ j : ℝ)
    have hx_nn : 0 ≤ x := mul_nonneg ht0 h2j_pos.le
    have hx_lt : x < ((2 ^ j : ℕ) : ℝ) := by
      dsimp [x]; push_cast; nlinarith
    have h2x_eq : t * (2 ^ (j + 1) : ℝ) = 2 * x := by
      dsimp [x]; rw [pow_succ]; ring
    let m : ℕ := Nat.floor x
    have hm_le : (m : ℝ) ≤ x := Nat.floor_le hx_nn
    have hm_lt : x < (m : ℝ) + 1 := Nat.lt_floor_add_one x
    have hm_bound : m < 2 ^ j := by
      have : (m : ℝ) < ((2 ^ j : ℕ) : ℝ) := hm_le.trans_lt hx_lt
      exact_mod_cast this
    have h2x_ge : ((2 * m : ℕ) : ℝ) ≤ 2 * x := by push_cast; linarith
    have h2x_lt : 2 * x < ((2 * m + 2 : ℕ) : ℝ) := by push_cast; linarith
    have hfl2_ge : 2 * m ≤ Nat.floor (2 * x) := Nat.le_floor h2x_ge
    have hfl2_lt : Nat.floor (2 * x) < 2 * m + 2 := (Nat.floor_lt (by linarith)).mpr h2x_lt
    have hfl2_le_pow : Nat.floor (2 * x) ≤ 2 ^ (j + 1) := by rw [pow_succ]; omega
    rw [h2x_eq, min_eq_right hfl2_le_pow, min_eq_right hm_bound.le]
    omega

private theorem geom_sum_le_inv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, r ^ k ≤ 1 / (1 - r) := by
  rw [geom_sum_eq hr1.ne]
  have hden : 0 < 1 - r := sub_pos.mpr hr1
  have heq : (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) := by
    have : r - 1 = -(1 - r) := by ring
    have : r ^ N - 1 = -(1 - r ^ N) := by ring
    rw [‹r ^ N - 1 = _›, ‹r - 1 = _›, neg_div_neg_eq]
  rw [heq]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 N]) hden.le

private theorem bernoulli_six_fifths (j : ℕ) :
    1 + (j : ℝ) / 5 ≤ (6 / 5 : ℝ) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    nlinarith

private theorem exists_max_dyadic {A M : ℝ} (hA : 0 < A) (hle : A ≤ M) :
    ∃ J : ℕ, A * (2 : ℝ) ^ J ≤ M ∧ M < A * (2 : ℝ) ^ (J + 1) := by
  have hex : ∃ n : ℕ, M < A * (2 : ℝ) ^ n := by
    obtain ⟨n, hn⟩ := exists_nat_gt (M / A)
    refine ⟨n, ?_⟩
    have hpow : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
    have h1 : M / A < (2 : ℝ) ^ n := hn.trans hpow
    rwa [div_lt_iff₀ hA, mul_comm] at h1
  let k : ℕ := Nat.find hex
  have hk_spec : M < A * (2 : ℝ) ^ k := Nat.find_spec hex
  have hk_ne0 : k ≠ 0 := by
    intro h0
    rw [h0, pow_zero, mul_one] at hk_spec
    linarith
  obtain ⟨J, hJ⟩ : ∃ J, k = J + 1 := ⟨k - 1, by omega⟩
  have hnot := Nat.find_min hex (show J < k by omega)
  exact ⟨J, not_lt.mp hnot, hJ ▸ hk_spec⟩

/-! ## Section 4: Chaining algebra on the good event -/

private theorem chain_super_start {b : Boundary} {r : Rule} (J : TiltWindow b r) (s : ℝ)
    {ω : Noise} (hg : Gradients b r ω) (hm : Marks b r ω)
    (node : ℕ → ℤ × ℤ) (cost : ℕ → ℝ) (n : ℕ)
    (hstep : ∀ j < n, Feasible (node (j + 1)).1 (node (j + 1)).2 (node j).1 (node j).2 ∧
      -cost (j + 1) ≤ centeredHeight J s ω (node (j + 1)).1 (node (j + 1)).2 (node j).1 (node j).2) :
    Feasible (node n).1 (node n).2 (node 0).1 (node 0).2 ∧
      -(∑ j ∈ Finset.range n, cost (j + 1)) ≤
        centeredHeight J s ω (node n).1 (node n).2 (node 0).1 (node 0).2 := by
  induction n with
  | zero =>
    refine ⟨Feasible.refl _ _, ?_⟩
    simp [centeredHeight, height, TiltWindow.plane]
  | succ n ih =>
    obtain ⟨hf_tail, hc_tail⟩ := ih (fun j hj => hstep j (by omega))
    obtain ⟨hf_head, hc_head⟩ := hstep n (by omega)
    refine ⟨hf_head.trans hf_tail, ?_⟩
    rw [Finset.sum_range_succ]
    have hsup := centeredHeight_super J s hg hm hf_head hf_tail
    linarith

private theorem chain_super_end {b : Boundary} {r : Rule} (J : TiltWindow b r) (s : ℝ)
    {ω : Noise} (hg : Gradients b r ω) (hm : Marks b r ω)
    (node : ℕ → ℤ × ℤ) (cost : ℕ → ℝ) (n : ℕ)
    (hstep : ∀ j < n, Feasible (node j).1 (node j).2 (node (j + 1)).1 (node (j + 1)).2 ∧
      -cost (j + 1) ≤ centeredHeight J s ω (node j).1 (node j).2 (node (j + 1)).1 (node (j + 1)).2) :
    Feasible (node 0).1 (node 0).2 (node n).1 (node n).2 ∧
      -(∑ j ∈ Finset.range n, cost (j + 1)) ≤
        centeredHeight J s ω (node 0).1 (node 0).2 (node n).1 (node n).2 := by
  induction n with
  | zero =>
    refine ⟨Feasible.refl _ _, ?_⟩
    simp [centeredHeight, height, TiltWindow.plane]
  | succ n ih =>
    obtain ⟨hf_init, hc_init⟩ := ih (fun j hj => hstep j (by omega))
    obtain ⟨hf_last, hc_last⟩ := hstep n (by omega)
    refine ⟨hf_init.trans hf_last, ?_⟩
    rw [Finset.sum_range_succ]
    have hsup := centeredHeight_super J s hg hm hf_init hf_last
    linarith

/-! ## Section 5: Main simultaneous lower bound (`LAT10.box_lower`) -/

/-- Small-`m` regime (`C₀ m ≤ M_small`): finite union over all feasible pairs in `boxFinset`
using `LAT06.point_lower_excess_exp_tail` (covers all directions including both axes). -/
private theorem box_lower_small {b : Boundary} {r : Rule} (J : TiltWindow b r)
    {C₀_cr c_cr M_pl C₀ M_small C c : ℝ}
    (hC₀_cr_nn : 0 ≤ C₀_cr) (_hc_cr : 0 < c_cr) (hM_pl_nn : 0 ≤ M_pl)
    (hC₀ : 0 < C₀) (hM_small_pos : 0 < M_small) (hC_pos : 0 < C)
    (hC_det : (C₀_cr + 2 * M_pl) * M_small + 1 ≤ C)
    (hC_prob : ((M_small + 2) ^ 2) ^ 2 ≤ C)
    (hc_le : c ≤ c_cr)
    (hcrude : ∀ (e : Environment) (src : Site) (i j : ℕ) (t : ℝ), 0 ≤ t →
      (e.law : Measure Noise).real
          {ω | C₀_cr * ((i : ℝ) + (j : ℝ)) + t <
            max (J.shape (i : ℝ) (j : ℝ) - height r ω src (i + j) i) 0} ≤
        Real.exp (-c_cr * t))
    (hpl_bd : ∀ s ∈ Icc J.lo J.hi, ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      |J.plane s x y| ≤ M_pl * (x + y) ∧ |J.shape x y| ≤ M_pl * (x + y))
    {s : ℝ} (hs_mem : s ∈ Icc J.lo J.hi)
    (e : Environment) (k₀ w₀ m a c₀ : ℝ) (hm : 1 ≤ m) (ha : 1 ≤ a)
    (hWk_le : C₀ * m ≤ M_small) :
    (e.law : Measure Noise).real
        {ω | ∃ k i l j : ℤ,
          InBox (b.velocity s) k₀ w₀ (C₀ * m) (C₀ * m ^ (2 / 3 : ℝ)) k i ∧
          InBox (b.velocity s) k₀ w₀ (C₀ * m) (C₀ * m ^ (2 / 3 : ℝ)) l j ∧
          Feasible k i l j ∧
          c₀ * m ≤ (l : ℝ) - (k : ℝ) ∧
          centeredHeight J s ω k i l j < -C * a * m ^ (1 / 3 : ℝ)} ≤
      C * Real.exp (-c * a) := by
  let v : ℝ := b.velocity s
  let Wk : ℝ := C₀ * m
  let Ww : ℝ := C₀ * m ^ (2 / 3 : ℝ)
  have hm_pos : 0 < m := zero_lt_one.trans_le hm
  have hm13_ge1 : (1 : ℝ) ≤ m ^ (1 / 3 : ℝ) := Real.one_le_rpow hm (by norm_num)
  have hWk_pos : 0 < Wk := mul_pos hC₀ hm_pos
  have hWw_pos : 0 < Ww := mul_pos hC₀ (Real.rpow_pos_of_pos hm_pos _)
  have hWw_le : Ww ≤ M_small := by
    have hm23_le : m ^ (2 / 3 : ℝ) ≤ m := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hm (by norm_num : (2 / 3 : ℝ) ≤ 1)
    exact (mul_le_mul_of_nonneg_left hm23_le hC₀.le).trans hWk_le
  let Bad : Set Noise :=
    {ω | ∃ k i l j : ℤ,
      InBox v k₀ w₀ Wk Ww k i ∧ InBox v k₀ w₀ Wk Ww l j ∧
      Feasible k i l j ∧ c₀ * m ≤ (l : ℝ) - (k : ℝ) ∧
      centeredHeight J s ω k i l j < -C * a * m ^ (1 / 3 : ℝ)}
  change (e.law : Measure Noise).real Bad ≤ C * Real.exp (-c * a)
  let Vbox : Finset (ℤ × ℤ) := boxFinset v k₀ w₀ Wk Ww
  let EligiblePairs : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
    (Vbox ×ˢ Vbox).filter fun pq =>
      Feasible pq.1.1 pq.1.2 pq.2.1 pq.2.2 ∧ ((pq.2.1 - pq.1.1 : ℤ) : ℝ) ≤ M_small
  have hBad_sub : Bad ⊆ ⋃ pq ∈ EligiblePairs,
      {ω | centeredHeight J s ω pq.1.1 pq.1.2 pq.2.1 pq.2.2 < -C * a * m ^ (1 / 3 : ℝ)} := by
    intro ω hω
    rcases hω with ⟨k, i, l, j, hp_box, hq_box, hfeas, _, hlt⟩
    refine Set.mem_biUnion (x := ((k, i), (l, j))) ?_ hlt
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨mem_boxFinset_of_inBox hWk_pos.le hWw_pos.le hp_box,
       mem_boxFinset_of_inBox hWk_pos.le hWw_pos.le hq_box⟩, hfeas, ?_⟩
    have hlk : ((l - k : ℤ) : ℝ) ≤ Wk := by push_cast; linarith only [hp_box.1.1, hq_box.1.2]
    exact hlk.trans hWk_le
  have hpair_tail : ∀ pq ∈ EligiblePairs,
      (e.law : Measure Noise).real
        {ω | centeredHeight J s ω pq.1.1 pq.1.2 pq.2.1 pq.2.2 < -C * a * m ^ (1 / 3 : ℝ)} ≤
        Real.exp (-c_cr * a) := by
    intro pq hpq
    obtain ⟨_, hfeas, hlen⟩ := Finset.mem_filter.mp hpq
    let k := pq.1.1; let i := pq.1.2; let l := pq.2.1; let j := pq.2.2
    let dx : ℕ := (j - i).toNat
    let dy : ℕ := (l - j - (k - i)).toNat
    have h1a := hfeas.1; have h1b := hfeas.2
    have hdx_cast : (dx : ℝ) = ((j - i : ℤ) : ℝ) := by
      dsimp [dx]; exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ j - i)
    have hdy_cast : (dy : ℝ) = ((l - j - (k - i) : ℤ) : ℝ) := by
      dsimp [dy]; exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ l - j - (k - i))
    have hsum_nat : dx + dy = (l - k).toNat := by dsimp [dx, dy]; omega
    have hsum_cast : (dx : ℝ) + (dy : ℝ) = ((l - k : ℤ) : ℝ) := by
      rw [hdx_cast, hdy_cast]; push_cast; ring
    have hpl := hpl_bd s hs_mem (dx : ℝ) (dy : ℝ) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hdiff_le : J.plane s (dx : ℝ) (dy : ℝ) - J.shape (dx : ℝ) (dy : ℝ) ≤
        2 * M_pl * ((dx : ℝ) + (dy : ℝ)) := by
      linarith only [(abs_le.mp hpl.1).2, (abs_le.mp hpl.2).1]
    have hsub_ev :
        {ω | centeredHeight J s ω k i l j < -C * a * m ^ (1 / 3 : ℝ)} ⊆
        {ω | C₀_cr * ((dx : ℝ) + (dy : ℝ)) + a <
          max (J.shape (dx : ℝ) (dy : ℝ) - height r ω (i, k - i) (dx + dy) dx) 0} := by
      intro ω hω
      change centeredHeight J s ω k i l j < -C * a * m ^ (1 / 3 : ℝ) at hω
      unfold centeredHeight at hω
      rw [← hsum_nat, ← hdx_cast, ← hdy_cast] at hω
      change height r ω (i, k - i) (dx + dy) dx - J.plane s (dx : ℝ) (dy : ℝ) <
        -C * a * m ^ (1 / 3 : ℝ) at hω
      have hCam : ((C₀_cr + 2 * M_pl) * M_small + 1) * a ≤ C * a * m ^ (1 / 3 : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_right hC_det (by positivity : (0 : ℝ) ≤ a)
        have h2 := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ C * a) hm13_ge1
        exact h1.trans h2
      have hdet_ge : (C₀_cr + 2 * M_pl) * ((dx : ℝ) + (dy : ℝ)) + a ≤
          ((C₀_cr + 2 * M_pl) * M_small + 1) * a := by
        have hsum_le : (dx : ℝ) + (dy : ℝ) ≤ M_small := hsum_cast.le.trans hlen
        have h1 : (C₀_cr + 2 * M_pl) * ((dx : ℝ) + (dy : ℝ)) ≤ (C₀_cr + 2 * M_pl) * M_small :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
        have h2 : (C₀_cr + 2 * M_pl) * M_small ≤ (C₀_cr + 2 * M_pl) * M_small * a :=
          le_mul_of_one_le_right (by positivity) ha
        linarith only [h1, h2]
      exact lt_of_lt_of_le
        (show C₀_cr * ((dx : ℝ) + (dy : ℝ)) + a <
            J.shape (dx : ℝ) (dy : ℝ) - height r ω (i, k - i) (dx + dy) dx by
          linarith only [hω, hdiff_le, hCam, hdet_ge,
            show -C * a * m ^ (1 / 3 : ℝ) = -(C * a * m ^ (1 / 3 : ℝ)) by ring,
            show (C₀_cr + 2 * M_pl) * ((dx : ℝ) + (dy : ℝ)) =
              C₀_cr * ((dx : ℝ) + (dy : ℝ)) + 2 * M_pl * ((dx : ℝ) + (dy : ℝ)) by ring])
        (le_max_left _ _)
    exact (measureReal_mono hsub_ev (measure_ne_top _ _)).trans
      (hcrude e (i, k - i) dx dy a (by positivity))
  have hcard_el : (EligiblePairs.card : ℝ) ≤ ((M_small + 2) ^ 2) ^ 2 := by
    have h1 : EligiblePairs.card ≤ (Vbox ×ˢ Vbox).card := Finset.card_filter_le _ _
    have h2 : Vbox.card ≤ (Nat.floor Wk + 2) * (Nat.floor Ww + 2) := card_boxFinset_le v k₀ w₀ Wk Ww
    have hV_le : (Vbox.card : ℝ) ≤ (M_small + 2) ^ 2 := by
      have hflk : (Nat.floor Wk : ℝ) ≤ M_small := (Nat.floor_le hWk_pos.le).trans hWk_le
      have hflw : (Nat.floor Ww : ℝ) ≤ M_small := (Nat.floor_le hWw_pos.le).trans hWw_le
      have h2R : (Vbox.card : ℝ) ≤ ((Nat.floor Wk + 2 : ℕ) : ℝ) * ((Nat.floor Ww + 2 : ℕ) : ℝ) := by
        exact_mod_cast h2
      refine h2R.trans ?_
      rw [sq]; push_cast
      exact mul_le_mul (by linarith only [hflk]) (by linarith only [hflw]) (by positivity) (by positivity)
    have h1R : (EligiblePairs.card : ℝ) ≤ (Vbox.card : ℝ) * (Vbox.card : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).mpr h1
      simpa only [Finset.card_product, Nat.cast_mul] using this
    refine h1R.trans ?_
    rw [sq]
    exact mul_le_mul hV_le hV_le (Nat.cast_nonneg _) (by positivity)
  have hexp_c : Real.exp (-c_cr * a) ≤ Real.exp (-c * a) :=
    Real.exp_le_exp.mpr (by nlinarith only [ha, hc_le])
  calc
    (e.law : Measure Noise).real Bad
      ≤ (e.law : Measure Noise).real (⋃ pq ∈ EligiblePairs,
          {ω | centeredHeight J s ω pq.1.1 pq.1.2 pq.2.1 pq.2.2 < -C * a * m ^ (1 / 3 : ℝ)}) :=
        measureReal_mono hBad_sub (measure_ne_top _ _)
    _ ≤ ∑ pq ∈ EligiblePairs, (e.law : Measure Noise).real
          {ω | centeredHeight J s ω pq.1.1 pq.1.2 pq.2.1 pq.2.2 < -C * a * m ^ (1 / 3 : ℝ)} :=
        measureReal_biUnion_finset_le EligiblePairs _
    _ ≤ ∑ _pq ∈ EligiblePairs, Real.exp (-c_cr * a) := Finset.sum_le_sum hpair_tail
    _ = (EligiblePairs.card : ℝ) * Real.exp (-c_cr * a) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((M_small + 2) ^ 2) ^ 2 * Real.exp (-c * a) :=
        mul_le_mul hcard_el hexp_c (Real.exp_pos _).le (by positivity)
    _ ≤ C * Real.exp (-c * a) := mul_le_mul_of_nonneg_right hC_prob (Real.exp_pos _).le

private theorem dyadic_parent_target_diff {Ww : ℝ} (hWw : 0 < Ww) (j u : ℕ) :
    |((u / 2 : ℕ) : ℝ) * (Ww / (2 : ℝ) ^ j) - (u : ℝ) * (Ww / (2 : ℝ) ^ (j + 1))| ≤
      Ww / (2 : ℝ) ^ (j + 1) := by
  have h2eq : Ww / (2 : ℝ) ^ j = 2 * (Ww / (2 : ℝ) ^ (j + 1)) := by rw [pow_succ]; ring
  rw [h2eq]
  have hdiff : ((u / 2 : ℕ) : ℝ) * (2 * (Ww / (2 : ℝ) ^ (j + 1))) -
      (u : ℝ) * (Ww / (2 : ℝ) ^ (j + 1)) =
      (2 * ((u / 2 : ℕ) : ℝ) - (u : ℝ)) * (Ww / (2 : ℝ) ^ (j + 1)) := by ring
  rw [hdiff, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ Ww / (2 : ℝ) ^ (j + 1) by positivity)]
  have hle1 : |2 * ((u / 2 : ℕ) : ℝ) - (u : ℝ)| ≤ 1 := by
    have ha1 : 2 * ((u / 2 : ℕ) : ℝ) ≤ (u : ℝ) := by exact_mod_cast (by omega : 2 * (u / 2) ≤ u)
    have ha2 : (u : ℝ) ≤ 2 * ((u / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : u ≤ 2 * (u / 2) + 1)
    rw [abs_le]; constructor <;> linarith only [ha1, ha2]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hle1 (by positivity : (0 : ℝ) ≤ Ww / (2 : ℝ) ^ (j + 1))

private theorem dyadic_box_card_bound {v k₀ w₀ c₀ C₀ m C_term_k C_term_w : ℝ} {B Jstar : ℕ}
    (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hm : 1 ≤ m) (hB_pos : 1 ≤ B)
    (hC_term_k_def : C_term_k = 64 * C₀ / c₀ + 2)
    (hC_term_w_def : C_term_w = C₀ * (64 / c₀) ^ (2 / 3 : ℝ) + 2)
    (hb0_hi : c₀ * m < 64 * ((B : ℝ) * (2 : ℝ) ^ Jstar)) :
    ((boxFinset v k₀ w₀ (C₀ * m) (C₀ * m ^ (2 / 3 : ℝ))).card : ℝ) ≤
      ((C_term_k * (B : ℝ)) * (C_term_w * (B : ℝ))) * (4 : ℝ) ^ Jstar := by
  have hm_pos : 0 < m := zero_lt_one.trans_le hm
  have hWk_pos : 0 < C₀ * m := mul_pos hC₀ hm_pos
  have hWw_pos : 0 < C₀ * m ^ (2 / 3 : ℝ) := mul_pos hC₀ (Real.rpow_pos_of_pos hm_pos _)
  have hC_term_k_pos : 0 < C_term_k := by rw [hC_term_k_def]; positivity
  have hcardR : ((boxFinset v k₀ w₀ (C₀ * m) (C₀ * m ^ (2 / 3 : ℝ))).card : ℝ) ≤
      ((Nat.floor (C₀ * m) + 2 : ℕ) : ℝ) * ((Nat.floor (C₀ * m ^ (2 / 3 : ℝ)) + 2 : ℕ) : ℝ) := by
    exact_mod_cast card_boxFinset_le v k₀ w₀ (C₀ * m) (C₀ * m ^ (2 / 3 : ℝ))
  have hB2_ge1 : (1 : ℝ) ≤ (B : ℝ) * (2 : ℝ) ^ Jstar :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hB_pos) (one_le_pow₀ (by norm_num))
  have h1 : ((Nat.floor (C₀ * m) + 2 : ℕ) : ℝ) ≤ C_term_k * (B : ℝ) * (2 : ℝ) ^ Jstar := by
    have hfl : (Nat.floor (C₀ * m) : ℝ) ≤ C₀ * m := Nat.floor_le hWk_pos.le
    have hWk_le : C₀ * m ≤ (64 * C₀ / c₀) * ((B : ℝ) * (2 : ℝ) ^ Jstar) := by
      have h2 : C₀ * (c₀ * m) ≤ C₀ * (64 * ((B : ℝ) * (2 : ℝ) ^ Jstar)) :=
        mul_le_mul_of_nonneg_left hb0_hi.le hC₀.le
      have heq : (64 * C₀ / c₀) * ((B : ℝ) * (2 : ℝ) ^ Jstar) =
          C₀ * (64 * ((B : ℝ) * (2 : ℝ) ^ Jstar)) / c₀ := by ring
      rw [heq, le_div_iff₀ hc₀]
      linarith only [h2, show C₀ * m * c₀ = C₀ * (c₀ * m) by ring]
    rw [hC_term_k_def]; push_cast; linarith only [hfl, hWk_le, hB2_ge1]
  have h2 : ((Nat.floor (C₀ * m ^ (2 / 3 : ℝ)) + 2 : ℕ) : ℝ) ≤ C_term_w * (B : ℝ) * (2 : ℝ) ^ Jstar := by
    have hfl : (Nat.floor (C₀ * m ^ (2 / 3 : ℝ)) : ℝ) ≤ C₀ * m ^ (2 / 3 : ℝ) := Nat.floor_le hWw_pos.le
    have hm_le : m ≤ (64 / c₀) * ((B : ℝ) * (2 : ℝ) ^ Jstar) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc₀]; linarith only [hb0_hi]
    have hWw_le : C₀ * m ^ (2 / 3 : ℝ) ≤ C₀ * (64 / c₀) ^ (2 / 3 : ℝ) * ((B : ℝ) * (2 : ℝ) ^ Jstar) := by
      have hm23 : m ^ (2 / 3 : ℝ) ≤ (64 / c₀) ^ (2 / 3 : ℝ) * ((B : ℝ) * (2 : ℝ) ^ Jstar) ^ (2 / 3 : ℝ) := by
        calc
          m ^ (2 / 3 : ℝ) ≤ ((64 / c₀) * ((B : ℝ) * (2 : ℝ) ^ Jstar)) ^ (2 / 3 : ℝ) :=
            Real.rpow_le_rpow hm_pos.le hm_le (by norm_num)
          _ = (64 / c₀) ^ (2 / 3 : ℝ) * ((B : ℝ) * (2 : ℝ) ^ Jstar) ^ (2 / 3 : ℝ) :=
            Real.mul_rpow (by positivity) (by positivity)
      have hrpow_le : ((B : ℝ) * (2 : ℝ) ^ Jstar) ^ (2 / 3 : ℝ) ≤ (B : ℝ) * (2 : ℝ) ^ Jstar := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hB2_ge1 (by norm_num : (2 / 3 : ℝ) ≤ 1)
      have hmul := hm23.trans (mul_le_mul_of_nonneg_left hrpow_le (by positivity))
      exact (mul_le_mul_of_nonneg_left hmul hC₀.le).trans_eq (by ring)
    rw [hC_term_w_def]; push_cast; linarith only [hfl, hWw_le, hB2_ge1]
  have hprod := hcardR.trans (mul_le_mul h1 h2 (Nat.cast_nonneg _)
    (mul_nonneg (mul_nonneg hC_term_k_pos.le (Nat.cast_nonneg _)) (pow_nonneg (by norm_num) _)))
  have h4 : (2 : ℝ) ^ Jstar * (2 : ℝ) ^ Jstar = (4 : ℝ) ^ Jstar := by rw [← mul_pow]; norm_num
  refine hprod.trans_eq ?_
  rw [← h4]; ring

private theorem dyadic_prob_geom_sum {a : ℝ} (ha : 1 ≤ a) (Jstar : ℕ) :
    ∑ r ∈ Finset.range (Jstar + 1), (4 : ℝ) ^ r * Real.exp (-(20 * a * (6 / 5 : ℝ) ^ r)) ≤
      5 * Real.exp (-20 * a) := by
  have h4e4 : 4 * Real.exp (-4) ≤ 4 / 5 := by
    have h5 : (5 : ℝ) ≤ Real.exp 4 := by linarith only [Real.add_one_le_exp (4 : ℝ)]
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h5
  have hterm : ∀ r ∈ Finset.range (Jstar + 1),
      (4 : ℝ) ^ r * Real.exp (-(20 * a * (6 / 5 : ℝ) ^ r)) ≤ Real.exp (-20 * a) * (4 / 5 : ℝ) ^ r := by
    intro r _
    have hp_lo : 20 * a + 4 * (r : ℝ) ≤ 20 * a * (6 / 5 : ℝ) ^ r := by
      have h1 : 20 * a * (1 + (r : ℝ) / 5) ≤ 20 * a * (6 / 5 : ℝ) ^ r :=
        mul_le_mul_of_nonneg_left (bernoulli_six_fifths r) (by positivity)
      have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      nlinarith only [h1, ha, hr]
    have h1 : Real.exp (-(20 * a * (6 / 5 : ℝ) ^ r)) ≤ Real.exp (-(20 * a + 4 * (r : ℝ))) :=
      Real.exp_le_exp.mpr (by linarith only [hp_lo])
    have h2 : Real.exp (-(20 * a + 4 * (r : ℝ))) = Real.exp (-20 * a) * (Real.exp (-4)) ^ r := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    have h3 : (4 : ℝ) ^ r * (Real.exp (-4)) ^ r ≤ (4 / 5 : ℝ) ^ r := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) h4e4 r
    calc
      (4 : ℝ) ^ r * Real.exp (-(20 * a * (6 / 5 : ℝ) ^ r))
        ≤ (4 : ℝ) ^ r * (Real.exp (-20 * a) * (Real.exp (-4)) ^ r) :=
          mul_le_mul_of_nonneg_left (h1.trans_eq h2) (by positivity)
      _ = Real.exp (-20 * a) * ((4 : ℝ) ^ r * (Real.exp (-4)) ^ r) := by ring
      _ ≤ Real.exp (-20 * a) * (4 / 5 : ℝ) ^ r :=
          mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  have hgs := geom_sum_le_inv (by norm_num : (0 : ℝ) ≤ 4 / 5) (by norm_num : (4 / 5 : ℝ) < 1) (Jstar + 1)
  norm_num at hgs
  nlinarith only [hgs, Real.exp_pos (-20 * a)]

/-- Large-`m` dyadic multi-scale chaining regime (`32 * B ≤ c₀ * m`). -/
private theorem box_lower_large {b : Boundary} {r : Rule} (J : TiltWindow b r)
    {K K₀ : Set ℝ} (hK_sub : K ⊆ Ioo (b.velocity J.hi) (b.velocity J.lo))
    {δ C_pt C_tan c₀ C₀ C_w C_gap r_cost C_term_k C_term_w C_prob_scale C c : ℝ}
    {B K_time : ℕ}
    (hδ : 0 < δ) (hC_pt : 0 < C_pt) (hC_tan : 0 < C_tan) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (hC_w_def : C_w = C₀ * (64 / c₀) ^ (2 / 3 : ℝ) + 1)
    (hC_gap_3 : 3 ≤ C_gap) (hC_gap_rat : 64 * C₀ / c₀ ≤ C_gap)
    (hB_pos : 1 ≤ B) (hB_dir : C_w / (B : ℝ) ^ (1 / 3 : ℝ) ≤ δ)
    (hr_cost_def : r_cost = (6 / 5 : ℝ) * (2 : ℝ) ^ (-(1 / 3 : ℝ)))
    (hr_cost_lt1 : r_cost < 1)
    (hK_time_def : K_time = Nat.ceil (64 * C₀ / c₀) + 2)
    (hC_term_k_def : C_term_k = 64 * C₀ / c₀ + 2)
    (hC_term_w_def : C_term_w = C₀ * (64 / c₀) ^ (2 / 3 : ℝ) + 2)
    (hC_prob_scale_def : C_prob_scale =
      ((K_time + 1 : ℕ) : ℝ) ^ 2 * 4 + 4 * ((K_time + 1 : ℕ) : ℝ) +
        2 * (C_term_k * (B : ℝ)) * (C_term_w * (B : ℝ)))
    (hC_det : 80 * (Real.exp 1 * C_pt * C_gap ^ (1 / 3 : ℝ) + C_tan * C_w ^ 2) *
      (c₀ / 32) ^ (1 / 3 : ℝ) / (1 - r_cost) ≤ C)
    (hC_prob : 5 * C_prob_scale ≤ C) (hC_pos : 0 < C) (hc_le : c ≤ 20)
    (hsep : ∀ v ∈ K₀, ∀ ρ : ℝ, |ρ - v| ≤ δ → ρ ∈ K)
    (hpt : ∀ (e : Environment) (src : Site) (i j : ℕ), 1 ≤ i + j →
      (i : ℝ) / ((i : ℝ) + (j : ℝ)) ∈ K →
      ∀ p : ℝ, 1 ≤ p →
        Integrable (fun ω => |height r ω src (i + j) i - J.shape (i : ℝ) (j : ℝ)| ^ p)
          (e.law : Measure Noise) ∧
        (∫ ω, |height r ω src (i + j) i - J.shape (i : ℝ) (j : ℝ)| ^ p ∂(e.law : Measure Noise)) ^ (1 / p) ≤
          C_pt * p * ((i : ℝ) + (j : ℝ)) ^ (1 / 3 : ℝ))
    (htan : ∀ x i n : ℝ, 0 < n →
      |J.shape i (n - i) - J.plane (J.tilt x) i (n - i)| ≤ C_tan * (i - x * n) ^ 2 / n)
    {s : ℝ} (hs_mem : s ∈ Icc J.lo J.hi) (hs_K₀ : b.velocity s ∈ K₀)
    (e : Environment) (k₀ w₀ m a : ℝ) (hm : 1 ≤ m) (ha : 1 ≤ a)
    (hlarge : 32 * (B : ℝ) ≤ c₀ * m) :
    (e.law : Measure Noise).real
        {ω | ∃ k i l j : ℤ,
          InBox (b.velocity s) k₀ w₀ (C₀ * m) (C₀ * m ^ (2 / 3 : ℝ)) k i ∧
          InBox (b.velocity s) k₀ w₀ (C₀ * m) (C₀ * m ^ (2 / 3 : ℝ)) l j ∧
          Feasible k i l j ∧
          c₀ * m ≤ (l : ℝ) - (k : ℝ) ∧
          centeredHeight J s ω k i l j < -C * a * m ^ (1 / 3 : ℝ)} ≤
      C * Real.exp (-c * a) := by
  have hC_w_pos : 0 < C_w := by rw [hC_w_def]; positivity
  have hC_gap_ge1 : 1 ≤ C_gap := by linarith only [hC_gap_3]
  have hr_cost_pos : 0 < r_cost := by rw [hr_cost_def]; positivity
  have hC_term_k_pos : 0 < C_term_k := by rw [hC_term_k_def]; positivity
  have hC_term_w_pos : 0 < C_term_w := by rw [hC_term_w_def]; positivity
  have hC_prob_scale_pos : 0 < C_prob_scale := by rw [hC_prob_scale_def]; positivity
  let C_link : ℝ := Real.exp 1 * C_pt * C_gap ^ (1 / 3 : ℝ) + C_tan * C_w ^ 2
  have hC_link_pos : 0 < C_link := by dsimp [C_link]; positivity
  let v : ℝ := b.velocity s
  let Wk : ℝ := C₀ * m
  let Ww : ℝ := C₀ * m ^ (2 / 3 : ℝ)
  have hm_pos : 0 < m := zero_lt_one.trans_le hm
  have hWk_pos : 0 < Wk := mul_pos hC₀ hm_pos
  have hWw_pos : 0 < Ww := mul_pos hC₀ (Real.rpow_pos_of_pos hm_pos _)
  let Bad : Set Noise :=
    {ω | ∃ k i l j : ℤ,
      InBox v k₀ w₀ Wk Ww k i ∧ InBox v k₀ w₀ Wk Ww l j ∧
      Feasible k i l j ∧ c₀ * m ≤ (l : ℝ) - (k : ℝ) ∧
      centeredHeight J s ω k i l j < -C * a * m ^ (1 / 3 : ℝ)}
  change (e.law : Measure Noise).real Bad ≤ C * Real.exp (-c * a)
  obtain ⟨Jstar, hJ_lo, hJ_hi⟩ := exists_max_dyadic
    (mul_pos (by norm_num : (0 : ℝ) < 32) (Nat.cast_pos.mpr (by omega : 0 < B))) hlarge
  let bScale : ℕ → ℕ := fun r => B * 2 ^ (Jstar - r)
  have hbScale_ge_B : ∀ r, B ≤ bScale r := fun r => Nat.le_mul_of_pos_right B (by positivity)
  have hbScale_step : ∀ j < Jstar, bScale j = 2 * bScale (j + 1) := fun j hj => by
    dsimp [bScale]
    have hsub : Jstar - j = (Jstar - (j + 1)) + 1 := by omega
    rw [hsub, pow_succ]; ring
  have hb0_lo : 32 * (bScale 0 : ℝ) ≤ c₀ * m := by
    dsimp [bScale]; push_cast; linarith only [hJ_lo]
  have hb0_hi : c₀ * m < 64 * (bScale 0 : ℝ) := by
    dsimp [bScale]; rw [pow_succ] at hJ_hi; push_cast; linarith only [hJ_hi]
  have hbScale_rpow : ∀ r ≤ Jstar,
      (bScale r : ℝ) ^ (1 / 3 : ℝ) = (bScale 0 : ℝ) ^ (1 / 3 : ℝ) * ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ r := by
    intro r hr
    have hmul : (bScale r : ℝ) * (2 : ℝ) ^ r = (bScale 0 : ℝ) := by
      dsimp [bScale]; push_cast; rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hr]
    have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
    have hbr_eq : (bScale r : ℝ) = (bScale 0 : ℝ) * ((2 : ℝ) ^ (-(1 : ℝ))) ^ r := by
      rw [← hmul, Real.rpow_neg_one, inv_pow, mul_inv_cancel_right₀ h2r_pos.ne']
    rw [hbr_eq, Real.mul_rpow (Nat.cast_nonneg _) (by positivity)]
    congr 1
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 : ℝ))) r,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 3 : ℝ))) r,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; ring
  have hΔ_le : ∀ r ≤ Jstar, Ww / (2 : ℝ) ^ r + 1 ≤ C_w * (bScale r : ℝ) ^ (2 / 3 : ℝ) := by
    intro r hr
    have hm_le_b0 : m ≤ (64 / c₀) * (bScale 0 : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc₀]; linarith only [hb0_hi]
    have hm23 : m ^ (2 / 3 : ℝ) ≤ (64 / c₀) ^ (2 / 3 : ℝ) * (bScale 0 : ℝ) ^ (2 / 3 : ℝ) := by
      calc
        m ^ (2 / 3 : ℝ) ≤ ((64 / c₀) * (bScale 0 : ℝ)) ^ (2 / 3 : ℝ) :=
          Real.rpow_le_rpow hm_pos.le hm_le_b0 (by norm_num)
        _ = (64 / c₀) ^ (2 / 3 : ℝ) * (bScale 0 : ℝ) ^ (2 / 3 : ℝ) :=
          Real.mul_rpow (by positivity) (Nat.cast_nonneg _)
    have hb0_eq : (bScale 0 : ℝ) = (bScale r : ℝ) * (2 : ℝ) ^ r := by
      dsimp [bScale]; push_cast; rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hr]
    have hb023 : (bScale 0 : ℝ) ^ (2 / 3 : ℝ) / (2 : ℝ) ^ r ≤ (bScale r : ℝ) ^ (2 / 3 : ℝ) := by
      rw [hb0_eq, Real.mul_rpow (Nat.cast_nonneg _) (by positivity), mul_div_assoc]
      have h2le : ((2 : ℝ) ^ r) ^ (2 / 3 : ℝ) / (2 : ℝ) ^ r ≤ 1 := by
        rw [div_le_one (by positivity)]
        have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le h2ge1 (by norm_num : (2 / 3 : ℝ) ≤ 1)
      exact mul_le_of_le_one_right (Real.rpow_nonneg (Nat.cast_nonneg _) _) h2le
    have h1_le_br : (1 : ℝ) ≤ (bScale r : ℝ) ^ (2 / 3 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast (show 1 ≤ bScale r by have := hbScale_ge_B r; omega)) (by norm_num)
    have hterm1 : Ww / (2 : ℝ) ^ r ≤ C₀ * (64 / c₀) ^ (2 / 3 : ℝ) * (bScale r : ℝ) ^ (2 / 3 : ℝ) := by
      dsimp [Ww]
      calc
        C₀ * m ^ (2 / 3 : ℝ) / (2 : ℝ) ^ r
          ≤ C₀ * ((64 / c₀) ^ (2 / 3 : ℝ) * (bScale 0 : ℝ) ^ (2 / 3 : ℝ)) / (2 : ℝ) ^ r :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm23 hC₀.le) (by positivity)
        _ = C₀ * (64 / c₀) ^ (2 / 3 : ℝ) * ((bScale 0 : ℝ) ^ (2 / 3 : ℝ) / (2 : ℝ) ^ r) := by ring
        _ ≤ C₀ * (64 / c₀) ^ (2 / 3 : ℝ) * (bScale r : ℝ) ^ (2 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_left hb023 (by positivity)
    rw [hC_w_def]; linarith only [hterm1, h1_le_br]
  let pOrd : ℕ → ℝ := fun r => 20 * a * (6 / 5 : ℝ) ^ r
  have hpOrd_ge1 : ∀ r, 1 ≤ pOrd r := fun r => by
    dsimp [pOrd]
    have h1 : (1 : ℝ) ≤ (6 / 5 : ℝ) ^ r := one_le_pow₀ (by norm_num)
    nlinarith only [ha, h1]
  let linkCost : ℕ → ℝ := fun r => C_link * pOrd r * (bScale r : ℝ) ^ (1 / 3 : ℝ)
  let startLayer : ℕ → ℤ → ℤ := fun r q => (bScale r : ℤ) * q + 3 * (bScale r : ℤ)
  let endLayer : ℕ → ℤ → ℤ := fun r q => (bScale r : ℤ) * q - 2 * (bScale r : ℤ)
  let approxStation : ℕ → ℤ → ℕ → ℤ := fun r κ u =>
    ⌊w₀ + (u : ℝ) * (Ww / (2 : ℝ) ^ r) + v * (κ : ℝ)⌋
  let startNode : ℕ → ℤ → ℕ → ℤ × ℤ := fun r q u =>
    (startLayer r q, approxStation r (startLayer r q) u)
  let endNode : ℕ → ℤ → ℕ → ℤ × ℤ := fun r q u =>
    (endLayer r q, approxStation r (endLayer r q) u)
  let spaceIdx : ℕ → ℝ → ℕ := fun r w =>
    min (2 ^ r) (Nat.floor (((w - w₀) / Ww) * (2 : ℝ) ^ r))
  have happrox_pos : ∀ r κ u,
      |movingPos v κ (approxStation r κ u) - (w₀ + (u : ℝ) * (Ww / (2 : ℝ) ^ r))| ≤ 1 ∧
      movingPos v κ (approxStation r κ u) ≤ w₀ + (u : ℝ) * (Ww / (2 : ℝ) ^ r) ∧
      w₀ + (u : ℝ) * (Ww / (2 : ℝ) ^ r) - 1 < movingPos v κ (approxStation r κ u) := by
    intro r κ u
    unfold movingPos approxStation
    have h1 := Int.floor_le (w₀ + (u : ℝ) * (Ww / (2 : ℝ) ^ r) + v * (κ : ℝ))
    have h2 := Int.lt_floor_add_one (w₀ + (u : ℝ) * (Ww / (2 : ℝ) ^ r) + v * (κ : ℝ))
    exact ⟨abs_le.mpr ⟨by linarith only [h2], by linarith only [h1]⟩,
      by linarith only [h1], by linarith only [h2]⟩
  have hcell_err : ∀ r, ∀ w ∈ Icc w₀ (w₀ + Ww),
      |w - (w₀ + (spaceIdx r w : ℝ) * (Ww / (2 : ℝ) ^ r))| ≤ Ww / (2 : ℝ) ^ r ∧
      spaceIdx r w ≤ 2 ^ r := by
    intro r w hw
    refine ⟨?_, min_le_left _ _⟩
    let t : ℝ := (w - w₀) / Ww
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hw.1) hWw_pos.le
    have ht1 : t ≤ 1 := (div_le_one hWw_pos).mpr (by linarith only [hw.2])
    have h2r : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
    by_cases hteq : t = 1
    · have hw_eq : w = w₀ + Ww := by
        have := (div_eq_one_iff_eq hWw_pos.ne').mp hteq; linarith only [this]
      have hidx : spaceIdx r w = 2 ^ r := by
        dsimp [spaceIdx]
        rw [show (w - w₀) / Ww = 1 from hteq, one_mul,
          show (2 : ℝ) ^ r = ((2 ^ r : ℕ) : ℝ) by push_cast; rfl,
          Nat.floor_natCast, min_self]
      rw [hidx, hw_eq]
      have hmul : ((2 ^ r : ℕ) : ℝ) * (Ww / (2 : ℝ) ^ r) = Ww := by
        push_cast; field_simp [h2r.ne']
      rw [hmul, sub_self, abs_zero]
      exact div_nonneg hWw_pos.le h2r.le
    · have ht_lt : t < 1 := lt_of_le_of_ne ht1 hteq
      have hfl_lt : Nat.floor (t * (2 : ℝ) ^ r) < 2 ^ r := by
        refine (Nat.floor_lt (mul_nonneg ht0 h2r.le)).mpr ?_
        push_cast; nlinarith only [ht_lt, h2r]
      have hidx : spaceIdx r w = Nat.floor (t * (2 : ℝ) ^ r) := min_eq_right hfl_lt.le
      rw [hidx]
      have h1 : (Nat.floor (t * (2 : ℝ) ^ r) : ℝ) ≤ t * (2 : ℝ) ^ r :=
        Nat.floor_le (mul_nonneg ht0 h2r.le)
      have h2 : t * (2 : ℝ) ^ r < (Nat.floor (t * (2 : ℝ) ^ r) : ℝ) + 1 :=
        Nat.lt_floor_add_one (t * (2 : ℝ) ^ r)
      have hsub : w - w₀ = t * (2 : ℝ) ^ r * (Ww / (2 : ℝ) ^ r) := by
        dsimp [t]; field_simp [hWw_pos.ne', h2r.ne']
      rw [abs_le]
      have hlo : (Nat.floor (t * (2 : ℝ) ^ r) : ℝ) * (Ww / (2 : ℝ) ^ r) ≤ w - w₀ := by
        rw [hsub]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
      have hhi : w - w₀ ≤ ((Nat.floor (t * (2 : ℝ) ^ r) : ℝ) + 1) * (Ww / (2 : ℝ) ^ r) := by
        rw [hsub]; exact mul_le_mul_of_nonneg_right h2.le (by positivity)
      constructor <;> linarith only [hlo, hhi]
  let qMin : ℕ → ℤ := fun r => ⌊k₀⌋ / (bScale r : ℤ)
  let Qset : ℕ → Finset ℤ := fun r => Finset.Icc (qMin r) (qMin r + ((K_time * 2 ^ r : ℕ) : ℤ))
  let Uset : ℕ → Finset ℕ := fun r => Finset.range (2 ^ r + 1)
  let Vbox : Finset (ℤ × ℤ) := boxFinset v k₀ w₀ Wk Ww
  have hq_mem : ∀ r ≤ Jstar, ∀ k : ℤ, (k : ℝ) ∈ Icc k₀ (k₀ + Wk) → k / (bScale r : ℤ) ∈ Qset r := by
    intro r hr k hk
    have hbr_posZ : (0 : ℤ) < (bScale r : ℤ) := by
      exact_mod_cast (show 0 < bScale r by have := hbScale_ge_B r; omega)
    have hfl_le : ⌊k₀⌋ ≤ k := by exact_mod_cast (Int.floor_le k₀).trans hk.1
    dsimp [Qset]
    rw [Finset.mem_Icc]
    refine ⟨Int.ediv_le_ediv hbr_posZ hfl_le, ?_⟩
    have hdiv0 := Int.mul_ediv_add_emod ⌊k₀⌋ (bScale r : ℤ)
    have hmod0 : ⌊k₀⌋ % (bScale r : ℤ) < (bScale r : ℤ) := Int.emod_lt_of_pos _ hbr_posZ
    have hk0_lt : k₀ < ((qMin r + 1) * (bScale r : ℤ) : ℤ) + 1 := by
      have hfl := Int.lt_floor_add_one k₀
      have hltZ : (⌊k₀⌋ : ℤ) < (qMin r + 1) * (bScale r : ℤ) := by
        dsimp [qMin]; linarith only [hdiv0, hmod0]
      have hltR : (⌊k₀⌋ : ℝ) < ((qMin r + 1) * (bScale r : ℤ) : ℤ) := by exact_mod_cast hltZ
      linarith only [hfl, hltR]
    have hWk_lt : Wk < (Nat.ceil (64 * C₀ / c₀) : ℝ) * (2 : ℝ) ^ r * (bScale r : ℝ) := by
      have hb0_eq : (bScale 0 : ℝ) = (2 : ℝ) ^ r * (bScale r : ℝ) := by
        dsimp [bScale]; push_cast
        rw [mul_comm ((2 : ℝ) ^ r), mul_assoc, ← pow_add, Nat.sub_add_cancel hr]
      have h1 : Wk < (64 * C₀ / c₀) * (bScale 0 : ℝ) := by
        dsimp [Wk]
        have h2 : C₀ * (c₀ * m) < C₀ * (64 * (bScale 0 : ℝ)) := mul_lt_mul_of_pos_left hb0_hi hC₀
        have : (64 * C₀ / c₀) * (bScale 0 : ℝ) = C₀ * (64 * (bScale 0 : ℝ)) / c₀ := by ring
        rw [this, lt_div_iff₀ hc₀]
        linarith only [h2, show C₀ * m * c₀ = C₀ * (c₀ * m) by ring]
      have h2 : (64 * C₀ / c₀) * (bScale 0 : ℝ) ≤
          (Nat.ceil (64 * C₀ / c₀) : ℝ) * (bScale 0 : ℝ) :=
        mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _)
      have h3 : Wk < (Nat.ceil (64 * C₀ / c₀) : ℝ) * (bScale 0 : ℝ) := lt_of_lt_of_le h1 h2
      rw [hb0_eq, ← mul_assoc] at h3
      exact h3
    have h1_le_br : (1 : ℝ) ≤ (bScale r : ℝ) := by
      exact_mod_cast (show 1 ≤ bScale r by have := hbScale_ge_B r; omega)
    have h1_le_2r : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
    have hk_lt_R : (k : ℝ) < ((qMin r + ((K_time * 2 ^ r : ℕ) : ℤ) + 1) * (bScale r : ℤ) : ℤ) := by
      have h1 : (bScale r : ℝ) + 1 ≤ 2 * (2 : ℝ) ^ r * (bScale r : ℝ) + (bScale r : ℝ) := by
        nlinarith only [h1_le_br, h1_le_2r]
      have hK_eq : (((qMin r + ((K_time * 2 ^ r : ℕ) : ℤ) + 1) * (bScale r : ℤ) : ℤ) : ℝ) =
          (qMin r : ℝ) * (bScale r : ℝ) + (Nat.ceil (64 * C₀ / c₀) : ℝ) * (2 : ℝ) ^ r * (bScale r : ℝ) +
            2 * (2 : ℝ) ^ r * (bScale r : ℝ) + (bScale r : ℝ) := by
        rw [hK_time_def]; push_cast; ring
      have hk0_lt' : k₀ < (qMin r : ℝ) * (bScale r : ℝ) + (bScale r : ℝ) + 1 := by
        push_cast at hk0_lt; linarith only [hk0_lt]
      rw [hK_eq]
      linarith only [hk.2, hk0_lt', hWk_lt, h1]
    have hk_lt_Z : k < (qMin r + ((K_time * 2 ^ r : ℕ) : ℤ) + 1) * (bScale r : ℤ) := by
      exact_mod_cast hk_lt_R
    have hdivk := Int.mul_ediv_add_emod k (bScale r : ℤ)
    have hmodk : 0 ≤ k % (bScale r : ℤ) := Int.emod_nonneg k hbr_posZ.ne'
    by_contra hgt
    have hge : qMin r + ((K_time * 2 ^ r : ℕ) : ℤ) + 1 ≤ k / (bScale r : ℤ) := by
      push_cast; omega
    nlinarith only [hk_lt_Z, hdivk, hmodk, hbr_posZ, hge]
  let badLink : ℕ → ℤ × ℤ → ℤ × ℤ → Set Noise := fun r p q =>
    {ω | centeredHeight J s ω p.1 p.2 q.1 q.2 < -linkCost r}
  let CentralPairs : Finset ((ℤ × ℕ) × (ℤ × ℕ)) :=
    ((Qset 0 ×ˢ Uset 0) ×ˢ (Qset 0 ×ˢ Uset 0)).filter fun x =>
      (bScale 0 : ℤ) ≤ endLayer 0 x.2.1 - startLayer 0 x.1.1 ∧
      ((endLayer 0 x.2.1 - startLayer 0 x.1.1 : ℤ) : ℝ) ≤ C_gap * (bScale 0 : ℝ)
  let E_central : Set Noise :=
    ⋃ x ∈ CentralPairs, badLink 0 (startNode 0 x.1.1 x.1.2) (endNode 0 x.2.1 x.2.2)
  let E_start (j : ℕ) : Set Noise :=
    ⋃ x ∈ (Qset (j + 1) ×ˢ Uset (j + 1)),
      badLink (j + 1) (startNode (j + 1) x.1 x.2) (startNode j (x.1 / 2) (x.2 / 2))
  let E_end (j : ℕ) : Set Noise :=
    ⋃ x ∈ (Qset (j + 1) ×ˢ Uset (j + 1)),
      badLink (j + 1) (endNode j (x.1 / 2) (x.2 / 2)) (endNode (j + 1) x.1 x.2)
  let VboxIn : Finset (ℤ × ℤ) := Vbox.filter fun p => InBox v k₀ w₀ Wk Ww p.1 p.2
  have hVboxIn_card : VboxIn.card ≤ Vbox.card := Finset.card_filter_le _ _
  let E_term_start : Set Noise :=
    ⋃ p ∈ VboxIn,
      badLink Jstar p (startNode Jstar (p.1 / (bScale Jstar : ℤ)) (spaceIdx Jstar (movingPos v p.1 p.2)))
  let E_term_end : Set Noise :=
    ⋃ p ∈ VboxIn,
      badLink Jstar (endNode Jstar (p.1 / (bScale Jstar : ℤ)) (spaceIdx Jstar (movingPos v p.1 p.2))) p
  let E_gm : Set Noise := {ω | ¬ (Gradients b r ω ∧ Marks b r ω)}
  let E_all : Set Noise :=
    E_gm ∪ E_central ∪ (⋃ j ∈ Finset.range Jstar, E_start j) ∪
      (⋃ j ∈ Finset.range Jstar, E_end j) ∪ E_term_start ∪ E_term_end
  -- Feasibility and single-link tail for each of the four link families.
  have hlink_central : ∀ x ∈ CentralPairs,
      Feasible (startNode 0 x.1.1 x.1.2).1 (startNode 0 x.1.1 x.1.2).2
        (endNode 0 x.2.1 x.2.2).1 (endNode 0 x.2.1 x.2.2).2 ∧
      (e.law : Measure Noise).real
        (badLink 0 (startNode 0 x.1.1 x.1.2) (endNode 0 x.2.1 x.2.2)) ≤ Real.exp (-pOrd 0) := by
    intro x hx
    simp only [CentralPairs, Finset.mem_filter, Finset.mem_product, Uset, Finset.mem_range] at hx
    have hu1 : x.1.2 ≤ 1 := by omega
    have hu2 : x.2.2 ≤ 1 := by omega
    have hpos1 := happrox_pos 0 (startLayer 0 x.1.1) x.1.2
    have hpos2 := happrox_pos 0 (endLayer 0 x.2.1) x.2.2
    have hdisp : |movingPos v (endLayer 0 x.2.1) (approxStation 0 (endLayer 0 x.2.1) x.2.2) -
        movingPos v (startLayer 0 x.1.1) (approxStation 0 (startLayer 0 x.1.1) x.1.2)| ≤
        C_w * (bScale 0 : ℝ) ^ (2 / 3 : ℝ) := by
      have h1 : |movingPos v (endLayer 0 x.2.1) (approxStation 0 (endLayer 0 x.2.1) x.2.2) -
          movingPos v (startLayer 0 x.1.1) (approxStation 0 (startLayer 0 x.1.1) x.1.2)| ≤
          Ww + 1 := by
        have hu1R : (0 : ℝ) ≤ (x.1.2 : ℝ) ∧ (x.1.2 : ℝ) ≤ 1 := ⟨Nat.cast_nonneg _, by exact_mod_cast hu1⟩
        have hu2R : (0 : ℝ) ≤ (x.2.2 : ℝ) ∧ (x.2.2 : ℝ) ≤ 1 := ⟨Nat.cast_nonneg _, by exact_mod_cast hu2⟩
        simp only [pow_zero, div_one] at hpos1 hpos2
        have hm1 : 0 ≤ (x.1.2 : ℝ) * Ww ∧ (x.1.2 : ℝ) * Ww ≤ Ww :=
          ⟨mul_nonneg hu1R.1 hWw_pos.le, by simpa using mul_le_mul_of_nonneg_right hu1R.2 hWw_pos.le⟩
        have hm2 : 0 ≤ (x.2.2 : ℝ) * Ww ∧ (x.2.2 : ℝ) * Ww ≤ Ww :=
          ⟨mul_nonneg hu2R.1 hWw_pos.le, by simpa using mul_le_mul_of_nonneg_right hu2R.2 hWw_pos.le⟩
        rw [abs_le]; constructor <;> linarith only [hpos1.2.1, hpos1.2.2, hpos2.2.1, hpos2.2.2, hm1.1, hm1.2, hm2.1, hm2.2]
      have h2 := hΔ_le 0 (Nat.zero_le _)
      simp only [pow_zero, div_one] at h2
      exact h1.trans h2
    exact link_feasible_and_lower_tail J hK_sub hδ hC_pt hC_tan hC_gap_ge1 hC_w_pos.le
      hsep hpt htan hs_mem hs_K₀ hB_pos hB_dir e (hbScale_ge_B 0) hx.2.1 hx.2.2 hdisp (hpOrd_ge1 0)
  have hlink_start : ∀ j < Jstar, ∀ x ∈ Qset (j + 1) ×ˢ Uset (j + 1),
      Feasible (startNode (j + 1) x.1 x.2).1 (startNode (j + 1) x.1 x.2).2
        (startNode j (x.1 / 2) (x.2 / 2)).1 (startNode j (x.1 / 2) (x.2 / 2)).2 ∧
      (e.law : Measure Noise).real
        (badLink (j + 1) (startNode (j + 1) x.1 x.2)
          (startNode j (x.1 / 2) (x.2 / 2))) ≤ Real.exp (-pOrd (j + 1)) := by
    intro j hj x _
    have hb_eq := hbScale_step j hj
    have hdiv2 := Int.mul_ediv_add_emod x.1 2
    have hmod0 : 0 ≤ x.1 % 2 := Int.emod_nonneg x.1 (by norm_num)
    have hmod1 : x.1 % 2 < 2 := Int.emod_lt_of_pos x.1 (by norm_num)
    have hgap_eq : startLayer j (x.1 / 2) - startLayer (j + 1) x.1 =
        (3 - x.1 % 2) * (bScale (j + 1) : ℤ) := by
      dsimp [startLayer]; rw [hb_eq]; push_cast; nlinarith only [hdiv2]
    have hgap_lo : (bScale (j + 1) : ℤ) ≤ startLayer j (x.1 / 2) - startLayer (j + 1) x.1 := by
      rw [hgap_eq]; nlinarith only [hmod1, Nat.cast_nonneg (α := ℤ) (bScale (j + 1))]
    have hgap_hi : ((startLayer j (x.1 / 2) - startLayer (j + 1) x.1 : ℤ) : ℝ) ≤
        C_gap * (bScale (j + 1) : ℝ) := by
      rw [hgap_eq]; push_cast
      have hmod0R : (0 : ℝ) ≤ ((x.1 % 2 : ℤ) : ℝ) := by exact_mod_cast hmod0
      nlinarith only [hC_gap_3, hmod0R, Nat.cast_nonneg (α := ℝ) (bScale (j + 1))]
    have hpos1 := happrox_pos (j + 1) (startLayer (j + 1) x.1) x.2
    have hpos2 := happrox_pos j (startLayer j (x.1 / 2)) (x.2 / 2)
    have htarget := dyadic_parent_target_diff hWw_pos j x.2
    have hdisp : |movingPos v (startLayer j (x.1 / 2)) (approxStation j (startLayer j (x.1 / 2)) (x.2 / 2)) -
        movingPos v (startLayer (j + 1) x.1) (approxStation (j + 1) (startLayer (j + 1) x.1) x.2)| ≤
        C_w * (bScale (j + 1) : ℝ) ^ (2 / 3 : ℝ) := by
      have h1 : |movingPos v (startLayer j (x.1 / 2)) (approxStation j (startLayer j (x.1 / 2)) (x.2 / 2)) -
          movingPos v (startLayer (j + 1) x.1) (approxStation (j + 1) (startLayer (j + 1) x.1) x.2)| ≤
          Ww / (2 : ℝ) ^ (j + 1) + 1 := by
        have ht := abs_le.mp htarget
        rw [abs_le]; constructor <;> linarith only [ht.1, ht.2, hpos1.2.1, hpos1.2.2, hpos2.2.1, hpos2.2.2]
      exact h1.trans (hΔ_le (j + 1) (by omega))
    exact link_feasible_and_lower_tail J hK_sub hδ hC_pt hC_tan hC_gap_ge1 hC_w_pos.le
      hsep hpt htan hs_mem hs_K₀ hB_pos hB_dir e (hbScale_ge_B (j + 1)) hgap_lo hgap_hi hdisp
      (hpOrd_ge1 (j + 1))
  have hlink_end : ∀ j < Jstar, ∀ x ∈ Qset (j + 1) ×ˢ Uset (j + 1),
      Feasible (endNode j (x.1 / 2) (x.2 / 2)).1 (endNode j (x.1 / 2) (x.2 / 2)).2
        (endNode (j + 1) x.1 x.2).1 (endNode (j + 1) x.1 x.2).2 ∧
      (e.law : Measure Noise).real
        (badLink (j + 1) (endNode j (x.1 / 2) (x.2 / 2))
          (endNode (j + 1) x.1 x.2)) ≤ Real.exp (-pOrd (j + 1)) := by
    intro j hj x _
    have hb_eq := hbScale_step j hj
    have hdiv2 := Int.mul_ediv_add_emod x.1 2
    have hmod0 : 0 ≤ x.1 % 2 := Int.emod_nonneg x.1 (by norm_num)
    have hmod1 : x.1 % 2 < 2 := Int.emod_lt_of_pos x.1 (by norm_num)
    have hgap_eq : endLayer (j + 1) x.1 - endLayer j (x.1 / 2) =
        (2 + x.1 % 2) * (bScale (j + 1) : ℤ) := by
      dsimp [endLayer]; rw [hb_eq]; push_cast; nlinarith only [hdiv2]
    have hgap_lo : (bScale (j + 1) : ℤ) ≤ endLayer (j + 1) x.1 - endLayer j (x.1 / 2) := by
      rw [hgap_eq]; nlinarith only [hmod0, Nat.cast_nonneg (α := ℤ) (bScale (j + 1))]
    have hgap_hi : ((endLayer (j + 1) x.1 - endLayer j (x.1 / 2) : ℤ) : ℝ) ≤
        C_gap * (bScale (j + 1) : ℝ) := by
      rw [hgap_eq]; push_cast
      have hmod1R : ((x.1 % 2 : ℤ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : x.1 % 2 ≤ 1)
      nlinarith only [hC_gap_3, hmod1R, Nat.cast_nonneg (α := ℝ) (bScale (j + 1))]
    have hpos1 := happrox_pos (j + 1) (endLayer (j + 1) x.1) x.2
    have hpos2 := happrox_pos j (endLayer j (x.1 / 2)) (x.2 / 2)
    have htarget : |(x.2 : ℝ) * (Ww / (2 : ℝ) ^ (j + 1)) -
        ((x.2 / 2 : ℕ) : ℝ) * (Ww / (2 : ℝ) ^ j)| ≤ Ww / (2 : ℝ) ^ (j + 1) := by
      rw [abs_sub_comm]; exact dyadic_parent_target_diff hWw_pos j x.2
    have hdisp : |movingPos v (endLayer (j + 1) x.1) (approxStation (j + 1) (endLayer (j + 1) x.1) x.2) -
        movingPos v (endLayer j (x.1 / 2)) (approxStation j (endLayer j (x.1 / 2)) (x.2 / 2))| ≤
        C_w * (bScale (j + 1) : ℝ) ^ (2 / 3 : ℝ) := by
      have h1 : |movingPos v (endLayer (j + 1) x.1) (approxStation (j + 1) (endLayer (j + 1) x.1) x.2) -
          movingPos v (endLayer j (x.1 / 2)) (approxStation j (endLayer j (x.1 / 2)) (x.2 / 2))| ≤
          Ww / (2 : ℝ) ^ (j + 1) + 1 := by
        have ht := abs_le.mp htarget
        rw [abs_le]; constructor <;> linarith only [ht.1, ht.2, hpos1.2.1, hpos1.2.2, hpos2.2.1, hpos2.2.2]
      exact h1.trans (hΔ_le (j + 1) (by omega))
    exact link_feasible_and_lower_tail J hK_sub hδ hC_pt hC_tan hC_gap_ge1 hC_w_pos.le
      hsep hpt htan hs_mem hs_K₀ hB_pos hB_dir e (hbScale_ge_B (j + 1)) hgap_lo hgap_hi hdisp
      (hpOrd_ge1 (j + 1))
  have hlink_term_start : ∀ p ∈ VboxIn,
      Feasible p.1 p.2
        (startNode Jstar (p.1 / (bScale Jstar : ℤ)) (spaceIdx Jstar (movingPos v p.1 p.2))).1
        (startNode Jstar (p.1 / (bScale Jstar : ℤ)) (spaceIdx Jstar (movingPos v p.1 p.2))).2 ∧
      (e.law : Measure Noise).real
        (badLink Jstar p (startNode Jstar (p.1 / (bScale Jstar : ℤ))
          (spaceIdx Jstar (movingPos v p.1 p.2)))) ≤ Real.exp (-pOrd Jstar) := by
    intro p hp
    have hp_in : InBox v k₀ w₀ Wk Ww p.1 p.2 := (Finset.mem_filter.mp hp).2
    have hbr_posZ : (0 : ℤ) < (bScale Jstar : ℤ) := by
      exact_mod_cast (show 0 < bScale Jstar by have := hbScale_ge_B Jstar; omega)
    have hdiv := Int.mul_ediv_add_emod p.1 (bScale Jstar : ℤ)
    have hmod0 : 0 ≤ p.1 % (bScale Jstar : ℤ) := Int.emod_nonneg p.1 hbr_posZ.ne'
    have hmod1 : p.1 % (bScale Jstar : ℤ) < (bScale Jstar : ℤ) := Int.emod_lt_of_pos p.1 hbr_posZ
    have hgap_eq : startLayer Jstar (p.1 / (bScale Jstar : ℤ)) - p.1 =
        3 * (bScale Jstar : ℤ) - p.1 % (bScale Jstar : ℤ) := by
      dsimp [startLayer]; linarith only [hdiv]
    have hgap_lo : (bScale Jstar : ℤ) ≤ startLayer Jstar (p.1 / (bScale Jstar : ℤ)) - p.1 := by
      rw [hgap_eq]; omega
    have hgap_hi : ((startLayer Jstar (p.1 / (bScale Jstar : ℤ)) - p.1 : ℤ) : ℝ) ≤
        C_gap * (bScale Jstar : ℝ) := by
      rw [hgap_eq]; push_cast
      have hmod0R : (0 : ℝ) ≤ ((p.1 % (bScale Jstar : ℤ) : ℤ) : ℝ) := by exact_mod_cast hmod0
      nlinarith only [hC_gap_3, hmod0R, Nat.cast_nonneg (α := ℝ) (bScale Jstar)]
    have hpos := happrox_pos Jstar (startLayer Jstar (p.1 / (bScale Jstar : ℤ)))
      (spaceIdx Jstar (movingPos v p.1 p.2))
    have hcell := (hcell_err Jstar (movingPos v p.1 p.2) hp_in.2).1
    have hdisp : |movingPos v (startLayer Jstar (p.1 / (bScale Jstar : ℤ)))
          (approxStation Jstar (startLayer Jstar (p.1 / (bScale Jstar : ℤ)))
            (spaceIdx Jstar (movingPos v p.1 p.2))) - movingPos v p.1 p.2| ≤
        C_w * (bScale Jstar : ℝ) ^ (2 / 3 : ℝ) := by
      have htri := abs_sub_le
        (movingPos v (startLayer Jstar (p.1 / (bScale Jstar : ℤ)))
          (approxStation Jstar (startLayer Jstar (p.1 / (bScale Jstar : ℤ)))
            (spaceIdx Jstar (movingPos v p.1 p.2))))
        (w₀ + (spaceIdx Jstar (movingPos v p.1 p.2) : ℝ) * (Ww / (2 : ℝ) ^ Jstar))
        (movingPos v p.1 p.2)
      rw [abs_sub_comm (w₀ + _) (movingPos v p.1 p.2)] at htri
      exact (htri.trans (by linarith only [hpos.1, hcell])).trans (hΔ_le Jstar le_rfl)
    exact link_feasible_and_lower_tail J hK_sub hδ hC_pt hC_tan hC_gap_ge1 hC_w_pos.le
      hsep hpt htan hs_mem hs_K₀ hB_pos hB_dir e (hbScale_ge_B Jstar) hgap_lo hgap_hi hdisp
      (hpOrd_ge1 Jstar)
  have hlink_term_end : ∀ p ∈ VboxIn,
      Feasible
        (endNode Jstar (p.1 / (bScale Jstar : ℤ)) (spaceIdx Jstar (movingPos v p.1 p.2))).1
        (endNode Jstar (p.1 / (bScale Jstar : ℤ)) (spaceIdx Jstar (movingPos v p.1 p.2))).2
        p.1 p.2 ∧
      (e.law : Measure Noise).real
        (badLink Jstar (endNode Jstar (p.1 / (bScale Jstar : ℤ))
          (spaceIdx Jstar (movingPos v p.1 p.2))) p) ≤ Real.exp (-pOrd Jstar) := by
    intro p hp
    have hp_in : InBox v k₀ w₀ Wk Ww p.1 p.2 := (Finset.mem_filter.mp hp).2
    have hbr_posZ : (0 : ℤ) < (bScale Jstar : ℤ) := by
      exact_mod_cast (show 0 < bScale Jstar by have := hbScale_ge_B Jstar; omega)
    have hdiv := Int.mul_ediv_add_emod p.1 (bScale Jstar : ℤ)
    have hmod0 : 0 ≤ p.1 % (bScale Jstar : ℤ) := Int.emod_nonneg p.1 hbr_posZ.ne'
    have hmod1 : p.1 % (bScale Jstar : ℤ) < (bScale Jstar : ℤ) := Int.emod_lt_of_pos p.1 hbr_posZ
    have hgap_eq : p.1 - endLayer Jstar (p.1 / (bScale Jstar : ℤ)) =
        2 * (bScale Jstar : ℤ) + p.1 % (bScale Jstar : ℤ) := by
      dsimp [endLayer]; linarith only [hdiv]
    have hgap_lo : (bScale Jstar : ℤ) ≤ p.1 - endLayer Jstar (p.1 / (bScale Jstar : ℤ)) := by
      rw [hgap_eq]; omega
    have hgap_hi : ((p.1 - endLayer Jstar (p.1 / (bScale Jstar : ℤ)) : ℤ) : ℝ) ≤
        C_gap * (bScale Jstar : ℝ) := by
      rw [hgap_eq]; push_cast
      have hmod1R : ((p.1 % (bScale Jstar : ℤ) : ℤ) : ℝ) ≤ (bScale Jstar : ℝ) := by
        exact_mod_cast hmod1.le
      nlinarith only [hC_gap_3, hmod1R, Nat.cast_nonneg (α := ℝ) (bScale Jstar)]
    have hpos := happrox_pos Jstar (endLayer Jstar (p.1 / (bScale Jstar : ℤ)))
      (spaceIdx Jstar (movingPos v p.1 p.2))
    have hcell := (hcell_err Jstar (movingPos v p.1 p.2) hp_in.2).1
    have hdisp : |movingPos v p.1 p.2 - movingPos v (endLayer Jstar (p.1 / (bScale Jstar : ℤ)))
          (approxStation Jstar (endLayer Jstar (p.1 / (bScale Jstar : ℤ)))
            (spaceIdx Jstar (movingPos v p.1 p.2)))| ≤
        C_w * (bScale Jstar : ℝ) ^ (2 / 3 : ℝ) := by
      have htri := abs_sub_le (movingPos v p.1 p.2)
        (w₀ + (spaceIdx Jstar (movingPos v p.1 p.2) : ℝ) * (Ww / (2 : ℝ) ^ Jstar))
        (movingPos v (endLayer Jstar (p.1 / (bScale Jstar : ℤ)))
          (approxStation Jstar (endLayer Jstar (p.1 / (bScale Jstar : ℤ)))
            (spaceIdx Jstar (movingPos v p.1 p.2))))
      rw [abs_sub_comm (w₀ + _) (movingPos v (endLayer _ _) _)] at htri
      exact (htri.trans (by linarith only [hpos.1, hcell])).trans (hΔ_le Jstar le_rfl)
    exact link_feasible_and_lower_tail J hK_sub hδ hC_pt hC_tan hC_gap_ge1 hC_w_pos.le
      hsep hpt htan hs_mem hs_K₀ hB_pos hB_dir e (hbScale_ge_B Jstar) hgap_lo hgap_hi hdisp
      (hpOrd_ge1 Jstar)
  -- Deterministic inclusion `Bad ⊆ E_all`.
  have hBad_sub : Bad ⊆ E_all := by
    intro ω hω
    by_contra hnot
    have hgm : Gradients b r ω ∧ Marks b r ω := by
      by_contra hngm
      exact hnot (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hngm)))))
    have hno_central : ∀ x ∈ CentralPairs,
        -linkCost 0 ≤ centeredHeight J s ω
          (startNode 0 x.1.1 x.1.2).1 (startNode 0 x.1.1 x.1.2).2
          (endNode 0 x.2.1 x.2.2).1 (endNode 0 x.2.1 x.2.2).2 := fun x hx => by
      by_contra hlt
      exact hnot (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_biUnion hx (not_le.mp hlt)))))))
    have hno_start : ∀ j < Jstar, ∀ x ∈ Qset (j + 1) ×ˢ Uset (j + 1),
        -linkCost (j + 1) ≤ centeredHeight J s ω
          (startNode (j + 1) x.1 x.2).1 (startNode (j + 1) x.1 x.2).2
          (startNode j (x.1 / 2) (x.2 / 2)).1 (startNode j (x.1 / 2) (x.2 / 2)).2 :=
      fun j hj x hx => by
        by_contra hlt
        exact hnot (Or.inl (Or.inl (Or.inl (Or.inr
          (Set.mem_biUnion (Finset.mem_range.mpr hj) (Set.mem_biUnion hx (not_le.mp hlt)))))))
    have hno_end : ∀ j < Jstar, ∀ x ∈ Qset (j + 1) ×ˢ Uset (j + 1),
        -linkCost (j + 1) ≤ centeredHeight J s ω
          (endNode j (x.1 / 2) (x.2 / 2)).1 (endNode j (x.1 / 2) (x.2 / 2)).2
          (endNode (j + 1) x.1 x.2).1 (endNode (j + 1) x.1 x.2).2 :=
      fun j hj x hx => by
        by_contra hlt
        exact hnot (Or.inl (Or.inl (Or.inr
          (Set.mem_biUnion (Finset.mem_range.mpr hj) (Set.mem_biUnion hx (not_le.mp hlt))))))
    have hno_term_start : ∀ p ∈ VboxIn,
        -linkCost Jstar ≤ centeredHeight J s ω p.1 p.2
          (startNode Jstar (p.1 / (bScale Jstar : ℤ)) (spaceIdx Jstar (movingPos v p.1 p.2))).1
          (startNode Jstar (p.1 / (bScale Jstar : ℤ)) (spaceIdx Jstar (movingPos v p.1 p.2))).2 :=
      fun p hp => by
        by_contra hlt
        exact hnot (Or.inl (Or.inr (Set.mem_biUnion hp (not_le.mp hlt))))
    have hno_term_end : ∀ p ∈ VboxIn,
        -linkCost Jstar ≤ centeredHeight J s ω
          (endNode Jstar (p.1 / (bScale Jstar : ℤ)) (spaceIdx Jstar (movingPos v p.1 p.2))).1
          (endNode Jstar (p.1 / (bScale Jstar : ℤ)) (spaceIdx Jstar (movingPos v p.1 p.2))).2
          p.1 p.2 :=
      fun p hp => by
        by_contra hlt
        exact hnot (Or.inr (Set.mem_biUnion hp (not_le.mp hlt)))
    rcases hω with ⟨k, i, l, j, hp_box, hq_box, _, hgap_m, hbad_h⟩
    have hp_in_Vbox : (k, i) ∈ VboxIn := Finset.mem_filter.mpr
      ⟨mem_boxFinset_of_inBox hWk_pos.le hWw_pos.le hp_box, hp_box⟩
    have hq_in_Vbox : (l, j) ∈ VboxIn := Finset.mem_filter.mpr
      ⟨mem_boxFinset_of_inBox hWk_pos.le hWw_pos.le hq_box, hq_box⟩
    let wp : ℝ := movingPos v k i
    let wq : ℝ := movingPos v l j
    let sN : ℕ → ℤ × ℤ := fun r => startNode r (k / (bScale r : ℤ)) (spaceIdx r wp)
    let eN : ℕ → ℤ × ℤ := fun r => endNode r (l / (bScale r : ℤ)) (spaceIdx r wq)
    have hparent_q : ∀ r < Jstar, ∀ z : ℤ,
        (z / (bScale (r + 1) : ℤ)) / 2 = z / (bScale r : ℤ) := fun r hr z => by
      rw [hbScale_step r hr]
      exact ediv_mul_two_eq z (show 0 < bScale (r + 1) by have := hbScale_ge_B (r + 1); omega)
    have hparent_u : ∀ r < Jstar, ∀ w ∈ Icc w₀ (w₀ + Ww),
        spaceIdx (r + 1) w / 2 = spaceIdx r w := fun r _ w hw =>
      spaceCell_parent (div_nonneg (sub_nonneg.mpr hw.1) hWw_pos.le)
        ((div_le_one hWw_pos).mpr (by linarith only [hw.2])) r
    have hchain_s := chain_super_start J s hgm.1 hgm.2 sN linkCost Jstar (fun r hr => by
      have hx : (k / (bScale (r + 1) : ℤ), spaceIdx (r + 1) wp) ∈
          Qset (r + 1) ×ˢ Uset (r + 1) :=
        Finset.mem_product.mpr ⟨hq_mem (r + 1) (by omega) k hp_box.1,
          Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_left _ _))⟩
      have hpar : startNode r ((k / (bScale (r + 1) : ℤ)) / 2)
          (spaceIdx (r + 1) wp / 2) = sN r := by
        dsimp [sN]; rw [hparent_q r hr k, hparent_u r hr wp hp_box.2]
      have hf := (hlink_start r hr _ hx).1
      have hc := hno_start r hr _ hx
      rw [hpar] at hf hc
      exact ⟨hf, hc⟩)
    have hchain_e := chain_super_end J s hgm.1 hgm.2 eN linkCost Jstar (fun r hr => by
      have hx : (l / (bScale (r + 1) : ℤ), spaceIdx (r + 1) wq) ∈
          Qset (r + 1) ×ˢ Uset (r + 1) :=
        Finset.mem_product.mpr ⟨hq_mem (r + 1) (by omega) l hq_box.1,
          Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_left _ _))⟩
      have hpar : endNode r ((l / (bScale (r + 1) : ℤ)) / 2)
          (spaceIdx (r + 1) wq / 2) = eN r := by
        dsimp [eN]; rw [hparent_q r hr l, hparent_u r hr wq hq_box.2]
      have hf := (hlink_end r hr _ hx).1
      have hc := hno_end r hr _ hx
      rw [hpar] at hf hc
      exact ⟨hf, hc⟩)
    have hmid_mem : ((k / (bScale 0 : ℤ), spaceIdx 0 wp),
        (l / (bScale 0 : ℤ), spaceIdx 0 wq)) ∈ CentralPairs := by
      simp only [CentralPairs, Finset.mem_filter, Finset.mem_product]
      have hb0_posZ : (0 : ℤ) < (bScale 0 : ℤ) := by
        exact_mod_cast (show 0 < bScale 0 by have := hbScale_ge_B 0; omega)
      have hdk := Int.mul_ediv_add_emod k (bScale 0 : ℤ)
      have hdl := Int.mul_ediv_add_emod l (bScale 0 : ℤ)
      have hmk0 := Int.emod_nonneg k hb0_posZ.ne'
      have hmk1 := Int.emod_lt_of_pos k hb0_posZ
      have hml0 := Int.emod_nonneg l hb0_posZ.ne'
      have hml1 := Int.emod_lt_of_pos l hb0_posZ
      have hkl_ge : 32 * (bScale 0 : ℤ) ≤ l - k := by
        have : ((32 * (bScale 0 : ℤ) : ℤ) : ℝ) ≤ ((l - k : ℤ) : ℝ) := by
          push_cast; linarith only [hb0_lo, hgap_m]
        exact_mod_cast this
      have hkl_le : ((l - k : ℤ) : ℝ) ≤ C_gap * (bScale 0 : ℝ) := by
        have hlk_box : ((l - k : ℤ) : ℝ) ≤ Wk := by
          push_cast; linarith only [hp_box.1.1, hq_box.1.2]
        have hWk_b0 : Wk ≤ (64 * C₀ / c₀) * (bScale 0 : ℝ) := by
          dsimp [Wk]
          have h2 : C₀ * (c₀ * m) ≤ C₀ * (64 * (bScale 0 : ℝ)) :=
            mul_le_mul_of_nonneg_left hb0_hi.le hC₀.le
          have heq : (64 * C₀ / c₀) * (bScale 0 : ℝ) = C₀ * (64 * (bScale 0 : ℝ)) / c₀ := by ring
          rw [heq, le_div_iff₀ hc₀]
          linarith only [h2, show C₀ * m * c₀ = C₀ * (c₀ * m) by ring]
        exact (hlk_box.trans hWk_b0).trans
          (mul_le_mul_of_nonneg_right hC_gap_rat (Nat.cast_nonneg _))
      refine ⟨⟨⟨hq_mem 0 (Nat.zero_le _) k hp_box.1,
          Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_left _ _))⟩,
        ⟨hq_mem 0 (Nat.zero_le _) l hq_box.1,
          Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_left _ _))⟩⟩, ?_, ?_⟩
      · dsimp [startLayer, endLayer]; linarith only [hdk, hdl, hmk0, hmk1, hml0, hml1, hkl_ge]
      · have hsub_le : endLayer 0 (l / (bScale 0 : ℤ)) - startLayer 0 (k / (bScale 0 : ℤ)) ≤ l - k := by
          dsimp [startLayer, endLayer]; linarith only [hdk, hdl, hmk0, hmk1, hml0, hml1, hb0_posZ]
        have hsub_leR : ((endLayer 0 (l / (bScale 0 : ℤ)) -
            startLayer 0 (k / (bScale 0 : ℤ)) : ℤ) : ℝ) ≤ ((l - k : ℤ) : ℝ) := by
          exact_mod_cast hsub_le
        exact hsub_leR.trans hkl_le
    have hf_mid := (hlink_central _ hmid_mem).1
    have hc_mid := hno_central _ hmid_mem
    have hf_ts := (hlink_term_start _ hp_in_Vbox).1
    have hc_ts := hno_term_start _ hp_in_Vbox
    have hf_te := (hlink_term_end _ hq_in_Vbox).1
    have hc_te := hno_term_end _ hq_in_Vbox
    have h12 := centeredHeight_super J s hgm.1 hgm.2 hf_ts hchain_s.1
    have h123 := centeredHeight_super J s hgm.1 hgm.2 (hf_ts.trans hchain_s.1) hf_mid
    have h1234 := centeredHeight_super J s hgm.1 hgm.2 ((hf_ts.trans hchain_s.1).trans hf_mid) hchain_e.1
    have h12345 := centeredHeight_super J s hgm.1 hgm.2
      (((hf_ts.trans hchain_s.1).trans hf_mid).trans hchain_e.1) hf_te
    have htotal_cost :
        2 * linkCost Jstar + linkCost 0 + 2 * (∑ r ∈ Finset.range Jstar, linkCost (r + 1)) ≤
          C * a * m ^ (1 / 3 : ℝ) := by
      have hlc_nn : ∀ r, 0 ≤ linkCost r := fun r => by dsimp [linkCost, pOrd]; positivity
      have hsum_full :
          linkCost 0 + ∑ r ∈ Finset.range Jstar, linkCost (r + 1) =
            ∑ r ∈ Finset.range (Jstar + 1), linkCost r := by
        rw [Finset.sum_range_succ', add_comm]
      have hJ_le_sum : linkCost Jstar ≤ ∑ r ∈ Finset.range (Jstar + 1), linkCost r :=
        Finset.single_le_sum (fun r _ => hlc_nn r) (Finset.mem_range.mpr (Nat.lt_succ_self Jstar))
      have h4 : 2 * linkCost Jstar + linkCost 0 + 2 * (∑ r ∈ Finset.range Jstar, linkCost (r + 1)) ≤
          4 * ∑ r ∈ Finset.range (Jstar + 1), linkCost r := by
        linarith only [hsum_full, hJ_le_sum, hlc_nn 0]
      have hsum_geom : ∑ r ∈ Finset.range (Jstar + 1), linkCost r ≤
          20 * C_link * a * (bScale 0 : ℝ) ^ (1 / 3 : ℝ) / (1 - r_cost) := by
        have hterm : ∀ r ∈ Finset.range (Jstar + 1),
            linkCost r = (20 * C_link * a * (bScale 0 : ℝ) ^ (1 / 3 : ℝ)) * r_cost ^ r := by
          intro r hr
          have hr_le : r ≤ Jstar := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          dsimp [linkCost, pOrd]
          rw [hr_cost_def, hbScale_rpow r hr_le, mul_pow]
          ring
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
        have hgs := geom_sum_le_inv hr_cost_pos.le hr_cost_lt1 (Jstar + 1)
        have hmul := mul_le_mul_of_nonneg_left hgs (by positivity : (0 : ℝ) ≤ 20 * C_link * a * (bScale 0 : ℝ) ^ (1 / 3 : ℝ))
        linarith only [hmul, show 20 * C_link * a * (bScale 0 : ℝ) ^ (1 / 3 : ℝ) * (1 / (1 - r_cost)) =
          20 * C_link * a * (bScale 0 : ℝ) ^ (1 / 3 : ℝ) / (1 - r_cost) by ring]
      have hb013 : (bScale 0 : ℝ) ^ (1 / 3 : ℝ) ≤ (c₀ / 32) ^ (1 / 3 : ℝ) * m ^ (1 / 3 : ℝ) := by
        have hb0_m : (bScale 0 : ℝ) ≤ (c₀ / 32) * m := by linarith only [hb0_lo]
        calc
          (bScale 0 : ℝ) ^ (1 / 3 : ℝ) ≤ ((c₀ / 32) * m) ^ (1 / 3 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hb0_m (by norm_num)
          _ = (c₀ / 32) ^ (1 / 3 : ℝ) * m ^ (1 / 3 : ℝ) :=
            Real.mul_rpow (by positivity) hm_pos.le
      have hstep1 : 4 * (20 * C_link * a * (bScale 0 : ℝ) ^ (1 / 3 : ℝ) / (1 - r_cost)) ≤
          (80 * C_link * (c₀ / 32) ^ (1 / 3 : ℝ) / (1 - r_cost)) * a * m ^ (1 / 3 : ℝ) := by
        have h1 : 80 * C_link * a * (bScale 0 : ℝ) ^ (1 / 3 : ℝ) / (1 - r_cost) ≤
            80 * C_link * a * ((c₀ / 32) ^ (1 / 3 : ℝ) * m ^ (1 / 3 : ℝ)) / (1 - r_cost) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb013 (by positivity))
            (sub_pos.mpr hr_cost_lt1).le
        have heq1 : 4 * (20 * C_link * a * (bScale 0 : ℝ) ^ (1 / 3 : ℝ) / (1 - r_cost)) =
            80 * C_link * a * (bScale 0 : ℝ) ^ (1 / 3 : ℝ) / (1 - r_cost) := by ring
        have heq2 : 80 * C_link * a * ((c₀ / 32) ^ (1 / 3 : ℝ) * m ^ (1 / 3 : ℝ)) / (1 - r_cost) =
            80 * C_link * (c₀ / 32) ^ (1 / 3 : ℝ) / (1 - r_cost) * a * m ^ (1 / 3 : ℝ) := by ring
        linarith only [h1, heq1, heq2]
      have hstep2 : (80 * C_link * (c₀ / 32) ^ (1 / 3 : ℝ) / (1 - r_cost)) * a * m ^ (1 / 3 : ℝ) ≤
          C * a * m ^ (1 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_det (by positivity)) (by positivity)
      linarith only [h4, hsum_geom, hstep1, hstep2]
    linarith only [h12, h123, h1234, h12345, hc_ts, hchain_s.2, hc_mid, hchain_e.2, hc_te,
      htotal_cost, hbad_h]
  -- Union bound on `(e.law : Measure Noise).real E_all`.
  have hE_gm_zero : (e.law : Measure Noise).real E_gm = 0 := by
    have hae : ∀ᵐ ω ∂(e.law : Measure Noise), Gradients b r ω ∧ Marks b r ω :=
      (valid_of_PC b r e J.pc).and (marks_ae b r e J.pc)
    have h0 : (e.law : Measure Noise) E_gm = 0 := ae_iff.mp hae
    rw [measureReal_def, h0, ENNReal.toReal_zero]
  have hcard_Q : ∀ r, ((Qset r).card : ℝ) ≤ ((K_time + 1 : ℕ) : ℝ) * (2 : ℝ) ^ r := fun r => by
    dsimp [Qset]
    rw [Int.card_Icc]
    have hcastZ : ((K_time * 2 ^ r : ℕ) : ℤ) = (K_time : ℤ) * (2 : ℤ) ^ r := by push_cast; rfl
    have hsub : (qMin r + (K_time : ℤ) * (2 : ℤ) ^ r + 1 - qMin r).toNat = K_time * 2 ^ r + 1 := by
      rw [← hcastZ]; omega
    rw [hsub]
    push_cast
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
    linarith only [h1]
  have hcard_U : ∀ r, ((Uset r).card : ℝ) ≤ 2 * (2 : ℝ) ^ r := fun r => by
    dsimp [Uset]
    rw [Finset.card_range]
    push_cast
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
    linarith only [h1]
  have hprob_central : (e.law : Measure Noise).real E_central ≤
      (((K_time + 1 : ℕ) : ℝ) ^ 2 * 4) * Real.exp (-pOrd 0) := by
    refine (measureReal_biUnion_finset_le CentralPairs _).trans ?_
    refine (Finset.sum_le_sum fun x hx => (hlink_central x hx).2).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have hcard : CentralPairs.card ≤ ((Qset 0 ×ˢ Uset 0) ×ˢ (Qset 0 ×ˢ Uset 0)).card :=
      Finset.card_filter_le _ _
    have hcardR : (CentralPairs.card : ℝ) ≤
        (((Qset 0).card : ℝ) * ((Uset 0).card : ℝ)) * (((Qset 0).card : ℝ) * ((Uset 0).card : ℝ)) := by
      have := (Nat.cast_le (α := ℝ)).mpr hcard
      simpa only [Finset.card_product, Nat.cast_mul] using this
    have hq0 := hcard_Q 0; simp only [pow_zero, mul_one] at hq0
    have hu0 := hcard_U 0; simp only [pow_zero, mul_one] at hu0
    have hprod : ((Qset 0).card : ℝ) * ((Uset 0).card : ℝ) ≤ ((K_time + 1 : ℕ) : ℝ) * 2 :=
      mul_le_mul hq0 hu0 (Nat.cast_nonneg _) (by positivity)
    have hsq : (((Qset 0).card : ℝ) * ((Uset 0).card : ℝ)) *
        (((Qset 0).card : ℝ) * ((Uset 0).card : ℝ)) ≤
        (((K_time + 1 : ℕ) : ℝ) * 2) * (((K_time + 1 : ℕ) : ℝ) * 2) :=
      mul_le_mul hprod hprod (by positivity) (by positivity)
    linarith only [hcardR, hsq, show (((K_time + 1 : ℕ) : ℝ) * 2) * (((K_time + 1 : ℕ) : ℝ) * 2) =
      ((K_time + 1 : ℕ) : ℝ) ^ 2 * 4 by ring]
  have hprob_start : ∀ j < Jstar, (e.law : Measure Noise).real (E_start j) ≤
      (2 * ((K_time + 1 : ℕ) : ℝ)) * (4 : ℝ) ^ (j + 1) * Real.exp (-pOrd (j + 1)) := by
    intro j hj
    refine (measureReal_biUnion_finset_le (Qset (j + 1) ×ˢ Uset (j + 1)) _).trans ?_
    refine (Finset.sum_le_sum fun x hx => (hlink_start j hj x hx).2).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [Finset.card_product, Nat.cast_mul]
    have hprod := mul_le_mul (hcard_Q (j + 1)) (hcard_U (j + 1)) (Nat.cast_nonneg _) (by positivity)
    have h4 : (2 : ℝ) ^ (j + 1) * (2 : ℝ) ^ (j + 1) = (4 : ℝ) ^ (j + 1) := by
      rw [← mul_pow]; norm_num
    refine hprod.trans_eq ?_
    rw [← h4]; ring
  have hprob_end : ∀ j < Jstar, (e.law : Measure Noise).real (E_end j) ≤
      (2 * ((K_time + 1 : ℕ) : ℝ)) * (4 : ℝ) ^ (j + 1) * Real.exp (-pOrd (j + 1)) := by
    intro j hj
    refine (measureReal_biUnion_finset_le (Qset (j + 1) ×ˢ Uset (j + 1)) _).trans ?_
    refine (Finset.sum_le_sum fun x hx => (hlink_end j hj x hx).2).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [Finset.card_product, Nat.cast_mul]
    have hprod := mul_le_mul (hcard_Q (j + 1)) (hcard_U (j + 1)) (Nat.cast_nonneg _) (by positivity)
    have h4 : (2 : ℝ) ^ (j + 1) * (2 : ℝ) ^ (j + 1) = (4 : ℝ) ^ (j + 1) := by
      rw [← mul_pow]; norm_num
    refine hprod.trans_eq ?_
    rw [← h4]; ring
  have hVboxIn_bound : (VboxIn.card : ℝ) ≤
      ((C_term_k * (B : ℝ)) * (C_term_w * (B : ℝ))) * (4 : ℝ) ^ Jstar := by
    have hb0_hi' : c₀ * m < 64 * ((B : ℝ) * (2 : ℝ) ^ Jstar) := by
      have : (bScale 0 : ℝ) = (B : ℝ) * (2 : ℝ) ^ Jstar := by dsimp [bScale]; push_cast; rfl
      rwa [← this]
    exact (Nat.cast_le.mpr hVboxIn_card).trans
      (dyadic_box_card_bound hc₀ hC₀ hm hB_pos hC_term_k_def hC_term_w_def hb0_hi')
  have hprob_ts : (e.law : Measure Noise).real E_term_start ≤
      ((C_term_k * (B : ℝ)) * (C_term_w * (B : ℝ))) * (4 : ℝ) ^ Jstar * Real.exp (-pOrd Jstar) := by
    refine (measureReal_biUnion_finset_le VboxIn _).trans ?_
    refine (Finset.sum_le_sum fun p hp => (hlink_term_start p hp).2).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hVboxIn_bound (Real.exp_pos _).le
  have hprob_te : (e.law : Measure Noise).real E_term_end ≤
      ((C_term_k * (B : ℝ)) * (C_term_w * (B : ℝ))) * (4 : ℝ) ^ Jstar * Real.exp (-pOrd Jstar) := by
    refine (measureReal_biUnion_finset_le VboxIn _).trans ?_
    refine (Finset.sum_le_sum fun p hp => (hlink_term_end p hp).2).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hVboxIn_bound (Real.exp_pos _).le
  have hprob_all : (e.law : Measure Noise).real E_all ≤
      C_prob_scale * ∑ r ∈ Finset.range (Jstar + 1), (4 : ℝ) ^ r * Real.exp (-pOrd r) := by
    have hu1 := measureReal_union_le (μ := (e.law : Measure Noise))
      (E_gm ∪ E_central ∪ (⋃ j ∈ Finset.range Jstar, E_start j) ∪
        (⋃ j ∈ Finset.range Jstar, E_end j) ∪ E_term_start) E_term_end
    have hu2 := measureReal_union_le (μ := (e.law : Measure Noise))
      (E_gm ∪ E_central ∪ (⋃ j ∈ Finset.range Jstar, E_start j) ∪
        (⋃ j ∈ Finset.range Jstar, E_end j)) E_term_start
    have hu3 := measureReal_union_le (μ := (e.law : Measure Noise))
      (E_gm ∪ E_central ∪ (⋃ j ∈ Finset.range Jstar, E_start j))
      (⋃ j ∈ Finset.range Jstar, E_end j)
    have hu4 := measureReal_union_le (μ := (e.law : Measure Noise))
      (E_gm ∪ E_central) (⋃ j ∈ Finset.range Jstar, E_start j)
    have hu5 := measureReal_union_le (μ := (e.law : Measure Noise)) E_gm E_central
    have hs_union : (e.law : Measure Noise).real (⋃ j ∈ Finset.range Jstar, E_start j) ≤
        (2 * ((K_time + 1 : ℕ) : ℝ)) * ∑ j ∈ Finset.range Jstar, (4 : ℝ) ^ (j + 1) * Real.exp (-pOrd (j + 1)) := by
      refine (measureReal_biUnion_finset_le (Finset.range Jstar) E_start).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have := hprob_start j (Finset.mem_range.mp hj)
      linarith only [this]
    have he_union : (e.law : Measure Noise).real (⋃ j ∈ Finset.range Jstar, E_end j) ≤
        (2 * ((K_time + 1 : ℕ) : ℝ)) * ∑ j ∈ Finset.range Jstar, (4 : ℝ) ^ (j + 1) * Real.exp (-pOrd (j + 1)) := by
      refine (measureReal_biUnion_finset_le (Finset.range Jstar) E_end).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have := hprob_end j (Finset.mem_range.mp hj)
      linarith only [this]
    let S_all : ℝ := ∑ r ∈ Finset.range (Jstar + 1), (4 : ℝ) ^ r * Real.exp (-pOrd r)
    have hterm_nn : ∀ r, 0 ≤ (4 : ℝ) ^ r * Real.exp (-pOrd r) := fun r => by positivity
    have h0_le : Real.exp (-pOrd 0) ≤ S_all := by
      simpa only [pow_zero, one_mul] using
        Finset.single_le_sum (fun r _ => hterm_nn r) (Finset.mem_range.mpr (Nat.zero_lt_succ Jstar))
    have hJ_le : (4 : ℝ) ^ Jstar * Real.exp (-pOrd Jstar) ≤ S_all :=
      Finset.single_le_sum (fun r _ => hterm_nn r) (Finset.mem_range.mpr (Nat.lt_succ_self Jstar))
    have htail_le : (∑ j ∈ Finset.range Jstar, (4 : ℝ) ^ (j + 1) * Real.exp (-pOrd (j + 1))) ≤ S_all := by
      have hsplit := Finset.sum_range_succ' (fun r => (4 : ℝ) ^ r * Real.exp (-pOrd r)) Jstar
      dsimp [S_all]; linarith only [hsplit, hterm_nn 0]
    have hS_step :
        (((K_time + 1 : ℕ) : ℝ) ^ 2 * 4) * Real.exp (-pOrd 0) +
        (4 * ((K_time + 1 : ℕ) : ℝ)) * (∑ j ∈ Finset.range Jstar, (4 : ℝ) ^ (j + 1) * Real.exp (-pOrd (j + 1))) +
        (2 * ((C_term_k * (B : ℝ)) * (C_term_w * (B : ℝ)))) * ((4 : ℝ) ^ Jstar * Real.exp (-pOrd Jstar)) ≤
          C_prob_scale * S_all := by
      rw [hC_prob_scale_def]
      have h1 := mul_le_mul_of_nonneg_left h0_le (by positivity : (0 : ℝ) ≤ ((K_time + 1 : ℕ) : ℝ) ^ 2 * 4)
      have h2 := mul_le_mul_of_nonneg_left htail_le (by positivity : (0 : ℝ) ≤ 4 * ((K_time + 1 : ℕ) : ℝ))
      have h3 := mul_le_mul_of_nonneg_left hJ_le (by positivity : (0 : ℝ) ≤ 2 * ((C_term_k * (B : ℝ)) * (C_term_w * (B : ℝ))))
      linarith only [h1, h2, h3]
    change (e.law : Measure Noise).real
      (E_gm ∪ E_central ∪ (⋃ j ∈ Finset.range Jstar, E_start j) ∪
        (⋃ j ∈ Finset.range Jstar, E_end j) ∪ E_term_start ∪ E_term_end) ≤ C_prob_scale * S_all
    linarith only [hu1, hu2, hu3, hu4, hu5, hE_gm_zero, hprob_central, hs_union, he_union,
      hprob_ts, hprob_te, hS_step]
  have hsum_exp : ∑ r ∈ Finset.range (Jstar + 1), (4 : ℝ) ^ r * Real.exp (-pOrd r) ≤
      5 * Real.exp (-20 * a) := dyadic_prob_geom_sum ha Jstar
  have hexp_c : Real.exp (-20 * a) ≤ Real.exp (-c * a) :=
    Real.exp_le_exp.mpr (by nlinarith only [ha, hc_le])
  calc
    (e.law : Measure Noise).real Bad
      ≤ (e.law : Measure Noise).real E_all := measureReal_mono hBad_sub (measure_ne_top _ _)
    _ ≤ C_prob_scale * (5 * Real.exp (-20 * a)) :=
        hprob_all.trans (mul_le_mul_of_nonneg_left hsum_exp hC_prob_scale_pos.le)
    _ = (5 * C_prob_scale) * Real.exp (-20 * a) := by ring
    _ ≤ C * Real.exp (-c * a) :=
        mul_le_mul hC_prob hexp_c (Real.exp_pos _).le hC_pos.le

/-- **Simultaneous lower bound in a moving box (`ksz.tex:824-872`, lower half of `(box)`)**:
for any closed `K ⊆ Ioo (b.velocity J.hi) (b.velocity J.lo)`, compact `K₀ ⊆ interior K`, and
`c₀ > 0, C₀ > 0`, there exist uniform `C > 0, c > 0` such that for every `s ∈ Icc J.lo J.hi`
with `b.velocity s ∈ K₀`, every `e : Environment`, every `(k₀, w₀) : ℝ × ℝ`, every `m ≥ 1`,
and every `a ≥ 1`, outside an event of probability at most `C exp(-c a)`, every feasible pair
`(k, i), (l, j)` in the box of widths `C₀ m` (time) and `C₀ m^(2/3)` (moving space) with
`l - k ≥ c₀ m` satisfies `centeredHeight J s ω k i l j ≥ -C a m^(1/3)`. -/
theorem box_lower (srcIn : IN01.Source) {b : Boundary} {r : Rule} (J : TiltWindow b r)
    {K K₀ : Set ℝ} (hK_closed : IsClosed K) (hK_sub : K ⊆ Ioo (b.velocity J.hi) (b.velocity J.lo))
    (hK₀_compact : IsCompact K₀) (hK₀_sub : K₀ ⊆ interior K)
    {c₀ C₀ : ℝ} (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) :
    ∃ C > 0, ∃ c > 0,
      ∀ s ∈ Icc J.lo J.hi, b.velocity s ∈ K₀ →
      ∀ (e : Environment) (k₀ w₀ m a : ℝ), 1 ≤ m → 1 ≤ a →
        (e.law : Measure Noise).real
            {ω | ∃ k i l j : ℤ,
              InBox (b.velocity s) k₀ w₀ (C₀ * m) (C₀ * m ^ (2 / 3 : ℝ)) k i ∧
              InBox (b.velocity s) k₀ w₀ (C₀ * m) (C₀ * m ^ (2 / 3 : ℝ)) l j ∧
              Feasible k i l j ∧
              c₀ * m ≤ (l : ℝ) - (k : ℝ) ∧
              centeredHeight J s ω k i l j < -C * a * m ^ (1 / 3 : ℝ)} ≤
          C * Real.exp (-c * a) := by
  by_cases hK₀_ne : K₀.Nonempty
  swap
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun s _ hs => (hK₀_ne ⟨_, hs⟩).elim⟩
  obtain ⟨δ, hδ, hsep⟩ := compact_subset_interior_sep hK₀_compact hK₀_sub hK₀_ne
  obtain ⟨C_pt, hC_pt, hpt_full⟩ := LAT08.point_moment_from srcIn J hK_closed hK_sub
  obtain ⟨C_tan, hC_tan, htan⟩ := J.shape_tangent_bound
  obtain ⟨C₀_cr, hC₀_cr_nn, c_cr, hc_cr, hcrude⟩ := LAT06.point_lower_excess_exp_tail J
  obtain ⟨M_pl, hM_pl_nn, hpl_bd⟩ := plane_and_shape_linear_bound J
  have hpt : ∀ (e : Environment) (src : Site) (i j : ℕ), 1 ≤ i + j →
      (i : ℝ) / ((i : ℝ) + (j : ℝ)) ∈ K →
      ∀ p : ℝ, 1 ≤ p →
        Integrable (fun ω => |height r ω src (i + j) i - J.shape (i : ℝ) (j : ℝ)| ^ p)
          (e.law : Measure Noise) ∧
        (∫ ω, |height r ω src (i + j) i - J.shape (i : ℝ) (j : ℝ)| ^ p ∂(e.law : Measure Noise)) ^ (1 / p) ≤
          C_pt * p * ((i : ℝ) + (j : ℝ)) ^ (1 / 3 : ℝ) := fun e src i j hij hdir p hp =>
    ⟨(hpt_full e src i j hij hdir p hp).2.2.1, (hpt_full e src i j hij hdir p hp).2.2.2⟩
  let C_w : ℝ := C₀ * (64 / c₀) ^ (2 / 3 : ℝ) + 1
  have hC_w_pos : 0 < C_w := by dsimp [C_w]; positivity
  let C_gap : ℝ := max 3 (64 * C₀ / c₀)
  let B : ℕ := max 1 (Nat.ceil ((C_w / δ) ^ 3))
  have hB_pos : 1 ≤ B := le_max_left _ _
  have hB_posR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  have hB_dir : C_w / (B : ℝ) ^ (1 / 3 : ℝ) ≤ δ := by
    have h1 : (C_w / δ) ^ 3 ≤ (B : ℝ) :=
      (Nat.le_ceil ((C_w / δ) ^ 3)).trans (Nat.cast_le.mpr (le_max_right 1 _))
    have h2 : C_w / δ ≤ (B : ℝ) ^ (1 / 3 : ℝ) := by
      have hr := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [← Real.rpow_natCast (C_w / δ) 3, ← Real.rpow_mul (by positivity),
        Nat.cast_ofNat, show (3 : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at hr
      exact hr
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hB_posR _)]
    have := (div_le_iff₀ hδ).mp h2
    linarith only [this]
  let r_cost : ℝ := (6 / 5 : ℝ) * (2 : ℝ) ^ (-(1 / 3 : ℝ))
  have hr_cost_lt1 : r_cost < 1 := by
    by_contra hge
    have hge1 : 1 ≤ r_cost := not_lt.mp hge
    have hcube : (1 : ℝ) ≤ r_cost ^ 3 := by
      simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hge1 3
    have hval : r_cost ^ 3 = 108 / 125 := by
      dsimp [r_cost]
      rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 3 : ℝ))) 3,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    linarith only [hcube, hval]
  let K_time : ℕ := Nat.ceil (64 * C₀ / c₀) + 2
  let C_term_k : ℝ := 64 * C₀ / c₀ + 2
  let C_term_w : ℝ := C₀ * (64 / c₀) ^ (2 / 3 : ℝ) + 2
  let C_prob_scale : ℝ :=
    ((K_time + 1 : ℕ) : ℝ) ^ 2 * 4 + 4 * ((K_time + 1 : ℕ) : ℝ) +
      2 * (C_term_k * (B : ℝ)) * (C_term_w * (B : ℝ))
  let C_det_large : ℝ :=
    80 * (Real.exp 1 * C_pt * C_gap ^ (1 / 3 : ℝ) + C_tan * C_w ^ 2) *
      (c₀ / 32) ^ (1 / 3 : ℝ) / (1 - r_cost)
  have hC_det_large_pos : 0 < C_det_large := by
    have : 0 < C_gap := lt_of_lt_of_le (by norm_num) (le_max_left 3 _)
    exact div_pos (by positivity) (sub_pos.mpr hr_cost_lt1)
  let M_small : ℝ := 32 * (B : ℝ) * C₀ / c₀
  have hM_small_pos : 0 < M_small := by dsimp [M_small]; positivity
  let C_det_small : ℝ := (C₀_cr + 2 * M_pl) * M_small + 1
  let C_prob_small : ℝ := ((M_small + 2) ^ 2) ^ 2
  let C : ℝ := max (max C_det_large C_det_small) (max (5 * C_prob_scale) C_prob_small)
  let c : ℝ := min 20 c_cr
  have hC_pos : 0 < C := lt_of_lt_of_le (lt_of_lt_of_le hC_det_large_pos (le_max_left _ _)) (le_max_left _ _)
  have hc_pos : 0 < c := lt_min (by norm_num) hc_cr
  refine ⟨C, hC_pos, c, hc_pos, fun s hs_mem hs_K₀ e k₀ w₀ m a hm ha => ?_⟩
  by_cases hlarge : 32 * (B : ℝ) ≤ c₀ * m
  · exact box_lower_large J hK_sub hδ hC_pt hC_tan hc₀ hC₀ rfl (le_max_left _ _) (le_max_right _ _)
      hB_pos hB_dir rfl hr_cost_lt1 rfl rfl rfl rfl
      ((le_max_left _ _).trans (le_max_left _ _))
      ((le_max_left _ _).trans (le_max_right _ _))
      hC_pos (min_le_left _ _) hsep hpt htan hs_mem hs_K₀ e k₀ w₀ m a hm ha hlarge
  · have hWk_le : C₀ * m ≤ M_small := by
      have hsmall : c₀ * m < 32 * (B : ℝ) := not_le.mp hlarge
      dsimp [M_small]
      rw [le_div_iff₀ hc₀]
      have h2 : C₀ * (c₀ * m) ≤ C₀ * (32 * (B : ℝ)) := mul_le_mul_of_nonneg_left hsmall.le hC₀.le
      linarith only [h2, show C₀ * m * c₀ = C₀ * (c₀ * m) by ring]
    exact box_lower_small J hC₀_cr_nn hc_cr hM_pl_nn hC₀ hM_small_pos hC_pos
      ((le_max_right _ _).trans (le_max_left _ _))
      ((le_max_right _ _).trans (le_max_right _ _))
      (min_le_right _ _) hcrude hpl_bd hs_mem e k₀ w₀ m a c₀ hm ha hWk_le

/-- Specialization of `box_lower` to a symmetric closed neighborhood `[-δ, δ]` of tilt `0`,
constructed via `TiltWindow.exists_around_zero`. -/
theorem box_lower_around_zero (srcIn : IN01.Source) {b : Boundary} {r : Rule} (h : b.PC r)
    {c₀ C₀ : ℝ} (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) :
    ∃ (J : TiltWindow b r) (δ C c : ℝ),
      0 ∈ Ioo J.lo J.hi ∧ 0 < δ ∧ Icc (-δ) δ ⊆ Ioo J.lo J.hi ∧ 0 < C ∧ 0 < c ∧
      ∀ s ∈ Icc (-δ) δ,
      ∀ (e : Environment) (k₀ w₀ m a : ℝ), 1 ≤ m → 1 ≤ a →
        (e.law : Measure Noise).real
            {ω | ∃ k i l j : ℤ,
              InBox (b.velocity s) k₀ w₀ (C₀ * m) (C₀ * m ^ (2 / 3 : ℝ)) k i ∧
              InBox (b.velocity s) k₀ w₀ (C₀ * m) (C₀ * m ^ (2 / 3 : ℝ)) l j ∧
              Feasible k i l j ∧
              c₀ * m ≤ (l : ℝ) - (k : ℝ) ∧
              centeredHeight J s ω k i l j < -C * a * m ^ (1 / 3 : ℝ)} ≤
          C * Real.exp (-c * a) := by
  obtain ⟨J, K, K₀, δ, h0, hδ, hδ_sub, hK_cl, hK_sub, hK₀_cp, hK₀_sub, hmem⟩ :=
    exists_tiltWindow_with_K₀ h
  obtain ⟨C, hC, c, hc, hbox⟩ := box_lower srcIn J hK_cl hK_sub hK₀_cp hK₀_sub hc₀ hC₀
  exact ⟨J, δ, C, c, h0, hδ, hδ_sub, hC, hc, fun s hs e k₀ w₀ m a hm ha =>
    hbox s (hmem s hs).1 (hmem s hs).2 e k₀ w₀ m a hm ha⟩

end KSZ.Work.LAT10

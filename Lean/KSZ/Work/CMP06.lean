import KSZ.Work.CMP05
import KSZ.Work.LAT04
import KSZ.Work.LAT05

/-!
# The mean height in forward equilibrium (§5.2)

Compute the deterministic centering and the centered second moment on
the same lattice station as the pin in CMP-05. Bounded continuous clips
transfer its mean through the compactified joint limit. Changing the
scale of a subsequence then yields (T3) for arbitrary real durations.
-/

open MeasureTheory Filter Topology Set
noncomputable section
namespace KSZ.Work.CMP06
open KSZ.Model KSZ.Model.Stationary KSZ.Model.Stationary.MovingTilt
open KSZ.Window KSZ.SectionCopies

/-- Scaled stationary-plane displacement at layer `rk n t`, station `ri c n t 0`. -/
def center (b : Boundary) (c : Scales) (θ t : ℝ) (n : ℕ) : ℝ :=
  let k := rk n t
  let i := ri c n t 0
  (LAT04.stationaryPlane b (b.α*θ / vertical c n) i.toNat (k-i).toNat -
    (c.mx * (i:ℝ) + c.my * ((k:ℝ) - i))) / vertical c n

/-- Along the characteristic the linear term vanishes. The mean-value bound
on a ball works for both signs of the tilt. -/
private theorem quadratic_limit {f g : ℝ → ℝ} {D : ℝ}
    (hf : ∀ᶠ z in 𝓝 0, HasDerivAt f (g z) z)
    (hg : HasDerivAt g D 0) (h0 : g 0 = 0) :
    Tendsto (fun z => (f z - f 0) / z^2) (𝓝[≠] 0) (𝓝 (D/2)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he := half_pos hε
  have hlin : ∀ᶠ z in 𝓝 0, ‖g z - D * z‖ ≤ (ε/2) * ‖z‖ := by
    simpa only [h0, sub_zero, smul_eq_mul, mul_comm _ D] using
      hg.isLittleO.bound he
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hf.and hlin)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds (0 : ℝ) hr)] with z hz hz'
  change z ≠ 0 at hz
  let S := Metric.closedBall (0 : ℝ) ‖z‖
  let F (x : ℝ) := f x - D/2 * x^2
  have sub : S ⊆ Metric.ball 0 r :=
    Metric.closedBall_subset_ball (by simpa using hz')
  have hder (x : ℝ) (hx : x ∈ S) : HasDerivAt F (g x - D*x) x := by
    refine ((hball (sub hx)).1.sub (((hasDerivAt_id' x).pow 2).const_mul (D/2))).congr_deriv ?_
    norm_num
    ring
  have hb (x : ℝ) (hx : x ∈ S) : ‖g x - D*x‖ ≤ ε/2 * ‖z‖ :=
    (hball (sub hx)).2.trans (mul_le_mul_of_nonneg_left (by simpa [S] using hx) he.le)
  have hm := (convex_closedBall (0 : ℝ) ‖z‖).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (hder x hx).hasDerivWithinAt) hb (Metric.mem_closedBall_self (norm_nonneg _))
    (show z ∈ S by simp [S])
  rw [sub_zero] at hm
  rw [dist_eq_norm, div_sub' (pow_ne_zero 2 hz), norm_div, norm_pow]
  apply (div_lt_iff₀ (pow_pos (norm_pos_iff.mpr hz) 2)).mpr
  rw [show (f z - f 0) - z^2 * (D/2) = F z - F 0 by dsimp [F]; ring]
  rw [mul_assoc, ← sq] at hm
  exact hm.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hε) (pow_pos (norm_pos_iff.mpr hz) _))

private theorem plane_limit {b : Boundary} {r : Rule} (J : TiltWindow b r) (u : ℝ) :
    Tendsto (fun z => (J.plane (u*z) b.v (1 - b.v) - J.plane 0 b.v (1 - b.v)) / z^2)
      (𝓝[≠] 0) (𝓝 (b.D * u^2 / 2)) := by
  let g (s : ℝ) := b.v * tiltVar b.μ s - (1 - b.v) * tiltVar b.ν (-s)
  have hg : HasDerivAt g b.D 0 := by
    have h₁ := tiltVar_hasDerivAt (μ := b.μ) b.tiltDomain_zero.1
    have h₂ := (tiltVar_hasDerivAt (μ := b.ν) b.tiltDomain_zero.2).comp (0:ℝ)
      (hasDerivAt_neg' 0)
    refine ((h₁.const_mul b.v).sub (h₂.const_mul (1 - b.v))).congr_deriv ?_
    simp only [Boundary.D, neg_zero, tiltThird, expTilt_zero, thirdOf]
    ring
  have h0 : g 0 = 0 := by
    simp only [g, neg_zero, tiltVar, expTilt_zero, sub_eq_zero]
    exact b.characteristic
  have hf (s : ℝ) (hs : b.TiltDomain s) :
      HasDerivAt (fun y => J.plane y b.v (1 - b.v)) (g s) s := by
    have h₁ := tiltMean_hasDerivAt (μ := b.μ) hs.1
    have h₂ := (tiltMean_hasDerivAt (μ := b.ν) hs.2).comp s (hasDerivAt_neg' s)
    refine ((h₁.const_mul b.v).add (h₂.const_mul (1 - b.v))).congr_deriv ?_
    dsimp [g]
    ring
  have hu : Tendsto (fun z : ℝ => u*z) (𝓝 0) (𝓝 0) := by
    simpa using (hasDerivAt_const_mul (x := 0) u).continuousAt.tendsto
  have hc : HasDerivAt g b.D (u*0) := by simpa using hg
  have hq := quadratic_limit
    (f := fun z => J.plane (u*z) b.v (1 - b.v)) (g := fun z => g (u*z) * u)
    (D := b.D * u^2)
    (by filter_upwards [hu.eventually b.tiltDomain_nhds] with z hz
        exact (hf (u*z) hz).comp z (hasDerivAt_const_mul u))
    (by exact ((hc.comp 0 (hasDerivAt_const_mul u)).mul_const u).congr_deriv (by ring))
    (by simp [h0])
  simpa only [mul_zero] using hq

private theorem station_error_bound (c : Scales) (t : ℝ) :
    IsBoundedUnder (· ≤ ·) atTop
      (norm ∘ fun n => (ri c n t 0 : ℝ) - c.v * rk n t) := by
  refine isBoundedUnder_of_eventually_le (a := 1) (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply, Real.norm_eq_abs, ri, station, mul_zero, add_zero, abs_le]
  exact ⟨by linarith [Int.lt_floor_add_one (c.v * rk n t)],
    sub_nonpos.mpr (Int.floor_le _) |>.trans zero_le_one⟩

private theorem scale_center_identity {a k V A M : ℝ} (hv : V ≠ 0) (hc : V^3 = A^3*M) :
    k / M * (a / V⁻¹ ^ 2) / A ^ 3 = k * a / V := by
  rw [div_mul_eq_mul_div, div_div, mul_comm M, ← hc]
  field_simp

/-- The expected stationary-plane displacement at the rounded origin.
The layer rounding enters through `loc_lim`. The station rounding multiplies
a bounded error by a vanishing rescaled slope change. -/
theorem center_limit {b : Boundary} {r : Rule} (pc : b.PC r) {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    Tendsto (center b (b.pcScales pc) θ t) atTop (𝓝 (t*(2*(b.α*θ))^2/4)) := by
  let c := b.pcScales pc
  let u := b.α * θ
  obtain ⟨J,_,_⟩ := TiltWindow.exists_around_zero pc
  have hv (n : ℕ) : 0 < vertical c n :=
    mul_pos c.ha (Real.rpow_pos_of_pos (by unfold N; positivity) _)
  have hV : Tendsto (vertical c) atTop atTop :=
    Tendsto.const_mul_atTop c.ha
      ((tendsto_rpow_atTop (show (0:ℝ) < 1/3 by norm_num)).comp
        (show Tendsto N atTop atTop from
          tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
  have hiV : Tendsto (fun n => (vertical c n)⁻¹) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hV.inv_tendsto_atTop, Eventually.of_forall fun n =>
      inv_ne_zero (hv n).ne'⟩
  have hk : Tendsto (fun n => (rk n t : ℝ) / N n) atTop (𝓝 t) :=
    (loc_lim c t 0).fst_nhds
  have hmain := (hk.mul ((plane_limit J u).comp hiV)).div_const (b.α^3)
  have hnorm : t * (b.D * u^2 / 2) / b.α^3 = t * (2*u)^2 / 4 := by
    rw [show b.D * u^2 / 2 = b.α^3 * u^2 by rw [b.α_cube pc.C3_pos]; ring]
    have ha := (b.α_pos pc.C3_pos).ne'
    field_simp
    ring
  rw [hnorm] at hmain
  have hs : Tendsto (fun n => u / vertical c n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hV
  have hδ := (((J.slope_hasDerivAt b.tiltDomain_zero).continuousAt.tendsto.comp hs).sub_const
    (J.slope 0)).div_atTop hV
  have herror := hδ.zero_mul_isBoundedUnder_le (station_error_bound c t)
  have hsum := hmain.add herror
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [feasible c ht 0 0] with n hn
  have hi : 0 ≤ ri c n t 0 := by simpa [ri, station, rk] using hn.2.1
  have hj : 0 ≤ rk n t - ri c n t 0 := by simpa [ri, station, rk] using hn.2.2
  have hcast {i : ℤ} (h : 0 ≤ i) : (i.toNat : ℝ) = i := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h]
  have hc : vertical c n ^ 3 = b.α^3 * N n := by
    change (b.α * N n ^ (1/3 : ℝ)) ^ 3 = _
    rw [mul_pow, ← Real.rpow_mul_natCast (show 0 ≤ N n by unfold N; positivity)]
    norm_num
  change (rk n t : ℝ) / N n *
      ((J.plane (u * (vertical c n)⁻¹) b.v (1 - b.v) - J.plane 0 b.v (1 - b.v)) /
        (vertical c n)⁻¹ ^ 2) / b.α ^ 3 +
    (J.slope (u / vertical c n) - J.slope 0) / vertical c n *
      ((ri c n t 0 : ℝ) - c.v * rk n t) = center b c θ t n
  rw [scale_center_identity (hv n).ne' hc, ← div_eq_mul_inv]
  simp only [center, LAT04.stationaryPlane, hcast hi, hcast hj, Int.cast_sub, TiltWindow.plane,
    TiltWindow.slope, neg_zero]
  have hμ : tiltMoment b.μ 1 0 = c.mx := by
    simp only [tiltMoment, expTilt_zero, pow_one]
    rfl
  have hν : tiltMoment b.ν 1 0 = c.my := by
    simp only [tiltMoment, expTilt_zero, pow_one]
    rfl
  rw [hμ,hν, show c.v = b.v from rfl, show b.α * θ = u from rfl]
  ring

/-! ### Second moments at the observation station -/

/-- The height measured at the unperturbed characteristic. -/
def pinAt (r : Rule) (c : Scales) (t : ℝ) (n : ℕ) (w : Layer × Noise) : ℝ :=
  scaled c n (rk n t).toNat (H r w 0 (rk n t).toNat) (ri c n t 0)

attribute [local instance] diff_probability

variable {b : Boundary} {r : Rule}

private def fluct (r : Rule) (b : Boundary) (k i : ℤ) (w : Layer × Noise) : ℝ :=
  H r w 0 k.toNat i - ((i:ℝ) * meanOf b.μ + ((k:ℝ) - i) * meanOf b.ν)

private theorem forward_second (pc : b.PC r) (e : Environment) (k : ℤ)
    {i j : ℤ} (hij : i ≤ j) :
    let P := (sourceLaw b e : Measure (Layer × Noise))
    let X := fun w => (fluct r b k j w - fluct r b k i w)^2
    Integrable X P ∧ (∫ w, X w ∂P) = |(j:ℝ) - i| * b.S := by
  intro P X
  let c := b.pcScales pc
  let Y := fun (l : ℤ) (A : Layer) => A l - (c.mx - c.my)
  let s := Finset.Ioc i j
  have hm : c.mx - c.my = ∫ z, z ∂b.diffLaw := (diff_mean b).symm
  have hi : ProbabilityTheory.iIndepFun Y (iid ℤ b.diffLaw) :=
    ProbabilityTheory.iIndepFun_infinitePi
      (X := fun (_ : ℤ) (x : ℝ) => x - (c.mx - c.my)) (by fun_prop)
  have hc := WalkMoment.centered_sum (WalkMoment.centered_coordinate b c hm) hi s
  have hv : (∫ z, (z - (c.mx-c.my))^2 ∂b.diffLaw) = b.S := by
    rw [hm, ← diff_variance b, ProbabilityTheory.variance_eq_integral measurable_id.aemeasurable]
    rfl
  have hcard : (s.card : ℝ) = |(j:ℝ)-i| := by
    rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hij))]
    unfold s
    rw [Int.card_Ioc]
    exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hij)
  let G := fun w => increments (H r w 0 k.toNat)
  have hG : MeasurePreserving G P (iid ℤ b.diffLaw) :=
    stationary_heights e pc.toConditionalQuantile 0 k.toNat
  let F := fun A : Layer => ((∑ l ∈ s, Y l) A)^2
  have hXF : X = F ∘ G := by
    funext w
    change (fluct r b k j w - fluct r b k i w)^2 = ((∑ l ∈ s, Y l) (G w))^2
    rw [Finset.sum_apply]
    change _ = (∑ l ∈ Finset.Ioc i j, centered c (increments (H r w 0 k.toNat)) l)^2
    rw [← pinned_sub _ hij, pinned_centered, pinned_centered, pinned_increments,
      pinned_increments]
    unfold fluct
    change _ = (_ - (meanOf b.μ - meanOf b.ν)*j - (_ - (meanOf b.μ - meanOf b.ν)*i))^2
    ring
  have hF : Integrable F (iid ℤ b.diffLaw) := hc.int (n := 2) (by decide)
  rw [hXF]
  refine ⟨hG.integrable_comp_of_integrable hF, ?_⟩
  rw [hG.hasLaw.integral_comp hF.aestronglyMeasurable]
  exact hc.second.trans (congrArg₂ (· * ·) hcard hv)

/-- The output gradient has the product law, in either direction along a layer. -/
private theorem correction_second (pc : b.PC r) (e : Environment) (k i j : ℤ) :
    let P := (sourceLaw b e : Measure (Layer × Noise))
    let X := fun w => (fluct r b k j w - fluct r b k i w)^2
    Integrable X P ∧ (∫ w, X w ∂P) = |(j:ℝ) - i| * b.S := by
  rcases le_total i j with hij | hji
  · exact forward_second pc e k hij
  · have he (w : Layer × Noise) : (fluct r b k j w - fluct r b k i w)^2 =
        (fluct r b k i w - fluct r b k j w)^2 := by ring
    simp only [he, abs_sub_comm (j:ℝ) (i:ℝ)]
    exact forward_second pc e k hji

private theorem cast_station {i : ℤ} (hi : 0 ≤ i) : (i.toNat : ℝ) = i := by
  exact_mod_cast Int.toNat_of_nonneg hi

private theorem fluct_eq {s : ℝ} (hs : b.TiltDomain s) (r : Rule)
    {k i : ℤ} (hi : 0 ≤ i) (hik : i ≤ k) (w : Layer × Noise) :
    fluct r (b.tilt hs) k i w =
      LAT01.quadrant r 0 0 w i.toNat (k-i).toNat -
        LAT04.stationaryPlane b s i.toNat (k-i).toNat := by
  have he : i.toNat + (k-i).toNat = k.toNat := by omega
  simp only [fluct, LAT01.quadrant, LAT04.stationaryPlane_eq_means b hs, he,
    zero_add, Int.toNat_of_nonneg hi, Stationary.pinned_zero, sub_zero, cast_station hi,
    cast_station (sub_nonneg.mpr hik), Int.cast_sub]

private theorem fluct_mean (pc : b.PC r) {s : ℝ} (hs : b.TiltDomain s)
    (e : Environment) {k i : ℤ} (hi : 0 ≤ i) (hik : i ≤ k) :
    let P := (sourceLaw (b.tilt hs) e : Measure (Layer × Noise))
    Integrable (fluct r (b.tilt hs) k i) P ∧ (∫ w, fluct r (b.tilt hs) k i w ∂P) = 0 := by
  intro P
  obtain ⟨hI, hM⟩ := LAT01.quadrant_mean pc hs e 0 0 i.toNat (k-i).toNat
  change Integrable _ P at hI
  change (∫ w, LAT01.quadrant r 0 0 w i.toNat (k-i).toNat ∂P) = _ at hM
  have he := funext (fluct_eq hs r hi hik)
  rw [he]
  refine ⟨hI.sub (integrable_const _), ?_⟩
  dsimp only
  rw [integral_sub hI (integrable_const _), hM, integral_const, probReal_univ, one_smul,
    LAT04.stationaryPlane_eq_means b hs, sub_self]

private theorem char_second (src : IN01.Source) (J : TiltWindow b r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℝ) (hs : b.TiltDomain s), s ∈ Icc J.lo J.hi →
    ∀ (e : Environment) (k i : ℤ), 0 < k → 0 ≤ i → i ≤ k →
    |(i:ℝ) - b.velocity s * k| ≤ 2 →
    let P := (sourceLaw (b.tilt hs) e : Measure (Layer × Noise))
    let X := fun w => (fluct r (b.tilt hs) k i w)^2
    Integrable X P ∧ (∫ w, X w ∂P) ≤ (C * (k:ℝ)^(1/3:ℝ))^2 := by
  obtain ⟨C, hC, h⟩ := LAT04.stationary_moment_quadrant src J.pc J.ordered J.inside
  refine ⟨C*2, by positivity, ?_⟩
  intro s hs hsJ e k i hk hi hik hchar P X
  have hk' : (i.toNat:ℝ) + (↑(k-i).toNat:ℝ) = k := by
    rw [cast_station hi, cast_station (sub_nonneg.mpr hik), Int.cast_sub]
    ring
  obtain ⟨_, _, hI, hB⟩ :=
    h s hs hsJ e 0 0 i.toNat (k-i).toNat (by omega) (by rwa [hk', cast_station hi]) 2
      (by norm_num)
  simp only [Real.rpow_two, sq_abs, ← fluct_eq hs r hi hik, hk', ← Real.sqrt_eq_rpow] at hI hB
  refine ⟨hI, ?_⟩
  have hn : 0 ≤ ∫ w, X w ∂P := integral_nonneg (fun w => sq_nonneg _)
  rw [← Real.sq_sqrt hn]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hB _

private theorem sq_transfer {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable (fun w => Y w ^ 2) P)
    (hD : Integrable (fun w => (X w - Y w)^2) P) :
    Integrable (fun w => X w ^ 2) P ∧
      (∫ w, X w ^ 2 ∂P) ≤ 2 * ((∫ w, Y w ^ 2 ∂P) + ∫ w, (X w - Y w)^2 ∂P) := by
  let Z := fun w => 2 * (Y w ^ 2 + (X w - Y w)^2)
  have hZ : Integrable Z P := (hY.add hD).const_mul 2
  have hb (w : Ω) : X w ^ 2 ≤ Z w := by
    unfold Z
    nlinarith [sq_nonneg (X w - 2*Y w)]
  have hi : Integrable (fun w => X w ^ 2) P := by
    refine hZ.mono' (hX.aestronglyMeasurable.pow 2) (Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hb w
  refine ⟨hi, (integral_mono hi hZ hb).trans_eq ?_⟩
  unfold Z
  rw [integral_const_mul, integral_add hY hD]

/-- At an arbitrary station the loss in the second moment is at most linear
in its distance to the characteristic. No joint independence is used. -/
private theorem layer_second (src : IN01.Source) (J : TiltWindow b r) :
    ∃ C V : ℝ, 0 < C ∧ 0 < V ∧ ∀ (s : ℝ) (hs : b.TiltDomain s), s ∈ Icc J.lo J.hi →
    ∀ (e : Environment) (k i : ℤ), 0 < k → 0 ≤ i → i ≤ k →
    let P := (sourceLaw (b.tilt hs) e : Measure (Layer × Noise))
    let X := fun w => (fluct r (b.tilt hs) k i w)^2
    Integrable X P ∧ (∫ w, X w ∂P) ≤
      2 * ((C * (k:ℝ)^(1/3:ℝ))^2 + |(i:ℝ) - ↑⌊b.velocity s * k⌋| * V) := by
  obtain ⟨C, hC, h⟩ := char_second src J
  obtain ⟨_, V, _, hV, hvar⟩ := J.slope_bounds
  refine ⟨C, V, hC, hV, ?_⟩
  intro s hs hsJ e k i hk hi hik P X
  let j := ⌊b.velocity s * k⌋
  have hv : 0 < b.velocity s ∧ b.velocity s < 1 := (b.tilt hs).v_interior
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hj : 0 ≤ j := Int.floor_nonneg.mpr (mul_pos hv.1 hk').le
  have hjk : j ≤ k := by
    apply (Int.cast_le (R := ℝ)).mp
    exact (Int.floor_le _).trans (mul_le_of_le_one_left hk'.le hv.2.le)
  have hchar : |(j:ℝ) - b.velocity s * k| ≤ 2 := by
    unfold j
    rw [abs_le]
    constructor <;> linarith [Int.floor_le (b.velocity s * k), Int.lt_floor_add_one (b.velocity s * k)]
  obtain ⟨hY, hYB⟩ := h s hs hsJ e k j hk hj hjk hchar
  obtain ⟨hD, hDB⟩ := correction_second (J.pc.tilt hs) e k j i
  have hS : (b.tilt hs).S ≤ V := (J.slope_hasDerivAt hs).deriv ▸ (hvar s hsJ).2
  obtain ⟨hI, hB⟩ := sq_transfer (fluct_mean J.pc hs e hi hik).1 hY hD
  rw [hDB] at hB
  exact ⟨hI, hB.trans (mul_le_mul_of_nonneg_left
    (add_le_add hYB (mul_le_mul_of_nonneg_left hS (abs_nonneg _))) (by norm_num))⟩

private theorem velocity_shift (J : TiltWindow b r) (hz : 0 ∈ Icc J.lo J.hi) :
    ∃ L : ℝ, 0 < L ∧ ∀ s ∈ Icc J.lo J.hi, |b.velocity s - b.v| ≤ L * |s| := by
  obtain ⟨_, L, _, hL, h⟩ := J.velocity_bounds
  refine ⟨L, hL, fun s hs => ?_⟩
  have hd (x : ℝ) (hx : x ∈ Icc J.lo J.hi) : DifferentiableAt ℝ b.velocity x :=
    (b.velocity_hasDerivAt (J.inside x hx)).differentiableAt
  have hb (x : ℝ) (hx : x ∈ Icc J.lo J.hi) : ‖deriv b.velocity x‖ ≤ L := by
    rw [Real.norm_eq_abs, abs_of_neg (J.pc.velocity_deriv_neg (J.inside _ hx))]
    exact (h x hx).2
  simpa only [Real.norm_eq_abs, sub_zero, b.velocity_zero] using
    (convex_Icc J.lo J.hi).norm_image_sub_le_of_norm_deriv_le hd hb hz hs

private theorem floor_gap (x y : ℝ) : |(⌊x⌋:ℝ) - ↑⌊y⌋| ≤ 1 + |y - x| := by
  rw [abs_le]
  constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x, Int.floor_le y,
    Int.lt_floor_add_one y, le_abs_self (y-x), neg_le_abs (y-x)]

private theorem displacement (pc : b.PC r) {θ t L : ℝ} (ht : 0 < t) (hL : 0 < L)
    {n : ℕ} (hk : 0 < rk n t)
    {s : ℝ} (hs : s = b.α * θ / vertical (b.pcScales pc) n)
    (hshift : |b.velocity s - b.v| ≤ L * |s|) :
    |(ri (b.pcScales pc) n t 0 : ℝ) - ↑⌊b.velocity s * rk n t⌋| ≤
      ((t^(1/3:ℝ))^2 + L * |θ| * t) * (N n ^ (1/3:ℝ))^2 := by
  let u := N n ^ (1/3:ℝ)
  let a := t ^ (1/3:ℝ)
  have hn : 0 < N n := by unfold N; positivity
  have hu : 0 < u := Real.rpow_pos_of_pos hn _
  have hu3 : u^3 = N n := by
    unfold u
    rw [← Real.rpow_mul_natCast hn.le]
    norm_num
  have hk' : (1:ℝ) ≤ rk n t := by exact_mod_cast (show 1 ≤ rk n t by omega)
  have hkt : (rk n t:ℝ) ≤ N n * t := Int.floor_le _
  have h1 : 1 ≤ a^2*u^2 := by
    have h := Real.one_le_rpow (hk'.trans hkt) (show (0:ℝ) ≤ 1/3 by norm_num)
    rw [Real.mul_rpow hn.le ht.le, mul_comm] at h
    rw [← mul_pow]
    exact one_le_pow₀ h
  have hs' : |s| = |θ| / u := by
    rw [hs, param_eq pc θ, Real.rpow_neg hn.le, ← div_eq_mul_inv, abs_div, abs_of_pos hu]
  have hi : ri (b.pcScales pc) n t 0 = ⌊b.v * rk n t⌋ := by simp [ri, station]; rfl
  rw [hi]
  refine (floor_gap _ _).trans ?_
  rw [← sub_mul, abs_mul, abs_of_nonneg (show (0:ℝ) ≤ rk n t by linarith)]
  rw [hs'] at hshift
  calc
    _ ≤ a^2*u^2 + L * (|θ|/u) * (N n*t) :=
      add_le_add h1 (mul_le_mul hshift hkt (by linarith) (by positivity))
    _ = (a^2 + L * |θ| * t) * u^2 := by rw [← hu3]; field_simp

private theorem scale_second (pc : b.PC r) {θ t C V L M : ℝ} (ht : 0 < t)
    (hC : 0 < C) (hV : 0 < V) (hL : 0 < L)
    {n : ℕ} (hk : 0 < rk n t)
    {s : ℝ} (hs : s = b.α * θ / vertical (b.pcScales pc) n)
    (hshift : |b.velocity s - b.v| ≤ L * |s|)
    (hM : M ≤ 2 * ((C * (rk n t:ℝ)^(1/3:ℝ))^2 +
      |(ri (b.pcScales pc) n t 0 : ℝ) - ↑⌊b.velocity s * rk n t⌋| * V)) :
    M / vertical (b.pcScales pc) n ^ 2 ≤
      (2 * (C^2 + V) / b.α^2) * t^(2/3:ℝ) + (2 * L * V / b.α^2) * |θ| * t := by
  let u := N n ^ (1/3:ℝ)
  let a := t ^ (1/3:ℝ)
  have hn : 0 < N n := by unfold N; positivity
  have hu : 0 < u := Real.rpow_pos_of_pos hn _
  have ha : 0 < b.α := (b.pcScales pc).ha
  have hk' : (0:ℝ) < rk n t := by exact_mod_cast hk
  have hr : (rk n t:ℝ)^(1/3:ℝ) ≤ u*a := by
    unfold u a
    rw [← Real.mul_rpow hn.le ht.le]
    exact Real.rpow_le_rpow hk'.le (Int.floor_le _) (by norm_num)
  have ht' : t^(2/3:ℝ) = a^2 := by
    unfold a
    rw [← Real.rpow_mul_natCast ht.le]
    norm_num
  have hd := displacement pc ht hL hk hs hshift
  have he : vertical (b.pcScales pc) n = b.α * u := rfl
  rw [ht', he, div_le_iff₀ (by positivity)]
  calc
    M ≤ _ := hM
    _ ≤ 2 * ((C * (u*a))^2 + ((a^2 + L * |θ| * t) * u^2) * V) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hr hC.le) 2)
        (mul_le_mul_of_nonneg_right hd hV.le)) (by norm_num)
    _ = _ := by field_simp; ring

private theorem pin_eq (pc : b.PC r) (θ t : ℝ) (n : ℕ)
    (hs : b.TiltDomain (b.α*θ / vertical (b.pcScales pc) n))
    (hi : 0 ≤ ri (b.pcScales pc) n t 0) (hik : ri (b.pcScales pc) n t 0 ≤ rk n t) :
    let c := b.pcScales pc
    ∀ w, pinAt r c t n w = fluct r (b.tilt hs) (rk n t) (ri c n t 0) w / vertical c n +
      center b c θ t n := by
  intro c w
  have hk := hi.trans hik
  dsimp only [pinAt, scaled, center, fluct, c]
  rw [cast_station hk, LAT04.stationaryPlane_eq_means b hs, cast_station hi,
    cast_station (sub_nonneg.mpr hik), Int.cast_sub]
  ring

/-- Uniform in time and tilt apart from the displayed powers and the threshold
on the lattice size. In particular for θ = q t^(-1/3) the centered second
moment divided by t^(2/3) is bounded by A + B |q|. -/
theorem pin_moments_uniform (src : IN01.Source) (pc : b.PC r) :
    let c := b.pcScales pc
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ (e : Environment) (θ t : ℝ), 0 < t →
      ∀ᶠ n in atTop,
        let P := (sourceLaw (row b c (b.α*θ) n) e : Measure (Layer × Noise))
        Integrable (pinAt r c t n) P ∧
        (∫ w, pinAt r c t n w ∂P) = center b c θ t n ∧
        Integrable (fun w => (pinAt r c t n w - center b c θ t n)^2) P ∧
        (∫ w, (pinAt r c t n w - center b c θ t n)^2 ∂P) ≤
          A * t^(2/3:ℝ) + B * |θ| * t := by
  intro c
  obtain ⟨J, hz, _⟩ := TiltWindow.exists_around_zero pc
  obtain ⟨C, V, hC, hV, hmoment⟩ := layer_second src J
  obtain ⟨L, hL, hshift⟩ := velocity_shift J (Ioo_subset_Icc_self hz)
  have ha : 0 < b.α := c.ha
  refine ⟨2 * (C^2 + V) / b.α^2, 2 * L * V / b.α^2, by positivity, by positivity, ?_⟩
  intro e θ t ht
  have hs : Tendsto (fun n => b.α*θ / vertical c n) atTop (𝓝 0) := by
    simp_rw [show ∀ n, b.α*θ / vertical c n = θ * N n ^ (-(1/3:ℝ)) from param_eq pc θ]
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop (show (0:ℝ) < 1/3 by norm_num)).comp
        (show Tendsto N atTop atTop from
          tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).const_mul θ
  have hf : ∀ᶠ n in atTop, 0 < rk n t ∧ 0 ≤ ri c n t 0 ∧ ri c n t 0 ≤ rk n t := by
    filter_upwards [feasible c ht 0 0] with n hn
    have hr : rk n 0 = 0 := by simp [rk]
    have hi : ri c n 0 0 = 0 := by simp [ri, station, hr]
    rw [hr, hi] at hn
    omega
  filter_upwards [hf, hs.eventually (Icc_mem_nhds hz.1 hz.2)] with n hn hsJ
  obtain ⟨hk, hi, hik⟩ := hn
  have hdom := J.inside _ hsJ
  rw [row_eq b c (b.α*θ) n hdom]
  intro P
  obtain ⟨hI, hM⟩ := fluct_mean pc hdom e hi hik
  obtain ⟨hI2, hM2⟩ := hmoment _ hdom hsJ e _ _ hk hi hik
  have he := pin_eq pc θ t n hdom hi hik
  have hi' := hI.div_const (vertical c n)
  rw [funext he]
  dsimp only [c]
  refine ⟨hi'.add (integrable_const _), ?_, ?_⟩
  · rw [integral_add hi' (integrable_const _), integral_div, hM, zero_div, zero_add,
      integral_const, probReal_univ, one_smul]
  · simp_rw [add_sub_cancel_right, div_pow]
    refine ⟨hI2.div_const _, ?_⟩
    rw [integral_div]
    exact scale_second pc ht hC hV hL hk rfl (hshift _ hsJ) hM2

theorem pin_moments (src : IN01.Source) (pc : b.PC r) (e : Environment) (θ : ℝ)
    {t : ℝ} (ht : 0 < t) :
    let c := b.pcScales pc
    ∃ C : ℝ, ∀ᶠ n in atTop,
      let P := (sourceLaw (row b c (b.α*θ) n) e : Measure (Layer × Noise))
      Integrable (pinAt r c t n) P ∧
      (∫ w, pinAt r c t n w ∂P) = center b c θ t n ∧
      Integrable (fun w => (pinAt r c t n w - center b c θ t n)^2) P ∧
      (∫ w, (pinAt r c t n w - center b c θ t n)^2 ∂P) ≤ C := by
  obtain ⟨A, B, _, _, h⟩ := pin_moments_uniform src pc
  exact ⟨A * t^(2/3:ℝ) + B * |θ| * t, h e θ t ht⟩

/-! ### Passing the first moment through a weak limit of pin laws -/

/-- Clip at both ends before taking the real part, to include both infinities. -/
private def clipPin (k : ℕ) : BoundedContinuousFunction EReal ℝ := by
  let f : EReal → EReal := fun x => min ((k : ℝ) : EReal) (max (Real.toEReal (-(k : ℝ))) x)
  have hc : Continuous f := continuous_const.min (continuous_const.max continuous_id)
  refine BoundedContinuousFunction.mkOfCompact ⟨fun x => (f x).toReal,
    continuous_iff_continuousAt.mpr fun x => ?_⟩
  have ht : f x < ⊤ := (min_le_left _ _).trans_lt (EReal.coe_lt_top _)
  have hb : ⊥ < f x := lt_min (EReal.bot_lt_coe _)
    ((EReal.bot_lt_coe _).trans_le (le_max_left _ _))
  exact (EReal.tendsto_toReal ht.ne hb.ne').comp (hc.tendsto x)

private theorem clipPin_real (k : ℕ) (x : ℝ) :
    clipPin k x = min (k : ℝ) (max (-(k : ℝ)) x) := by
  change (min ((k : ℝ) : EReal) (max (Real.toEReal (-(k : ℝ))) ↑x)).toReal = _
  rw [← EReal.coe_strictMono.monotone.map_max, ← EReal.coe_strictMono.monotone.map_min,
    EReal.toReal_coe]

private theorem clipPin_eq {k : ℕ} {x : ℝ} (h : |x| ≤ (k : ℝ)) : clipPin k x = x := by
  rw [clipPin_real, max_eq_right (abs_le.mp h).1, min_eq_right (abs_le.mp h).2]

private theorem clipPin_bounds (k : ℕ) (x : ℝ) :
    |clipPin k x| ≤ |x| ∧ |x - clipPin k x| * (k : ℝ) ≤ x ^ 2 := by
  have hk : 0 ≤ (k : ℝ) := by positivity
  rcases le_or_gt |x| (k : ℝ) with hx | hx
  · rw [clipPin_eq hx, sub_self, abs_zero, zero_mul]
    exact ⟨le_rfl, sq_nonneg _⟩
  rw [clipPin_real]
  rcases le_total 0 x with hx' | hx'
  · rw [abs_of_nonneg hx'] at hx
    rw [max_eq_right (by linarith), min_eq_left hx.le, abs_of_nonneg hk, abs_of_nonneg hx',
      abs_of_nonneg (sub_nonneg.mpr hx.le)]
    exact ⟨hx.le, by nlinarith [sq_nonneg (x - k)]⟩
  · rw [abs_of_nonpos hx'] at hx
    rw [max_eq_left (by linarith), min_eq_right (by linarith), abs_neg, abs_of_nonneg hk,
      abs_of_nonpos hx', abs_of_nonpos (by linarith : x - -(k : ℝ) ≤ 0)]
    exact ⟨hx.le, by nlinarith [sq_nonneg (x + k)]⟩

private theorem clipPin_integrable {A : Type} [MeasurableSpace A] {X : A → ℝ}
    (P : ProbabilityMeasure A) (hX : Measurable X) (k : ℕ) :
    Integrable (fun w => clipPin k (X w)) (P : Measure A) :=
  ((clipPin k).integrable _).comp_measurable hX.coe_real_ereal

private theorem centered_bound {A : Type} [MeasurableSpace A] {X g : A → ℝ}
    {P : Measure A} [IsProbabilityMeasure P] {d C : ℝ}
    (hi : Integrable (fun w => (X w - d)^2) P)
    (hb : (∫ w, (X w - d)^2 ∂P) ≤ C)
    (hg : Integrable g P) (hle : ∀ w, g w ≤ X w ^ 2 + 1) :
    (∫ w, g w ∂P) ≤ 2 * C + (2 * d^2 + 1) := by
  have he (w : A) : g w ≤ 2 * (X w - d)^2 + (2 * d^2 + 1) := by
    nlinarith [hle w, sq_nonneg (X w - 2 * d)]
  refine (integral_mono hg ((hi.const_mul 2).add (integrable_const (2 * d^2 + 1))) he).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (hi.const_mul 2) (integrable_const _), integral_const_mul, integral_const]
  simp only [probReal_univ, one_smul]
  linarith

/-- A quantitative uniform integrability bound with the actual changing
probability laws. One lattice threshold works for every cutoff. -/
theorem pin_tails (src : IN01.Source) (pc : b.PC r) (e : Environment)
    (θ : ℝ) {t : ℝ} (ht : 0 < t) :
    let X := pinAt r (b.pcScales pc) t
    ∃ n₀ : ℕ, ∃ M : ℝ, 0 < M ∧ ∀ n ≥ n₀, ∀ R : ℝ, 0 < R →
      let P := (CMP05.sampleLaw pc e θ n : Measure (Layer × Noise))
      Integrable (X n) P ∧
        (∫ w in {w | R ≤ |X n w|}, |X n w| ∂P) ≤ M / R := by
  intro X
  obtain ⟨C,hC⟩ := pin_moments src pc e θ ht
  let d := center b (b.pcScales pc) θ t
  let a := t * (2 * (b.α * θ))^2 / 4
  let M := 2 * |C| + (2 * (|a| + 1)^2 + 1)
  have hd : ∀ᶠ n in atTop, |d n| < |a| + 1 :=
    (center_limit pc ht θ).abs.eventually (gt_mem_nhds (by linarith : |a| < |a| + 1))
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.1 (hC.and hd)
  refine ⟨n₀,M,by unfold M; positivity,?_⟩
  intro n hn R hR P
  obtain ⟨⟨hi,_,hi₂,hb⟩,hdn⟩ := hn₀ n hn
  refine ⟨hi, (le_div_iff₀ hR).mpr ?_⟩
  let s := {w | R ≤ |X n w|}
  have hx : Measurable (X n) := by
    have hH (k : ℕ) (i : ℤ) : Measurable (fun w => H r w 0 k i) := by
      induction k generalizing i with
      | zero =>
        simp only [H_zero]
        exact (pinned_eval_meas _).comp measurable_fst
      | succ k ih =>
        simp only [H_step, increments]
        exact (ih _).add (r.hθ.comp (((measurable_pi_apply _).comp measurable_snd).prodMk
          ((ih _).sub (ih _))))
    unfold X pinAt scaled
    exact ((hH _ _).sub measurable_const).div_const _
  have hs : MeasurableSet s := measurableSet_le measurable_const (continuous_abs.measurable.comp hx)
  rw [← integral_indicator hs, ← integral_mul_const]
  have hg : Integrable (fun w => s.indicator (fun v => |X n v|) w * R) P :=
    (hi.abs.indicator hs).mul_const R
  refine (centered_bound hi₂ hb hg ?_).trans ?_
  · intro w
    change s.indicator (fun v => |X n v|) w * R ≤ X n w ^ 2 + 1
    by_cases hw : w ∈ s
    · rw [indicator_of_mem hw]
      have h := mul_le_mul_of_nonneg_left (show R ≤ |X n w| from hw) (abs_nonneg (X n w))
      nlinarith [sq_abs (X n w)]
    · rw [indicator_of_notMem hw]
      nlinarith [sq_nonneg (X n w)]
  · have hsq := pow_le_pow_left₀ (abs_nonneg (d n)) hdn.le 2
    rw [sq_abs] at hsq
    change 2 * C + (2 * d n ^ 2 + 1) ≤ M
    unfold M
    linarith [le_abs_self C]

private theorem integrable_of_clipPin {B : Type} [MeasurableSpace B] {Y : B → ℝ}
    (Q : ProbabilityMeasure B) (hY : Measurable Y) {M : ℝ}
    (hb : ∀ k, (∫ w, |clipPin k (Y w)| ∂(Q : Measure B)) ≤ M) :
    Integrable Y (Q : Measure B) := by
  let s := fun k : ℕ => {w | |Y w| ≤ (k : ℝ)}
  have hs : AECover (Q : Measure B) atTop s :=
    ⟨ae_of_all _ fun w => tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |Y w|),
      fun _ => measurableSet_le (continuous_id.abs.measurable.comp hY) measurable_const⟩
  apply hs.integrable_of_integral_norm_bounded M
  · intro k
    exact (clipPin_integrable Q hY k).integrableOn.congr_fun
      (fun _ hw => clipPin_eq hw) (hs.measurableSet k)
  · refine Eventually.of_forall fun k => ?_
    have he : EqOn (fun w => ‖Y w‖) (fun w => |clipPin k (Y w)|) (s k) := by
      intro w hw
      change |Y w| ≤ (k : ℝ) at hw
      simp only [Real.norm_eq_abs, clipPin_eq hw]
    rw [setIntegral_congr_fun (hs.measurableSet k) he]
    exact (setIntegral_le_integral (clipPin_integrable Q hY k).abs
      (ae_of_all _ fun _ => abs_nonneg _)).trans (hb k)

/-- Weak convergence on the compactified line identifies the limiting first
moment once the centered second moments are eventually bounded. -/
theorem mean_of_weak {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (P : ℕ → ProbabilityMeasure A) (Q : ProbabilityMeasure B)
    (X : ℕ → A → ℝ) (Y : B → ℝ) (hX : ∀ n, Measurable (X n)) (hY : Measurable Y)
    (hw : Tendsto (fun n => (P n).map (fun w => (X n w : EReal))) atTop
      (𝓝 (Q.map (fun w => (Y w : EReal)))))
    {d : ℕ → ℝ} {a C : ℝ} (hd : Tendsto d atTop (𝓝 a))
    (h : ∀ᶠ n in atTop, Integrable (X n) (P n : Measure A) ∧
      (∫ w, X n w ∂(P n : Measure A)) = d n ∧
      Integrable (fun w => (X n w - d n)^2) (P n : Measure A) ∧
      (∫ w, (X n w - d n)^2 ∂(P n : Measure A)) ≤ C) :
    Integrable Y (Q : Measure B) ∧ (∫ w, Y w ∂(Q : Measure B)) = a := by
  have ht (f : BoundedContinuousFunction EReal ℝ) :
      Tendsto (fun n => ∫ w, f (X n w) ∂(P n : Measure A)) atTop
        (𝓝 (∫ w, f (Y w) ∂(Q : Measure B))) := by
    have hw' := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hw f
    simp only [ProbabilityMeasure.toMeasure_map] at hw'
    rw [integral_map hY.coe_real_ereal.aemeasurable f.continuous.aestronglyMeasurable] at hw'
    exact hw'.congr' (Eventually.of_forall fun n =>
      integral_map (hX n).coe_real_ereal.aemeasurable f.continuous.aestronglyMeasurable)
  let M := 2 * C + (2 * a^2 + 1)
  have hM : Tendsto (fun n => 2 * C + (2 * d n^2 + 1)) atTop (𝓝 M) :=
    tendsto_const_nhds.add (((hd.pow 2).const_mul 2).add tendsto_const_nhds)
  have hY' : Integrable Y (Q : Measure B) := by
    refine integrable_of_clipPin Q hY (M := M) fun k => ?_
    let F := BoundedContinuousFunction.mkOfCompact
      ⟨fun z => |clipPin k z|, (clipPin k).continuous.abs⟩
    refine le_of_tendsto_of_tendsto (ht F) hM ?_
    filter_upwards [h] with n hn
    refine centered_bound hn.2.2.1 hn.2.2.2 (clipPin_integrable (P n) (hX n) k).abs ?_
    intro w
    refine (clipPin_bounds k (X n w)).1.trans ?_
    nlinarith [sq_abs (X n w), sq_nonneg (|X n w| - 1)]
  refine ⟨hY', ?_⟩
  have herr (k : ℕ) : |(∫ w, clipPin k (Y w) ∂(Q : Measure B)) - a| * (k : ℝ) ≤ M := by
    refine le_of_tendsto_of_tendsto (((ht (clipPin k)).sub hd).abs.mul_const (k : ℝ)) hM ?_
    filter_upwards [h] with n hn
    obtain ⟨hi, he, hj, hb⟩ := hn
    have ht' := (clipPin_integrable (P n) (hX n) k).sub hi
    nth_rw 1 [← he]
    rw [← integral_sub (clipPin_integrable (P n) (hX n) k) hi]
    refine (mul_le_mul_of_nonneg_right abs_integral_le_integral_abs (Nat.cast_nonneg k)).trans ?_
    rw [← integral_mul_const]
    refine centered_bound hj hb (ht'.abs.mul_const (k : ℝ)) ?_
    intro w
    rw [abs_sub_comm (clipPin k (X n w))]
    exact (clipPin_bounds k (X n w)).2.trans (le_add_of_nonneg_right zero_le_one)
  have hlim : Tendsto (fun k => ∫ w, clipPin k (Y w) ∂(Q : Measure B)) atTop
      (𝓝 (∫ w, Y w ∂(Q : Measure B))) := by
    refine tendsto_integral_of_dominated_convergence (fun w => |Y w|)
      (fun k => (clipPin_integrable Q hY k).aestronglyMeasurable) hY'.abs
      (fun k => ae_of_all _ fun w => ?_) (ae_of_all _ fun w => ?_)
    · rw [Real.norm_eq_abs]
      exact (clipPin_bounds k (Y w)).1
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |Y w|)]
        with k hk
      exact (clipPin_eq hk).symm
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  have hzero : Tendsto (fun k : ℕ => M / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine le_of_tendsto_of_tendsto ((hlim.sub tendsto_const_nhds).abs) hzero ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  exact (le_div_iff₀ (by positivity : 0 < (k : ℝ))).mpr (herr k)

/-! ### The variational mean -/

/-- The rounded layer and station in the joint comparison are exactly
those used in the moment estimates. -/
private theorem same_pin (r : Rule) (c : Scales) (p : Times) (hs : p.s = 0) (n : ℕ) :
    Stationary.pin r c p n = pinAt r c p.t n := by
  funext w
  simp [Stationary.pin, pinAt, hs, rk]

/-- At each positive rational time, the limit of the prelimit means is the
mean of the actual unpinned variational output. -/
theorem rational_mean (src : IN01.Source) (pc : b.PC r) {e : Environment}
    (hd : VertexSharp r (b.pcScales pc) e) {φ : ℕ → ℕ} {μ : Law} {W : ProfileLaw}
    (hφ : StrictMono φ) (hl : Tendsto (laws r (b.pcScales pc) e ∘ φ) atTop (𝓝 μ))
    (hw : TwoSided W) (p : Times) (hs : p.s = 0) (ht : 0 < (p.t : ℝ)) (m : ℝ) :
    ∃ Y, CMP05.Output W μ p.t ht m Y ∧ Integrable (fun v => Y v 0) (inputLaw W μ) ∧
      (∫ v, Y v 0 ∂inputLaw W μ) = p.t * m^2 / 4 := by
  obtain ⟨θ,rfl⟩ := CMP05.slope pc m
  obtain ⟨Y,ho,a,ha,hwk⟩ := CMP05.rational_output pc hd hφ hl hw θ p hs ht
  refine ⟨Y,ho,?_⟩
  let c := b.pcScales pc
  obtain ⟨C,hC⟩ := pin_moments src pc e θ ht
  have hm (n : ℕ) : Measurable (pinAt r c p.t (a n)) := by
    rw [← same_pin r c p hs]
    exact pin_meas _ _ _ _
  simp_rw [same_pin r (b.pcScales pc) p hs] at hwk
  exact mean_of_weak (fun n => CMP05.sampleLaw pc e θ (a n)) (W.prod μ)
    (fun n => pinAt r c p.t (a n)) (fun v => Y v 0) hm
    ((ContinuousMap.measurable_eval (0:ℝ)).comp ho.meas) hwk
    ((center_limit pc ht θ).comp ha.tendsto_atTop) (ha.tendsto_atTop.eventually hC)

/-- Proposition `prop:forward`, including integrability and the exact pin
mean, for every positive real duration and every real drift. -/
theorem evolution (src : IN01.Source) (pc : b.PC r) {e : Environment}
    (hd : VertexSharp r (b.pcScales pc) e) {φ : ℕ → ℕ} {μ : Law} {W : ProfileLaw}
    (hφ : StrictMono φ) (hl : Tendsto (laws r (b.pcScales pc) e ∘ φ) atTop (𝓝 μ))
    (hw : TwoSided W) : REF06.BrownianEvolution W μ := by
  intro t ht m
  let h : Duration := ⟨t,ht⟩
  obtain ⟨ψ,hψ,hk⟩ := CMP05.reindex hφ hl h
  let p : Times := ⟨0,1,by norm_num⟩
  let u := (h : ℝ) ^ (1/3 : ℝ) * m
  obtain ⟨Y,ho,hi,he⟩ := rational_mean src pc hd hψ hk hw p rfl (by norm_num [p]) u
  have hy : CMP05.Output W (μ.map (CMP05.dilate h)) 1 zero_lt_one u Y := by
    simpa [p] using ho
  obtain ⟨V,hv,hmean⟩ := CMP05.scale_output hw h m hy
  exact ⟨V,hv.meas,hv.realises,hv.invariant,hmean ⟨hi,by simpa [p,u] using he⟩⟩

end KSZ.Work.CMP06

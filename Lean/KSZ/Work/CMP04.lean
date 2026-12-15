import KSZ.WalkDonsker
import KSZ.Work.CMP80
import KSZ.Velocity

/-!
# Moving-tilt stationary walk (§5.2)

The base PC scales and plane are kept fixed. A finite rounded increment of a
row is an exact exponential tilt of the base increment. Paired bounded tests
pass this identity through a weak limit. Uniform fourth moments of the
recentered array yield tightness, and disjoint blocks recover the full
two-sided law. Finally a stopped exponential product bounds both signs on
each half-line, with no cutoff in the number of stations.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace KSZ.Model.Stationary.MovingTilt
attribute [local instance] diff_probability

variable {b : Boundary} {r : Rule} {c : Scales}

private theorem scale_pos (c : Scales) (n : ℕ) : 0 < vertical c n :=
  mul_pos c.ha (Real.rpow_pos_of_pos (by unfold N; positivity) _)

private theorem scale_lim (c : Scales) : Tendsto (vertical c) atTop atTop :=
  Tendsto.const_mul_atTop c.ha
    ((tendsto_rpow_atTop (show (0:ℝ) < 1/3 by norm_num)).comp
      (show Tendsto N atTop atTop from
        tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))

private theorem param_lim (c : Scales) (t : ℝ) :
    Tendsto (fun n => t / vertical c n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (scale_lim c)

/-- Out-of-domain initial rows are immaterial. Eventually this is the
opposite exponential tilt of the two input laws, with the original scales. -/
def row (b : Boundary) (c : Scales) (t : ℝ) (n : ℕ) : Boundary := by
  classical
  exact if hs : b.TiltDomain (t / vertical c n) then b.tilt hs else b

theorem row_eq (b : Boundary) (c : Scales) (t : ℝ) (n : ℕ)
    (hs : b.TiltDomain (t / vertical c n)) : row b c t n = b.tilt hs := by
  classical
  unfold row
  split
  · rfl
  · contradiction

theorem param_eq (h : b.PC r) (θ : ℝ) (n : ℕ) :
    b.α * θ / vertical (b.pcScales h) n = θ * N n ^ (-(1/3 : ℝ)) := by
  change b.α * θ / (b.α * N n ^ (1/3 : ℝ)) = _
  rw [Real.rpow_neg (by unfold N; positivity), ← div_eq_mul_inv, mul_div_mul_left _ _ (show 0 < b.α from (b.pcScales h).ha).ne']

/-- The eventually admissible row uses precisely the prescribed tilt. -/
theorem admissible (h : b.PC r) (θ : ℝ) :
    ∀ᶠ n in atTop, b.TiltDomain (b.α * θ / vertical (b.pcScales h) n) :=
  (param_lim _ _).eventually b.tiltDomain_nhds

/-- The stationary rule is unchanged, including on any initial fallback rows. -/
theorem row_pc (h : b.PC r) (c : Scales) (t : ℝ) (n : ℕ) : (row b c t n).PC r := by
  classical
  unfold row
  split
  · exact h.tilt ‹_›
  · exact h

private theorem diff_domain (b : Boundary) : (0 : ℝ) ∈ interior (integrableExpSet id b.diffLaw) := by
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [b.tiltDomain_nhds] with s hs
  apply mgf_pos_iff.mp
  rw [b.mgf_difference]
  exact mul_pos (mgf_pos (interior_subset hs.1)) (mgf_pos (interior_subset hs.2))

/-! ### Exact change of law on rounded increments -/

private def blockLaw (b : Boundary) (c : Scales) (x y : ℝ) (n : ℕ) : ProbabilityMeasure ℝ :=
  (walkLaw b c n).map (fun f : Profile =>
    f (coord c n 0 (ri c n 0 y)) - f (coord c n 0 (ri c n 0 x)))

private theorem block_mgf (b : Boundary) (c : Scales) {x y : ℝ} (hxy : x ≤ y) (n : ℕ) (u : ℝ) :
    mgf id (blockLaw b c x y n : Measure ℝ) u =
      (mgf id b.diffLaw (u / vertical c n) *
        Real.exp ((u / vertical c n) * (-(c.mx-c.my)))) ^ steps c x y n := by
  let s := Finset.Ioc (ri c n 0 x) (ri c n 0 y)
  let X := fun i : ℤ => fun A : Layer => A i + (-(c.mx-c.my))
  let F := fun f : Profile => f (coord c n 0 (ri c n 0 y)) - f (coord c n 0 (ri c n 0 x))
  have hm : Measurable F := (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  have hi : iIndepFun X (iid ℤ b.diffLaw) :=
    iIndepFun_infinitePi (X := fun (_ : ℤ) (z : ℝ) => z + (-(c.mx-c.my))) (by fun_prop)
  have hx (i : ℤ) : Measurable (X i) := (measurable_pi_apply i).add measurable_const
  have he : F ∘ walk c n = fun A => (vertical c n)⁻¹ * (∑ i ∈ s, X i) A := by
    funext A
    simp only [F, Function.comp_apply, zero_coord, walk_sub c n A (ri_mono c n 0 hxy)]
    simp only [Finset.sum_apply, X, sub_eq_add_neg, div_eq_inv_mul, s]
  have hmg (i : ℤ) : mgf (X i) (iid ℤ b.diffLaw) (u / vertical c n) =
      mgf id b.diffLaw (u / vertical c n) * Real.exp ((u / vertical c n) * (-(c.mx-c.my))) := by
    have hp : MeasurePreserving (fun A : Layer => A i) (iid ℤ b.diffLaw) b.diffLaw :=
      measurePreserving_eval_infinitePi (fun _ => b.diffLaw) i
    rw [show X i = fun A : Layer => A i + (-(c.mx-c.my)) from rfl, mgf_add_const,
      ← mgf_id_map hp.aemeasurable,hp.map_eq]
  change mgf id ((walkLaw b c n : Measure Profile).map F) u = _
  rw [← (walk_law b c n).map_eq, Measure.map_map hm (walk_meas c n),
    mgf_id_map (hm.comp (walk_meas c n)).aemeasurable, he, mgf_const_mul,
    ← div_eq_inv_mul, hi.mgf_sum hx]
  simp only [hmg, Finset.prod_const, s, Int.card_Ioc, steps]

private theorem eq_of_mgf {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h0 : (0 : ℝ) ∈ interior (integrableExpSet id μ)) (he : mgf id μ = mgf id ν) : μ = ν := by
  apply Measure.ext_of_charFun
  funext t
  rw [← complexMGF_id_mul_I, ← complexMGF_id_mul_I]
  exact eqOn_complexMGF_of_mgf he
    (show ((t : ℂ) * Complex.I).re ∈ interior (integrableExpSet id μ) by simpa using h0)

private theorem block_tilt (b : Boundary) (c : Scales) (t : ℝ) {x y : ℝ} (hxy : x ≤ y) :
    ∀ᶠ n in atTop, (blockLaw (row b c t n) c x y n : Measure ℝ) =
      expTilt (blockLaw b c x y n : Measure ℝ) t := by
  filter_upwards [(param_lim c t).eventually b.tiltDomain_nhds] with n hs
  have hpos (d : Boundary) (u : ℝ) (hu : u / vertical c n ∈ integrableExpSet id d.diffLaw) :
      u ∈ integrableExpSet id (blockLaw d c x y n : Measure ℝ) := by
    apply mgf_pos_iff.mp
    rw [block_mgf d c hxy]
    exact pow_pos (mul_pos (mgf_pos hu) (Real.exp_pos _)) _
  have hb : t / vertical c n ∈ integrableExpSet id b.diffLaw := by
    apply mgf_pos_iff.mp
    rw [b.mgf_difference]
    exact mul_pos (mgf_pos (interior_subset hs.1)) (mgf_pos (interior_subset hs.2))
  let _ := expTilt_probability (hpos b t hb)
  rw [row_eq b c t n hs]
  apply eq_of_mgf
  · have h0 : Tendsto (fun u : ℝ => u / vertical c n) (𝓝 0) (𝓝 0) := by
      simpa using (show Tendsto (fun u : ℝ => u) (𝓝 0) (𝓝 0) from tendsto_id).div_const (vertical c n)
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [h0.eventually (mem_interior_iff_mem_nhds.mp (diff_domain (b.tilt hs)))] with u hu
    exact hpos _ _ hu
  · funext u
    rw [mgf_expTilt, block_mgf _ _ hxy, block_mgf _ _ hxy, block_mgf _ _ hxy,
      b.tilt_diffLaw_eq hs, mgf_expTilt, ← div_pow, add_div, add_mul, Real.exp_add]
    have he := (Real.exp_pos (t / vertical c n * (-(c.mx-c.my)))).ne'
    congr 1
    field_simp

/-- The normalization cancels for paired bounded test functions. -/
private theorem tilted_cross {μ ν : ℕ → ProbabilityMeasure ℝ} {M P : ProbabilityMeasure ℝ}
    {t : ℝ} (hm : Tendsto μ atTop (𝓝 M)) (hp : Tendsto ν atTop (𝓝 P))
    (he : ∀ᶠ n in atTop, (ν n : Measure ℝ) = expTilt (μ n : Measure ℝ) t)
    (w g f : BoundedContinuousFunction ℝ ℝ) (hw : ∀ x, Real.exp (t*x) * w x = g x) :
    (∫ x, w x * f x ∂(P : Measure ℝ)) * (∫ x, g x ∂(M : Measure ℝ)) =
      (∫ x, w x ∂(P : Measure ℝ)) * (∫ x, g x * f x ∂(M : Measure ℝ)) := by
  have hm' := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hm
  have hp' := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hp
  refine tendsto_nhds_unique_of_eventuallyEq ((hp' (w*f)).mul (hm' g))
    ((hp' w).mul (hm' (g*f))) ?_
  filter_upwards [he] with n hn
  change (∫ x, w x * f x ∂(ν n : Measure ℝ)) * (∫ x, g x ∂(μ n : Measure ℝ)) =
    (∫ x, w x ∂(ν n : Measure ℝ)) * (∫ x, g x * f x ∂(μ n : Measure ℝ))
  rw [hn, integral_expTilt, integral_expTilt]
  simp_rw [← mul_assoc, hw]
  ring

private theorem cutoff_limit (M : ProbabilityMeasure ℝ) (u : ℝ → ℝ)
    (hu : Integrable u (M : Measure ℝ)) (φ : ℕ → BoundedContinuousFunction ℝ ℝ)
    (hφ : ∀ n x, ‖φ n x‖ ≤ u x) (hlim : ∀ x, ∀ᶠ n in atTop, φ n x = u x)
    (f : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun n => ∫ x, φ n x * f x ∂(M : Measure ℝ)) atTop
      (𝓝 (∫ x, u x * f x ∂(M : Measure ℝ))) := by
  refine tendsto_integral_of_dominated_convergence (fun x => u x * ‖f‖)
    (fun n => ((φ n).continuous.mul f.continuous).aestronglyMeasurable)
    (hu.mul_const _) (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · rw [norm_mul]
    exact mul_le_mul (hφ n x) (f.norm_coe_le_norm x) (norm_nonneg _)
      ((norm_nonneg _).trans (hφ n x))
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hlim x] with n hn
    exact congrArg (· * f x) hn.symm

/-- Exponential tilting commutes with a simultaneous pair of weak limits.
Only the limiting base law needs an explicit integrability hypothesis. -/
private theorem tilted_limit {μ ν : ℕ → ProbabilityMeasure ℝ} {M P : ProbabilityMeasure ℝ}
    {t : ℝ} (hm : Tendsto μ atTop (𝓝 M)) (hp : Tendsto ν atTop (𝓝 P))
    (he : ∀ᶠ n in atTop, (ν n : Measure ℝ) = expTilt (μ n : Measure ℝ) t)
    (hi : Integrable (fun x : ℝ => Real.exp (t*x)) (M : Measure ℝ)) :
    (P : Measure ℝ) = expTilt (M : Measure ℝ) t := by
  let w := fun n : ℕ => BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : ℝ => min 1 ((n:ℝ) / Real.exp (t*x)))
    (continuous_const.min (continuous_const.div (by fun_prop) (fun _ => (Real.exp_pos _).ne')))
    1 (fun x => by rw [Real.norm_of_nonneg (by positivity)]; exact min_le_left _ _)
  let g := fun n : ℕ => BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : ℝ => min (Real.exp (t*x)) (n:ℝ)) (by fun_prop)
    (n:ℝ) (fun x => by rw [Real.norm_of_nonneg (by positivity)]; exact min_le_right _ _)
  have hw (n : ℕ) (x : ℝ) : Real.exp (t*x) * w n x = g n x := by
    change Real.exp (t*x) * min 1 ((n:ℝ) / Real.exp (t*x)) = min (Real.exp (t*x)) (n:ℝ)
    rw [mul_min_of_nonneg _ _ (Real.exp_pos _).le, mul_one, mul_div_cancel₀ _ (Real.exp_pos _).ne']
  have large (x : ℝ) : ∀ᶠ n : ℕ in atTop, Real.exp (t*x) ≤ (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  have hw' := cutoff_limit P (fun _ => 1) (integrable_const _) w
    (fun n x => by
      change ‖min 1 ((n:ℝ) / Real.exp (t*x))‖ ≤ 1
      rw [Real.norm_of_nonneg (by positivity)]
      exact min_le_left _ _)
    (fun x => (large x).mono fun n hn => min_eq_left ((one_le_div (Real.exp_pos _)).mpr hn))
  have hg' := cutoff_limit M _ hi g
    (fun n x => by
      change ‖min (Real.exp (t*x)) (n:ℝ)‖ ≤ _
      rw [Real.norm_of_nonneg (by positivity)]
      exact min_le_left _ _)
    (fun x => (large x).mono fun n hn => min_eq_left hn)
  have : IsProbabilityMeasure (expTilt (M : Measure ℝ) t) := expTilt_probability hi
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_expTilt, eq_div_iff (mgf_pos (X := id) hi).ne']
  have hw1 : Tendsto (fun n => ∫ x, w n x ∂(P : Measure ℝ)) atTop (𝓝 1) := by
    simpa using hw' 1
  have hg1 : Tendsto (fun n => ∫ x, g n x ∂(M : Measure ℝ)) atTop
      (𝓝 (mgf id (M : Measure ℝ) t)) := by
    simpa [mgf] using hg' 1
  have h := tendsto_nhds_unique_of_eventuallyEq ((hw' f).mul hg1) (hw1.mul (hg' f))
    (Eventually.of_forall fun n => tilted_cross hm hp he (w n) (g n) f (hw n))
  simpa only [one_mul] using h

private theorem gaussian_tilt (v : NNReal) (t : ℝ) :
    gaussianReal (v*t) v = expTilt (gaussianReal 0 v) t := by
  let _ : IsProbabilityMeasure (expTilt (gaussianReal 0 v) t) :=
    expTilt_probability (integrable_exp_mul_gaussianReal t)
  apply eq_of_mgf
  · apply mem_interior_iff_mem_nhds.mpr
    exact Eventually.of_forall fun u => integrable_exp_mul_gaussianReal u
  · funext u
    rw [mgf_expTilt, mgf_id_gaussianReal, mgf_id_gaussianReal, ← Real.exp_sub]
    apply congrArg Real.exp
    ring

private theorem tilted_block_limit (h : b.PC r) (t : ℝ) {x y : ℝ} (hxy : x < y)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {P : ProbabilityMeasure ℝ}
    (hp : Tendsto (fun n => blockLaw (row b (b.pcScales h) t (φ n)) (b.pcScales h) x y (φ n))
      atTop (𝓝 P)) :
    (P : Measure ℝ) = gaussianReal (2*t*(y-x)) (2*(y-x)).toNNReal := by
  have he := tilted_limit ((increment_clt h hxy).comp hφ.tendsto_atTop) hp
    (hφ.tendsto_atTop.eventually (block_tilt b (b.pcScales h) t hxy.le))
    (integrable_exp_mul_gaussianReal t)
  refine he.trans ?_
  change expTilt (gaussianReal 0 _) t = _
  rw [← gaussian_tilt, Real.coe_toNNReal _ (by linarith : 0 ≤ 2*(y-x))]
  congr 1
  ring

/-! ### Centered tightness and the deterministic slope correction -/

/-- A single fourth-moment constant works for every row of the tilted array. -/
private theorem centered_uniform {B : ℕ → Boundary} {D : ℕ → Scales} {b : Boundary}
    (he : ∀ n, (D n).mx - (D n).my = ∫ x, x ∂(B n).diffLaw)
    (hl : ∀ k : ℕ, Tendsto (fun n => ∫ x, x^k ∂(B n).diffLaw) atTop
      (𝓝 (∫ x, x^k ∂b.diffLaw))) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ s : Finset ℤ,
      Integrable (fun A : Layer => (∑ i ∈ s, (A i - ((D n).mx-(D n).my)))^4)
        (iid ℤ (B n).diffLaw) ∧
      (∫ A : Layer, (∑ i ∈ s, (A i - ((D n).mx-(D n).my)))^4 ∂iid ℤ (B n).diffLaw) ≤
        C * (s.card:ℝ)^2 := by
  obtain ⟨R,hR⟩ := (hl 4).bddAbove_range
  obtain ⟨S,hS⟩ := ((hl 1).pow 4).bddAbove_range
  let K := 8 * (|R| + |S|)
  have hk : 0 ≤ K := by unfold K; positivity
  refine ⟨1 + K + 3*(1+K)^2, by positivity, ?_⟩
  intro n s
  let ρ := (B n).diffLaw
  let d := (D n).mx - (D n).my
  let v := ∫ x, (x-d)^2 ∂ρ
  let q := ∫ x, (x-d)^4 ∂ρ
  have hraw : WalkMoment.Bound ρ (fun x => x) |R| := by
    refine ⟨measurable_id, ?_, (hR (Set.mem_range_self n)).trans (le_abs_self _)⟩
    have h : MemLp id ((4:ℕ) : ℝ≥0∞) ρ := by simpa [ρ] using diff_fourth (B n)
    apply (integrable_norm_iff (by fun_prop : AEStronglyMeasurable (fun x : ℝ => x^4) ρ)).mp
    simpa only [norm_pow, id_eq] using h.integrable_norm_pow'
  have hconst : WalkMoment.Bound ρ (fun _ => -d) |S| := by
    refine ⟨measurable_const, integrable_const _, ?_⟩
    rw [integral_const, probReal_univ, one_smul]
    have hd : d^4 ≤ S := by simpa only [d, he, pow_one] using hS (Set.mem_range_self n)
    simpa only [Even.neg_pow (show Even 4 by decide)] using hd.trans (le_abs_self S)
  have hcenter : WalkMoment.Bound ρ (fun x => x-d) K := hraw.add hconst
  have hq : q ≤ K := hcenter.bound
  have hv : v ≤ 1+K := by
    have hi : Integrable (fun x => 1 + (x-d)^4) ρ := (integrable_const _).add hcenter.int
    refine (integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg (x-d)) hi
      (ae_of_all _ fun x => ?_)).trans ?_
    · change (x-d)^2 ≤ 1 + (x-d)^4
      nlinarith [sq_nonneg ((x-d)^2 - 1)]
    · rw [integral_add (integrable_const _) hcenter.int,integral_const,probReal_univ,one_smul]
      exact add_le_add_right hq _
  let X := fun (i : ℤ) (A : Layer) => A i - d
  have hi : iIndepFun X (iid ℤ ρ) :=
    iIndepFun_infinitePi (X := fun (_ : ℤ) (x : ℝ) => x - d) (by fun_prop)
  have hs : WalkMoment.Centered (iid ℤ ρ) (∑ i ∈ s, X i)
      (s.card*v) (s.card*q + 3*(s.card:ℝ)*(s.card-1)*v^2) :=
    WalkMoment.centered_sum (WalkMoment.centered_coordinate (B n) (D n) (he n)) hi s
  have h4 := hs.fourth
  have hi4 := hs.int (n := 4) (by decide)
  simp only [Finset.sum_apply, X] at h4 hi4
  refine ⟨hi4,h4.le.trans ?_⟩
  have hc : (s.card:ℝ) ≤ (s.card:ℝ)^2 := by
    exact_mod_cast (show s.card ≤ s.card^2 by nlinarith)
  have hv0 : 0 ≤ v := integral_nonneg (fun x => sq_nonneg _)
  have hq0 : 0 ≤ q := integral_nonneg (fun x => by positivity)
  have hq' := mul_le_mul hc hq hq0 (sq_nonneg _)
  have hv' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv0 hv 2) (sq_nonneg (s.card:ℝ))
  linarith only [hq', hv', sq_nonneg (s.card:ℝ),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) s.card) (sq_nonneg v)]

private def center (c : Scales) (d : Boundary) : Scales :=
  { c with mx := ∫ x, x ∂d.diffLaw, my := 0 }

private theorem moments (b : Boundary) (c : Scales) (t : ℝ) (k : ℕ) :
    Tendsto (fun n => ∫ x, x^k ∂(row b c t n).diffLaw) atTop (𝓝 (∫ x, x^k ∂b.diffLaw)) := by
  let μ : ProbabilityMeasure ℝ := ⟨b.diffLaw,inferInstance⟩
  have ht := ((tiltMoment_hasDerivAt (μ := μ) (diff_domain b) k).continuousAt.tendsto.comp
    (param_lim c t))
  have h0 : tiltMoment μ k 0 = ∫ x, x^k ∂b.diffLaw := by rw [tiltMoment,expTilt_zero]; rfl
  rw [h0] at ht
  refine ht.congr' ?_
  filter_upwards [(param_lim c t).eventually b.tiltDomain_nhds] with n hs
  rw [row_eq _ _ _ _ hs, b.tilt_diffLaw_eq hs]
  rfl

private theorem pinned_law (b : Boundary) (c : Scales) (n : ℕ) :
    ∀ᵐ f ∂(walkLaw b c n : Measure Profile), f 0 = 0 := by
  rw [← (walk_law b c n).map_eq]
  have he : MeasurableSet {f : Profile | ¬ f 0 = 0} :=
    (isClosed_eq (continuous_eval_const _) continuous_const).measurableSet.compl
  rw [ae_iff,Measure.map_apply (walk_meas c n) he]
  simp [walk_zero]

private theorem centered_tight (b : Boundary) (c : Scales) (t : ℝ) :
    IsTightMeasureSet (Set.range (fun n =>
      (walkLaw (row b c t n) (center c (row b c t n)) n : Measure Profile))) := by
  let D := fun n => center c (row b c t n)
  refine profileTight (X := fun n => walkLaw (row b c t n) (D n) n)
    (fun n => pinned_law _ _ _) ?_
  obtain ⟨C,hc,hs⟩ := centered_uniform (D := D) (fun n => by simp [D,center]) (moments b c t)
  have ha := c.ha
  have hb := c.hb
  refine ⟨64*C*c.β^2/c.α^4,by positivity,?_⟩
  intro n x y
  have hm : Measurable (fun f : Profile => (f x - f y)^4) :=
    ((ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)).pow_const _
  have hf := walk_law (row b c t n) (D n) n
  rw [← hf.map_eq,integrable_map_measure hm.aestronglyMeasurable hf.aemeasurable,
    integral_map hf.aemeasurable hm.aestronglyMeasurable]
  simp only [Function.comp_def]
  rcases le_total y x with h | h
  · have hB := WalkMoment.forward (row b c t n) (D n) n hc (hs n) y x h
    exact ⟨hB.int,hB.bound⟩
  · have hB := WalkMoment.forward (row b c t n) (D n) n hc (hs n) x y h
    have he (A : Layer) : (walk (D n) n A x - walk (D n) n A y)^4 =
        (walk (D n) n A y - walk (D n) n A x)^4 := by ring
    simp_rw [he,abs_sub_comm x y]
    exact ⟨hB.int,hB.bound⟩

/-- Addition of a deterministic linear slope on profiles. -/
def addSlope (m : ℝ) (f : Profile) : Profile :=
  ⟨fun x => f x + m*x, f.continuous.add (continuous_const.mul continuous_id)⟩

theorem continuous_addSlope : Continuous (fun p : ℝ × Profile => addSlope p.1 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (continuous_fst.snd.eval continuous_snd).add (continuous_fst.fst.mul continuous_snd)

private def slopeCorrection (b : Boundary) (c : Scales) (n : ℕ) : ℝ :=
  ((∫ z, z ∂b.diffLaw) - (c.mx-c.my)) * space c n / vertical c n

private theorem correction_limit (h : b.PC r) (t : ℝ) :
    let c := b.pcScales h
    Tendsto (fun n => slopeCorrection (row b c t n) c n) atTop (𝓝 (2*t)) := by
  let c := b.pcScales h
  let μ : ProbabilityMeasure ℝ := ⟨b.diffLaw,inferInstance⟩
  have h0 : tiltMoment μ 1 0 = c.mx - c.my := by
    simp only [tiltMoment, expTilt_zero, pow_one]
    exact diff_mean b
  have hv : tiltVar μ 0 = b.S := by
    rw [tiltVar, expTilt_zero]
    exact diff_variance b
  have hm (n : ℕ) (hs : b.TiltDomain (t / vertical c n)) :
      (∫ z, z ∂(row b c t n).diffLaw) = tiltMoment μ 1 (t / vertical c n) := by
    rw [row_eq _ _ _ _ hs, b.tilt_diffLaw_eq, tiltMoment]
    simp only [pow_one]
    rfl
  dsimp only
  by_cases ht : t = 0
  · refine (tendsto_const_nhds (x := 2*t)).congr' ?_
    filter_upwards [(param_lim c t).eventually b.tiltDomain_nhds] with n hs
    change 2*t = slopeCorrection (row b c t n) c n
    rw [slopeCorrection, hm n hs, ht, zero_div, h0]
    ring
  have hn : Tendsto (fun n => t / vertical c n) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨param_lim c t, Eventually.of_forall fun n =>
      div_ne_zero ht (scale_pos c n).ne'⟩
  have hs := ((tiltMean_hasDerivAt (μ := μ) (diff_domain b)).tendsto_slope_zero.comp hn).mul_const
    (2*t / b.S)
  rw [hv, mul_div_cancel₀ _ b.S_pos.ne'] at hs
  refine hs.congr' ?_
  filter_upwards [(param_lim c t).eventually b.tiltDomain_nhds] with n hdom
  change (t / vertical c n)⁻¹ • (tiltMoment μ 1 (0 + t / vertical c n) - tiltMoment μ 1 0) *
      (2*t / b.S) = slopeCorrection (row b c t n) c n
  rw [zero_add, smul_eq_mul, h0, slopeCorrection, hm n hdom]
  have he : b.S * space c n = 2 * vertical c n ^ 2 := space_vertical h n
  have hsp : space c n = 2 * vertical c n ^ 2 / b.S :=
    (eq_div_iff b.S_pos.ne').mpr ((mul_comm _ _).trans he)
  rw [hsp]
  have hV := (scale_pos c n).ne'
  field_simp

private theorem range_compact (h : b.PC r) (t : ℝ) :
    let c := b.pcScales h
    IsCompact (closure (Set.range fun n => walkLaw (row b c t n) c n)) := by
  let c := b.pcScales h
  let B := row b c t
  let D := fun n => center c (B n)
  let J := fun n => walkLaw (B n) (D n) n
  let m := fun n => slopeCorrection (B n) c n
  let F := fun p : ℝ × Profile => addSlope p.1 p.2
  let G := fun p : ℝ × ProfileLaw => ((diracProba p.1).prod p.2).map F
  have hg : Continuous G :=
    (ProbabilityMeasure.continuous_map continuous_addSlope).comp
      (ProbabilityMeasure.continuous_prod.comp
        ((continuous_diracProba.comp continuous_fst).prodMk continuous_snd))
  have ht : IsTightMeasureSet {((p : ProfileLaw) : Measure Profile) | p ∈ Set.range J} := by
    apply (centered_tight b c t).subset
    rintro _ ⟨q,⟨n,rfl⟩,rfl⟩
    exact ⟨n,rfl⟩
  have hc := isCompact_closure_of_isTightMeasureSet (S := Set.range J) ht
  have hm : IsCompact (insert (2*t) (Set.range m)) := (correction_limit h t).isCompact_insert_range
  refine ((hm.prod hc).image hg).closure_of_subset ?_
  rintro _ ⟨n,rfl⟩
  refine ⟨(m n,J n),⟨Set.mem_insert_of_mem _ (Set.mem_range_self n),
    subset_closure (Set.mem_range_self n)⟩,?_⟩
  have he : (F ∘ Prod.mk (m n)) ∘ walk (D n) n = walk c n := by
    funext A
    ext x
    change walk (D n) n A x + m n * x = walk c n A x
    simp only [walk, ContinuousMap.coe_mk, lin, m, slopeCorrection, D, center, space, vertical,
      sub_zero, Int.cast_add, Int.cast_one]
    ring
  have hmk : Measurable (Prod.mk (m n) : Profile → ℝ × Profile) := measurable_const.prodMk measurable_id
  apply Subtype.ext
  change ((Measure.dirac (m n)).prod (J n : Measure Profile)).map F = (walkLaw (B n) c n : Measure Profile)
  have hf : Measurable F := continuous_addSlope.measurable
  rw [Measure.dirac_prod, Measure.map_map hf hmk, show (J n : Measure Profile) =
    (iid ℤ (B n).diffLaw).map (walk (D n) n) from rfl,
    Measure.map_map (hf.comp hmk) (walk_meas (D n) n), he]
  rfl

variable {P W : ProfileLaw} {φ : ℕ → ℕ} {ι : Type} [Fintype ι]

/-! ### Identification from disjoint increments -/

private def blocks (d : ι → ℝ × ℝ) (f : Profile) (i : ι) := f (d i).2 - f (d i).1

omit [Fintype ι] in
private theorem blocks_meas (a : ι → ℝ × ℝ) (i : ι) :
    Measurable (fun f : Profile => blocks a f i) :=
  (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)

private theorem shifted_blocks (hw : TwoSided W) (t : ℝ) (x y : ι → ℝ)
    (hxy : ∀ i, x i < y i) (hd : ∀ i j, i ≠ j → y i ≤ x j ∨ y j ≤ x i) :
    let a := fun i => (x i,y i)
    let G := fun i => (⟨gaussianReal (2*t*(y i-x i)) (2*(y i-x i)).toNNReal,
      inferInstance⟩ : ProbabilityMeasure ℝ)
    (W.map (addSlope (2*t))).map (blocks a) = ProbabilityMeasure.pi G := by
  let a := fun i => (x i,y i)
  let X := fun i => fun f : Profile => blocks a f i
  let F := fun i => fun z : ℝ => z + 2*t*(y i-x i)
  have hm : Measurable (addSlope (2*t)) :=
    (continuous_addSlope.comp (continuous_const.prodMk continuous_id)).measurable
  have hf (i) : Measurable (F i) := measurable_id.add measurable_const
  have hi : iIndepFun X (W : Measure Profile) := hw.increments x y (fun i => (hxy i).le) hd
  have he : blocks a ∘ addSlope (2*t) = fun f i => F i (X i f) := by
    funext f i
    simp only [Function.comp_apply, blocks, a, X, addSlope, ContinuousMap.coe_mk, F]
    ring
  dsimp only
  apply Subtype.ext
  change ((W : Measure Profile).map (addSlope (2*t))).map (blocks a) = Measure.pi _
  rw [Measure.map_map (Measurable.of_eval (blocks_meas a)) hm, he]
  refine ((hi.comp F hf).map_fun_eq_pi_map
    (fun i => ((hf i).comp (blocks_meas a i)).aemeasurable)).trans ?_
  congrm Measure.pi fun i => ?_
  have hw' : (W : Measure Profile).map (X i) = gaussianReal 0 (2*(y i-x i)).toNNReal := by
    have hu := (hw.increment_law (x i) (y i)).map_eq
    rw [abs_of_pos (sub_pos.mpr (hxy i))] at hu
    exact hu
  change (W : Measure Profile).map (F i ∘ X i) = gaussianReal _ _
  rw [← Measure.map_map (hf i) (blocks_meas a i), hw']
  simp only [F, gaussianReal_map_add_const, zero_add]

private theorem blocks_limit (h : b.PC r) (hw : TwoSided W) (t : ℝ) (hφ : StrictMono φ)
    (hp : Tendsto (fun n => walkLaw (row b (b.pcScales h) t (φ n)) (b.pcScales h) (φ n))
      atTop (𝓝 P))
    (x y : ι → ℝ) (hxy : ∀ i, x i < y i)
    (hd : ∀ i j, i ≠ j → y i ≤ x j ∨ y j ≤ x i) :
    (P : Measure Profile).map (fun f i => f (y i) - f (x i)) =
    (W.map (addSlope (2*t)) : Measure Profile).map (fun f i => f (y i) - f (x i)) := by
  let c := b.pcScales h
  let z := fun n u => coord c n 0 (ri c n 0 u)
  let d := fun n i => (z n (x i),z n (y i))
  let a := fun i => (x i, y i)
  let I := fun n => walkLaw (row b c t n) c n
  let M := fun n i => blockLaw (row b c t n) c (x i) (y i) n
  let G := fun i => (⟨gaussianReal (2*t*(y i-x i)) (2*(y i-x i)).toNNReal,
    inferInstance⟩ : ProbabilityMeasure ℝ)
  have ht : Tendsto (d ∘ φ) atTop (𝓝 a) := tendsto_pi_nhds.mpr fun i =>
    (coord_lim c hφ.tendsto_atTop 0 (x i)).prodMk_nhds (coord_lim c hφ.tendsto_atTop 0 (y i))
  have hcont : Continuous (fun p : (ι → ℝ × ℝ) × Profile => blocks p.1 p.2) := by
    apply continuous_pi
    intro i
    have h : Continuous (fun p : (ι → ℝ × ℝ) × Profile => p.1 i) := by fun_prop
    exact (continuous_snd.eval h.snd).sub (continuous_snd.eval h.fst)
  have hlim : Tendsto (fun n => (I (φ n)).map (blocks (d (φ n)))) atTop (𝓝 (P.map (blocks a))) :=
    SectionCopies.moving_map hp ht hcont
  have hm : Tendsto (M ∘ φ) atTop (𝓝 G) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have hcont' : Continuous (fun p : (ι → ℝ × ℝ) × Profile => blocks p.1 p.2 i) :=
      (continuous_apply i).comp hcont
    have hh := SectionCopies.moving_map hp ht hcont'
    have he : P.map (fun f => blocks a f i) = G i :=
      Subtype.ext (tilted_block_limit h t (hxy i) hφ hh)
    rw [← he]
    exact hh
  have hprod : Tendsto (fun n => ProbabilityMeasure.pi (M (φ n))) atTop
      (𝓝 (ProbabilityMeasure.pi G)) :=
    ProbabilityMeasure.continuous_pi.continuousAt.tendsto.comp hm
  have he : P.map (blocks a) = ProbabilityMeasure.pi G := by
    refine tendsto_nhds_unique_of_eventuallyEq hlim hprod ?_
    filter_upwards with n
    apply Subtype.ext
    exact (iIndepFun_iff_map_fun_eq_pi_map
      (fun i => (blocks_meas (d (φ n)) i).aemeasurable)).mp
      (rounded_independent (row b c t (φ n)) c (φ n) x y hxy hd)
  exact congrArg ProbabilityMeasure.toMeasure (he.trans (shifted_blocks hw t x y hxy hd).symm)

/-- The row at macroscopic tilt θ, always in the original spatial and vertical coordinates.
See `param_eq` for the microscopic tilt. -/
def law (h : b.PC r) (θ : ℝ) (n : ℕ) : ProfileLaw :=
  walkLaw (row b (b.pcScales h) (b.α*θ) n) (b.pcScales h) n

/-- At zero tilt the whole sequence is exactly the original stationary walk. -/
theorem law_zero (h : b.PC r) : law h 0 = walkLaw b (b.pcScales h) := by
  funext n
  let c := b.pcScales h
  have hs : b.TiltDomain (b.α * 0 / vertical c n) := by
    simpa using b.tiltDomain_nhds.self_of_nhds
  have he : (row b c (b.α * 0) n).diffLaw = b.diffLaw := by
    rw [row_eq _ _ _ _ hs, b.tilt_diffLaw_eq hs, mul_zero, zero_div, expTilt_zero]
  apply Subtype.ext
  change (iid ℤ (row b c (b.α * 0) n).diffLaw).map (walk c n) = (iid ℤ b.diffLaw).map (walk c n)
  rw [he]

/-- Two-sided invariance principle in the compact-open topology, including the
rounded stations on both sides of zero. At θ = 0 this gives the stationary limit. -/
theorem convergence (h : b.PC r) (hw : TwoSided W) (θ : ℝ) :
    Tendsto (law h θ) atTop (𝓝 (W.map (addSlope (2 * (b.α * θ))))) := by
  let c := b.pcScales h
  let t := b.α * θ
  have hc : IsCompact (closure (Set.range (law h θ))) := range_compact h t
  refine hc.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun n => subset_closure (Set.mem_range_self n)) ?_
  intro P _ hP
  obtain ⟨φ,hφ,hL⟩ := hP.tendsto_subseq
  have hp : ∀ᵐ f ∂(P : Measure Profile), f 0 = 0 := by
    let V : Set Profile := {f | f 0 ≠ 0}
    have ho : IsOpen V := isClosed_eq (continuous_eval_const (0:ℝ)) continuous_const |>.isOpen_compl
    refine ae_iff.mpr (nonpos_iff_eq_zero.mp
      ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto hL ho).trans ?_))
    refine (liminf_le_limsup).trans (limsup_le_of_le (h := ?_))
    filter_upwards with n
    exact (ae_iff.mp (pinned_law (row b c t (φ n)) c (φ n))).le
  have hW : ∀ᵐ f ∂(W.map (addSlope (2*t)) : Measure Profile), f 0 = 0 := by
    have h0 : ∀ᵐ f ∂(W : Measure Profile), f 0 = 0 := by
      simpa using hw.1.eval_zero_ae_eq_zero
    have hm : Measurable (addSlope (2*t)) :=
      (continuous_addSlope.comp (continuous_const.prodMk continuous_id)).measurable
    rw [ProbabilityMeasure.toMeasure_map, ae_map_iff hm.aemeasurable
      (isClosed_eq (continuous_eval_const _) continuous_const).measurableSet]
    simpa [addSlope] using h0
  exact profile_eq_of_increments hp hW (fun _ _ => blocks_limit h hw t hφ hL)

/-! ### Uniform one-step exponential estimates -/

/-- First order error for a *difference* of cumulants near zero.  The
linear term uses the unperturbed mean even for the tilted increment. -/
private theorem cumulant_pair (b : Boundary) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ u : ℝ × ℝ in 𝓝 (0, 0),
      0 < mgf id b.diffLaw u.1 ∧ 0 < mgf id b.diffLaw u.2 ∧
      cgf id b.diffLaw u.1 - cgf id b.diffLaw u.2 -
        (meanOf b.μ - meanOf b.ν) * (u.1 - u.2) ≤
        K * (max |u.1| |u.2| * |u.1 - u.2|) := by
  have he : ∀ᶠ u in 𝓝 (0 : ℝ), 0 < mgf id b.diffLaw u := by
    filter_upwards [b.tiltDomain_nhds] with u hu
    rw [b.mgf_difference]
    exact mul_pos (mgf_pos (interior_subset hu.1)) (mgf_pos (interior_subset hu.2))
  have h0 := diff_domain b
  obtain ⟨p, hp⟩ := analyticAt_cgf h0
  obtain ⟨K, hK, h⟩ := hp.isBigO_image_sub_norm_mul_norm_sub.exists_pos
  have hl (t : ℝ) : p 1 (fun _ => t) = (meanOf b.μ - meanOf b.ν) * t := by
    have hsn : (fun _ : Fin 1 => t) = Fin.snoc (0 : Fin 0 → ℝ) t := by
      funext i
      fin_cases i
      rfl
    rw [hsn, ← continuousMultilinearCurryFin1_apply, ← hp.fderiv_eq, fderiv_eq_deriv_mul,
      deriv_cgf_zero h0, probReal_univ, div_one]
    exact congrArg (· * t) (diff_mean b)
  refine ⟨K, hK, ?_⟩
  filter_upwards [h.bound, (continuous_fst.tendsto ((0:ℝ),(0:ℝ))).eventually he,
    (continuous_snd.tendsto ((0:ℝ),(0:ℝ))).eventually he] with u hu h₁ h₂
  refine ⟨h₁, h₂, le_of_abs_le ?_⟩
  simpa only [hl, show ((0:ℝ), (0:ℝ)) = (0:ℝ × ℝ) from rfl, sub_zero,
    Prod.norm_def, Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg
      (le_trans (abs_nonneg u.1) (le_max_left |u.1| |u.2|))] using hu

private theorem exp_step {b : Boundary} {s u m L : ℝ} (hs : b.TiltDomain s)
    (h₁ : 0 < mgf id b.diffLaw (s + u)) (h₂ : 0 < mgf id b.diffLaw s)
    (h : cgf id b.diffLaw (s + u) - cgf id b.diffLaw s - m * u ≤ L) :
    Integrable (fun x => Real.exp (u * (x - m) - L)) (b.tilt hs).diffLaw ∧
      (∫ x, Real.exp (u * (x - m) - L) ∂(b.tilt hs).diffLaw) ≤ 1 := by
  have he : mgf id (b.tilt hs).diffLaw u =
      Real.exp (cgf id b.diffLaw (s + u) - cgf id b.diffLaw s) := by
    rw [b.tilt_diffLaw_eq hs, mgf_expTilt, Real.exp_sub, exp_cgf (mgf_pos_iff.mp h₁),
      exp_cgf (mgf_pos_iff.mp h₂)]
  have hi : Integrable (fun x => Real.exp (u * x)) (b.tilt hs).diffLaw :=
    mgf_pos_iff.mp (show 0 < mgf id (b.tilt hs).diffLaw u by rw [he]; exact Real.exp_pos _)
  have hf : (fun x => Real.exp (u * (x - m) - L)) =
      fun x => Real.exp (u * x) / Real.exp (m * u + L) := by
    funext x
    rw [← Real.exp_sub]
    congr 1
    ring
  rw [hf]
  refine ⟨hi.div_const _, ?_⟩
  rw [integral_div, div_le_one (Real.exp_pos _)]
  change mgf id (b.tilt hs).diffLaw u ≤ _
  rw [he, Real.exp_le_exp]
  linarith

private theorem scaled_error {K t d v S w : ℝ} (hK : 0 < K) (hd : |d| = 1)
    (hv : 0 < v) (hscale : S * w = 2 * v ^ 2) :
    K * (max |t / v + d / v| |t / v| * |d / v|) ≤
      (2 * K * (|t| + 1) / S) / w := by
  have hu : max |t / v + d / v| |t / v| ≤ (|t| + 1) / v := by
    rw [← add_div, abs_div, abs_div, abs_of_pos hv, max_div_div_right hv.le]
    apply div_le_div_of_nonneg_right _ hv.le
    exact max_le ((abs_add_le t d).trans_eq (by rw [hd])) (by linarith)
  rw [abs_div d v, abs_of_pos hv, hd]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu
    (one_div_nonneg.mpr hv.le)) hK.le).trans_eq ?_
  rw [div_div, hscale]
  field_simp

/-- Uniform exponential supermartingale factor for either sign.  The
parameter t is the physical tilt multiplied by the vertical scale. -/
private theorem step_bound {b : Boundary} {r : Rule} (h : b.PC r) (t : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ hs : b.TiltDomain (t / vertical (b.pcScales h) n),
      ∀ d : ℝ, |d| = 1 →
        Integrable (fun x : ℝ => Real.exp (d * ((x - ((b.pcScales h).mx - (b.pcScales h).my)) /
          vertical (b.pcScales h) n) - C / space (b.pcScales h) n)) (b.tilt hs).diffLaw ∧
        (∫ x : ℝ, Real.exp (d * ((x - ((b.pcScales h).mx - (b.pcScales h).my)) /
          vertical (b.pcScales h) n) - C / space (b.pcScales h) n) ∂(b.tilt hs).diffLaw) ≤ 1 := by
  let c := b.pcScales h
  have hlim := param_lim c
  obtain ⟨K, hK, hpair⟩ := cumulant_pair b
  let C := 2 * K * (|t| + 1) / b.S
  have hC : 0 < C := div_pos (by positivity) b.S_pos
  refine ⟨C, hC, ?_⟩
  have hsign (d : ℝ) (hd : |d| = 1) :
      ∀ᶠ n in atTop, ∀ hs : b.TiltDomain (t / vertical c n),
        Integrable (fun x : ℝ => Real.exp (d * ((x - (c.mx - c.my)) / vertical c n) -
          C / space c n)) (b.tilt hs).diffLaw ∧
        (∫ x : ℝ, Real.exp (d * ((x - (c.mx - c.my)) / vertical c n) -
          C / space c n) ∂(b.tilt hs).diffLaw) ≤ 1 := by
    have hsum : Tendsto (fun n => t / vertical c n + d / vertical c n) atTop (𝓝 0) := by
      simpa using (hlim t).add (hlim d)
    filter_upwards [(hsum.prodMk_nhds (hlim t)).eventually hpair] with n hest
    intro hs
    obtain ⟨h₁, h₂, h₃⟩ := hest
    rw [add_sub_cancel_left] at h₃
    have hn' : 0 < vertical c n :=
      mul_pos c.ha (Real.rpow_pos_of_pos (by unfold N; positivity) _)
    have hb := h₃.trans (scaled_error hK hd hn' (space_vertical h n))
    have he (x : ℝ) : d * ((x - (c.mx - c.my)) / vertical c n) =
        d / vertical c n * (x - (c.mx - c.my)) := by ring
    simp_rw [he]
    exact exp_step hs h₁ h₂ hb
  filter_upwards [hsign 1 abs_one, hsign (-1) (by simp)] with n hp hm
  intro hs d hd
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hd with rfl | rfl
  · exact hp hs
  · exact hm hs

/-! ### Maximal inequality by stopping the product at first passage -/

section ProductBound

variable {Ω : Type} {Y : ℕ → Ω → ℝ}

/-- Stop multiplying as soon as the capital is at least `q`. -/
private def stopped (Y : ℕ → Ω → ℝ) (q : ℝ) : ℕ → Ω → ℝ
  | 0 => fun _ => 1
  | n + 1 => fun ω =>
      if stopped Y q n ω < q then stopped Y q n ω * Y n ω else stopped Y q n ω

private abbrev past (Y : ℕ → Ω → ℝ) (n : ℕ) : MeasurableSpace Ω :=
  ⨆ i ∈ {i | i < n}, MeasurableSpace.comap (Y i) inferInstance

private theorem stopped_meas (Y : ℕ → Ω → ℝ) (q : ℝ) (n : ℕ) :
    Measurable[past Y n] (stopped Y q n) := by
  induction n with
  | zero => exact measurable_const
  | succ n h =>
    have hle : past Y n ≤ past Y (n + 1) :=
      iSup₂_le fun i hi => le_iSup₂_of_le i (Nat.lt_succ_of_lt hi) le_rfl
    have hk := h.mono hle le_rfl
    have hy : Measurable[past Y (n + 1)] (Y n) :=
      Measurable.of_comap_le (le_iSup₂_of_le n (Nat.lt_succ_self n) le_rfl)
    rw [stopped]
    exact Measurable.ite (measurableSet_lt hk measurable_const) (hk.mul hy) hk

private theorem stopped_nonneg (hp : ∀ n ω, 0 ≤ Y n ω) (q : ℝ) (n : ℕ) (ω : Ω) :
    0 ≤ stopped Y q n ω := by
  induction n with
  | zero => exact zero_le_one
  | succ n h =>
    simp only [stopped]
    split
    · exact mul_nonneg h (hp n ω)
    · exact h

private theorem stopped_hit (Y : ℕ → Ω → ℝ) (q : ℝ) (n : ℕ) (ω : Ω) :
    q ≤ stopped Y q n ω ∨ stopped Y q n ω = ∏ i ∈ Finset.range n, Y i ω := by
  induction n with
  | zero => right; simp [stopped]
  | succ n h =>
    simp only [stopped]
    split
    next hq => exact Or.inr (by rw [h.resolve_left (not_le.mpr hq), Finset.prod_range_succ])
    next hq => exact Or.inl (le_of_not_gt hq)

variable [MeasurableSpace Ω] {μ : Measure Ω}

private theorem stopped_step {K Z : Ω → ℝ} (q : ℝ) (hi : IndepFun K Z μ)
    (hm : Measurable K) (hp : ∀ ω, 0 ≤ K ω) (hint : Integrable K μ)
    (hz : Integrable Z μ) (hE : (∫ ω, Z ω ∂μ) ≤ 1) :
    let L := fun ω => if K ω < q then K ω * Z ω else K ω
    Integrable L μ ∧ (∫ ω, L ω ∂μ) ≤ ∫ ω, K ω ∂μ := by
  let G := fun x : ℝ => if x < q then x else 0
  have hg : Measurable G :=
    Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_id measurable_const
  have hi' : IndepFun (G ∘ K) Z μ := hi.comp hg measurable_id
  have hg' : Integrable (G ∘ K) μ := by
    have he : G ∘ K = {ω | K ω < q}.indicator K := by
      funext ω
      simp [Set.indicator, G]
    rw [he]
    exact hint.indicator (measurableSet_lt hm measurable_const)
  have hgz := hi'.integrable_mul hg' hz
  have hG : 0 ≤ ∫ ω, (G ∘ K) ω ∂μ := by
    apply integral_nonneg
    intro ω
    exact ite_nonneg (hp ω) le_rfl
  have eq : (fun ω => if K ω < q then K ω * Z ω else K ω) =
      K + (G ∘ K) * Z - G ∘ K := by
    funext ω
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Function.comp_apply, G]
    split <;> ring
  dsimp only
  rw [eq]
  refine ⟨(hint.add hgz).sub hg', ?_⟩
  rw [integral_sub' (hint.add hgz) hg', integral_add' hint hgz,
    hi'.integral_mul_eq_mul_integral hg'.aestronglyMeasurable hz.aestronglyMeasurable]
  linarith [mul_le_mul_of_nonneg_left hE hG]

variable [IsProbabilityMeasure μ]

private theorem stopped_mean (hi : iIndepFun Y μ) (hm : ∀ n, Measurable (Y n))
    (hp : ∀ n ω, 0 ≤ Y n ω) (hint : ∀ n, Integrable (Y n) μ)
    (hE : ∀ n, (∫ ω, Y n ω ∂μ) ≤ 1) (q : ℝ) (n : ℕ) :
    Integrable (stopped Y q n) μ ∧ (∫ ω, stopped Y q n ω ∂μ) ≤ 1 := by
  induction n with
  | zero => exact ⟨integrable_const _, by simp [stopped]⟩
  | succ n h =>
    have hdisj : Disjoint {i : ℕ | i < n} {n} := by simp
    have hdep := indep_iSup_of_disjoint (fun i => (hm i).comap_le)
      ((iIndepFun_iff_iIndep _ _ _).mp hi) hdisj
    rw [iSup_singleton] at hdep
    have hm' := stopped_meas Y q n
    have hle : past Y n ≤ ‹MeasurableSpace Ω› := iSup₂_le fun i _ => (hm i).comap_le
    have hi' : IndepFun (stopped Y q n) (Y n) μ :=
      (IndepFun_iff_Indep _ _ _).mpr (indep_of_indep_of_le_left hdep hm'.comap_le)
    have hk := stopped_step q hi' (hm'.mono hle le_rfl) (stopped_nonneg hp q n)
      h.1 (hint n) (hE n)
    rw [stopped]
    exact ⟨hk.1, hk.2.trans h.2⟩

/-- Ville's bound for independent nonnegative factors of mean at most one.
Stopping at the first crossing makes the threshold events increasing in time. -/
private theorem product_bound (hi : iIndepFun Y μ) (hm : ∀ n, Measurable (Y n))
    (hp : ∀ n ω, 0 ≤ Y n ω) (hint : ∀ n, Integrable (Y n) μ)
    (hE : ∀ n, (∫ ω, Y n ω ∂μ) ≤ 1) (a : ℝ) :
    μ {ω | ∃ n : ℕ, Real.exp a ≤ ∏ i ∈ Finset.range n, Y i ω} ≤
      ENNReal.ofReal (Real.exp (-a)) := by
  let E := fun n => {ω | Real.exp a ≤ stopped Y (Real.exp a) n ω}
  have hE' : Monotone E := by
    apply monotone_nat_of_le_succ
    intro n ω h
    change Real.exp a ≤ stopped Y (Real.exp a) n ω at h
    change Real.exp a ≤ stopped Y (Real.exp a) (n+1) ω
    simp only [stopped, not_lt.mpr h, ↓reduceIte]
    exact h
  refine le_trans (measure_mono (t := ⋃ n, E n) ?_) ?_
  · rintro ω ⟨n,hn⟩
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    rcases stopped_hit Y (Real.exp a) n ω with h | h
    · exact h
    · exact hn.trans h.ge
  rw [hE'.measure_iUnion]
  refine iSup_le fun n => ?_
  obtain ⟨hkn,hmean⟩ := stopped_mean hi hm hp hint hE (Real.exp a) n
  have h := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall (stopped_nonneg hp (Real.exp a) n)) hkn (Real.exp a)
  rw [← ofReal_measureReal (μ := μ) (s := E n), Real.exp_neg, ← one_div]
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀' (Real.exp_pos a)).mpr (h.trans hmean))

end ProductBound

/-! ### The two signs on each half-line -/

section PinnedBound

private def station (right : Bool) (k : ℕ) : ℤ :=
  if right then (k : ℤ) else -(k : ℤ)

private def stepIndex (right : Bool) (k : ℕ) : ℤ :=
  if right then (k : ℤ) + 1 else -(k : ℤ)

private def directed (right : Bool) (d : ℝ) : ℝ := if right then d else -d

private theorem station_sum (A : Layer) (right : Bool) (d m v u : ℝ) (k : ℕ) :
    (∑ j ∈ Finset.range k, (directed right d * ((A (stepIndex right j) - m) / v) - u)) =
      d * ((pinned A (station right k) - m * station right k) / v) - k * u := by
  induction k with
  | zero => simp [station, pinned_zero]
  | succ k h =>
    rw [Finset.sum_range_succ, h]
    cases right
    · simp only [directed, stepIndex, station, Bool.false_eq_true, ↓reduceIte,
        Nat.cast_succ, Int.cast_neg, Int.cast_natCast]
      rw [← pinned_step A (-(k : ℤ)), show -((k:ℤ) + 1) = -k - 1 by omega]
      push_cast
      ring
    · simp only [directed, stepIndex, station, ↓reduceIte, Nat.cast_succ, Int.cast_natCast]
      rw [← pinned_step A ((k : ℤ) + 1), add_sub_cancel_right]
      push_cast
      ring

private def crossing (right : Bool) (c : Scales) (n : ℕ) (C a d : ℝ) : Set Layer :=
  {A | ∃ k : ℕ, C * k / space c n + a <
    d * ((pinned A (station right k) - (c.mx - c.my) * station right k) / vertical c n)}

private theorem crossing_bound (b : Boundary) (right : Bool) (c : Scales) (n : ℕ) (C a d : ℝ)
    (hstep : ∀ e : ℝ, |e| = 1 →
      Integrable (fun x : ℝ => Real.exp (e * ((x - (c.mx - c.my)) / vertical c n) -
        C / space c n)) b.diffLaw ∧
      (∫ x : ℝ, Real.exp (e * ((x - (c.mx - c.my)) / vertical c n) -
        C / space c n) ∂b.diffLaw) ≤ 1)
    (hd : |d| = 1) :
    iid ℤ b.diffLaw (crossing right c n C a d) ≤ ENNReal.ofReal (Real.exp (-a)) := by
  let g := fun x : ℝ => Real.exp (directed right d * ((x - (c.mx - c.my)) / vertical c n) -
    C / space c n)
  have hg : Measurable g := by unfold g; fun_prop
  have hg' : Integrable g b.diffLaw ∧ (∫ x, g x ∂b.diffLaw) ≤ 1 :=
    hstep _ (by cases right <;> simp [directed, hd])
  have hj : Function.Injective (stepIndex right) := by
    intro i j he
    cases right <;> simp [stepIndex] at he <;> exact he
  let Y := fun k (A : Layer) => g (A (stepIndex right k))
  have hi : iIndepFun Y (iid ℤ b.diffLaw) :=
    (iIndepFun_infinitePi (P := fun _ : ℤ => b.diffLaw) (X := fun _ => g) (fun _ => hg)).precomp hj
  have hev (k : ℕ) : MeasurePreserving (fun A : Layer => A (stepIndex right k))
      (iid ℤ b.diffLaw) b.diffLaw :=
    measurePreserving_eval_infinitePi (fun _ => b.diffLaw) _
  have he (k : ℕ) : (∫ A, Y k A ∂iid ℤ b.diffLaw) ≤ 1 := by
    change (∫ A : Layer, g (A (stepIndex right k)) ∂iid ℤ b.diffLaw) ≤ 1
    rw [← integral_map (hev k).aemeasurable hg.aestronglyMeasurable, (hev k).map_eq]
    exact hg'.2
  have htail := product_bound hi (fun k => hg.comp (hev k).measurable)
    (fun _ _ => (Real.exp_pos _).le)
    (fun k => (hev k).integrable_comp_of_integrable hg'.1) he a
  refine (measure_mono ?_).trans htail
  rintro A ⟨k,hk⟩
  refine ⟨k, ?_⟩
  unfold Y g
  rw [← Real.exp_sum, station_sum, Real.exp_le_exp]
  rw [le_sub_iff_add_le', ← mul_div_assoc, mul_comm (k : ℝ)]
  exact hk.le

/-- Both halves of the pinned walk, with a common random intercept. The positive
half uses stations `1,2,…`, the negative half uses `0,-1,…` with opposite sign. -/
private theorem pinned_bound (b : Boundary) (c : Scales) (n : ℕ) (C a : ℝ)
    (hstep : ∀ d : ℝ, |d| = 1 →
      Integrable (fun x : ℝ => Real.exp (d * ((x - (c.mx - c.my)) / vertical c n) -
        C / space c n)) b.diffLaw ∧
      (∫ x : ℝ, Real.exp (d * ((x - (c.mx - c.my)) / vertical c n) -
        C / space c n) ∂b.diffLaw) ≤ 1) :
    iid ℤ b.diffLaw {A : Layer | ∃ i : ℤ, C * |(i : ℝ)| / space c n + a <
      |(pinned A i - (c.mx - c.my)*i) / vertical c n|} ≤
        ENNReal.ofReal (4 * Real.exp (-a)) := by
  let E := fun r => crossing r c n C a 1 ∪ crossing r c n C a (-1)
  have hr (r : Bool) : iid ℤ b.diffLaw (E r) ≤
      ENNReal.ofReal (Real.exp (-a) + Real.exp (-a)) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (measure_union_le _ _).trans (add_le_add
      (crossing_bound b r c n C a _ hstep (by norm_num))
      (crossing_bound b r c n C a _ hstep (by norm_num)))
  refine (measure_mono (t := E true ∪ E false) ?_).trans ((measure_union_le _ _).trans ?_)
  · rintro A ⟨i,hi⟩
    obtain ⟨r,k,rfl⟩ : ∃ (r : Bool) (k : ℕ), station r k = i := by
      rcases le_total 0 i with h | h
      · exact ⟨true,i.toNat,Int.toNat_of_nonneg h⟩
      · exact ⟨false,(-i).toNat,by simp [station, Int.toNat_of_nonneg (neg_nonneg.mpr h)]⟩
    have habs : |(station r k : ℝ)| = (k : ℝ) := by cases r <;> simp [station]
    rw [habs,lt_abs] at hi
    have he : A ∈ E r := by
      rcases hi with h | h
      · exact Or.inl ⟨k, by simpa only [one_mul] using h⟩
      · exact Or.inr ⟨k, by simpa only [neg_one_mul] using h⟩
    cases r
    · exact Or.inr he
    · exact Or.inl he
  · refine (add_le_add (hr true) (hr false)).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)

end PinnedBound

/-! ### From station bounds to the whole profile -/

/-- The linear envelope has its only corner at a station, namely zero.
Interpolation therefore preserves the bound with exactly the same intercept. -/
private theorem lin_abs_le {f : ℤ → ℝ} {d a : ℝ}
    (h : ∀ i : ℤ, |f i| ≤ d * |(i : ℝ)| + a) (x : ℝ) : |lin f x| ≤ d * |x| + a := by
  let i := ⌊x⌋
  let u := x - i
  have hu : 0 ≤ u := sub_nonneg.mpr (Int.floor_le x)
  have hu' : 0 ≤ 1-u := by
    have hx : x < (i:ℝ) + 1 := Int.lt_floor_add_one x
    unfold u
    linarith
  have he : lin f x = (1-u)*f i + u*f (i+1) := by unfold lin; dsimp [i,u]; ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hu', abs_of_nonneg hu]
  refine (add_le_add (mul_le_mul_of_nonneg_left (h i) hu')
    (mul_le_mul_of_nonneg_left (h (i+1)) hu)).trans_eq ?_
  have hlo : (i:ℝ) ≤ x := Int.floor_le x
  have hhi : x < (i:ℝ) + 1 := Int.lt_floor_add_one x
  push_cast
  rcases le_or_gt 0 i with hi | hi
  · have hi' : 0 ≤ (i:ℝ) := by exact_mod_cast hi
    rw [abs_of_nonneg hi', abs_of_nonneg (by linarith : 0 ≤ (i:ℝ)+1), abs_of_nonneg (hi'.trans hlo)]
    unfold u
    ring
  · have hi' : (i:ℝ)+1 ≤ 0 := by exact_mod_cast (show i+1 ≤ 0 by omega)
    rw [abs_of_nonpos (by linarith : (i:ℝ) ≤ 0), abs_of_nonpos hi', abs_of_nonpos (by linarith : x ≤ 0)]
    unfold u
    ring

/-- Failure of a global linear upper bound on the absolute profile. -/
def excess (C a : ℝ) : Set Profile := {f | ∃ x : ℝ, C*|x| + a < |f x|}

theorem excess_open (C a : ℝ) : IsOpen (excess C a) := by
  rw [excess, Set.ofPred_exists]
  exact isOpen_iUnion fun x => isOpen_lt continuous_const (continuous_eval_const x).abs

/-- Exponential tails for the intercept, simultaneously over the whole real line.
In particular the slope constant is independent of both the row and the window. -/
theorem envelope (h : b.PC r) (θ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ a : ℝ,
      (law h θ n : Measure Profile) (excess C a) ≤ ENNReal.ofReal (4 * Real.exp (-a)) := by
  let c := b.pcScales h
  let t := b.α*θ
  obtain ⟨C,hC,hstep⟩ := step_bound h t
  refine ⟨C,hC,?_⟩
  filter_upwards [hstep, (param_lim c t).eventually b.tiltDomain_nhds] with n hn hs
  intro a
  change (walkLaw (row b c t n) c n : Measure Profile) (excess C a) ≤ _
  rw [row_eq _ _ _ _ hs, ← (walk_law (b.tilt hs) c n).map_eq,
    Measure.map_apply (walk_meas c n) (excess_open C a).measurableSet]
  refine (measure_mono ?_).trans (pinned_bound (b.tilt hs) c n C a (hn hs))
  rintro A ⟨x,hx⟩
  by_contra hbad
  have hA (i : ℤ) : |(pinned A i - (c.mx - c.my)*i) / vertical c n| ≤ C / space c n * |(i : ℝ)| + a := by
    rw [div_mul_eq_mul_div]
    exact le_of_not_gt (fun hi => hbad ⟨i,hi⟩)
  have hh := lin_abs_le hA (space c n * x)
  have hs' : 0 < space c n := mul_pos c.hb (Real.rpow_pos_of_pos (by unfold N; positivity) _)
  rw [abs_mul, abs_of_pos hs', ← mul_assoc, div_mul_cancel₀ _ hs'.ne'] at hh
  exact (not_lt.mpr hh) hx

/-- The window estimate in §5.2, also valid at nonintegral radii. -/
theorem maximal (h : b.PC r) (θ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ j a : ℝ, 0 ≤ j → 0 ≤ a →
      (law h θ n : Measure Profile) {f | ∃ x : ℝ, |x| ≤ j ∧ C * (j+a) < |f x|} ≤
        ENNReal.ofReal (4 * Real.exp (-(j+a))) := by
  obtain ⟨C,hC,hb⟩ := envelope h θ
  refine ⟨C+1, by positivity, ?_⟩
  filter_upwards [hb] with n hn
  intro j a _ ha
  refine (measure_mono ?_).trans (hn (j+a))
  rintro f ⟨x,hx,hf⟩
  exact ⟨x,lt_of_le_of_lt (by nlinarith) hf⟩

/-- For any tolerance one intercept suffices for all large rows, with a slope
that depends only on the model and tilt. -/
theorem tight_intercept (h : b.PC r) (θ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ≥0∞, 0 < ε → ∃ a : ℝ, 0 ≤ a ∧
      ∀ᶠ n in atTop, (law h θ n : Measure Profile) (excess C a) ≤ ε := by
  obtain ⟨C,hC,hb⟩ := envelope h θ
  refine ⟨C,hC,?_⟩
  intro ε hε
  have ht : Tendsto (fun a : ℝ => ENNReal.ofReal (4 * Real.exp (-a))) atTop (𝓝 0) := by
    have hl : Tendsto (fun a : ℝ => Real.exp (-a)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    simpa only [Function.comp_def, mul_zero, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto _).comp (hl.const_mul 4)
  obtain ⟨a,ha,he⟩ := ((eventually_ge_atTop (0:ℝ)).and (ht.eventually (gt_mem_nhds hε))).exists
  exact ⟨a, ha, hb.mono fun n hn => (hn a).trans he.le⟩

end KSZ.Model.Stationary.MovingTilt

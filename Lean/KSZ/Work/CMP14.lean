import KSZ.Work.CMP08
import KSZ.PaperEstimates
import KSZ.BrownianFarSup

/-!
# Nonlocal regularity at every cut (§6.5)

A two-sided linear allowance reduces all four exterior tests and the height
and pin tests to one event. The bound is uniform down to arbitrarily small
positive durations. At zero the barrier law is exactly its initial law.

* `physical_tail` rescales the normalized scores in either orientation.
* `ray_bound` sums them at physical mesh h^(2/3). The height factor h^(1/3)
  in the change pays for the growing number of boxes.
* `Lines.orbit` starts the transpose evolution from the dominated profile.
  The upper barrier is reflected only after that evolution.
* `comparison` supplies ten tests and the second moment for each trial.
  `Exterior.regularity` leaves precisely the six local tests for CMP-16.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal
noncomputable section
namespace KSZ.Work.CMP14
open KSZ.SectionCopies KSZ.Work.CMP08

section PhysicalScale

/-- Variational output before rescaling, with the orientation of the time section explicit. -/
def evolve (h : Duration) (rev : Bool) (g : ℝ → ℝ) (w : LocalSample) (y : ℝ) : ℝ :=
  ⨆ x : ℝ, w.1 x + g x + (if rev then timeSlice h.property w.2 y x
    else timeSlice h.property w.2 x y)

/-- A physical drift of Lipschitz constant one has normalized constant at most
the cube root of the total time. The additive intercept drops out. -/
theorem normalized_lip {h : Duration} {K : ℝ≥0} (hk : unitScale h ≤ (K:ℝ))
    {g : ℝ → ℝ} (hg : LipschitzWith 1 g) :
    LipschitzWith K (fun x => g ((unitScale h)^2*x)/unitScale h) := by
  have hs := unitScale_pos h
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hl := hg.dist_le_mul ((unitScale h)^2*x) ((unitScale h)^2*y)
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul ((unitScale h)^2) (x-y),
    abs_of_nonneg (sq_nonneg (unitScale h))] at hl
  rw [Real.dist_eq, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hs]
  apply le_trans (div_le_div_of_nonneg_right hl hs.le)
  rw [show (unitScale h)^2 * |x-y| / unitScale h = unitScale h * |x-y| by field_simp]
  exact mul_le_mul_of_nonneg_right hk (abs_nonneg _)

private theorem evolve_scaled (h : Duration) (rev : Bool) (g : ℝ → ℝ) (w : LocalSample)
    (y : ℝ) :
    evolve h rev g w y = unitScale h *
      profileOut (CMP07.sectionValue h.property rev w.2)
        (fun x => scaleInput h w.1 x + g ((unitScale h)^2*x)/unitScale h)
        (y / (unitScale h)^2) := by
  have ha := unitScale_pos h
  have hs : (h : ℝ) ^ (2/3 : ℝ) = (unitScale h) ^ 2 := by
    rw [unitScale, ← Real.rpow_mul_natCast h.property.le]
    norm_num
  have ht : (h : ℝ) ^ (-1/3 : ℝ) = (unitScale h)⁻¹ := by
    rw [neg_div, Real.rpow_neg h.property.le]
    rfl
  rw [evolve, profileOut, Real.mul_iSup_of_nonneg ha.le]
  refine Function.Surjective.iSup_congr (fun x : ℝ => x / (unitScale h) ^ 2) ?_ ?_
  · exact fun z => ⟨z * (unitScale h) ^ 2, mul_div_cancel_right₀ _ (by positivity)⟩
  · intro x
    cases rev <;> simp [CMP07.sectionValue, scaleInput_eval, hs, ht, mul_add,
      mul_div_cancel₀ _ (pow_ne_zero 2 ha.ne'), mul_div_cancel₀ _ ha.ne',
      mul_inv_cancel_left₀ ha.ne']

/-- In physical coordinates the unit interval has length h^(2/3), and a
displacement a costs the normalized tail at a/h^(1/3). The kernel needs
neither a scaling symmetry nor a transpose symmetry. -/
theorem physical_tail {W : ProfileLaw} {μ : Law} {A b : ℝ} {K : ℝ≥0}
    (hw : TwoSided W) (H : CMP07.Bound (Window.inputLaw W μ) K A b) (hA : 0 < A)
    (h : Duration) (rev : Bool) (g : ℝ → ℝ)
    (hg : LipschitzWith K (fun x => g ((unitScale h)^2*x)/unitScale h))
    (z a : ℝ) (ha : 0 ≤ a) :
    let s := unitScale h
    (Window.inputLaw W μ).real {w | ∃ y ∈ Icc (s^2*z) (s^2*(z+1)),
      a < |evolve h rev g w y - (w.1 y + g y)|} ≤ A * Real.exp (-b*(a/s)) := by
  intro s
  have hs : 0 < s := unitScale_pos h
  have hm : MeasurePreserving (Prod.map (scaleInput h) id) (Window.inputLaw W μ)
      (Window.inputLaw W μ) :=
    (scaleInput_preserving hw h).prod (MeasurePreserving.id (μ : Measure Kernel))
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  refine (measure_mono ?_).trans ((hm.measure_preimage_le _).trans
    (H h h.property rev z (a/s) (by positivity)))
  rintro ⟨B, K'⟩ ⟨y, hy, hx⟩ hgood
  have hz : y / s^2 ∈ Icc z (z+1) :=
    ⟨(le_div_iff₀ (by positivity : 0 < s^2)).mpr (by rw [mul_comm]; exact hy.1),
      (div_le_iff₀ (by positivity : 0 < s^2)).mpr (by rw [mul_comm]; exact hy.2)⟩
  have hc := hgood _ hg
  have hle := hc.change_le _ hz
  rw [hc.change_eq hz] at hle
  simp only [Prod.map_apply, id_eq] at hle
  have he := mul_le_mul_of_nonneg_left hle hs.le
  rw [← abs_of_pos hs, ← abs_mul, abs_of_pos hs, mul_sub, mul_add, scaleInput_eval,
    mul_div_cancel₀ _ (pow_ne_zero 2 hs.ne'), mul_div_cancel₀ _ hs.ne',
    mul_div_cancel₀ _ hs.ne', ← evolve_scaled h rev g (B, K') y] at he
  rw [← mul_div_assoc, mul_div_cancel₀ _ hs.ne'] at he
  exact hx.not_ge (he.trans (by linarith))

end PhysicalScale

section Rays

private theorem geometric_cover {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M k : ℝ} (hM : 0 ≤ M) (hk : 0 < k)
    {F : Set Ω} (E : ℕ → Set Ω) (hcov : ∀ᵐ w ∂P, w ∈ F → w ∈ ⋃ n, E n)
    (ht : ∀ n : ℕ, P.real (E n) ≤ M * Real.exp (n * (-k))) :
    P.real F ≤ M * (1 - Real.exp (-k))⁻¹ := by
  let q := Real.exp (-k)
  have hq : 0 ≤ q := (Real.exp_pos _).le
  have hq' : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hk)
  have hn (n : ℕ) : 0 ≤ M * q^n := mul_nonneg hM (pow_nonneg hq n)
  have hs : Summable (fun n : ℕ => M * q^n) := (summable_geometric_of_lt_one hq hq').mul_left _
  have hb (n : ℕ) : P (E n) ≤ ENNReal.ofReal (M * q^n) := by
    apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (hn n)).mpr
    rw [show q^n = Real.exp (n * (-k)) from (Real.exp_nat_mul _ _).symm]
    exact ht n
  have hu := (measure_mono_ae hcov).trans ((measure_iUnion_le _).trans (tsum_le_tsum hb))
  rw [← ENNReal.ofReal_tsum_of_nonneg hn hs] at hu
  refine ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
    (tsum_nonneg hn)).mp hu).trans_eq ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq hq']

private theorem small_threshold {a k C : ℝ} (ha : a ≤ 1) (hk : 0 < k)
    (hC : Real.exp k ≤ C) : 1 ≤ C * Real.exp (-k*a) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le)
  rw [← Real.exp_add, Real.one_le_exp_iff]
  nlinarith

private theorem inverse_gap {x : ℝ} (hx : 0 < x) :
    (1 - Real.exp (-x))⁻¹ ≤ 1 + x⁻¹ := by
  have hp := Real.exp_pos x
  apply (inv_le_iff_one_le_mul₀ (sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)))).mpr
  rw [Real.exp_neg]
  field_simp
  linarith [Real.add_one_le_exp x]

/-- At scale s the number of comparable boxes costs order 1/s.
For a ≥ 1 half the exponent pays that cost uniformly down to s = 0. -/
private theorem ray_cost {a b s T : ℝ} (ha : 1 ≤ a) (hb : 0 < b) (hs : 0 < s) (hT : s ≤ T) :
    Real.exp (-b*(a/s)) * (1 - Real.exp (-(b*s/40)))⁻¹ ≤
      (1 + 80/b^2) * Real.exp (-(b/(2*T))*a) := by
  have hT' := hs.trans_le hT
  have ha' := zero_lt_one.trans_le ha
  have hp : (b*s/40)⁻¹ ≤ (80/b^2) * (b*a/(2*s)) := by
    field_simp
    linarith
  have hm := Real.add_one_le_exp (b*a/(2*s))
  have he : (1 - Real.exp (-(b*s/40)))⁻¹ ≤
      (1 + 80/b^2) * Real.exp (b*a/(2*s)) := by
    refine (inverse_gap (by positivity)).trans ?_
    rw [add_mul, one_mul]
    exact add_le_add (Real.one_le_exp_iff.mpr (by positivity))
      (hp.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
  refine (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp]
  field_simp
  nlinarith

/-- Sum the supplied box estimates on both rays. The constants are
uniform over all scales between zero and a fixed positive upper bound. -/
theorem ray_bound {A b T : ℝ} (hA : 0 < A) (hb : 0 < b) (hT : 0 < T) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (X : Ω → ℝ → ℝ) (s : ℝ), 0 < s → s ≤ T →
      (∀ z a : ℝ, 0 ≤ a →
        P.real {w | ∃ y ∈ Icc (s^2*z) (s^2*(z+1)), a < |X w y|} ≤
          A * Real.exp (-b*(a/s))) →
      ∀ a : ℝ, 0 ≤ a →
        P.real {w | ∃ y : ℝ, a + |y|/40 < |X w y|} ≤ C * Real.exp (-c*a) := by
  let c := b/(2*T)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨max (Real.exp c) (2*A*(1+80/b^2)), c, lt_max_of_lt_left (Real.exp_pos _), hc, ?_⟩
  intro Ω _ P _ X s hs hs' ht a ha
  by_cases ha' : a ≤ 1
  · exact measureReal_le_one.trans (small_threshold ha' hc (le_max_left _ _))
  let U (n : ℕ) := a + s^2*n/40
  let E (n : ℕ) (z : ℝ) := {w | ∃ y ∈ Icc (s^2*z) (s^2*(z+1)), U n < |X w y|}
  let S (n : ℕ) := E n n ∪ E n (-(n:ℝ)-1)
  have hcov : ∀ᵐ w ∂P, (∃ y : ℝ, a + |y|/40 < |X w y|) → w ∈ ⋃ n, S n := by
    refine ae_of_all _ ?_
    rintro w ⟨y,hy⟩
    let n := ⌊|y|/s^2⌋₊
    have hlo : s^2*n ≤ |y| :=
      (le_div_iff₀' (by positivity : 0 < s^2)).mp (Nat.floor_le (by positivity))
    have hhi : |y| < s^2*((n:ℝ)+1) :=
      (div_lt_iff₀' (by positivity : 0 < s^2)).mp (Nat.lt_floor_add_one _)
    have hlevel : U n < |X w y| := by unfold U; linarith
    refine mem_iUnion.mpr ⟨n, ?_⟩
    rcases le_total 0 y with h | h
    · rw [abs_of_nonneg h] at hlo hhi
      exact Or.inl ⟨y, ⟨hlo, hhi.le⟩, hlevel⟩
    · rw [abs_of_nonpos h] at hlo hhi
      exact Or.inr ⟨y, ⟨by linarith, by linarith⟩, hlevel⟩
  refine (geometric_cover (M := 2*A*Real.exp (-b*(a/s))) (k := b*s/40)
    (by positivity) (by positivity) S hcov ?_).trans ?_
  · intro n
    have hn (z : ℝ) := ht z (U n) (by unfold U; positivity)
    refine (measureReal_union_le _ _).trans ((add_le_add (hn n) (hn (-(n:ℝ)-1))).trans_eq ?_)
    rw [← two_mul, ← mul_assoc, mul_assoc (2*A), ← Real.exp_add]
    unfold U
    congr 2
    field_simp
    ring
  · rw [mul_assoc (2*A)]
    refine (mul_le_mul_of_nonneg_left (ray_cost (le_of_not_ge ha') hb hs hs')
      (by positivity : 0 ≤ 2*A)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

private theorem brownian_exponent {a : ℝ} (ha : 1 ≤ a) (n : ℕ) :
    -((a+(n:ℝ)/40)^2)/(4*((n:ℝ)+1)) ≤
      -(1/6400)*a + n*(-(1/6400)) := by
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hu : (a+n)*((n:ℝ)+1) ≤ (a+n)^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hv : (a+n)^2 ≤ (40*(a+(n:ℝ)/40))^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  rw [div_le_iff₀ (by positivity : 0 < 4*((n:ℝ)+1))]
  linarith only [hu.trans hv]

/-- The Brownian part of the linear envelope follows by applying the
two-sided supremum estimate from the origin to each shell. -/
theorem brownian_tail {W : ProfileLaw} (hw : TwoSided W) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ a : ℝ, 0 ≤ a →
      (W : Measure Profile).real {B | ∃ y : ℝ, a + |y|/40 < |B y|} ≤
        C * Real.exp (-c*a) := by
  let c : ℝ := 1/6400
  have hc : 0 < c := by unfold c; norm_num
  refine ⟨max (Real.exp c) (8*(1-Real.exp (-c))⁻¹), c, lt_max_of_lt_left (Real.exp_pos _), hc, ?_⟩
  intro a ha
  by_cases ha' : a ≤ 1
  · exact measureReal_le_one.trans (small_threshold ha' hc (le_max_left _ _))
  let E (n : ℕ) := {B : Profile | ∃ y : ℝ, |y-0| ≤ (n:ℝ)+1 ∧ a+n/40 < |B y - B 0|}
  have hcov : ∀ᵐ B ∂(W : Measure Profile),
      (∃ y : ℝ, a + |y|/40 < |B y|) → B ∈ ⋃ n, E n := by
    filter_upwards [pinned_zero hw] with B hB
    rintro ⟨y,hy⟩
    refine mem_iUnion.mpr ⟨⌊|y|⌋₊, y, ?_, ?_⟩
    · rw [sub_zero]
      exact (Nat.lt_floor_add_one _).le
    · rw [hB, sub_zero]
      linarith [Nat.floor_le (abs_nonneg y)]
  refine (geometric_cover (M := 8*Real.exp (-c*a)) (by positivity) hc E hcov ?_).trans ?_
  · intro n
    refine (hw.sup_tail 0 (by positivity : 0 < (n:ℝ)+1)
      (by positivity : 0 ≤ a+(n:ℝ)/40)).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (brownian_exponent (le_of_not_ge ha') n)) (by norm_num)
  · rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

end Rays

section Orbit

/-- All possible deviations from the drift with a linear allowance on the rays. -/
def dev (g : ℝ → ℝ) (a : ℝ) : Set Profile :=
  {f | ∃ x : ℝ, a + |x|/20 < |f x - g x|}

theorem dev_meas (g : ℝ → ℝ) (a : ℝ) : MeasurableSet (dev g a) := by
  unfold dev
  rw [ofPred_exists]
  exact (isOpen_iUnion fun x =>
    isOpen_lt continuous_const (((continuous_eval_const x).sub continuous_const).abs)).measurableSet

/-- Drift addition is invertible. This lets us transport the raw supremum
event without asserting that the chosen output version is also valid under
the dominating law. -/
private def addDrift (c : ℝ) : Profile ≃ᵐ Profile where
  toFun := drift c
  invFun := fun f => ⟨fun x => f x + |x| - c,
    (f.continuous.add continuous_id.abs).sub continuous_const⟩
  left_inv f := by ext x; simp [drift]; ring
  right_inv f := by ext x; simp [drift]; ring
  measurable_toFun := ContinuousMap.measurable_iff_eval.mpr fun x =>
    ((ContinuousMap.measurable_eval x).sub measurable_const).add measurable_const
  measurable_invFun := ContinuousMap.measurable_iff_eval.mpr fun x =>
    ((ContinuousMap.measurable_eval x).add measurable_const).sub measurable_const

variable {W V : ProfileLaw} {μ : Law} {c : ℝ} {M : ℝ≥0}

private theorem product_bound
    (hd : ∀ E : Set Profile, MeasurableSet E →
      (V : Measure Profile) E ≤ M * (W : Measure Profile) (drift c ⁻¹' E))
    (μ : Law) (E : Set LocalSample) :
    ((V : Measure Profile).prod (μ : Measure Kernel)).real E ≤
      (M:ℝ) * (Window.inputLaw W μ).real (Prod.map (drift c) id ⁻¹' E) := by
  let e := addDrift c
  let f := e.prodCongr (MeasurableEquiv.refl Kernel)
  have he : (V : Measure Profile) ≤ M • (W : Measure Profile).map e := by
    refine Measure.le_iff.mpr fun T ht => ?_
    rw [smul_apply, e.map_apply]
    exact hd T ht
  have hp := Measure.prod_mono he (le_refl (μ : Measure Kernel))
  rw [Measure.prod_smul_left] at hp
  have hf : ((W : Measure Profile).map e).prod (μ : Measure Kernel) =
      (Window.inputLaw W μ).map f := by
    change _ = ((W : Measure Profile).prod (μ : Measure Kernel)).map (Prod.map e id)
    simpa only [Measure.map_id] using
      Measure.map_prod_map (W : Measure Profile) (μ : Measure Kernel) e.measurable measurable_id
  rw [hf] at hp
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (hp E)).trans_eq ?_
  rw [smul_apply, f.map_apply]
  change ((M:ℝ≥0∞) * _).toReal = _
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal]
  rfl

/-- Zero elapsed time is the original dominated law. -/
theorem initial_bound (O : BarrierOrbit V μ)
    (hd : ∀ E : Set Profile, MeasurableSet E →
      (V : Measure Profile) E ≤ M * (W : Measure Profile) (drift c ⁻¹' E)) (a : ℝ) :
    (O.law 0 : Measure Profile).real (dev (fun x => -|x|) a) ≤
      (M:ℝ) * (W : Measure Profile).real
        {B | ∃ x : ℝ, a + |x|/20 < |B x + (-|x| + c) - (-|x|)|} := by
  rw [O.initial]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _))
    (hd _ (dev_meas _ _))).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal]
  simp only [measureReal_def, dev, preimage_ofPred_eq, drift, ContinuousMap.coe_mk,
    sub_eq_add_neg, add_assoc]

/-- At a positive cut, use one transposed evolution from time zero.
The sign in the upper trial cancels the sign in the orbit map. -/
theorem orbit_bound (O : BarrierOrbit V μ)
    (hd : ∀ E : Set Profile, MeasurableSet E →
      (V : Measure Profile) E ≤ M * (W : Measure Profile) (drift c ⁻¹' E))
    (h : Duration) (hr : ∃ q : ℚ, (h:ℝ) = (q:ℝ)) (a : ℝ) :
    (O.law h : Measure Profile).real (dev (fun x => -|x|) a) ≤
      (M:ℝ) * (Window.inputLaw W μ).real {w | ∃ x : ℝ, a + |x|/20 <
        |evolve h true (fun x => -|x| + c) w x - (-|x|)|} := by
  have hstep := O.evolve 0 h le_rfl h.property ⟨0, by simp⟩ hr
  rw [zero_add, O.initial] at hstep
  obtain ⟨T, ht, _⟩ := hstep
  let E := {w : LocalSample | ∃ x : ℝ,
    a + |x|/20 < |transposeAt w.2 h w.1 x - (-|x|)|}
  rw [measureReal_def, ← ht.measure_preimage (dev_meas _ _).nullMeasurableSet]
  have hsub : (fun w => -T.U w) ⁻¹' dev (fun x => -|x|) a ≤ᵐ[
      (V : Measure Profile).prod (μ : Measure Kernel)] E := by
    filter_upwards [T.eq] with w hw
    rintro ⟨x, hx⟩
    refine ⟨x, ?_⟩
    change a + |x|/20 < |-(T.U w x) - (-|x|)| at hx
    rwa [hw x, neg_neg] at hx
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans
    ((product_bound hd μ E).trans_eq ?_)
  have he : Prod.map (drift c) id ⁻¹' E =
      {w : LocalSample | ∃ x : ℝ, a + |x|/20 <
        |evolve h true (fun x => -|x| + c) w x - (-|x|)|} := by
    ext ⟨B, L⟩
    simp [E, transposeAt, show 0 < (h:ℝ) from h.property, drift, evolve,
      timeSlice, sub_eq_add_neg, add_assoc]
  rw [he]

end Orbit

section WindowTests

variable {W : ProfileLaw} {μ : Law} {δ : ℝ} {σ : ProbabilityMeasure ℝ}

/-- Simultaneous linear bounds for the two barriers, input and trial output.
The bounded shift is kept separate. -/
def GoodAt (t : Trial W μ δ) (a : ℝ) (w : WindowSample) : Prop :=
  w.1.1 ∉ dev (fun x => -|x|) a ∧ w.1.2 ∉ dev (fun x => |x|) a ∧
  w.2.1.1 ∉ dev (fun _ => 0) a ∧ t.Y w.2.1 ∉ dev (fun _ => 0) a

private theorem window_preimage {α : Type} [MeasurableSpace α] {P : Measure WindowSample}
    {Q : Measure α} [IsProbabilityMeasure Q] {f : WindowSample → α}
    (hf : MeasurePreserving f P Q) (E : Set α) :
    P.real (f ⁻¹' E) ≤ Q.real E :=
  ENNReal.toReal_mono (measure_ne_top _ _) (hf.measure_preimage_le E)

theorem window_bad (d : Window W σ) (t : Trial W μ δ) (a : ℝ) :
    (d.law μ).real {w | ¬ GoodAt t a w} ≤
      (d.L : Measure Profile).real (dev (fun x => -|x|) a) +
      (d.U : Measure Profile).real (dev (fun x => |x|) a) +
      (W : Measure Profile).real (dev (fun _ => 0) a) +
      (Window.inputLaw W μ).real {w | t.Y w ∈ dev (fun _ => 0) a} := by
  let L := {w : WindowSample | w.1.1 ∈ dev (fun x => -|x|) a}
  let U := {w : WindowSample | w.1.2 ∈ dev (fun x => |x|) a}
  let B := {w : WindowSample | w.2.1.1 ∈ dev (fun _ => 0) a}
  let Y := {w : WindowSample | t.Y w.2.1 ∈ dev (fun _ => 0) a}
  have hcov : {w | ¬ GoodAt t a w} ⊆ L ∪ U ∪ B ∪ Y := by
    intro w hw
    simp only [mem_ofPred_eq, GoodAt, not_and_or, not_not] at hw
    simpa only [L, U, B, Y, mem_union, mem_ofPred_eq, or_assoc] using hw
  have h₁ : MeasurePreserving Prod.fst (d.law μ) d.barriers := measurePreserving_fst
  have h₂ : MeasurePreserving Prod.snd (d.law μ) ((Window.inputLaw W μ).prod (σ : Measure ℝ)) :=
    measurePreserving_snd
  have h₃ : MeasurePreserving (fun w => w.2.1) (d.law μ) (Window.inputLaw W μ) :=
    measurePreserving_fst.comp h₂
  have hL : MeasurePreserving (fun w => w.1.1) (d.law μ) (d.L : Measure Profile) :=
    measurePreserving_fst.comp h₁
  have hU : MeasurePreserving (fun w => w.1.2) (d.law μ) (d.U : Measure Profile) :=
    measurePreserving_snd.comp h₁
  have hB : MeasurePreserving (fun w => w.2.1.1) (d.law μ) (W : Measure Profile) :=
    measurePreserving_fst.comp h₃
  refine (measureReal_mono hcov).trans ((measureReal_union_le _ _).trans
    (add_le_add ?_ (window_preimage h₃ {w | t.Y w ∈ dev (fun _ => 0) a})))
  refine (measureReal_union_le _ _).trans
    (add_le_add ?_ (window_preimage hB (dev (fun _ => 0) a)))
  exact (measureReal_union_le _ _).trans (add_le_add (window_preimage hL _)
    (window_preimage hU _))

/-- The nonlocal tests comprise the exterior, height, shift and pin events. -/
def exterior : Window.PathTest → Prop
  | .farL | .farU | .farB | .farY | .zeroL | .zeroU | .zeroB | .zeroY | .shift | .pin => True
  | _ => False

variable {t : Trial W μ δ} {a : ℝ} {w : WindowSample} {d : Window W σ}

private theorem within_dev {f : Profile} {g : ℝ → ℝ} (hf : f ∉ dev g a) (x : ℝ) :
    |f x - g x| ≤ a + |x|/20 :=
  le_of_not_gt (fun h => hf ⟨x, h⟩)

private theorem GoodAt.zero_bounds (hw : GoodAt t a w) :
    |w.1.1 0| ≤ a ∧ |w.1.2 0| ≤ a ∧ |w.2.1.1 0| ≤ a ∧ |t.Y w.2.1 0| ≤ a := by
  simpa using And.intro (within_dev hw.1 0) (And.intro (within_dev hw.2.1 0)
    (And.intro (within_dev hw.2.2.1 0) (within_dev hw.2.2.2 0)))

/-- The input lower bound consumes the full margin: outside the window
the intercept and the linear error each cost at most |x|/20. -/
theorem GoodAt.holds (hw : GoodAt t a w) (ha : a ≤ d.innerRadius/20)
    (hp : a + |d.pin|/20 ≤ d.radius/2) (hs : |w.2.2| ≤ a) {i : Window.PathTest}
    (hi : exterior i) : d.holds t w i := by
  obtain ⟨hL,hU,hB,hY⟩ := hw.zero_bounds
  have ha' : a ≤ d.innerRadius/10 := by linarith [abs_nonneg w.2.2]
  cases i <;> try exact False.elim hi
  · intro x hx
    linarith only [ha, d.innerRadius_le hx, abs_nonneg x, (abs_le.mp (within_dev hw.1 x)).2]
  · intro x hx
    linarith only [ha, d.innerRadius_le hx, abs_nonneg x, (abs_le.mp (within_dev hw.2.1 x)).1]
  · intro x hx
    linarith only [ha, d.innerRadius_le hx, (abs_le.mp (within_dev hw.2.2.1 x)).1]
  · intro x hx
    linarith only [ha, d.innerRadius_le hx, abs_nonneg x, (abs_le.mp (within_dev hw.2.2.2 x)).2]
  · exact hL.trans ha'
  · exact hU.trans ha'
  · exact hB.trans ha'
  · exact hY.trans ha'
  · exact hs.trans ha'
  · simpa only [Window.holds, sub_zero] using (within_dev hw.2.2.1 d.pin).trans hp

theorem GoodAt.envelope (hw : GoodAt t a w) (d : Window W σ) :
    |d.envelope t w - 2*d.radius| ≤ 4*a + |w.2.2| := by
  obtain ⟨hL,hU,hB,hY⟩ := hw.zero_bounds
  rw [Window.envelope, add_sub_cancel_right, abs_of_nonneg (by positivity)]
  linarith

end WindowTests

/-- The window envelope is a random height contribution plus a deterministic
cutoff. Only the former needs a uniform two-sided exponential tail. -/
theorem envelope_bound {A b : ℝ} (hA : 0 < A) (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (X : Ω → ℝ), Measurable X → (∀ a : ℝ, 0 ≤ a →
      P.real {w | a < |X w|} ≤ A * Real.exp (-b*a)) → ∀ D : ℝ,
      Integrable (fun w => (X w + D)^2) P ∧
        (∫ w, (X w + D)^2 ∂P) ≤ C + 2*D^2 := by
  obtain ⟨r, M, hr, hM, hm⟩ := CMP08.exp_of_tail hA hb
  refine ⟨2 * (2*r)⁻¹^2 * M^4, by positivity, ?_⟩
  intro Ω _ P _ X hX ht D
  have ht' (a : ℝ) (ha : 0 ≤ a) :
      P {w | a < |X w|} ≤ ENNReal.ofReal (A * Real.exp (-b*a)) := by
    have hu := ENNReal.ofReal_le_ofReal (ht a ha)
    rwa [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)] at hu
  obtain ⟨hi, hI⟩ := hm Ω P X hX ht'
  have he (w : Ω) : (X w + D)^2 ≤
      2 * (2*r)⁻¹^2 * Real.exp (4*r*|X w|) + 2*D^2 := by
    have hx : |X w| ≤ (2*r)⁻¹ * Real.exp (2*r*|X w|) :=
      (le_inv_mul_iff₀ (by positivity : 0 < 2*r)).mpr
        (by linarith [Real.add_one_le_exp (2*r*|X w|)])
    have hx₂ := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs, mul_pow, ← Real.exp_nat_mul,
      show (2 : ℕ) * (2*r*|X w|) = 4*r*|X w| by push_cast; ring] at hx₂
    nlinarith only [hx₂, sq_nonneg (X w - D)]
  have hj := (hi.const_mul (2 * (2*r)⁻¹^2)).add (integrable_const (2*D^2))
  have hk : Integrable (fun w => (X w + D)^2) P := by
    refine hj.mono' (by fun_prop) ?_
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact he w
  refine ⟨hk, (integral_mono hk hj he).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (hi.const_mul _) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul]
  exact add_le_add_left (mul_le_mul_of_nonneg_left hI (by positivity)) _

/-- The logarithmic window pays for all ten nonlocal test probabilities. -/
theorem tail_small {t A b : ℝ} (ht : 0 < t) (hb : 0 < b) :
    ∀ᶠ m : ℕ in atTop, A * Real.exp (-b * (Real.log (1/(t/(m:ℝ)^36)))^2) ≤
      ((m:ℝ)^180)⁻¹ := by
  filter_upwards [radius_power ht (show 0 < 2*b by positivity) A 180] with m hm
  rwa [slopeRadius, show -(2*b)*((Real.log (1/(t/(m:ℝ)^36)))^2/2) =
    -b * (Real.log (1/(t/(m:ℝ)^36)))^2 by ring] at hm

/-- Both the elapsed and remaining cut clocks lie below the test horizon. -/
theorem clock_le {W : ProfileLaw} (D : Test W) {m j : ℕ} (hm : 0 < m)
    (hj : j ≤ m^36) : D.clock m j ≤ D.t := by
  calc
    _ ≤ D.clock m (m^36) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (D.duration_pos hm).le
    _ = D.t := D.clock_end hm

/-- At the paper cutoff the translated pin and the bounded external shift
fit inside the window. The square of the deterministic cutoff costs only
order m^72 for fixed horizon. The coarser m^74 bound below suffices. -/
theorem eventually_cut {W : ProfileLaw} (D : Test W) (ε C : ℝ) :
    ∀ᶠ m : ℕ in atTop, 0 < m ∧ 0 < D.duration m ∧ D.duration m ≤ D.t ∧
      C + 2*(2*(1/D.duration m))^2 ≤ (m:ℝ)^80 ∧
      ∀ {σ : ProbabilityMeasure ℝ} {d : Window W σ} {c : ℝ}, d.Paper (D.duration m) c →
        let a := Real.log (1/D.duration m)^2 / 20
        ε ≤ a ∧ a ≤ d.innerRadius/20 ∧ a + |d.pin|/20 ≤ d.radius/2 := by
  have hn : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hn.eventually_ge_atTop 9, hn.eventually_ge_atTop C,
    hn.eventually_ge_atTop D.t, hn.eventually_ge_atTop (Real.exp (max 1 (20*ε))),
    hn.eventually (paper_log_power D.t D.positive 2 zero_lt_one zero_lt_one),
    paper_sizes D.t D.positive] with m h9 hC ht he hr hs
  have h1 : 1 ≤ (m:ℝ) := by linarith
  have hm : 0 < m := by exact_mod_cast (zero_lt_one.trans_le h1)
  have hδ := D.duration_pos hm
  have hlarge : (m:ℝ) ≤ 1 / D.duration m := by
    rw [Test.duration, one_div, inv_div]
    exact (le_div_iff₀ D.positive).mpr
      ((mul_le_mul_of_nonneg_left ht (by positivity)).trans (by
        rw [← sq]
        exact pow_le_pow_right₀ h1 (by decide)))
  have hbox : 1 / D.duration m ≤ (m:ℝ)^37 := hs.2.1
  refine ⟨hm, hδ, div_le_self D.positive.le (one_le_pow₀ h1), ?_, ?_⟩
  · have hc := hC.trans (le_self_pow₀ h1 (by decide : (74:ℕ) ≠ 0))
    have hb := pow_le_pow_left₀ (by positivity : 0 ≤ 1/D.duration m) hbox 2
    rw [← pow_mul] at hb
    have h6 := h9.trans (le_self_pow₀ h1 (by decide : (6:ℕ) ≠ 0))
    calc
      _ ≤ 9 * (m:ℝ)^74 := by linarith only [hb,hc]
      _ ≤ (m:ℝ)^6 * (m:ℝ)^74 := mul_le_mul_of_nonneg_right h6 (by positivity)
      _ = _ := by ring
  intro σ d c hd a
  let L := Real.log (1/D.duration m)
  have hl : max 1 (20*ε) ≤ L :=
    (Real.le_log_iff_exp_le (by positivity)).mpr (he.trans hlarge)
  have hl₁ := (le_max_left _ _).trans hl
  have ha : ε ≤ a := by
    change ε ≤ L^2/20
    linarith [(le_max_right _ _).trans hl, le_self_pow₀ hl₁ (by decide : (2:ℕ) ≠ 0)]
  rw [Real.rpow_one, one_mul] at hr
  have hR : L^2 ≤ d.radius := by rw [hd.box]; exact hr.trans hlarge
  have hδ1 : D.duration m ≤ 1 := by
    have := (le_div_iff₀ hδ).mp (h1.trans hlarge)
    simpa using this
  have hρ := Real.rpow_le_one hδ.le hδ1 (by norm_num : (0:ℝ) ≤ 1/3)
  have hp : |d.pin| ≤ 3*L^2 := by
    rw [hd.pin, hd.left, hd.step, abs_of_nonpos (by
      exact sub_nonpos.mpr (le_trans (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))]
    have hb := mul_le_mul_of_nonneg_left
      (pow_le_one₀ (Real.rpow_pos_of_pos hδ _).le hρ (n := 2)) (sq_nonneg L)
    unfold L at *
    linarith only [hb]
  refine ⟨ha, ?_, ?_⟩
  · rw [Window.innerRadius, hd.left, hd.right, neg_neg, min_self, min_eq_left hR]
  · change L^2/20 + |d.pin|/20 ≤ _
    linarith only [hR, hp, sq_nonneg L]

/-! ### Linear envelopes through every cut -/

section Lines

variable {W V : ProfileLaw} {μ : Law} {T A b : ℝ}

/-- The linear allowance can be used on both rays. Only the intercept
depends on the requested probability. The same constants cover the two
section orientations and every physical drift of Lipschitz constant one. -/
structure Lines (W : ProfileLaw) (μ : Law) (T A b : ℝ) : Prop where
  size : 1 ≤ A
  rate : 0 < b
  initial : ∀ a : ℝ, 0 ≤ a →
    (W : Measure Profile).real (dev (fun _ => 0) a) ≤ A * Real.exp (-b*a)
  moved : ∀ (h : Duration), (h:ℝ) ≤ T → ∀ (rev : Bool) (g : ℝ → ℝ), LipschitzWith 1 g →
    ∀ a : ℝ, 0 ≤ a →
    (Window.inputLaw W μ).real {w | ∃ x : ℝ, a + |x|/20 < |evolve h rev g w x - g x|} ≤
      A * Real.exp (-b*a)

/-- Constants depend on the time horizon, and not on a positive lower bound
for the individual durations. -/
theorem lines (hw : TwoSided W) (hT : 0 < T) (hA : 0 < A) (hb : 0 < b) :
    let k := T ^ (1/3 : ℝ)
    ∃ C c : ℝ, ∀ {μ : Law}, CMP07.Bound (Window.inputLaw W μ) k.toNNReal A b →
      Lines W μ T C c := by
  intro k
  have hk : 0 < k := Real.rpow_pos_of_pos hT _
  obtain ⟨M, d, hM, hd, hB⟩ := brownian_tail hw
  obtain ⟨N, e, hN, he, hY⟩ := ray_bound hA hb hk
  let c := min d e / 2
  have hc : 0 < c := by unfold c; positivity
  have hd' : c ≤ d/2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have he' : c ≤ e/2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  refine ⟨1+M+N, c, ?_⟩
  intro μ H
  refine ⟨by linarith, hc, ?_, ?_⟩
  · intro a ha
    refine le_trans (measureReal_mono ?_) ((hB a ha).trans ?_)
    · rintro B ⟨x, hx⟩
      simp only [sub_zero] at hx
      exact ⟨x, by linarith [abs_nonneg x]⟩
    · exact mul_le_mul (by linarith) (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by linarith) ha)) (Real.exp_pos _).le (by positivity)
  · intro h hT' rev g hg a ha
    have hs := unitScale_pos h
    have hs' : unitScale h ≤ k := Real.rpow_le_rpow h.property.le hT' (by norm_num)
    have hl := normalized_lip (h := h) (K := k.toNNReal)
      (by rw [Real.coe_toNNReal _ hk.le]; exact hs') hg
    let P := Window.inputLaw W μ
    let X := fun w : LocalSample => fun y => evolve h rev g w y - (w.1 y + g y)
    let E := {B : Profile | ∃ y : ℝ, a/2 + |y|/40 < |B y|}
    let F := {w : LocalSample | ∃ y : ℝ, a/2 + |y|/40 < |X w y|}
    have hu : MeasurePreserving Prod.fst P (W : Measure Profile) := measurePreserving_fst
    have h₁ : P.real (Prod.fst ⁻¹' E) ≤ M * Real.exp (-c*a) := by
      refine (ENNReal.toReal_mono (measure_ne_top _ _) (hu.measure_preimage_le E)).trans
        ((hB (a/2) (by positivity)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM.le))
      nlinarith
    have h₂ : P.real F ≤ N * Real.exp (-c*a) := by
      refine (hY P X (unitScale h) hs hs' (physical_tail hw H hA h rev g hl) (a/2)
        (by positivity)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hN.le)
      nlinarith
    refine (measureReal_mono (μ := P) (s₂ := (Prod.fst ⁻¹' E) ∪ F) ?_).trans
      ((measureReal_union_le _ _).trans ((add_le_add h₁ h₂).trans ?_))
    · rintro w ⟨y, hy⟩
      by_cases h₀ : a/2 + |y|/40 < |w.1 y|
      · exact Or.inl ⟨y,h₀⟩
      refine Or.inr ⟨y, ?_⟩
      rw [show evolve h rev g w y - g y = X w y + w.1 y by unfold X; ring] at hy
      linarith [abs_add_le (X w y) (w.1 y)]
    · rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

/-- Absorb an additive drift constant into the prefactor, even when the
requested intercept is smaller than the absolute shift. -/
private theorem shifted {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ → ℝ} (hA : 1 ≤ A) (hb : 0 < b)
    (ht : ∀ a : ℝ, 0 ≤ a →
      P.real {w | ∃ x : ℝ, a + |x|/20 < |f w x|} ≤ A * Real.exp (-b*a)) (c a : ℝ) :
    P.real {w | ∃ x : ℝ, a + |x|/20 < |f w x + c|} ≤
      A * Real.exp (b*|c|) * Real.exp (-b*a) := by
  rw [mul_assoc, ← Real.exp_add, show b*|c| + -b*a = -b*(a-|c|) by ring]
  by_cases ha : 0 ≤ a-|c|
  · refine (measureReal_mono ?_).trans (ht _ ha)
    rintro w ⟨x, hx⟩
    exact ⟨x, by linarith [abs_add_le (f w x) c]⟩
  · exact measureReal_le_one.trans (one_le_mul_of_one_le_of_one_le hA
      (Real.one_le_exp_iff.mpr (by nlinarith)))

private theorem slope_lip (c : ℝ) : LipschitzWith 1 (fun x : ℝ => -|x| + c) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq, NNReal.coe_one, one_mul, add_sub_add_right_eq_sub,
    neg_sub_neg, abs_sub_comm |y| |x|]
  exact abs_abs_sub_abs_le_abs_sub x y

/-- At time zero use the given initial law. At positive rational times
take one transpose step from zero, so the bound is uniform over all cuts. -/
theorem Lines.orbit (H : Lines W μ T A b) (hd : DominatedBarrier W V) :
    ∃ M : ℝ, 0 < M ∧ ∀ (O : BarrierOrbit V μ) (u : ℝ), 0 ≤ u → u ≤ T →
      (∃ q : ℚ, u = (q:ℝ)) → ∀ a : ℝ,
      (O.law u : Measure Profile).real (dev (fun x => -|x|) a) ≤ M * Real.exp (-b*a) := by
  obtain ⟨c, K, hK⟩ := hd
  have hA := zero_lt_one.trans_le H.size
  refine ⟨(1+(K:ℝ)) * (A * Real.exp (b*|c|)), by positivity, ?_⟩
  intro O u hu hT hr a
  rw [mul_assoc]
  have hmul : ∀ {x : ℝ}, x ≤ A * Real.exp (b*|c|) * Real.exp (-b*a) →
      (K:ℝ)*x ≤ (1+(K:ℝ)) * (A * Real.exp (b*|c|) * Real.exp (-b*a)) :=
    fun {x} hx => (mul_le_mul_of_nonneg_left hx K.coe_nonneg).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  rcases hu.eq_or_lt with rfl | hu
  · refine (initial_bound O hK a).trans (hmul ?_)
    have hi := shifted (P := (W : Measure Profile)) (f := fun B x => B x - 0)
      H.size H.rate H.initial c a
    simpa only [sub_zero, add_sub_assoc, add_sub_cancel_left, add_comm (-|_|) c,
      sub_self, add_zero] using hi
  · let h : Duration := ⟨u,hu⟩
    refine (orbit_bound O hK h hr a).trans (hmul ?_)
    let g : ℝ → ℝ := fun x => -|x| + c
    have hm := shifted (P := Window.inputLaw W μ)
      (f := fun w x => evolve h true g w x - g x)
      H.size H.rate (H.moved h hT true g (slope_lip c)) c a
    have e (w : LocalSample) (x : ℝ) :
        evolve h true g w x - g x + c = evolve h true g w x - (-|x|) := by
      change _ - (-|x| + c) + c = _
      ring
    simp_rw [e] at hm
    exact hm

theorem Lines.trial (H : Lines W μ T A b) {δ : ℝ} (hδ : 0 < δ) (ht : δ ≤ T)
    (t : Trial W μ δ) (a : ℝ) (ha : 0 ≤ a) :
    (Window.inputLaw W μ).real {w | t.Y w ∈ dev (fun _ => 0) a} ≤ A * Real.exp (-b*a) := by
  let h : Duration := ⟨δ, hδ⟩
  have hg : LipschitzWith 1 (fun _ : ℝ => (0:ℝ)) :=
    (LipschitzWith.const _).weaken (by norm_num)
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    (H.moved h ht false _ hg a ha)
  filter_upwards [t.eq] with w hw
  rintro ⟨x, hx⟩
  refine ⟨x, ?_⟩
  rw [hw x] at hx
  simpa only [flowAt, dite_eq_left hδ, evolve, h, Bool.false_eq_true, ite_false, add_zero,
    timeSlice] using hx

end Lines

/-! ### One simultaneous estimate for the ten tests -/

section Comparison

variable {W : ProfileLaw} {μ ν κ : Law} {D : Test W} {σ : ProbabilityMeasure ℝ}
  {d : Window W σ} {A b : ℝ} {m j : ℕ}

private theorem upper_dev {V U : ProfileLaw}
    (hn : MeasurePreserving (fun f : Profile => -f) (V : Measure Profile) (U : Measure Profile))
    (a : ℝ) :
    (U : Measure Profile).real (dev (fun x => |x|) a) =
      (V : Measure Profile).real (dev (fun x => -|x|) a) := by
  have he : (fun f : Profile => -f) ⁻¹' dev (fun x => |x|) a = dev (fun x => -|x|) a := by
    ext f
    simp only [mem_preimage, dev, mem_ofPred_eq, ContinuousMap.neg_apply,
      neg_sub_left, abs_neg, sub_neg_eq_add, add_comm]
  rw [measureReal_def, measureReal_def, ← hn.map_eq, Measure.map_apply hn.measurable
    (dev_meas _ _), he]

/-- At the two end cuts one of the orbits starts at time zero. All other
cut times use a single transpose step of duration at most the test horizon.
The constants are independent of the chosen versions of the two orbits. -/
theorem window_lines (L : Lines W ν D.t A b) (U : Lines W μ D.t A b) :
    ∃ M : ℝ, 0 < M ∧ ∀ (O : BarrierOrbit D.L ν) (Q : BarrierOrbit D.V μ)
      (m j : ℕ), 0 < m → j < m^36 → D.duration m ≤ D.t →
      ∀ {σ : ProbabilityMeasure ℝ} {d : Window W σ}, D.AtCut O Q d m j →
      ∀ {κ : Law}, Lines W κ D.t A b → ∀ (t : Trial W κ (D.duration m)) (a : ℝ),
        0 ≤ a → (d.law κ).real {w | ¬ GoodAt t a w} ≤ M * Real.exp (-b*a) := by
  obtain ⟨M, hM, hL⟩ := L.orbit D.domL
  obtain ⟨N, hN, hU⟩ := U.orbit D.domV
  have hA := zero_lt_one.trans_le L.size
  refine ⟨M + N + A + A, by positivity, ?_⟩
  intro O Q m j hm hj hδ σ d hc κ H t a ha
  refine (window_bad d t a).trans ?_
  rw [hc.left, upper_dev hc.right, add_mul, add_mul, add_mul]
  have h₁ := hL O _ (D.clock_nonneg hm j) (clock_le D hm hj.le) (D.clock_rat _ _) a
  have h₂ := hU Q _ (D.clock_nonneg hm (m^36-(j+1))) (clock_le D hm (Nat.sub_le _ _))
    (D.clock_rat _ _) a
  exact add_le_add (add_le_add (add_le_add h₁ h₂) (H.initial a ha))
    (H.trial (D.duration_pos hm) hδ t a ha)

/-- Components of regularity other than the six local mesh tests. -/
structure Exterior (d : Window W σ) {δ : ℝ} (t : Trial W κ δ) (m : ℕ) : Prop where
  integrable : Integrable (fun p => d.envelope t p ^ 2) (d.law κ)
  moment : (∫ p, d.envelope t p ^ 2 ∂d.law κ) ≤ (m:ℝ)^80
  tail : ∀ i : Window.PathTest, exterior i →
    (d.law κ).real {p | ¬ d.holds t p i} ≤ ((m:ℝ)^180)⁻¹

/-- The remaining tests can be checked on the same trial one at a time. -/
theorem Exterior.regularity {δ : ℝ} {t : Trial W κ δ} (H : Exterior d t m)
    (hl : ∀ i : Window.PathTest, ¬ exterior i →
      (d.law κ).real {p | ¬ d.holds t p i} ≤ ((m:ℝ)^180)⁻¹) : d.Regularity t m := by
  refine ⟨H.integrable, H.moment, ?_⟩
  intro i
  by_cases hi : exterior i
  · exact H.tail i hi
  · exact hl i hi

private theorem shift_ae (d : Window W σ) (κ : Law) {ε : ℝ}
    (hs : ∀ᵐ s ∂(σ : Measure ℝ), |s| ≤ ε) :
    ∀ᵐ w ∂d.law κ, |w.2.2| ≤ ε := by
  have hp : MeasurePreserving (fun w : WindowSample => w.2.2) (d.law κ) (σ : Measure ℝ) :=
    measurePreserving_snd.comp measurePreserving_snd
  exact hp.quasiMeasurePreserving.ae hs

/-- Subtract the deterministic cutoff before estimating the random heights.
The bounded external shift only affects the prefactor in the tail bound. -/
private theorem heights {δ ε : ℝ} {t : Trial W κ δ} (hA : 0 < A) (hb : 0 < b)
    (hs : ∀ᵐ s ∂(σ : Measure ℝ), |s| ≤ ε)
    (hw : ∀ a : ℝ, 0 ≤ a →
      (d.law κ).real {w | ¬ GoodAt t a w} ≤ A * Real.exp (-b*a)) (x : ℝ) :
    (d.law κ).real {w | x < |d.envelope t w - 2*d.radius|} ≤
      ((1+A)*Real.exp (b*ε/4)) * Real.exp (-(b/4)*x) := by
  rw [mul_assoc, ← Real.exp_add, show b*ε/4 + -(b/4)*x = -b*((x-ε)/4) by ring]
  by_cases he : ε ≤ x
  · have hh := hw ((x-ε)/4) (by linarith)
    refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
      (hh.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le))
    filter_upwards [shift_ae d κ hs] with w h
    intro ht hg
    change x < |d.envelope t w - 2*d.radius| at ht
    linarith [GoodAt.envelope hg d]
  · exact measureReal_le_one.trans (one_le_mul_of_one_le_of_one_le (by linarith)
      (Real.one_le_exp_iff.mpr (by nlinarith)))

private theorem of_window_lines {δ ε a C : ℝ} {t : Trial W κ δ}
    (hs : ∀ᵐ s ∂(σ : Measure ℝ), |s| ≤ ε)
    (ha : ε ≤ a) (hr : a ≤ d.innerRadius/20) (hp : a + |d.pin|/20 ≤ d.radius/2)
    (ht : (d.law κ).real {w | ¬ GoodAt t a w} ≤ ((m:ℝ)^180)⁻¹)
    (hv : Integrable (fun w => (d.envelope t w - 2*d.radius + 2*d.radius)^2) (d.law κ) ∧
      (∫ w, (d.envelope t w - 2*d.radius + 2*d.radius)^2 ∂d.law κ) ≤ C + 2*(2*d.radius)^2)
    (hC : C + 2*(2*d.radius)^2 ≤ (m:ℝ)^80) : Exterior d t m := by
  simp only [sub_add_cancel] at hv
  refine ⟨hv.1, hv.2.trans hC, ?_⟩
  intro i hi
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) ht
  filter_upwards [shift_ae d κ hs] with w hw
  exact fun hf hg => hf (GoodAt.holds hg hr hp (hw.trans ha) hi)

/-- Both trials have the required moment and ten tails on the same window,
uniformly in the cut. In particular no lower bound on either clock is needed. -/
theorem exterior_of_lines (L : Lines W ν D.t A b) (U : Lines W μ D.t A b)
    (ε : ℝ) (hs : ∀ᵐ s ∂(σ : Measure ℝ), |s| ≤ ε) :
    ∀ᶠ m : ℕ in atTop, ∀ (O : BarrierOrbit D.L ν) (Q : BarrierOrbit D.V μ),
      ∀ j < m^36, ∀ (t : Trial W μ (D.duration m)) (u : Trial W ν (D.duration m))
        (d : Window W σ) {c : ℝ}, D.AtCut O Q d m j → d.Paper (D.duration m) c →
          Exterior d t m ∧ Exterior d u m := by
  obtain ⟨M, hM, hw⟩ := window_lines L U
  have hb := L.rate
  obtain ⟨C, _, hC⟩ := envelope_bound
    (show 0 < (1+M)*Real.exp (b*ε/4) by positivity) (show 0 < b/4 by positivity)
  filter_upwards [eventually_cut D ε C, tail_small (A := M) D.positive
    (show 0 < b/20 by positivity)] with m hcut he O Q j hj t u d c hq hd
  obtain ⟨hm, _, hδ, hc, htest⟩ := hcut
  obtain ⟨ha, hr, hp⟩ := htest hd
  rw [← hd.box] at hc
  let a := Real.log (1/D.duration m)^2/20
  have he' : M * Real.exp (-b*a) ≤ ((m:ℝ)^180)⁻¹ := by
    rw [show -b*a = -(b/20)*Real.log (1/(D.t/(m:ℝ)^36))^2 by
      unfold a Test.duration; ring]
    exact he
  have both {κ : Law} (G : Lines W κ D.t A b) (v : Trial W κ (D.duration m)) :
      Exterior d v m := by
    have hg := hw O Q m j hm hj hδ hq G v
    refine of_window_lines hs ha hr hp ((hg a (by unfold a; positivity)).trans he') ?_ hc
    exact hC (d.law κ) (fun w => d.envelope v w - 2*d.radius)
      ((d.envelope_measurable v).sub measurable_const)
      (fun x _ => heights hM hb hs hg x) (2*d.radius)
  exact ⟨both U t, both L u⟩

/-- Only the box estimate for the candidate and the DOV source for the
reference are needed here. Brownian output stationarity is unnecessary. -/
theorem comparison {q : Model.Rule} {s : Model.Scales} {e : Model.Environment}
    {M c : ℝ} {φ : ℕ → ℕ} (hg : CMP07.GridBoxes q s e M c) (hM : 0 < M)
    (hc : 0 < c) (hφ : StrictMono φ) (hl : Tendsto (Model.laws q s e ∘ φ) atTop (𝓝 μ))
    {S : IN02.SheetLaw} (dov : IN02.Source S) (hw : TwoSided W)
    (D : Test W) (ε : ℝ) (hs : ∀ᵐ s ∂(σ : Measure ℝ), |s| ≤ ε) :
    ∀ᶠ m : ℕ in atTop, ∀ (O : BarrierOrbit D.L (REF01.DL dov)) (Q : BarrierOrbit D.V μ),
      ∀ j < m^36, ∀ (t : Trial W μ (D.duration m))
        (u : Trial W (REF01.DL dov) (D.duration m)) (d : Window W σ) {C : ℝ},
        D.AtCut O Q d m j → d.Paper (D.duration m) C → Exterior d t m ∧ Exterior d u m := by
  obtain ⟨A, b, hA, hb, H, H'⟩ :=
    CMP07.comparison hg hM hc hφ hl dov hw (D.t ^ (1/3 : ℝ)).toNNReal
  obtain ⟨_, _, h⟩ := lines hw D.positive hA hb
  exact exterior_of_lines (h H') (h H) ε hs

end Comparison
end KSZ.Work.CMP14

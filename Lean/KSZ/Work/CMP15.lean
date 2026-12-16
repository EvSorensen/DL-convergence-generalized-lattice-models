import KSZ.Work.CMP14
import KSZ.Work.REF90
import KSZ.Work.REF07
import KSZ.ReferenceFar
import KSZ.BrownianFar
import KSZ.LocalWeight

/-!
# Local transfer for the lower barrier (§6.5)

Two profiles on the same input differ by a constant on the retained interval.
The far estimates put a simultaneous maximizer there for both profiles.
Consequently one exceptional event suffices for the change of law in
`LocalWeight.transfer`. At elapsed time zero the agreement is deterministic.

The neighborhood has physical radius one. The larger localization interval
grows as log(1/δ)^(2/3). Its Gaussian weight and quadratic localization error
give both the contact estimate and an arbitrary polynomial margin for the
local mesh tests.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal
noncomputable section
namespace KSZ.Work.CMP15
open KSZ.LocalDrift

section Localization

/-- If the diagonal dominates every exterior start for both scores,
a maximizer of the first on the compact window also maximizes the second. -/
private theorem localized_sup {x y a d : ℝ} {F G : ℝ → ℝ} (hF : Continuous F)
    (hy : y ∈ Icc (x-a) (x+a))
    (hs : ∀ v ∈ Icc (x-a) (x+a), G v = F v + d)
    (he : ∀ v, a < |v-x| → F v ≤ F y ∧ G v ≤ G y) :
    (⨆ v, G v) = (⨆ v, F v) + d := by
  obtain ⟨w, hw, hm⟩ := isCompact_Icc.exists_isMaxOn ⟨y, hy⟩ hF.continuousOn
  have inside (v : ℝ) (hv : v ∈ Icc (x-a) (x+a)) : F v ≤ F w ∧ G v ≤ G w := by
    rw [hs v hv, hs w hw]
    exact ⟨hm hv, add_le_add_left (hm hv) d⟩
  have both (v : ℝ) : F v ≤ F w ∧ G v ≤ G w := by
    by_cases h : a < |v-x|
    · exact ⟨(he v h).1.trans (inside y hy).1, (he v h).2.trans (inside y hy).2⟩
    · obtain ⟨hl, hr⟩ := abs_le.mp (le_of_not_gt h)
      exact inside v ⟨by linarith, by linarith⟩
  have atMax (f : ℝ → ℝ) (h : ∀ v, f v ≤ f w) : (⨆ v, f v) = f w :=
    le_antisymm (ciSup_le h) (le_ciSup ⟨f w, forall_mem_range.mpr h⟩ w)
  rw [atMax G (fun v => (both v).2), atMax F (fun v => (both v).1), hs w hw]

/-- The Brownian and kernel bounds localize both variational problems at
once. The removed drift changes the height by a constant on the window. -/
theorem transpose_agree {a x k u : ℝ} (ha : 1 ≤ a) (hu : 0 < u) (B : Profile) (K : Kernel)
    (c : ℝ) (hb : ¬ ∃ y ∈ Icc (x-1) (x+1), ∃ v : ℝ, a < |v-x| ∧ k*(v-x)^2 < B v - B y)
    (hk : ¬ ∃ y ∈ Icc (x-1) (x+1), ∃ v : ℝ, a < |v-x| ∧
      timeSlice hu K y y < timeSlice hu K y v + |v-y| + k*(v-x)^2) :
    ∀ z ∈ Icc (x-1) (x+1), transposeAt K u (drift c B) z - transposeAt K u (drift c B) x =
      transposeAt K u (remove x a c (drift c B)) z -
        transposeAt K u (remove x a c (drift c B)) x := by
  have he (y : ℝ) (hy : y ∈ Icc (x-1) (x+1)) :
      transposeAt K u (remove x a c (drift c B)) y =
        transposeAt K u (drift c B) y + (|clip x a 0| - c) := by
    simp only [transposeAt, dite_eq_left hu]
    refine localized_sup (y := y) (x := x) (a := a) ?_ ?_ ?_ ?_
    · exact (drift c B).continuous.add (K.continuous.comp (by fun_prop))
    · exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    · intro v hv
      rw [remove_eq c _ hv]
      ring
    · intro v hv
      have hb' : B v - B y ≤ k*(v-x)^2 :=
        le_of_not_gt fun h => hb ⟨y, hy, v, hv, h⟩
      have hk' : timeSlice hu K y v + |v-y| + k*(v-x)^2 ≤ timeSlice hu K y y :=
        le_of_not_gt fun h => hk ⟨y, hy, v, hv, h⟩
      have hvy : |y| - |v| ≤ |v-y| := by
        rw [abs_sub_comm v y]
        exact abs_sub_abs_le_abs_sub _ _
      rw [remove_drift]
      change B v - |v| + c + timeSlice hu K y v ≤ B y - |y| + c + timeSlice hu K y y ∧
        B v + g x a v + timeSlice hu K y v ≤ B y + g x a y + timeSlice hu K y y
      constructor
      · linarith only [hb', hk', hvy]
      · linarith only [hb', hk', g_increment x a v y]
  intro z hz
  rw [he z hz, he x ⟨by linarith, by linarith⟩, add_sub_add_right_eq_sub]

end Localization

section Domination

variable {W L : ProfileLaw} {ν : Law} {c : ℝ} {C : ℝ≥0} {x a u k : ℝ}

private def undo (c : ℝ) (f : Profile) : Profile := f - drift c 0

private theorem undo_drift (c : ℝ) (B : Profile) : undo c (drift c B) = B := by
  ext y
  simp [undo, drift]

private theorem drift_undo (c : ℝ) (f : Profile) : drift c (undo c f) = f := by
  ext y
  simp [undo, drift]
  ring

/-- Pull a Brownian exceptional set back to the dominated input. No
measurability of a supremum over the exterior rays is needed here. -/
private theorem undo_bound
    (hd : ∀ A : Set Profile, MeasurableSet A →
      (L : Measure Profile) A ≤ C * (W : Measure Profile) (drift c ⁻¹' A))
    (ν : Law) (E : Set Profile) :
    ((L : Measure Profile).prod (ν : Measure Kernel)).real
      {p | undo c p.1 ∈ E} ≤ (C:ℝ) * (W : Measure Profile).real E := by
  have hm : Measurable (undo c) := measurable_id.sub measurable_const
  have h : (L : Measure Profile).map (undo c) ≤ C • (W : Measure Profile) := by
    refine Measure.le_iff.mpr fun A hA => ?_
    rw [Measure.map_apply hm hA, smul_apply]
    have he : drift c ⁻¹' (undo c ⁻¹' A) = A := by ext f; simp [undo_drift]
    exact (hd _ (hm hA)).trans_eq (by rw [he]; rfl)
  have hp : MeasurePreserving Prod.fst ((L : Measure Profile).prod (ν : Measure Kernel))
      (L : Measure Profile) := measurePreserving_fst
  refine (ENNReal.toReal_mono (measure_ne_top _ _)
    ((hp.measure_preimage_le (undo c ⁻¹' E)).trans
      ((Measure.le_map_apply hm.aemeasurable E).trans (h E)))).trans_eq ?_
  rw [smul_apply]
  change ((C:ℝ≥0∞) * _).toReal = _
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal]
  rfl

/-- A drift-free version of the transpose remains valid on the modified
input. Absolute continuity is enough, even when the initial law has zeros. -/
private theorem modified_ac (hw : TwoSided W) (x : ℝ) (ha : 0 < a)
    (hd : ∀ A : Set Profile, MeasurableSet A →
      (L : Measure Profile) A ≤ C * (W : Measure Profile) (drift c ⁻¹' A))
    (ν : Law) :
    QuasiMeasurePreserving (Prod.map (remove x a c) id)
      ((L : Measure Profile).prod (ν : Measure Kernel))
      ((W : Measure Profile).prod (ν : Measure Kernel)) := by
  refine ⟨((remove_meas _ _ _).prodMap measurable_id).aemeasurable, ?_⟩
  rw [← Measure.map_prod_map _ _ (remove_meas _ _ _) measurable_id, Measure.map_id]
  exact (remove_ac hw x ha hd).prod Measure.AbsolutelyContinuous.rfl

/-- Simultaneous agreement of increments in one coupling. The two
exceptional sets involve only the original Brownian and kernel coordinates. -/
theorem localization (hw : TwoSided W) (hu : 0 < u) (ha : 1 ≤ a)
    (hd : ∀ A : Set Profile, MeasurableSet A →
      (L : Measure Profile) A ≤ C * (W : Measure Profile) (drift c ⁻¹' A))
    {Y R : LocalSample → Profile}
    (hy : ∀ᵐ p ∂((L : Measure Profile).prod (ν : Measure Kernel)), ∀ z,
      Y p z = transposeAt p.2 u p.1 z)
    (hr : ∀ᵐ p ∂((W : Measure Profile).prod (ν : Measure Kernel)), ∀ y z,
      R p y - R p z = transposeAt p.2 u p.1 y - transposeAt p.2 u p.1 z)
    {e₁ e₂ : ℝ}
    (hb : (W : Measure Profile).real {B | ∃ y ∈ Icc (x-1) (x+1), ∃ v : ℝ,
      a < |v-x| ∧ k*(v-x)^2 < B v - B y} ≤ e₁)
    (hk : (ν : Measure Kernel).real {K | ∃ y ∈ Icc (x-1) (x+1), ∃ v : ℝ,
      a < |v-x| ∧ timeSlice hu K y y < timeSlice hu K y v + |v-y| + k*(v-x)^2} ≤ e₂) :
    ((L : Measure Profile).prod (ν : Measure Kernel)).real
      {p | ¬ ∀ z ∈ Icc (x-1) (x+1), Y p z - Y p x =
        R (remove x a c p.1, p.2) z - R (remove x a c p.1, p.2) x} ≤ (C:ℝ)*e₁ + e₂ := by
  let P := (L : Measure Profile).prod (ν : Measure Kernel)
  let E := {B : Profile | ∃ y ∈ Icc (x-1) (x+1), ∃ v : ℝ,
    a < |v-x| ∧ k*(v-x)^2 < B v - B y}
  let F := {K : Kernel | ∃ y ∈ Icc (x-1) (x+1), ∃ v : ℝ,
    a < |v-x| ∧ timeSlice hu K y y < timeSlice hu K y v + |v-y| + k*(v-x)^2}
  have hs : MeasurePreserving Prod.snd P (ν : Measure Kernel) := measurePreserving_snd
  have h₁ := (undo_bound hd ν E).trans (mul_le_mul_of_nonneg_left hb C.coe_nonneg)
  have h₂ : P.real (Prod.snd ⁻¹' F) ≤ e₂ :=
    (ENNReal.toReal_mono (measure_ne_top _ _) (hs.measure_preimage_le F)).trans hk
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    ((measureReal_union_le _ _).trans (add_le_add h₁ h₂))
  filter_upwards [hy, (modified_ac hw x (zero_lt_one.trans_le ha) hd ν).ae hr] with p hY hR
  intro hbad
  by_contra h
  have hh := not_or.mp h
  have he := transpose_agree ha hu (undo c p.1) p.2 c (k := k) hh.1 hh.2
  rw [drift_undo] at he
  apply hbad
  intro z hz
  change _ = R (Prod.map (remove x a c) id p) z - R (Prod.map (remove x a c) id p) x
  rw [hY z, hY x, hR z x]
  exact he z hz

end Domination

section Width

/-- Radius on which the lower input drift is retained. -/
def width (δ : ℝ) := Real.log (1/δ) ^ (2/3:ℝ)

private theorem compare_log {t : ℝ} (ht : 0 < t) :
    ∀ᶠ m : ℕ in atTop, 0 < (m:ℝ) ∧ 0 < Real.log (m:ℝ) ∧
      Real.log (m:ℝ) ≤ Real.log (1/(t/(m:ℝ)^36)) ∧
      Real.log (1/(t/(m:ℝ)^36)) ≤ 37 * Real.log (m:ℝ) := by
  have hm : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hm.eventually_gt_atTop 0,
    (Real.tendsto_log_atTop.comp hm).eventually_gt_atTop |Real.log t|] with m hp hl
  change 0 < (m:ℝ) at hp
  change |Real.log t| < Real.log (m:ℝ) at hl
  have h := (abs_nonneg _).trans_lt hl
  refine ⟨hp, h, ?_⟩
  rw [Real.log_div one_ne_zero (by positivity), Real.log_one,
    Real.log_div ht.ne' (by positivity), Real.log_pow]
  push_cast
  constructor <;> linarith [le_abs_self (Real.log t), neg_le_abs (Real.log t)]

private theorem log_tendsto {t : ℝ} (ht : 0 < t) :
    Tendsto (fun m : ℕ => Real.log (1/(t/(m:ℝ)^36))) atTop atTop :=
  tendsto_atTop_mono' atTop ((compare_log ht).mono fun _ h => h.2.2.1)
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem width_tendsto {t : ℝ} (ht : 0 < t) :
    Tendsto (fun m : ℕ => width (t/(m:ℝ)^36)) atTop atTop :=
  (tendsto_rpow_atTop (show (0:ℝ) < 2/3 by norm_num)).comp (log_tendsto ht)

/-- The density cost is subpolynomial, while the localization error
beats every prescribed inverse power of the subdivision parameter. -/
theorem width_estimates {t k : ℝ} (ht : 0 < t) (hk : 0 < k) (C M : ℝ) (N : ℕ) :
    ∀ᶠ m : ℕ in atTop, let a := width (t/(m:ℝ)^36)
      1 ≤ a ∧ C * Real.exp (5*a/2) ≤ Real.sqrt m ∧
        M * Real.exp (-k*a^2) ≤ ((m:ℝ)^N)⁻¹ := by
  have hm : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hb := (tendsto_rpow_atTop (show (0:ℝ) < 1/3 by norm_num)).comp (log_tendsto ht)
  filter_upwards [compare_log ht, hm.eventually_ge_atTop M,
    (Real.tendsto_log_atTop.comp hm).eventually_ge_atTop (4*C),
    hb.eventually_ge_atTop 370, hb.eventually_ge_atTop (((N:ℝ)+1)/k),
    (width_tendsto ht).eventually_ge_atTop 1] with m h hM hC h₁ h₂ ha
  obtain ⟨hp,hp',hl,hu⟩ := h
  let L := Real.log (1/(t/(m:ℝ)^36))
  let a := width (t/(m:ℝ)^36)
  let b := L ^ (1/3:ℝ)
  change L ≤ 37 * Real.log (m:ℝ) at hu
  change 370 ≤ b at h₁
  change ((N:ℝ)+1)/k ≤ b at h₂
  change 4*C ≤ Real.log (m:ℝ) at hC
  change 1 ≤ a at ha
  have hL : 0 < L := hp'.trans_le hl
  have hab : a * b = L := by
    change L ^ (2/3:ℝ) * L ^ (1/3:ℝ) = L
    rw [← Real.rpow_add hL]
    norm_num
  have hsq : a^2 = L*b := by
    change (L ^ (2/3:ℝ))^2 = L * L ^ (1/3:ℝ)
    rw [← Real.rpow_mul_natCast hL.le, show (2/3:ℝ)*↑(2:ℕ) = 1 + 1/3 by norm_num,
      Real.rpow_add hL, Real.rpow_one]
  refine ⟨ha, ?_, ?_⟩
  · have hsmall : 10*a ≤ Real.log (m:ℝ) := by
      have h := mul_le_mul_of_nonneg_left h₁ (by linarith : 0 ≤ a)
      rw [hab] at h
      linarith only [hu,h]
    have hc : C ≤ Real.exp (Real.log (m:ℝ)/4) := by
      linarith [Real.add_one_le_exp (Real.log (m:ℝ)/4)]
    refine (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp, Real.exp_le_exp]
    linarith only [hsmall]
  · have hlarge : ((N:ℝ)+1) * Real.log (m:ℝ) ≤ k * a^2 := by
      rw [hsq, mul_left_comm, mul_comm k b, mul_comm L]
      exact mul_le_mul ((div_le_iff₀ hk).mp h₂) hl hp'.le (by positivity)
    calc
      _ ≤ Real.exp (Real.log (m:ℝ)) * Real.exp (-k*a^2) := by
        rw [Real.exp_log hp]
        exact mul_le_mul_of_nonneg_right hM (Real.exp_pos _).le
      _ ≤ Real.exp (-((N:ℝ)*Real.log (m:ℝ))) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith only [hlarge]
      _ = _ := by rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hp]

end Width

section Transfer

variable {W L : ProfileLaw} {ν : Law} {c : ℝ} {C : ℝ≥0} {x a : ℝ}

/-- At the initial cut the two inputs agree in increments without any
localization error. This uses the same density as the positive-time proof. -/
theorem initial (hw : TwoSided W) (ν : Law) (x : ℝ) (ha : 1 ≤ a)
    (hd : ∀ A : Set Profile, MeasurableSet A →
      (L : Measure Profile) A ≤ C * (W : Measure Profile) (drift c ⁻¹' A))
    {e : ℝ} (he : 0 ≤ e) :
    Transfer W L x ((C:ℝ) * Real.exp (5*a/2)) e := by
  refine LocalWeight.transfer (ν := ν) (Y := Prod.fst) (R := Prod.fst)
    hw (zero_lt_one.trans_le ha) hd measurePreserving_fst measurePreserving_fst ?_
  have hi (p : LocalSample) (z : ℝ) (hz : z ∈ Icc (x-1) (x+1)) :
      p.1 z - p.1 x = remove x a c p.1 z - remove x a c p.1 x := by
    exact (remove_increment c p.1 ⟨by linarith [hz.1], by linarith [hz.2]⟩
      ⟨by linarith, by linarith⟩).symm
  refine (measureReal_mono (s₂ := ∅) ?_).trans (by simpa using he)
  exact fun p hp => (hp (hi p)).elim

/-- Uniform in the reference orbit, the center, and rational elapsed time
including zero. One far event for each marginal controls both maximizations. -/
theorem transfer (hw : TwoSided W) (hL : DominatedBarrier W L)
    (heq : TransposeEquilibrium W ν) (hbox : UniformReferenceBoxes ν)
    {t : ℝ} (ht : 0 < t) :
    ∃ C M k : ℝ, 0 < k ∧ ∀ᶠ a : ℝ in atTop,
      ∀ (O : BarrierOrbit L ν) (u : ℝ), 0 ≤ u → u ≤ t → (∃ q : ℚ, u = (q:ℝ)) →
      ∀ x : ℝ, Transfer W (O.law u) x (C * Real.exp (5*a/2)) (M * Real.exp (-k*a^2)) := by
  obtain ⟨c, C, hd⟩ := hL
  obtain ⟨k, M, r, hk, hM, hr, hK⟩ := hbox.far t ht
  obtain ⟨N, s, hN, hs, hB⟩ := hw.far hk
  let b := min r s
  refine ⟨C, (C:ℝ)*N + M, b, lt_min hr hs, ?_⟩
  filter_upwards [hK, hB, eventually_ge_atTop (1:ℝ)] with a hK' hB' ha O u hu hut hq x
  rcases hu.eq_or_lt with rfl | hu
  · rw [O.initial]
    exact initial hw ν x ha hd (by positivity)
  obtain ⟨T, hy, _⟩ := O.evolve 0 u le_rfl hu ⟨0, by simp⟩ hq
  rw [zero_add] at hy
  obtain ⟨R, hR, hinc⟩ := heq u hu.le hq
  have hd' : ∀ A : Set Profile, MeasurableSet A →
      (O.law 0 : Measure Profile) A ≤ C * (W : Measure Profile) (drift c ⁻¹' A) := by
    rw [O.initial]
    exact hd
  refine LocalWeight.transfer hw (zero_lt_one.trans_le ha) hd' hy hR ?_
  have hY : ∀ᵐ p ∂((O.law 0 : Measure Profile).prod (ν : Measure Kernel)), ∀ z,
      -T.U p z = transposeAt p.2 u p.1 z := by
    filter_upwards [T.eq] with p hp z
    rw [hp z, neg_neg]
  refine (localization (Y := fun p => -T.U p) hw hu ha hd' hY hinc (hB' x)
    (hK' x u hu hut hq)).trans ?_
  rw [add_mul, mul_assoc]
  have hle (d : ℝ) (hd : b ≤ d) : Real.exp (-d*a^2) ≤ Real.exp (-b*a^2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hd) (sq_nonneg _))
  exact add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hle s (min_le_right _ _)) hN.le) C.coe_nonneg)
    (mul_le_mul_of_nonneg_left (hle r (min_le_left _ _)) hM.le)

/-- Keep an arbitrary polynomial error until after the mesh unions. -/
def Local (W L : ProfileLaw) (m N : ℕ) : Prop :=
  ∀ x : ℝ, ∃ H e : ℝ, Transfer W L x H e ∧
    H ≤ Real.sqrt m ∧ e ≤ ((m:ℝ)^N)⁻¹

theorem Local.lower {m : ℕ} {σ : ProbabilityMeasure ℝ} {d : Window W σ}
    (h : Local W d.L m 24) : d.LowerControl m :=
  fun i => h (d.P.center i)

/-- The reference inputs give the lower estimate independently of the
candidate, upper barrier and shift. The cutoff is log(1/δ)^(2/3). -/
theorem at_clock {S : IN02.SheetLaw} (dov : IN02.Source S) (dv : IN03.Source (REF01.DL dov))
    (hw : TwoSided W) (D : Test W) (N : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ (O : BarrierOrbit D.L (REF01.DL dov)) (j : ℕ), j ≤ m^36 →
      Local W (O.law (D.clock m j)) m N := by
  have heq := (REF90.balance dov dv hw).transpose hw (REF01.reference dov).1
    (REF07.reversal dv) (REF02.upper dov)
  obtain ⟨C, M, k, hk, h⟩ := transfer hw D.domL heq (REF02.uniform dov) D.positive
  filter_upwards [eventually_gt_atTop (0 : ℕ), (width_tendsto D.positive).eventually h,
    width_estimates D.positive hk C M N] with m hm htr hsize O j hj x
  exact ⟨_, _, htr O _ (D.clock_nonneg hm j) (CMP14.clock_le D hm hj) (D.clock_rat _ _) x,
    hsize.2.1, hsize.2.2⟩

theorem comparison {S : IN02.SheetLaw} (dov : IN02.Source S) (dv : IN03.Source (REF01.DL dov))
    (hw : TwoSided W) (D : Test W) (N : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ (O : BarrierOrbit D.L (REF01.DL dov)) (Q : BarrierOrbit D.V ν),
      ∀ j < m^36, ∀ {σ : ProbabilityMeasure ℝ} {d : Window W σ},
        D.AtCut O Q d m j → Local W d.L m N ∧ d.LowerControl m := by
  filter_upwards [at_clock dov dv hw D N, at_clock dov dv hw D 24] with m hn hl O Q j hj σ d h
  have specialize (n : ℕ) (H : Local W (O.law (D.clock m j)) m n) : Local W d.L m n :=
    h.left.symm ▸ H
  exact ⟨specialize N (hn O j hj.le), Local.lower (specialize 24 (hl O j hj.le))⟩

end Transfer
end KSZ.Work.CMP15

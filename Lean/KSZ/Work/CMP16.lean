import KSZ.Work.CMP15

/-!
# Local oscillations and motion on the two paper meshes (§6.5)

A deterministic grid gives an excursion test at each center. A doubled
cell contains both endpoints of any bad pair assigned to that center.
Use Brownian reflection on the input, repinned stationarity on the output,
and the lower transfer on the first barrier. Apply the transfer *before*
the union bound. The motion estimate uses the original input and kernel.

We retain all three oscillation bounds on the enlarged interval J⁺ for
both meshes. The six required tests use only a subset of these bounds.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal
noncomputable section
namespace KSZ.Work.CMP16
open KSZ.Window

section Excursions

/-- A displacement from one center, expressed only in increments. -/
def excursion (x r b : ℝ) : Set Profile :=
  {B | ∃ y : ℝ, |y-x| ≤ r ∧ b < |B y - B x|}

theorem excursion_meas (x r b : ℝ) : MeasurableSet (excursion x r b) := by
  have he : excursion x r b =
      ⋃ y : {y : ℝ // |y-x| ≤ r}, {B : Profile | b < |B y - B x|} := by
    ext B
    simp [excursion]
  rw [he]
  have hc (z : ℝ) : Continuous (fun B : Profile => B z) := continuous_eval_const z
  exact (isOpen_iUnion fun y : {y : ℝ // |y-x| ≤ r} =>
    isOpen_lt (continuous_const (y := b)) ((hc y).sub (hc x)).abs).measurableSet

theorem transfer_excursion {W L : ProfileLaw} {x r b H e : ℝ} (h : Transfer W L x H e)
    (hr : r ≤ 1) :
    (L : Measure Profile).real (excursion x r b) ≤
      e + H * ((W : Measure Profile).real (excursion x r b) + e) ^ (5/6:ℝ) := by
  let E := excursion x r b
  have hw : WindowEvent x (Prod.fst ⁻¹' E) := by
    intro p q hp
    have hs (y : ℝ) (hy : |y-x| ≤ r) : y ∈ Icc (x-1) (x+1) := by
      have hh := abs_le.mp (hy.trans hr)
      constructor <;> linarith
    constructor
    · rintro ⟨y,hy,hb⟩
      exact ⟨y,hy,by rw [← (hp y (hs y hy)).1]; exact hb⟩
    · rintro ⟨y,hy,hb⟩
      exact ⟨y,hy,by rw [(hp y (hs y hy)).1]; exact hb⟩
  have hm : MeasurableSet E := excursion_meas x r b
  have he (V : ProfileLaw) :
      ((V : Measure Profile).prod (W : Measure Profile)).real (Prod.fst ⁻¹' E) =
        (V : Measure Profile).real E :=
    measurePreserving_fst.measureReal_preimage hm.nullMeasurableSet
  have ht := h.event (measurable_fst hm) hw
  rwa [he L, he W] at ht

private theorem two_powers {x : ℝ} (hx : 2 ≤ x) {n k : ℕ} (hn : n+1 ≤ k) :
    (x^k)⁻¹ + (x^k)⁻¹ ≤ (x^n)⁻¹ := by
  have hp : 0 < x := by linarith
  rw [← two_mul]
  calc
    _ ≤ x * (x^(n+1))⁻¹ := mul_le_mul hx
      ((inv_le_inv₀ (by positivity) (by positivity)).mpr
        (pow_le_pow_right₀ (by linarith : 1 ≤ x) hn)) (by positivity) hp.le
    _ = _ := by
      rw [pow_succ, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]

/-- Apply the transfer estimate before the union over mesh points. The second
localization error is inside the Hölder power. -/
theorem small_excursion :
    ∀ᶠ m : ℕ in atTop, ∀ {W L : ProfileLaw} {x r b H e : ℝ}, Transfer W L x H e →
      r ≤ 1 → H ≤ Real.sqrt m → e ≤ ((m:ℝ)^1200)⁻¹ →
      (W : Measure Profile).real (excursion x r b) ≤ ((m:ℝ)^1200)⁻¹ →
      (L : Measure Profile).real (excursion x r b) ≤ ((m:ℝ)^700)⁻¹ := by
  filter_upwards [eventually_ge_atTop (2:ℕ)] with m hm W L x r b H e h hr hH he hw
  have hm' : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have hp : 0 < (m:ℝ) := by linarith only [hm']
  have h₁ : H ≤ (m:ℝ) :=
    hH.trans (Real.sqrt_le_iff.mpr ⟨hp.le, by nlinarith only [hm']⟩)
  have h₂ : (W : Measure Profile).real (excursion x r b) + e ≤ ((m:ℝ)^1194)⁻¹ :=
    (add_le_add hw he).trans (two_powers hm' (by decide))
  have h₃ : e ≤ ((m:ℝ)^994)⁻¹ :=
    he.trans ((inv_le_inv₀ (by positivity) (by positivity)).mpr
      (pow_le_pow_right₀ (by linarith only [hm']) (by decide)))
  refine (transfer_excursion h hr).trans ((add_le_add h₃ ?_).trans (two_powers hm' (by decide)))
  refine (mul_le_mul h₁ (Real.rpow_le_rpow
    (add_nonneg measureReal_nonneg h.nonneg.2) h₂ (by norm_num))
      (Real.rpow_nonneg (add_nonneg measureReal_nonneg h.nonneg.2) _) hp.le).trans_eq ?_
  rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast_mul hp.le,
    show (↑(1194:ℕ):ℝ) * (5/6) = ↑(995:ℕ) by norm_num, Real.rpow_natCast,
    show (995:ℕ) = 994+1 by decide, pow_succ, mul_inv_rev, ← mul_assoc,
    mul_inv_cancel₀ hp.ne', one_mul]

/-- Repinning does not change any excursion from a fixed center. -/
theorem forward_excursion {W : ProfileLaw} {μ : Law} {δ : ℝ} {t : Trial W μ δ}
    (hf : t.Forward) (x r b : ℝ) :
    (Window.inputLaw W μ).real {w | t.Y w ∈ excursion x r b} =
      (W : Measure Profile).real (excursion x r b) := by
  rw [← hf.preserving.measureReal_preimage (excursion_meas x r b).nullMeasurableSet]
  simp only [preimage, excursion, Trial.centered, ContinuousMap.coe_mk, sub_sub_sub_cancel_right,
    mem_ofPred_eq]

end Excursions

section Covers

-- Keep elaboration of the literal powers m^400 and m^700 local to these bounds.
set_option maxRecDepth 4096

variable {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  {R d b : ℝ} {m : ℕ}

/-- Cover the whole observation interval by deterministic consecutive boxes.
The same grid serves both the variations and the change estimate. -/
private theorem grid_bound {N : ℕ} {p : ℝ} (hd : 0 < d) (hsize : 2*R < (N:ℝ)*d)
    (F : ℝ → Set Ω) (h : ∀ x : ℝ, P.real (F x) ≤ p)
    {E : Set Ω} (hc : ∀ w ∈ E, ∃ y ∈ Icc (-R) R, ∀ x : ℝ, y ∈ Icc x (x+d) → w ∈ F x) :
    P.real E ≤ (N:ℝ)*p := by
  let G (i : Fin N) := F (-R + (i.val:ℝ)*d)
  have he : E ⊆ ⋃ i, G i := by
    intro w hw
    obtain ⟨y, hy, hf⟩ := hc w hw
    let n := ⌊(y+R)/d⌋₊
    have hl : (n:ℝ) * d ≤ y+R :=
      (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg (by linarith [hy.1]) hd.le))
    have hu : y+R < ((n:ℝ)+1) * d :=
      (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
    have hn : n < N := by
      have hlt : (n:ℝ) < N :=
        lt_of_mul_lt_mul_right (by linarith [hy.2]) hd.le
      exact_mod_cast hlt
    exact mem_iUnion.mpr ⟨⟨n, hn⟩, hf (-R + n*d) ⟨by linarith, by linarith⟩⟩
  calc
    _ ≤ ∑ i, P.real (G i) := (measureReal_mono he).trans (measureReal_iUnion_fintype_le G)
    _ ≤ ∑ _i : Fin N, p := Finset.sum_le_sum fun i _ => h _
    _ = (N:ℝ)*p := by simp

private theorem grid_cover (hm : 2 ≤ m) (hd : 0 < d) (hsize : 2*R < (m:ℝ)^400*d)
    (F : ℝ → Set Ω) (h : ∀ x : ℝ, P.real (F x) ≤ ((m:ℝ)^700)⁻¹)
    {E : Set Ω} (hc : ∀ w ∈ E, ∃ y ∈ Icc (-R) R, ∀ x : ℝ, y ∈ Icc x (x+d) → w ∈ F x) :
    P.real E ≤ ((m:ℝ)^180)⁻¹ := by
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  refine (grid_bound P (N := m^400) hd (by rw [Nat.cast_pow]; exact hsize) F h hc).trans ?_
  have hp : 0 < (m:ℝ) := zero_lt_one.trans_le hm'
  rw [Nat.cast_pow, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity),
    one_mul, ← pow_add]
  exact pow_le_pow_right₀ hm' (by norm_num)

/-- A bad pair can be seen from one grid point. Both endpoints are within
twice the mesh, and at least one deviates by more than half the threshold. -/
theorem varies_cover (hm : 2 ≤ m) (hd : 0 < d) (hsize : 2*R < (m:ℝ)^400*d)
    (f : Ω → Profile)
    (h : ∀ x : ℝ, P.real {w | f w ∈ excursion x (2*d) (b/2)} ≤ ((m:ℝ)^700)⁻¹) :
    P.real {w | ¬ varies (Icc (-R) R) (f w) d b} ≤ ((m:ℝ)^180)⁻¹ := by
  refine grid_cover P hm hd hsize (fun x => {w | f w ∈ excursion x (2*d) (b/2)}) h ?_
  intro w hw
  change ¬ varies _ _ _ _ at hw
  unfold varies at hw
  push Not at hw
  obtain ⟨y, hy, z, _, hyz, hbad⟩ := hw
  refine ⟨y, hy, ?_⟩
  intro x hx
  have hyx : |y-x| ≤ d := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hzx : |z-x| ≤ 2*d := by
    linarith only [hyx, hyz, abs_sub_le z y x, abs_sub_comm z y]
  by_cases hh : b/2 < |f w y - f w x|
  · exact ⟨y, by linarith, hh⟩
  · refine ⟨z, hzx, ?_⟩
    linarith only [hh, hbad, abs_sub_le (f w y) (f w x) (f w z),
      abs_sub_comm (f w x) (f w z)]

/-- A bound for the change on every box gives the required motion tail. -/
theorem motion_cover (hm : 2 ≤ m) (hd : 0 < d) (hsize : 2*R < (m:ℝ)^400*d)
    (X : Ω → ℝ → ℝ)
    (h : ∀ x : ℝ, P.real {w | ∃ y ∈ Icc x (x+d), b < |X w y|} ≤ ((m:ℝ)^700)⁻¹) :
    P.real {w | ∃ y ∈ Icc (-R) R, b < |X w y|} ≤ ((m:ℝ)^180)⁻¹ := by
  refine grid_cover P hm hd hsize (fun x => {w | ∃ y ∈ Icc x (x+d), b < |X w y|}) h ?_
  rintro w ⟨y, hy, hv⟩
  exact ⟨y, hy, fun _ hx => ⟨y, hx, hv⟩⟩

end Covers

section MeshScales

set_option maxRecDepth 4096

/-- A deterministic mesh cover and the reflection bound on a doubled cell. -/
structure Mesh (m : ℕ) (R d b : ℝ) : Prop where
  pos : 0 < d
  height : 0 ≤ b
  small : 2*d ≤ 1
  cover : 2*R < (m:ℝ)^400*d
  tail : 8 * Real.exp (-((b/2)^2)/(4*(2*d))) ≤ ((m:ℝ)^1200)⁻¹

private theorem mesh_tail {m : ℕ} {R d b : ℝ} (hd : 0 < d) (h : R*d ≤ 4*b^2)
    (ht : 8 * Real.exp (-(1/64:ℝ)*(R/2)) ≤ ((m:ℝ)^1200)⁻¹) :
    8 * Real.exp (-((b/2)^2)/(4*(2*d))) ≤ ((m:ℝ)^1200)⁻¹ := by
  refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)) ht
  rw [div_le_iff₀ (by positivity)]
  linarith only [h]

/-- On the paper subdivision a single polynomial budget covers the change,
coarse and fine meshes. Both reflection exponents dominate R/128. -/
theorem meshes {t : ℝ} (ht : 0 < t) :
    ∀ᶠ m : ℕ in atTop,
      let δ := t/(m:ℝ)^36
      let R := Real.log (1/δ)^2
      let s := δ ^ (1/3:ℝ)
      2 ≤ m ∧ 0 < δ ∧ 2*(R+2) < (m:ℝ)^400*s^2 ∧ Mesh m (R+2) (4*R*s^2) (s*R) ∧
        ∀ d : ℝ, δ^10/2 ≤ d → d ≤ δ^10 → Mesh m (R+2) d (δ^3) := by
  have hm : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2:ℕ), hm.eventually_ge_atTop t,
    hm.eventually_ge_atTop (Real.exp 1), paper_sizes t ht,
    hm.eventually (paper_log_power t ht 2 (show (0:ℝ) < 12 by norm_num) zero_lt_one),
    hm.eventually (paper_log_power t ht 2
      (show (0:ℝ) < 8 * t ^ (2/3:ℝ) by positivity) zero_lt_one),
    radius_power ht (show (0:ℝ) < 1/64 by norm_num) 8 1200]
    with m hm₂ hmt hme hsize hR₁ hR₂ htail
  intro δ R s
  change 12 * R ≤ (m:ℝ) ^ (1:ℝ) at hR₁
  change 8 * t ^ (2/3:ℝ) * R ≤ (m:ℝ) ^ (1:ℝ) at hR₂
  rw [Real.rpow_one] at hR₁ hR₂
  have h₂ : (2:ℝ) ≤ m := by exact_mod_cast hm₂
  have h₁ : (1:ℝ) < m := by linarith
  have hp : (0:ℝ) < m := by linarith
  have hδ : 0 < δ := by unfold δ; positivity
  have hs : 0 < s := Real.rpow_pos_of_pos hδ _
  have hδm : (m:ℝ)*δ ≤ 1 := by
    unfold δ
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), one_mul]
    exact (mul_le_mul_of_nonneg_left hmt hp.le).trans
      ((sq (m:ℝ)).symm.le.trans (pow_le_pow_right₀ h₁.le (by decide)))
  have hsmall : 2*δ ≤ 1 := (mul_le_mul_of_nonneg_right h₂ hδ.le).trans hδm
  have hδ₁ : δ ≤ 1 := by linarith
  have hlog : 1 ≤ Real.log (1/δ) := by
    have := Real.log_le_log (Real.exp_pos 1) (hme.trans ((le_div_iff₀ hδ).mpr hδm))
    rwa [Real.log_exp] at this
  have hR : 1 ≤ R := one_le_pow₀ hlog
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hcov : 2*(R+2) < (m:ℝ)^400*s^2 := by
    rw [← div_lt_iff₀ (by positivity)]
    calc
      _ ≤ 3 * (2*R/s^2) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
      _ ≤ (m:ℝ)^2 * (m:ℝ)^25 :=
        mul_le_mul (by nlinarith only [h₂])
          (hsize.1 (s^2) (by change s^2/2 ≤ s^2; linarith only [sq_nonneg s]))
          (by positivity) (sq_nonneg _)
      _ < _ := by
        rw [← pow_add]
        exact pow_lt_pow_right₀ h₁ (by decide)
  refine ⟨hm₂,hδ,hcov,?_,?_⟩
  · have hd : 0 < 4*R*s^2 := by positivity
    refine ⟨hd,by positivity,?_,?_,mesh_tail (R := R) hd (by exact le_of_eq (by ring)) htail⟩
    · rw [show s^2 = t ^ (2/3:ℝ) / (m:ℝ)^24 from paper_rho ht hp]
      rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
      have h := hR₂.trans (le_self_pow₀ h₁.le (by decide : (24:ℕ) ≠ 0))
      linarith only [h]
    · refine hcov.trans_le (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact le_mul_of_one_le_left (sq_nonneg _) (by linarith)
  · intro d hd hu
    have hd₀ := lt_of_lt_of_le (by positivity : 0 < δ^10/2) hd
    refine ⟨hd₀,by positivity,?_,?_,mesh_tail (R := R) hd₀ ?_ htail⟩
    · have h := hu.trans (pow_le_of_le_one hδ.le hδ₁ (by decide))
      linarith
    · have hu₁ : (1/δ)^10 ≤ ((m:ℝ)^37)^10 :=
        pow_le_pow_left₀ (by positivity) hsize.2.1 _
      rw [one_div_pow, ← pow_mul] at hu₁
      have hh : 4*(R+2)/δ^10 < (m:ℝ)^400 := by
        rw [← mul_one_div (4*(R+2))]
        refine (mul_le_mul (show 4*(R+2) ≤ (m:ℝ) by linarith only [hR, hR₁])
          hu₁ (by positivity) hp.le).trans_lt ?_
        rw [← pow_succ']
        exact pow_lt_pow_right₀ h₁ (by decide)
      have := (div_lt_iff₀ (by positivity)).mp hh
      linarith only [this,mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ (m:ℝ)^400)]
    · have h : R*δ^4 ≤ 1 :=
        (mul_le_mul (show R ≤ (m:ℝ) by linarith)
          (pow_le_of_le_one hδ.le hδ₁ (by decide)) (by positivity) hp.le).trans hδm
      calc
        _ ≤ R*δ^10 := mul_le_mul_of_nonneg_left hu hR₀.le
        _ = (R*δ^4)*(δ^3)^2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

end MeshScales

section Motion
open KSZ.SectionCopies KSZ.Work.CMP08

/-- On one interval of physical length δ^(2/3), the absolute motion is
controlled by a single normalized box, uniformly in its left endpoint. -/
theorem motion_tail {W : ProfileLaw} {μ : Law} {A b : ℝ} (hw : TwoSided W)
    (H : CMP07.Bound (Window.inputLaw W μ) 1 A b) (hA : 0 < A) {δ : ℝ} (hδ : 0 < δ)
    (t : Trial W μ δ) (x : ℝ) :
    let s := δ ^ (1/3:ℝ)
    let R := Real.log (1/δ)^2
    (Window.inputLaw W μ).real {w | ∃ y ∈ Icc x (x+s^2), s*R < |w.1 y - t.Y w y|} ≤
      A * Real.exp (-b*R) := by
  intro s R
  let h : Duration := ⟨δ, hδ⟩
  have hs : 0 < s := unitScale_pos h
  have hR : 0 ≤ R := sq_nonneg _
  have hg : LipschitzWith 1 (fun _ : ℝ => (0:ℝ) / unitScale h) :=
    (LipschitzWith.const _).weaken (by norm_num)
  have hc := CMP14.physical_tail hw H hA h false (fun _ => 0) hg (x/s^2) (s*R)
    (mul_nonneg hs.le hR)
  dsimp only at hc
  rw [show unitScale h = s from rfl, mul_add, mul_one, mul_div_cancel₀ _ (pow_ne_zero 2 hs.ne'),
    show s*R/s = R by field_simp] at hc
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) hc
  filter_upwards [t.eq] with w hw'
  rintro ⟨y, hy, hx⟩
  refine ⟨y, hy, ?_⟩
  rw [hw' y, abs_sub_comm] at hx
  simpa only [flowAt, dite_eq_left hδ, CMP14.evolve, h, Bool.false_eq_true, ite_false, add_zero,
    timeSlice] using hx

theorem motion_small {t A b : ℝ} (ht : 0 < t) (hb : 0 < b) :
    ∀ᶠ m : ℕ in atTop, A * Real.exp (-b * (Real.log (1/(t/(m:ℝ)^36)))^2) ≤
      ((m:ℝ)^700)⁻¹ := by
  filter_upwards [radius_power ht (show 0 < 2*b by positivity) A 700] with m hm
  rwa [slopeRadius, show -(2*b)*((Real.log (1/(t/(m:ℝ)^36)))^2/2) =
    -b * (Real.log (1/(t/(m:ℝ)^36)))^2 by ring] at hm

end Motion

section Tests

-- The cover lemmas use the explicit power m^400.
set_option maxRecDepth 4096

variable {W : ProfileLaw} {μ ν : Law} {σ : ProbabilityMeasure ℝ} {m : ℕ}
  {R r b δ A c : ℝ} {d : Window W σ} {t : Trial W μ δ}

private theorem lower_preserving (d : Window W σ) (μ : Law) :
    MeasurePreserving (fun w : WindowSample => w.1.1) (d.law μ) (d.L : Measure Profile) := by
  have hp : MeasurePreserving Prod.fst (d.law μ) d.barriers := measurePreserving_fst
  exact measurePreserving_fst.comp hp

private theorem input_preserving (d : Window W σ) (μ : Law) :
    MeasurePreserving (fun w : WindowSample => w.2.1) (d.law μ) (Window.inputLaw W μ) := by
  have hp : MeasurePreserving Prod.snd (d.law μ) ((Window.inputLaw W μ).prod (σ : Measure ℝ)) :=
    measurePreserving_snd
  exact measurePreserving_fst.comp hp

private theorem pull {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : WindowSample → Ω}
    (h : MeasurePreserving f (d.law μ) P) (E : Set Ω) :
    (d.law μ).real (f ⁻¹' E) ≤ P.real E :=
  ENNReal.toReal_mono (measure_ne_top _ _) (h.measure_preimage_le E)

/-- Uniform oscillation bounds for all three profiles on the same interval. -/
structure Variations (d : Window W σ) {δ : ℝ} (t : Trial W μ δ)
    (m : ℕ) (R r b : ℝ) : Prop where
  lower : (d.law μ).real {w | ¬ varies (Icc (-R) R) w.1.1 r b} ≤ ((m:ℝ)^180)⁻¹
  input : (d.law μ).real {w | ¬ varies (Icc (-R) R) w.2.1.1 r b} ≤ ((m:ℝ)^180)⁻¹
  output : (d.law μ).real {w | ¬ varies (Icc (-R) R) (t.Y w.2.1) r b} ≤ ((m:ℝ)^180)⁻¹

/-- This threshold depends only on the numerical cost of the Hölder step.
The lower transfer and all three marginal tests can then be applied on
any qualifying mesh. -/
theorem variations :
    ∀ᶠ m : ℕ in atTop, ∀ {W : ProfileLaw} {μ : Law} {σ : ProbabilityMeasure ℝ}
      {d : Window W σ} {δ : ℝ} {t : Trial W μ δ} {R r b : ℝ},
      Mesh m R r b → CMP15.Local W d.L m 1200 → t.Forward → Variations d t m R r b := by
  filter_upwards [small_excursion, eventually_ge_atTop (2:ℕ)] with m htr hm
    W μ σ d δ t R r b hmesh hl hf
  have hB (x : ℝ) : (W : Measure Profile).real (excursion x (2*r) (b/2)) ≤
      ((m:ℝ)^1200)⁻¹ :=
    (d.brownian.sup_tail x (mul_pos (by norm_num) hmesh.pos)
      (div_nonneg hmesh.height (by norm_num))).trans hmesh.tail
  have hB' (x : ℝ) : (W : Measure Profile).real (excursion x (2*r) (b/2)) ≤
      ((m:ℝ)^700)⁻¹ := by
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have hp : (0:ℝ) < m := zero_lt_one.trans_le hm'
    exact (hB x).trans ((inv_le_inv₀ (by positivity) (by positivity)).mpr
      (pow_le_pow_right₀ hm' (by decide)))
  have hi := input_preserving d μ
  have hp : MeasurePreserving (fun w : WindowSample => w.2.1.1) (d.law μ)
      (W : Measure Profile) := measurePreserving_fst.comp hi
  constructor
  · apply varies_cover _ hm hmesh.pos hmesh.cover
    intro x
    obtain ⟨H, e, h, hH, he⟩ := hl x
    exact (pull (lower_preserving d μ) _).trans (htr h hmesh.small hH he (hB x))
  · exact varies_cover _ hm hmesh.pos hmesh.cover _ (fun x => (pull hp _).trans (hB' x))
  · apply varies_cover _ hm hmesh.pos hmesh.cover
    intro x
    exact (pull hi {w | t.Y w ∈ excursion x (2*r) (b/2)}).trans
      ((forward_excursion hf x _ _).le.trans (hB' x))

/-- The small-time motion estimate is two-sided and covers J⁺. -/
theorem motion {W : ProfileLaw} {μ : Law} {A c : ℝ}
    (hw : TwoSided W) (H : CMP07.Bound (Window.inputLaw W μ) 1 A c)
    (hA : 0 < A) (hc : 0 < c) (D : Test W) :
    ∀ᶠ m : ℕ in atTop, ∀ {σ : ProbabilityMeasure ℝ} (d : Window W σ)
      (t : Trial W μ (D.duration m)),
      let R := Real.log (1/D.duration m)^2
      let s := D.duration m ^ (1/3:ℝ)
      (d.law μ).real {w | ∃ y ∈ Icc (-(R+2)) (R+2),
        s*R < |w.2.1.1 y - t.Y w.2.1 y|} ≤ ((m:ℝ)^180)⁻¹ := by
  filter_upwards [meshes D.positive, motion_small (A := A) D.positive hc] with m hm htail σ d t
  intro R s
  have hs : 0 < s := Real.rpow_pos_of_pos hm.2.1 _
  refine motion_cover (d.law μ) hm.1 (pow_pos hs 2) hm.2.2.1
    (fun w y => w.2.1.1 y - t.Y w.2.1 y) ?_
  intro x
  exact (pull (input_preserving d μ)
    {w | ∃ y ∈ Icc x (x+s^2), s*R < |w.1 y - t.Y w y|}).trans
      ((motion_tail hw H hA hm.2.1 t x).trans htail)

end Tests

section LocalTests

variable {W : ProfileLaw} {μ ν : Law} {σ : ProbabilityMeasure ℝ} {m : ℕ}
  {R r b δ C : ℝ} {d : Window W σ} {t : Trial W μ δ}

/-- Exactly the six tests left by the nonlocal estimates. -/
def LocalTests (d : Window W σ) {δ : ℝ} (t : Trial W μ δ) (m : ℕ) : Prop :=
  ∀ i : Window.PathTest, ¬ CMP14.exterior i →
    (d.law μ).real {p | ¬ d.holds t p i} ≤ ((m:ℝ)^180)⁻¹

private theorem restrict_variation (hJ : d.P.J ⊆ Icc (-R) R) (f : WindowSample → Profile)
    (h : (d.law μ).real {w | ¬ varies (Icc (-R) R) (f w) r b} ≤ ((m:ℝ)^180)⁻¹) :
    (d.law μ).real {w | ¬ varies d.P.J (f w) r b} ≤ ((m:ℝ)^180)⁻¹ := by
  refine (measureReal_mono ?_).trans h
  exact fun _ hbad hv => hbad (fun x hx y hy => hv x (hJ hx) y (hJ hy))

/-- The window J and its enlarged motion domain fit inside J⁺. The
absolute motion bound implies the one-sided test required for pin lengths. -/
theorem tests_of_bounds (hd : d.Paper δ C)
    (hc : Variations d t m (Real.log (1/δ)^2+2) d.step d.η)
    (hf : Variations d t m (Real.log (1/δ)^2+2) d.Q.w d.fine)
    (hy : (d.law μ).real {w | ∃ y ∈ Icc (-(Real.log (1/δ)^2+2)) (Real.log (1/δ)^2+2),
      d.η < |w.2.1.1 y - t.Y w.2.1 y|} ≤ ((m:ℝ)^180)⁻¹) :
    LocalTests d t m := by
  have hD : d.P.D ⊆ Icc (-(Real.log (1/δ)^2+2)) (Real.log (1/δ)^2+2) := by
    unfold Partition.D
    rw [hd.left, hd.right]
    exact Icc_subset_Icc (by linarith) (by linarith)
  have hJ := d.P.inner.trans hD
  intro i hi
  cases i with
  | coarseL => exact restrict_variation hJ (fun w => w.1.1) hc.lower
  | coarseB => exact restrict_variation hJ (fun w => w.2.1.1) hc.input
  | fineL => exact restrict_variation hJ (fun w => w.1.1) hf.lower
  | fineB => exact restrict_variation hJ (fun w => w.2.1.1) hf.input
  | fineY => exact restrict_variation hJ (fun w => t.Y w.2.1) hf.output
  | motion =>
    refine (measureReal_mono ?_).trans hy
    intro w hbad
    by_contra hn
    apply hbad
    intro y h
    exact (le_abs_self _).trans (le_of_not_gt fun h' => hn ⟨y,hD h,h'⟩)
  | _ => exact (hi trivial).elim

/-- Only the centered forward law of this particular trial is needed.
The lower input uses the stronger transfer bound before any mesh union. -/
theorem local_tests {A c : ℝ} (hw : TwoSided W)
    (H : CMP07.Bound (Window.inputLaw W μ) 1 A c) (hA : 0 < A) (hc : 0 < c) (D : Test W) :
    ∀ᶠ m : ℕ in atTop, ∀ {σ : ProbabilityMeasure ℝ} {d : Window W σ} {C : ℝ},
      d.Paper (D.duration m) C → CMP15.Local W d.L m 1200 →
        ∀ t : Trial W μ (D.duration m), t.Forward → LocalTests d t m := by
  filter_upwards [meshes D.positive, variations, motion hw H hA hc D]
    with m hm hv hy σ d C hd hl t ht
  obtain ⟨_, _, _, hcoarse, hfine⟩ := hm
  refine tests_of_bounds hd ?_ ?_ ?_
  · rw [hd.step, hd.eta]
    exact hv hcoarse hl ht
  · rw [hd.tol]
    exact hv (hfine d.Q.w hd.mesh_min hd.mesh_max) hl ht
  · rw [hd.eta]
    exact hy d t

/-- Candidate and reference on the same literal subdivision. Only the
zero-drift equilibrium at positive rational durations is requested of the
candidate. The reference forward law follows from its balance identity. -/
theorem comparison {q : Model.Rule} {s : Model.Scales} {e : Model.Environment}
    {M c : ℝ} {φ : ℕ → ℕ} (hg : CMP07.GridBoxes q s e M c) (hM : 0 < M)
    (hc : 0 < c) (hφ : StrictMono φ) (hl : Tendsto (Model.laws q s e ∘ φ) atTop (𝓝 μ))
    {S : IN02.SheetLaw} (dov : IN02.Source S) (dv : IN03.Source (REF01.DL dov))
    (hw : TwoSided W) (he : ForwardEquilibrium W μ) (D : Test W) :
    ∀ᶠ m : ℕ in atTop, ∀ (O : BarrierOrbit D.L (REF01.DL dov)) (Q : BarrierOrbit D.V μ),
      ∀ j < m^36, ∀ (t : Trial W μ (D.duration m))
        (u : Trial W (REF01.DL dov) (D.duration m)) {σ : ProbabilityMeasure ℝ}
        (d : Window W σ) {C : ℝ}, D.AtCut O Q d m j → d.Paper (D.duration m) C →
          d.LowerControl m ∧ LocalTests d t m ∧ LocalTests d u m := by
  obtain ⟨A, b, hA, hb, H, H'⟩ := CMP07.comparison hg hM hc hφ hl dov hw 1
  have hbal := REF90.balance dov dv hw
  filter_upwards [CMP15.comparison (ν := μ) dov dv hw D 1200,
    local_tests hw H hA hb D, local_tests hw H' hA hb D, D.duration_small]
    with m ht h₁ h₂ hm O Q j hj t u σ d C hd hp
  obtain ⟨hloc, hlow⟩ := ht O Q j hj hd
  exact ⟨hlow, h₁ hp hloc t (he _ hm.1 (D.duration_rat m) t),
    h₂ hp hloc u (hbal.forward hw hm.1 (D.duration_rat m) u)⟩

end LocalTests
end KSZ.Work.CMP16

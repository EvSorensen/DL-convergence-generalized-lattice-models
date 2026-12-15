import KSZ.WindowError

/-!
# Path estimates sufficient for the pin-length comparison

Each of the sixteen failure probabilities is estimated separately.
The four exterior inequalities exploit the opposite drifts of the
barriers. Only an upper estimate on the evolved input and a lower
estimate on the original input are needed there. No bound on the
oscillations of the upper barrier occurs.
-/
open scoped ENNReal
noncomputable section
namespace KSZ.Window

/-- The six local estimates, four exterior estimates, and six height bounds. -/
inductive PathTest
  | coarseL | coarseB | motion | fineL | fineB | fineY
  | farL | farU | farB | farY
  | zeroL | zeroU | zeroB | zeroY | shift | pin
  deriving DecidableEq

instance : Fintype PathTest where
  elems := {.coarseL, .coarseB, .motion, .fineL, .fineB, .fineY,
    .farL, .farU, .farB, .farY, .zeroL, .zeroU, .zeroB, .zeroY, .shift, .pin}
  complete i := by cases i <;> decide

open MeasureTheory Filter Set

variable {W : ProfileLaw} {σ : ProbabilityMeasure ℝ} {μ : Law} {δ : ℝ}
variable (d : Window W σ) (t : Trial W μ δ)

/-- A symmetric interval contained in the comparison window, with
radius at most the cutoff in the external pin variable. -/
def innerRadius := min (min (-d.P.a) d.P.b) d.radius

theorem innerRadius_le {x : ℝ} (hx : x ∉ d.P.J) : d.innerRadius ≤ |x| := by
  by_contra! h
  have ha : |x| < -d.P.a := h.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hb : |x| < d.P.b := h.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  exact hx ⟨by linarith [neg_le_abs x], (le_abs_self x).trans hb.le⟩

def holds (p : WindowSample) : PathTest → Prop
  | .coarseL => varies d.P.J p.1.1 d.step d.η
  | .coarseB => varies d.P.J p.2.1.1 d.step d.η
  | .motion => ∀ z ∈ d.P.D, p.2.1.1 z - t.Y p.2.1 z ≤ d.η
  | .fineL => varies d.P.J p.1.1 d.Q.w d.fine
  | .fineB => varies d.P.J p.2.1.1 d.Q.w d.fine
  | .fineY => varies d.P.J (t.Y p.2.1) d.Q.w d.fine
  | .farL => ∀ x ∉ d.P.J, p.1.1 x ≤ -|x|/2
  | .farU => ∀ x ∉ d.P.J, |x|/2 ≤ p.1.2 x
  | .farB => ∀ x ∉ d.P.J, -|x|/10 ≤ p.2.1.1 x
  | .farY => ∀ x ∉ d.P.J, t.Y p.2.1 x ≤ |x|/5
  | .zeroL => |p.1.1 0| ≤ d.innerRadius/10
  | .zeroU => |p.1.2 0| ≤ d.innerRadius/10
  | .zeroB => |p.2.1.1 0| ≤ d.innerRadius/10
  | .zeroY => |t.Y p.2.1 0| ≤ d.innerRadius/10
  | .shift => |p.2.2| ≤ d.innerRadius/10
  | .pin => |p.2.1.1 d.pin| ≤ d.radius/2

/-- Probabilities can be bounded by any measurable supersets of the
respective failure events. The moment is that of the envelope at zero. -/
structure Regularity (m : ℕ) : Prop where
  integrable : Integrable (fun p => d.envelope t p ^ 2) (d.law μ)
  moment : (∫ p, d.envelope t p ^ 2 ∂d.law μ) ≤ (m:ℝ)^80
  tail : ∀ i : PathTest, (d.law μ).real {p | ¬ d.holds t p i} ≤ ((m:ℝ)^180)⁻¹

/-- Test the pin at zero first. It is then automatically valid outside
the comparison interval and stays inside the cutoff after translation. -/
theorem good_of_holds (p : WindowSample) (h : ∀ i, d.holds t p i) : d.Good t p := by
  have hs := abs_le.mp (h .shift)
  have bounds (c : ℝ) (hc : p.1.1 0 + p.2.2 ≤ p.2.1.1 0 + c ∧
      t.Y p.2.1 0 + c ≤ p.1.2 0) :
      -3*d.innerRadius/10 ≤ c ∧ c ≤ 2*d.innerRadius/10 := by
    constructor
    · linarith only [hc.1, hs.1, (abs_le.mp (h .zeroL)).1, (abs_le.mp (h .zeroB)).2]
    · linarith only [hc.2, (abs_le.mp (h .zeroU)).2, (abs_le.mp (h .zeroY)).1]
  refine ⟨h .coarseL, h .coarseB, h .motion, h .fineL, h .fineB, h .fineY, ?_, ?_⟩
  · intro c hc x _
    by_cases hx : x ∈ d.P.J
    · exact hc x hx
    have hb := bounds c (hc 0 d.zero)
    have hr := d.innerRadius_le hx
    constructor
    · linarith only [hb.1, hs.2, hr, h .farL x hx, h .farB x hx]
    · linarith only [hb.2, hr, abs_nonneg x, h .farU x hx, h .farY x hx]
  · intro c hc
    have hb := bounds c (hc 0 rfl)
    have hp := abs_le.mp (h .pin)
    have hr : d.innerRadius ≤ d.radius := min_le_right _ _
    rw [abs_le]
    constructor <;> linarith only [hp.1, hp.2, hr, d.rpos, hb.1, hb.2]

theorem envelope_measurable : Measurable (d.envelope t) := by
  have ha (f : WindowSample → Profile) (hf : Measurable f) :
      Measurable (fun p => |f p 0|) :=
    ((ContinuousMap.measurable_eval 0).comp hf).norm
  exact (((((ha _ measurable_fst.fst).add (ha _ measurable_fst.snd)).add
    (ha _ measurable_snd.fst.fst)).add (ha _ (t.meas.comp measurable_snd.fst))).add
    measurable_snd.snd.norm).add measurable_const

private theorem square_bound {m x y : ℝ} (hm : 16 ≤ m) (hx : 0 ≤ x) (hu : x ≤ m^80)
    (hy : 0 ≤ y) (hv : y ≤ 16 * (m^180)⁻¹) :
    x ^ (1/2:ℝ) * y ^ (1/2:ℝ) ≤ (m^48)⁻¹ := by
  have hp : 0 < m := by linarith
  have h4 : 16 ≤ m^4 := hm.trans (le_self_pow₀ (by linarith) (by decide))
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hx, Real.sqrt_le_iff]
  refine ⟨by positivity, (mul_le_mul hu hv hy (by positivity)).trans ?_⟩
  calc
    _ ≤ m^80 * (m^4 * (m^180)⁻¹) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 (by positivity)) (by positivity)
    _ = ((m^48)⁻¹)^2 := by field_simp

/-- A union bound suffices. There is no independence requirement on the
sixteen events. The exceptional set is taken to be a measurable hull. -/
theorem Regularity.sharp_control {m : ℕ} (h : d.Regularity t m) (hm : 16 ≤ m) :
    Nonempty (d.ErrorControl t (((m:ℝ)^48)⁻¹)) := by
  let F : PathTest → Set WindowSample := fun i => {p | ¬ d.holds t p i}
  let E := toMeasurable (d.law μ) (⋃ i, F i)
  have he : (d.law μ).real E ≤ 16 * ((m:ℝ)^180)⁻¹ := by
    unfold E
    rw [measureReal_def, measure_toMeasurable, ← measureReal_def]
    refine (measureReal_iUnion_fintype_le F).trans ?_
    calc
      _ ≤ ∑ _i : PathTest, ((m:ℝ)^180)⁻¹ := Finset.sum_le_sum fun i _ => h.tail i
      _ = _ := by
        have hc : Fintype.card PathTest = 16 := by decide
        simp [hc]
  refine ⟨⟨E, measurableSet_toMeasurable _ _, ?_, ?_, ?_⟩⟩
  · intro p hp
    apply d.good_of_holds t p
    intro i
    by_contra hi
    exact hp (subset_toMeasurable _ _ (mem_iUnion.mpr ⟨i, hi⟩))
  · have hi := (memLp_two_iff_integrable_sq
      (d.envelope_measurable t).aestronglyMeasurable).mpr h.integrable
    norm_num
    exact hi
  · simp_rw [Real.rpow_two]
    exact square_bound (by exact_mod_cast hm) (integral_nonneg fun _ => sq_nonneg _)
      h.moment measureReal_nonneg he

theorem Regularity.control {m : ℕ} (h : d.Regularity t m) (hm : 16 ≤ m) :
    Nonempty (d.ErrorControl t (((m:ℝ)^40)⁻¹)) := by
  obtain ⟨k⟩ := Regularity.sharp_control d t h hm
  have h1 : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hpos : 0 < (m:ℝ) := zero_lt_one.trans_le h1
  have he : ((m:ℝ)^48)⁻¹ ≤ ((m:ℝ)^40)⁻¹ := by
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h1 (by decide))
  exact ⟨⟨k.E, k.meas, k.good, k.moment, k.small.trans he⟩⟩

theorem eventually_control :
    ∀ᶠ m : ℕ in atTop, ∀ {W : ProfileLaw} {σ : ProbabilityMeasure ℝ}
      {μ : Law} {δ : ℝ} {d : Window W σ} {t : Trial W μ δ},
        d.Regularity t m → Nonempty (d.ErrorControl t (((m:ℝ)^40)⁻¹)) := by
  filter_upwards [eventually_ge_atTop 16] with m hm W σ μ δ d t h
  exact Regularity.control d t h hm

end KSZ.Window


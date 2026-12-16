import KSZ.Work.CMP08
import KSZ.LocalDrift

/-!
# Real slopes and the diagonal experiment (§6.2)

The increment of a two-sided Brownian path over an interval is independent
of its Gaussian regression residual. Shifting that one increment yields the
variance-two density, including for intervals crossing zero. Two such shifts
give the full three-coordinate law of a local reading.

We scale the Brownian evolution at physical slope `p / unitScale h`. This
gives both the true mean and the joint increment law needed for the cycles.
The diagonal experiment uses the original section at zero, so it needs no
coupling or translation hypothesis. Its constants are uniform in the radius.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal
noncomputable section
namespace KSZ.Work.CMP10
open KSZ.SectionCopies KSZ.Work.CMP08

/-- Unit slope on the selected interval, extended constantly outside it
and pinned at the origin. -/
def ramp (a b : ℝ) : Profile :=
  ⟨fun x => min b (max a x) - min b (max a 0), by fun_prop⟩

def shift (a b p : ℝ) (B : Profile) : Profile := B + p • ramp a b

def weight (a b p : ℝ) (B : Profile) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (p * (B b - B a) / 2 - (b-a)*p^2/4))

theorem shift_meas (a b p : ℝ) : Measurable (shift a b p) :=
  ContinuousMap.measurable_iff_eval.mpr fun y =>
    (ContinuousMap.measurable_eval y).add measurable_const

theorem weight_meas (a b p : ℝ) : Measurable (weight a b p) := by
  unfold weight
  fun_prop

section Regression

variable {W : ProfileLaw} {a b : ℝ}

private def increment (a b : ℝ) (B : Profile) : ℝ := B b - B a

private theorem increment_meas (a b : ℝ) : Measurable (increment a b) :=
  (ContinuousMap.measurable_eval b).sub (ContinuousMap.measurable_eval a)

private def direction (a b : ℝ) : Profile := (b-a)⁻¹ • ramp a b

private def residual (a b : ℝ) (B : Profile) : Profile :=
  B - increment a b B • direction a b

private theorem residual_meas (a b : ℝ) : Measurable (residual a b) :=
  ContinuousMap.measurable_iff_eval.mpr fun y =>
    (ContinuousMap.measurable_eval y).sub ((increment_meas a b).mul measurable_const)

private theorem clipped_dist (hab : a ≤ b) (y : ℝ) :
    |a-y| - |b-y| = 2 * min b (max a y) - a - b := by
  rcases le_total y a with h | h
  · rw [max_eq_left h, min_eq_right hab, abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr (h.trans hab))]
    ring
  rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
  rcases le_total y b with k | k
  · rw [min_eq_right k, abs_of_nonneg (sub_nonneg.mpr k)]
    ring
  · rw [min_eq_left k, abs_of_nonpos (sub_nonpos.mpr k)]
    ring

private theorem increment_cov (hw : TwoSided W) (hab : a ≤ b) (y : ℝ) :
    covariance (increment a b) (fun B : Profile => B y) (W : Measure Profile) =
      2 * ramp a b y := by
  have hm (t : ℝ) := (hw.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  unfold increment
  rw [covariance_fun_sub_left (hm _) (hm _) (hm _), hw.covariance_eval, hw.covariance_eval]
  have h := clipped_dist hab 0
  simp only [sub_zero] at h
  simp only [ramp, ContinuousMap.coe_mk]
  linarith only [h, clipped_dist hab y]

/-- Regress on the one increment changed by the drift. This is the
one-interval version of the argument in `KSZ.LocalDrift`. -/
private theorem increment_indep (hw : TwoSided W) (hab : a < b) :
    IndepFun (increment a b) (residual a b) (W : Measure Profile) := by
  let X := fun _ : Unit => increment a b
  let Y := fun y (w : Profile) => residual a b w y
  have hg : IsGaussianProcess (Sum.elim X Y) (W : Measure Profile) := by
    apply hw.isGaussianProcess.of_isGaussianProcess
    rintro (u | y)
    · refine ⟨{a, b}, ?_, ?_⟩
      exact { toFun := fun z => z ⟨b, by simp⟩ - z ⟨a, by simp⟩
              map_add' := by intros; simp; ring
              map_smul' := by intros; simp; ring }
      exact fun _ => rfl
    · refine ⟨{y, a, b}, ?_, ?_⟩
      exact { toFun := fun z => z ⟨y, by simp⟩ -
                (z ⟨b, by simp⟩ - z ⟨a, by simp⟩) * direction a b y
              map_add' := by intros; simp; ring
              map_smul' := by intros; simp; ring }
      exact fun _ => rfl
  have hX (u : Unit) : Measurable (X u) := increment_meas a b
  have hY (y : ℝ) : Measurable (Y y) :=
    (ContinuousMap.measurable_eval y).comp (residual_meas a b)
  have hzero (u : Unit) (y : ℝ) : covariance (X u) (Y y) (W : Measure Profile) = 0 := by
    have hx : MemLp (increment a b) 2 (W : Measure Profile) :=
      (hw.increment_law a b).hasGaussianLaw.memLp_two
    have ht := (hw.isGaussianProcess.hasGaussianLaw_eval y).memLp_two
    have hv : covariance (increment a b) (increment a b) (W : Measure Profile) = 2*(b-a) := by
      unfold increment
      rw [hw.covariance_increments, abs_of_nonneg (sub_nonneg.mpr hab.le),
        abs_of_nonpos (sub_nonpos.mpr hab.le), sub_self, sub_self, abs_zero]
      ring
    change covariance (increment a b)
      (fun w : Profile => w y - increment a b w * direction a b y) (W : Measure Profile) = 0
    rw [covariance_fun_sub_right hx ht (hx.mul_const _), covariance_mul_const_right,
      hv, increment_cov hw hab.le]
    change 2 * ramp a b y - 2*(b-a) * ((b-a)⁻¹ * ramp a b y) = 0
    rw [mul_assoc, mul_inv_cancel_left₀ (sub_pos.mpr hab).ne', sub_self]
  have hi := hg.indepFun_of_covariance_eq_zero
    (fun u => (hX u).aemeasurable) (fun y => (hY y).aemeasurable) hzero
  let e := fun w : Profile => fun y => w y
  have he : (inferInstance : MeasurableSpace Profile) =
      MeasurableSpace.comap e (inferInstance : MeasurableSpace (ℝ → ℝ)) := by
    change ContinuousMap.measurableSpace =
      MeasurableSpace.comap e (⨆ y : ℝ, MeasurableSpace.comap
        (fun v : ℝ → ℝ => v y) (inferInstance : MeasurableSpace ℝ))
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.comap_iSup]
    simp only [MeasurableSpace.comap_comp, Function.comp_def, e]
  have hc : MeasurableSpace.comap (residual a b) (inferInstance : MeasurableSpace Profile) =
      MeasurableSpace.comap (e ∘ residual a b) (inferInstance : MeasurableSpace (ℝ → ℝ)) := by
    rw [he, MeasurableSpace.comap_comp]
  change Indep (MeasurableSpace.comap (increment a b) (inferInstance : MeasurableSpace ℝ))
    (MeasurableSpace.comap (residual a b) (inferInstance : MeasurableSpace Profile))
    (W : Measure Profile)
  rw [hc]
  exact hi.comp (measurable_pi_apply ()) measurable_id

private def incrementWeight (d p t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (p * t / 2 - d * p^2 / 4))

private theorem incrementWeight_meas (d p : ℝ) : Measurable (incrementWeight d p) := by
  unfold incrementWeight
  fun_prop

private theorem shift_normal {d : ℝ} (hd : 0 < d) (p : ℝ) :
    (gaussianReal 0 (2*d).toNNReal).map (· + p*d) =
      (gaussianReal 0 (2*d).toNNReal).withDensity (incrementWeight d p) := by
  have ha : 0 < 2*d := by positivity
  have ha' : (2*d).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr ha).ne'
  rw [gaussianReal_map_add_const, zero_add, gaussianReal_of_var_ne_zero _ ha',
    gaussianReal_of_var_ne_zero _ ha', ← withDensity_mul _ (measurable_gaussianPDF _ _)
      (incrementWeight_meas d p)]
  apply congrArg (Measure.withDensity volume)
  funext t
  rw [Pi.mul_apply, incrementWeight, gaussianPDF, gaussianPDF,
    ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  unfold gaussianPDFReal
  rw [Real.coe_toNNReal _ ha.le, mul_assoc _ (Real.exp _), ← Real.exp_add]
  congr 3
  field_simp
  ring

private theorem map_weight {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure α) {f : α → β} {v : β → ℝ≥0∞} (hf : Measurable f) (hv : Measurable v) :
    (P.withDensity (v ∘ f)).map f = (P.map f).withDensity v := by
  ext s hs
  rw [Measure.map_apply hf hs, withDensity_apply _ (hf hs), withDensity_apply _ hs,
    Measure.restrict_map hf hs, lintegral_map hv hf]
  rfl

/-- Cameron–Martin formula for constant drift on one finite interval.
The normalization is for Brownian variance two. -/
theorem shift_map (hw : TwoSided W) {a b : ℝ} (hab : a < b) (p : ℝ) :
    (W : Measure Profile).map (shift a b p) =
      (W : Measure Profile).withDensity (weight a b p) := by
  let P := (W : Measure Profile)
  let X := increment a b
  let Y := residual a b
  let T := fun z : ℝ => z + p*(b-a)
  let F := fun w => (X w, Y w)
  let H := fun w => (T (X w), Y w)
  let G := fun p : ℝ × Profile => p.2 + p.1 • direction a b
  have hx : Measurable X := increment_meas a b
  have hy : Measurable Y := residual_meas a b
  have ht : Measurable T := measurable_id.add measurable_const
  have hf : Measurable F := hx.prodMk hy
  have hh : Measurable H := (ht.comp hx).prodMk hy
  have hg : Measurable G := ContinuousMap.measurable_iff_eval.mpr fun y =>
    ((ContinuousMap.measurable_eval y).comp measurable_snd).add
      (measurable_fst.mul measurable_const)
  have hi : IndepFun X Y P := increment_indep hw hab
  have hi' : IndepFun (T ∘ X) Y P := hi.comp ht measurable_id
  have hn : P.map (T ∘ X) = (P.map X).withDensity (incrementWeight (b-a) p) := by
    have hX : P.map X = gaussianReal 0 (2*(b-a)).toNNReal := by
      have h := hw.increment_law a b
      rw [abs_of_nonneg (sub_nonneg.mpr hab.le)] at h
      exact h.map_eq
    rw [← Measure.map_map ht hx, hX]
    exact shift_normal (sub_pos.mpr hab) p
  have hj : P.map H = (P.withDensity (incrementWeight (b-a) p ∘ X)).map F := by
    have hG := map_weight P hf ((incrementWeight_meas (b-a) p).comp measurable_fst)
    change (P.withDensity (incrementWeight (b-a) p ∘ X)).map F =
      (P.map F).withDensity (fun z => incrementWeight (b-a) p z.1) at hG
    rw [hG]
    unfold F H
    change P.map (fun w => ((T ∘ X) w, Y w)) = _
    have : IsProbabilityMeasure (P.map Y) := (Measure.isProbabilityMeasure_map_iff
      hy.aemeasurable).mpr inferInstance
    rw [hi'.map_prod_eq_prod_map_map (ht.comp hx).aemeasurable hy.aemeasurable,
      hi.map_prod_eq_prod_map_map hx.aemeasurable hy.aemeasurable, hn,
      prod_withDensity_left (incrementWeight_meas (b-a) p)]
  have h1 : G ∘ H = shift a b p := by
    funext w
    change w - X w • direction a b + (X w + p*(b-a)) • direction a b =
      w + p • ramp a b
    rw [add_smul, ← add_assoc, sub_add_cancel, direction, smul_smul, mul_assoc,
      mul_inv_cancel₀ (sub_pos.mpr hab).ne', mul_one]
  have h2 : G ∘ F = id := by
    funext w
    exact sub_add_cancel _ _
  have hmap := congrArg (Measure.map G) hj
  rw [Measure.map_map hg hh, Measure.map_map hg hf, h1, h2, Measure.map_id] at hmap
  exact hmap

end Regression

/-- Two consecutive intervals, including a zero slope on either one. -/
def twoShift (a b c p q : ℝ) : Profile → Profile := shift b c q ∘ shift a b p

theorem twoShift_meas (a b c p q : ℝ) : Measurable (twoShift a b c p q) :=
  (shift_meas _ _ _).comp (shift_meas _ _ _)

theorem shift_apply (a b p : ℝ) (B : Profile) (x : ℝ) :
    shift a b p B x = B x + p * (min b (max a x) - min b (max a 0)) := rfl

/-- The second shift leaves the first increment unchanged, so the two
likelihoods multiply without a cross term. -/
theorem twoShift_map {W : ProfileLaw} (hw : TwoSided W) {a b c : ℝ}
    (hab : a < b) (hbc : b < c) (p q : ℝ) :
    (W : Measure Profile).map (twoShift a b c p q) =
      (W : Measure Profile).withDensity (weight a b p * weight b c q) := by
  have he : weight a b p ∘ shift b c q = weight a b p := by
    funext B
    simp [weight, shift_apply, max_eq_left hab.le, add_sub_add_right_eq_sub]
  rw [twoShift, ← Measure.map_map (shift_meas _ _ _) (shift_meas _ _ _),
    shift_map hw hab, ← he, map_weight _ (shift_meas _ _ _) (weight_meas _ _ _),
    he, shift_map hw hbc, ← withDensity_mul _ (weight_meas _ _ _) (weight_meas _ _ _), mul_comm]

theorem twoShift_prod {W : ProfileLaw} (hw : TwoSided W) {a b c : ℝ}
    (hab : a < b) (hbc : b < c) (p q : ℝ) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] :
    ((W : Measure Profile).prod P).map (Prod.map (twoShift a b c p q) id) =
      ((W : Measure Profile).prod P).withDensity
        (fun w => weight a b p w.1 * weight b c q w.1) := by
  rw [← Measure.map_prod_map _ _ (twoShift_meas _ _ _ _ _) measurable_id,
    Measure.map_id, twoShift_map hw hab hbc, prod_withDensity_left
      ((weight_meas _ _ _).mul (weight_meas _ _ _))]
  rfl

/-- The drift need only agree with the two slopes inside the observed window. -/
def Matches (R y p q : ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ w : Segment R, g (y+(w:ℝ)) - g y = if (w:ℝ) ≤ 0 then p*(w:ℝ) else q*(w:ℝ)

private theorem shifted_increment {R y p q : ℝ} {g : ℝ → ℝ} (hm : Matches R y p q g)
    (B : Profile) (w : Segment R) :
    let T := twoShift (y-R) y (y+R) p q B
    T (y+w) - T y = B (y+w) + g (y+w) - (B y + g y) := by
  dsimp only [twoShift, Function.comp_apply, shift_apply]
  have hl := w.property.1
  have hr := w.property.2
  have h := hm w
  have hR : 0 ≤ R := by linarith
  rw [max_eq_right (show y-R ≤ y from by linarith), min_self, max_self,
      min_eq_right (show y ≤ y+R from by linarith),
      max_eq_right (show y-R ≤ y+w from by linarith)]
  split_ifs at h with hw
  · rw [min_eq_right (show y+w ≤ y from by linarith), max_eq_left (show y+w ≤ y from by linarith),
      min_eq_right (show y ≤ y+R from by linarith)]
    linarith
  · rw [min_eq_left (show y ≤ y+w from by linarith), max_eq_right (show y ≤ y+w from by linarith),
      min_eq_right (show y+w ≤ y+R from by linarith)]
    linarith

/-- Change the law of the whole reading before projecting to the response.
In particular the section need not be independent of the response. -/
theorem atSlopes {W : ProfileLaw} {μ : Law} (hw : TwoSided W)
    (h : Duration) {R : ℝ} (hR : 1 ≤ R) {y p q : ℝ} {g : ℝ → ℝ}
    (hm : Matches R y p q g)
    (hy : MeasurePreserving (readingAt h hR y) (Window.inputLaw W μ)
      (siteLaw W μ h hR : Measure SlopeSample)) :
    AtSlopes (Window.inputLaw W μ) (restricted hR h g y) R (siteLaw W μ h hR) p q := by
  let T : LocalSample → LocalSample := Prod.map (twoShift (y-R) y (y+R) p q) (id : _ → _)
  have ht : Measurable (T : LocalSample → LocalSample) :=
    (twoShift_meas _ _ _ _ _).prodMap measurable_id
  have hz : Measurable (fun s : SlopeSample => s.2.2) := measurable_snd.snd
  have he : restricted hR h g y = (fun s : SlopeSample => s.2.2) ∘ (readingAt h hR y ∘ T) := by
    funext w
    simp only [Function.comp_apply, readingAt, reading, T, Prod.map, id_eq, restricted,
      driftRead, observe, shifted_increment hm]
  have hv : (fun w : LocalSample => weight (y-R) y p w.1 * weight y (y+R) q w.1) =
      slopeDensity R p q ∘ readingAt h hR y := by
    funext w
    simp only [weight, Function.comp_apply, slopeDensity, readingAt, reading]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  have ht' : (Window.inputLaw W μ).map T =
      (Window.inputLaw W μ).withDensity (slopeDensity R p q ∘ readingAt h hR y) := by
    rw [← hv]
    exact twoShift_prod hw (a := y-R) (b := y) (c := y+R) (by linarith) (by linarith) p q
      (μ : Measure Kernel)
  unfold AtSlopes
  rw [he, ← Measure.map_map hz (hy.measurable.comp ht), ← Measure.map_map hy.measurable ht,
    ht', map_weight _ hy.measurable (slopeDensity_meas _ _ _), hy.map_eq]

/-- A common tail gives one fourth-moment constant for both the original and
restricted height changes, uniformly over all experiments. -/
theorem fourth_of_tail {A b : ℝ} (hA : 0 < A) (hb : 0 < b) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ),
        Measurable X → (∀ a : ℝ, 0 ≤ a →
          P {ω | a < |X ω|} ≤ ENNReal.ofReal (A * Real.exp (-b*a))) →
        FourthBound P (fun ω => (X ω : ℂ)) C := by
  obtain ⟨r, C, hr, hC, hm⟩ := CMP08.exp_of_tail hA hb
  refine ⟨max 1 (r⁻¹*C), le_max_left _ _, ?_⟩
  intro Ω _ P _ X hX ht
  obtain ⟨hi, hI⟩ := hm Ω P X hX ht
  have he (ω : Ω) : ‖(X ω : ℂ)‖^4 ≤ (r⁻¹)^4 * Real.exp (4*r*|X ω|) := by
    have hu : |X ω| ≤ r⁻¹ * Real.exp (r*|X ω|) :=
      (le_inv_mul_iff₀ hr).mpr (by linarith [Real.add_one_le_exp (r*|X ω|)])
    rw [Complex.norm_real, Real.norm_eq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) hu 4).trans_eq ?_
    rw [mul_pow, ← Real.exp_nat_mul, mul_assoc]
    norm_num
  have hj := hi.const_mul ((r⁻¹)^4)
  have hk : Integrable (fun ω => ‖(X ω : ℂ)‖^4) P := by
    refine hj.mono' (by fun_prop) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact he ω
  refine FourthBound.mono (F := r⁻¹*C)
    ⟨Complex.measurable_ofReal.comp hX, by positivity, hk, ?_⟩ (le_max_right _ _)
  refine (integral_mono hk hj he).trans ?_
  rw [integral_const_mul, mul_pow]
  exact mul_le_mul_of_nonneg_left hI (by positivity)

theorem change_meas (h : Duration) {g : ℝ → ℝ} (hg : Continuous g) (y : ℝ) :
    Measurable (fun w : LocalSample => CMP07.change h.property false g w y) := by
  have he : Measurable (fun w : LocalSample => (w, y)) := measurable_id.prodMk measurable_const
  have hm := CMP07.measurable_change (show 0 < (h : ℝ) from h.property) false hg
  have hc := hm.comp he
  simp only [Function.comp_def] at hc
  exact hc

section Scaling

open KSZ.Model.Stationary.MovingTilt

private theorem scaleSlope (h : Duration) (p : ℝ) (B : Profile) (x : ℝ) :
    scaleInput h B x + p * x =
      addSlope (p / unitScale h) B ((unitScale h) ^ 2 * x) / unitScale h := by
  have ha := unitScale_pos h
  rw [scaleInput_eval]
  simp only [addSlope, ContinuousMap.coe_mk]
  field_simp

private theorem sup_sub (f : ℝ → ℝ) (hf : BddAbove (range f)) (a : ℝ) :
    (⨆ x, f x) - a = ⨆ x, (f x - a) := by
  have hb (x : ℝ) : f x - a ≤ (⨆ z, f z) - a := sub_le_sub_right (le_ciSup hf x) _
  have bf : BddAbove (range fun x => f x - a) := ⟨_, forall_mem_range.mpr hb⟩
  exact le_antisymm (sub_le_iff_le_add.mpr (ciSup_le fun x =>
    sub_le_iff_le_add.mp (le_ciSup bf x))) (ciSup_le hb)

private theorem scaled_change (h : Duration) (p : ℝ) (w : LocalSample) (y : ℝ)
    (hb : BddAbove (range fun x => addSlope (p / unitScale h) w.1 x +
      timeSlice h.property w.2 x ((unitScale h) ^ 2 * y))) :
    CMP07.change h.property false (fun x => p * x) (scaleInput h w.1, w.2) y =
      (flowAt w.2 h (addSlope (p / unitScale h) w.1) ((unitScale h) ^ 2 * y) -
        addSlope (p / unitScale h) w.1 ((unitScale h) ^ 2 * y)) / unitScale h := by
  have ha := unitScale_pos h
  have hs : (h : ℝ) ^ (2/3 : ℝ) = (unitScale h) ^ 2 := by
    rw [unitScale, ← Real.rpow_mul_natCast h.property.le]
    norm_num
  have ht : (h : ℝ) ^ (-1/3 : ℝ) = (unitScale h)⁻¹ := by
    rw [neg_div, Real.rpow_neg h.property.le]
    rfl
  rw [flowAt, dite_eq_left (show 0 < (h : ℝ) from h.property)]
  erw [sup_sub _ hb]
  rw [div_eq_mul_inv (iSup _) (unitScale h), CMP07.change]
  rw [Real.iSup_mul_of_nonneg (inv_nonneg.mpr ha.le)]
  refine Function.Surjective.iSup_congr (fun x : ℝ => (unitScale h) ^ 2 * x) ?_ ?_
  · exact fun z => ⟨z / (unitScale h) ^ 2, mul_div_cancel₀ _ (by positivity)⟩
  intro x
  simp only [CMP07.score, scaleSlope]
  simp [CMP07.sectionValue, hs, ht]
  simp only [div_eq_mul_inv]
  ring

private theorem scale_preserves {W : ProfileLaw} {μ : Law} (hw : TwoSided W) (h : Duration) :
    MeasurePreserving (Prod.map (scaleInput h) id) (Window.inputLaw W μ) (Window.inputLaw W μ) :=
  (scaleInput_preserving hw h).prod (MeasurePreserving.id (μ : Measure Kernel))

private theorem measurable_linear_change (h : Duration) (p y : ℝ) :
    Measurable (fun w : LocalSample => CMP07.change h.property false (fun x => p * x) w y) :=
  change_meas h (continuous_const.mul continuous_id) y

/-- Normalized one-point mean at slope `p`, using physical slope `p / h^(1/3)`. -/
theorem change_mean {W : ProfileLaw} {μ : Law} (hw : TwoSided W)
    (he : REF06.BrownianEvolution W μ) (h : Duration) (p : ℝ) :
    (∫ w, (CMP07.change h.property false (fun x => p * x) w 0 : ℂ) ∂Window.inputLaw W μ) =
      (p : ℂ) ^ 2 / 4 := by
  obtain ⟨Y, _, hY, _, _, hm⟩ := he h h.property (p / unitScale h)
  have hscale := scale_preserves (μ := μ) hw h
  have hf : MeasurePreserving Prod.fst (Window.inputLaw W μ) (W : Measure Profile) :=
    measurePreserving_fst
  have hp : ∀ᵐ w ∂Window.inputLaw W μ, w.1 0 = 0 :=
    hf.quasiMeasurePreserving.ae (show ∀ᵐ f ∂(W : Measure Profile), f 0 = 0 by
      simpa using hw.1.eval_zero_ae_eq_zero)
  have heq : (fun w : LocalSample =>
      CMP07.change h.property false (fun x => p * x) (Prod.map (scaleInput h) id w) 0)
      =ᵐ[Window.inputLaw W μ] (fun w => Y w 0 / unitScale h) := by
    filter_upwards [hY, hp] with w hw hp
    change CMP07.change _ _ _ (scaleInput h w.1, w.2) _ = _
    rw [scaled_change h p w 0 (hw _).1, ← (hw _).2]
    simp [addSlope, hp]
  rw [integral_complex_ofReal, ← hscale.map_eq, integral_map hscale.measurable.aemeasurable
    (measurable_linear_change h p 0).aestronglyMeasurable, integral_congr_ae heq, integral_div, hm]
  have hc : (unitScale h) ^ 3 = (h : ℝ) := by
    rw [unitScale, ← Real.rpow_mul_natCast h.property.le]
    norm_num
  have ha := unitScale_pos h
  rw [show (h : ℝ) * (p / unitScale h) ^ 2 / 4 / unitScale h = p ^ 2 / 4 by
    rw [← hc]
    field_simp]
  push_cast
  rfl

/-- The entire repinned increment field is stationary in normalized coordinates. -/
theorem increment_law {W : ProfileLaw} {μ : Law} (hw : TwoSided W)
    (he : REF06.BrownianEvolution W μ) (h : Duration) (p : ℝ) :
    (Window.inputLaw W μ).map (fun w => fun x : ℝ => w.1 x + p * x - w.1 0) =
    (Window.inputLaw W μ).map (fun w => fun x : ℝ =>
      w.1 x + p * x + CMP07.change h.property false (fun y => p * y) w x -
      (w.1 0 + CMP07.change h.property false (fun y => p * y) w 0)) := by
  obtain ⟨Y, _, hY, hr, _, _⟩ := he h h.property (p / unitScale h)
  let X := fun w : LocalSample => fun x : ℝ => w.1 x + p * x - w.1 0
  let Z := fun w : LocalSample => fun x : ℝ =>
    w.1 x + p * x + CMP07.change h.property false (fun y => p * y) w x -
      (w.1 0 + CMP07.change h.property false (fun y => p * y) w 0)
  let F := fun B : Profile => fun x : ℝ => (B ((unitScale h) ^ 2 * x) - B 0) / unitScale h
  have hscale := scale_preserves (μ := μ) hw h
  have hf : MeasurePreserving Prod.fst (Window.inputLaw W μ) (W : Measure Profile) :=
    measurePreserving_fst
  have ha : Measurable (addSlope (p / unitScale h)) :=
    (continuous_addSlope.comp (continuous_const.prodMk continuous_id)).measurable
  have hev (x : ℝ) : Measurable (fun w : LocalSample => w.1 x) :=
    ((continuous_eval_const x).comp continuous_fst).measurable
  have hx : Measurable X := Measurable.of_eval fun x =>
    ((hev x).add measurable_const).sub (hev 0)
  have hz : Measurable Z := Measurable.of_eval fun x =>
    (((hev x).add measurable_const).add (measurable_linear_change h p x)).sub
      ((hev 0).add (measurable_linear_change h p 0))
  have hF : Measurable F := Measurable.of_eval fun x =>
    ((continuous_eval_const _).measurable.sub (continuous_eval_const 0).measurable).div_const _
  calc
    (Window.inputLaw W μ).map X =
        (Window.inputLaw W μ).map (X ∘ Prod.map (scaleInput h) id) := by
      rw [← Measure.map_map hx hscale.measurable, hscale.map_eq]
    _ = ((W : Measure Profile).map (addSlope (p / unitScale h))).map F := by
      rw [Measure.map_map hF ha, ← hf.map_eq, Measure.map_map (hF.comp ha) hf.measurable]
      apply congrArg ((Window.inputLaw W μ).map)
      funext w x
      simp only [X, F, Function.comp_apply, Prod.map, scaleSlope, sub_div]
      simp [scaleInput_eval, addSlope]
    _ = (Window.inputLaw W μ).map (F ∘ (REF06.repin ∘ Y)) := by
      rw [← hr.map_eq, Measure.map_map hF hr.measurable]
    _ = (Window.inputLaw W μ).map (Z ∘ Prod.map (scaleInput h) id) := by
      apply Measure.map_congr
      filter_upwards [hY] with w hw
      funext x
      simp only [Function.comp_apply, Z, F, REF06.repin, ContinuousMap.coe_mk, Prod.map, id_eq]
      rw [scaled_change h p w x (hw _).1, scaled_change h p w 0 (hw _).1,
        ← (hw _).2, ← (hw _).2, scaleSlope]
      simp [scaleInput_eval, addSlope]
      ring
    _ = _ := by rw [← Measure.map_map hz hscale.measurable, hscale.map_eq]

end Scaling

/-! ### Uniform diagonal experiments -/

theorem change_tail {P : Measure LocalSample} {A b : ℝ} {K : ℝ≥0}
    (H : CMP07.Bound P K A b) (h : Duration) {g : ℝ → ℝ} (hg : LipschitzWith K g)
    (y a : ℝ) (ha : 0 ≤ a) :
    P {w | a < |CMP07.change h.property false g w y|} ≤ ENNReal.ofReal (A * Real.exp (-b*a)) := by
  refine (measure_mono ?_).trans (H.change_tail h.property false hg y ha)
  exact fun _ hw => ⟨y, ⟨le_rfl, by linarith⟩, hw⟩

theorem error_mono {R r r' C C' : ℝ} (hR : 1 ≤ R) (hr' : 0 < r') (hr : r' ≤ r)
    (hc : 1 ≤ C) (hC : C ≤ C') : slopeError R r C ≤ slopeError R r' C' := by
  unfold slopeError
  refine mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans hc) hC _) (Real.exp_le_exp.mpr ?_)
    (Real.exp_pos _).le (sq_nonneg _)
  exact mul_le_mul_of_nonneg_right (by linarith [pow_le_pow_left₀ hr'.le hr 2])
    (zero_le_one.trans hR)

/-- Keep the full range of radii until the final restriction to the dyadic sequence. -/
def Means (W : ProfileLaw) (μ : Law) (r C : ℝ) : Prop :=
  ∀ (h : Duration) (R : ℝ) (hR : 1 ≤ R) (p : ℝ), |p| < r →
    MeanExperiment R C (slopeError R r C) (siteLaw W μ h hR) p

theorem Means.dyadic_mean {W : ProfileLaw} {μ : Law} {r C : ℝ} (H : Means W μ r C)
    (h : Duration) (hR : 1 ≤ slopeRadius h) (n : ℕ) {p : ℝ} (hp : |p| < r) :
    MeanExperiment (growRadius h n) C (slopeError (growRadius h n) r C) (dyadic W μ h hR n) p :=
  H h _ (grow_one hR n) p hp

theorem Means.weaken {W : ProfileLaw} {μ : Law} {r C r' C' : ℝ} (H : Means W μ r C)
    (hr' : 0 < r') (hr : r' ≤ r) (hc : 1 ≤ C) (hC : C ≤ C') : Means W μ r' C' := by
  intro h R hR p hp
  obtain ⟨Ω, m, P, hP, X, ht, he, hx, hy, hv⟩ := H h R hR p (hp.trans_le hr)
  exact ⟨Ω, m, P, hP, X, ht, he.trans (error_mono hR hr' hr hc hC),
    FourthBound.mono hx hC, FourthBound.mono hy hC, hv⟩

/-- The diagonal uses no resampling: the clipped response and true change
are read from one input. The constants depend only on the common envelope. -/
theorem means {A b : ℝ} (hA : 0 < A) (hb : 0 < b) :
    ∃ r C : ℝ, 0 < r ∧ 1 ≤ C ∧ ∀ {W : ProfileLaw} {μ : Law}, TwoSided W →
      REF06.BrownianEvolution W μ → CMP07.Bound (Window.inputLaw W μ) 5 A b → Means W μ r C := by
  obtain ⟨r, C, hr, hc, loss, _⟩ := constants hA hb hA hb
  obtain ⟨D, _, hm⟩ := fourth_of_tail hA hb
  have hr' := lt_min hr zero_lt_one
  have hC := le_max_left C D
  refine ⟨min r 1, max C D, hr', hc.trans hC, ?_⟩
  intro W μ hw he H h R hR p hp
  let g := fun x : ℝ => p * x
  have hg : LipschitzWith 5 g := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, Real.dist_eq, show g x - g y = p * (x-y) by unfold g; ring, abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    norm_num
    linarith [(lt_min_iff.mp hp).2]
  let X : Reading LocalSample := ⟨restricted hR h g 0,
    fun w => CMP07.change h.property false g w 0,
    restricted_meas hR h g 0, change_meas h hg.continuous 0⟩
  refine ⟨LocalSample, inferInstance, Window.inputLaw W μ, inferInstance, X, ?_, ?_,
    FourthBound.mono (hm _ _ _ X.copy_meas (restricted_tail hR H h hg 0)) (le_max_right _ _),
    FourthBound.mono (hm _ _ _ X.actual_meas (change_tail H h hg 0)) (le_max_right _ _),
    change_mean hw he h p⟩
  · have hs : Matches R 0 p p g := by intro w; simp [g]
    exact atSlopes hw h hR hs ⟨readingAt_meas h hR 0, rfl⟩
  · apply ENNReal.toReal_le_of_le_ofReal (by unfold slopeError; positivity)
    refine le_trans ?_ ((loss R hR).trans (ENNReal.ofReal_le_ofReal
      (error_mono hR hr' (min_le_left _ _) hc hC)))
    rw [two_mul]
    refine le_trans ?_ (le_add_self.trans le_self_add)
    refine (measure_mono ?_).trans (H.half_window h.property false hg 0 hR)
    intro w hne
    refine ⟨0, ⟨le_rfl, by norm_num⟩, ?_⟩
    rw [← restricted_eq hR h hg.continuous]
    exact Ne.symm hne

/-- One slope neighborhood and one fourth-moment constant for both evolutions. -/
theorem comparison {q : Model.Rule} {s : Model.Scales} {e : Model.Environment}
    {D b : ℝ} {μ : Law} {φ : ℕ → ℕ} (hg : CMP07.GridBoxes q s e D b) (hD : 0 < D)
    (hb : 0 < b) (hφ : StrictMono φ) (hl : Tendsto (Model.laws q s e ∘ φ) atTop (𝓝 μ))
    {S : IN02.SheetLaw} (dov : IN02.Source S) (dv : IN03.Source (REF01.DL dov))
    {W : ProfileLaw} (hw : TwoSided W) (he : REF06.BrownianEvolution W μ) :
    ∃ r C : ℝ, 0 < r ∧ 1 ≤ C ∧ Means W μ r C ∧ Means W (REF01.DL dov) r C := by
  obtain ⟨A, a, hA, ha, H, H'⟩ := CMP07.comparison hg hD hb hφ hl dov hw 5
  obtain ⟨r, C, hr, hC, hm⟩ := means hA ha
  exact ⟨r, C, hr, hC, hm hw he H, hm hw (REF06.reference hw dov dv) H'⟩

end KSZ.Work.CMP10

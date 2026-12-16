import KSZ.Work.CMP10

/-!
# Separated readings and the two-site drift cycle (§6.2)

The Brownian coordinate on the product space is centered. We add the
piecewise-linear drift directly, so the one-site error and moment bounds
hold on this space. Undoing the drift on the two consecutive intervals
identifies the stationary law. Its likelihood recovers the product space.

A zero second drift correction gives the two-site cycle. Keeping that
correction arbitrary makes the same construction usable for three sites.
Only the copied readings are independent.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal
noncomputable section
namespace KSZ.Work.CMP11
open KSZ.SectionCopies KSZ.Work.CMP08 KSZ.Work.CMP10

section Geometry

/-- Global drift with slopes p, q, u, p and corners at 0, L, 2L. -/
def drift (L p q u : ℝ) (x : ℝ) : ℝ :=
  p*x + (q-p)*ramp 0 L x + (u-p)*ramp L (2*L) x

variable {R L p q u : ℝ}

private theorem ramp_lip (a b : ℝ) : LipschitzWith 1 (ramp a b) := by
  have h : LipschitzWith 1 (fun x : ℝ => min b (max a x)) :=
    (LipschitzWith.id.const_max a).const_min b
  simpa only [add_zero, ramp, ContinuousMap.coe_mk] using h.sub (LipschitzWith.const (min b (max a 0)))

private theorem scale_lip {f : ℝ → ℝ} {a : ℝ} {K : ℝ≥0}
    (hf : LipschitzWith 1 f) (ha : |a| ≤ K) : LipschitzWith K (fun x => a * f x) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, ← mul_sub, abs_mul, ← Real.dist_eq]
  exact mul_le_mul ha (by simpa using hf.dist_le_mul x y) dist_nonneg K.coe_nonneg

theorem drift_lip (hp : |p| ≤ 1) (hq : |q| ≤ 1) (hu : |u| ≤ 1) :
    LipschitzWith 5 (drift L p q u) := by
  have hp' : |p| ≤ ((1 : ℝ≥0) : ℝ) := by simpa using hp
  have hq' : |q-p| ≤ ((2 : ℝ≥0) : ℝ) := by norm_num; linarith [abs_sub q p]
  have hu' : |u-p| ≤ ((2 : ℝ≥0) : ℝ) := by norm_num; linarith [abs_sub u p]
  exact (((scale_lip LipschitzWith.id hp').add (scale_lip (ramp_lip 0 L) hq')).add
    (scale_lip (ramp_lip L (2*L)) hu')).weaken (by norm_num)

private theorem drift_eq (hL : 0 ≤ L) (x : ℝ) :
    drift L p q u x =
      p*x + (q-p)*min L (max 0 x) + (u-p)*(min (2*L) (max L x) - L) := by
  simp only [drift, ramp, ContinuousMap.coe_mk, max_self, min_eq_right hL, sub_zero,
    max_eq_left hL, min_eq_right (show L ≤ 2*L by linarith)]

private theorem drift_left (hL : 0 ≤ L) {x : ℝ} (hx : x ≤ 0) :
    drift L p q u x = p*x := by
  rw [drift_eq hL, max_eq_left hx, min_eq_right hL, max_eq_left (hx.trans hL),
    min_eq_right (show L ≤ 2*L by linarith)]
  ring

private theorem drift_first {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ L) :
    drift L p q u x = q*x := by
  rw [drift_eq (hx.trans hy), max_eq_right hx, min_eq_right hy, max_eq_left hy,
    min_eq_right (show L ≤ 2*L by linarith)]
  ring

private theorem drift_second {x : ℝ} (hx : L ≤ x) (hy : x ≤ 2*L) :
    drift L p q u x = q*L + u*(x-L) := by
  have hL : 0 ≤ L := by linarith
  rw [drift_eq hL, max_eq_right (hL.trans hx), min_eq_left hx, max_eq_right hx,
    min_eq_right hy]
  ring

private theorem drift_right (hL : 0 ≤ L) {x : ℝ} (hx : 2*L ≤ x) :
    drift L p q u x = q*L + u*L + p*(x-2*L) := by
  have hy : L ≤ x := by linarith
  rw [drift_eq hL, max_eq_right (hL.trans hy), min_eq_left hy, max_eq_right hy,
    min_eq_left hx]
  ring

theorem drift_zero (L p q u : ℝ) : drift L p q u 0 = 0 := by
  simp [drift, ramp]

theorem drift_one (p q u : ℝ) (hL : 0 < L) : drift L p q u L = q*L :=
  drift_first hL.le le_rfl

theorem drift_two (p q u : ℝ) (hL : 0 < L) :
    drift L p q u (2*L) = q*L + u*L := by
  rw [drift_second (show L ≤ 2*L by linarith) le_rfl]
  ring

/-- Each observation window meets only the two adjoining linear pieces. -/
private theorem window (hL : R ≤ L) (w : Segment R) : -L ≤ (w:ℝ) ∧ (w:ℝ) ≤ L := by
  obtain ⟨hl, hr⟩ := w.property
  constructor <;> linarith

theorem matches_zero (hL : R ≤ L) : Matches R 0 p q (drift L p q u) := by
  intro w
  obtain ⟨hl, hr⟩ := window hL w
  rw [zero_add, drift_zero, sub_zero]
  split
  · exact drift_left (by linarith) ‹_›
  · exact drift_first (by linarith) hr

theorem matches_one (hL : R ≤ L) : Matches R L q u (drift L p q u) := by
  intro w
  obtain ⟨hl, hr⟩ := window hL w
  rw [drift_first (show 0 ≤ L by linarith) le_rfl]
  split
  · rw [drift_first (by linarith) (by linarith)]
    ring
  · rw [drift_second (by linarith) (by linarith)]
    ring

theorem matches_two (hL : R ≤ L) : Matches R (2*L) u p (drift L p q u) := by
  intro w
  obtain ⟨hl, hr⟩ := window hL w
  rw [drift_second (show L ≤ 2*L by linarith) le_rfl]
  split
  · rw [drift_second (by linarith) (by linarith)]
    ring
  · rw [drift_right (by linarith) (by linarith)]
    ring

end Geometry

/-- A measurable observation with a uniform two-sided exponential tail. -/
def Tail {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (A b : ℝ) (X : Ω → ℝ) : Prop :=
  Measurable X ∧ ∀ a : ℝ, 0 ≤ a →
    P {ω | a < |X ω|} ≤ ENNReal.ofReal (A * Real.exp (-b*a))

/-- The same constants control each localized factor and both products
of true factors. The true changes can be arbitrarily dependent. -/
structure FactorBounds (A b r C : ℝ) : Prop where
  single : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (p q : ℝ), Tail P A b X → |p| < r → |q| < r →
      FourthBound P (fun ω => cycleWeight p q (X ω)) C
  pair : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Ω → ℝ) (p q : ℝ), Tail P A b X → Tail P A b Y → |p| < r → |q| < r →
      FourthBound P (fun ω => cycleWeight p q (X ω) * cycleWeight q p (Y ω)) (C*C)
  triple : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y Z : Ω → ℝ) (p q u : ℝ), Tail P A b X → Tail P A b Y → Tail P A b Z →
      |p| < r → |q| < r → |u| < r →
      FourthBound P (fun ω => cycleWeight p q (X ω) * cycleWeight q u (Y ω) *
        cycleWeight u p (Z ω)) (C*C*C)

private theorem sum_tail {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y Z : Ω → ℝ} {A b : ℝ} (hA : 0 < A)
    (hx : Tail P A b X) (hy : Tail P A b Y) (hz : Tail P A b Z) :
    Tail P (3*A) (b/3) (fun ω => |X ω| + |Y ω| + |Z ω|) := by
  refine ⟨((continuous_abs.measurable.comp hx.1).add
    (continuous_abs.measurable.comp hy.1)).add (continuous_abs.measurable.comp hz.1), ?_⟩
  intro a ha
  have ht := show 0 ≤ a/3 by positivity
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans
    ((add_le_add ((measure_union_le _ _).trans (add_le_add (hx.2 _ ht) (hy.2 _ ht)))
      (hz.2 _ ht)).trans_eq ?_))
  · intro ω hw
    change a < abs (|X ω| + |Y ω| + |Z ω|) at hw
    rw [abs_of_nonneg (by positivity)] at hw
    simp only [mem_union, mem_ofPred_eq]
    by_contra! h
    linarith
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    rw [show -(b/3)*a = -b*(a/3) by ring]
    ring

private theorem factor_le {p q r : ℝ} (hp : |p| < r) (hq : |q| < r) (x : ℝ) :
    ‖cycleWeight p q x‖ ≤ Real.exp (r*|x|) := by
  rw [cycleWeight, Complex.norm_exp, Real.exp_le_exp]
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat,
    div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  have he : ‖(p : ℂ) - q‖ ≤ 2*r := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    linarith
  linarith [mul_le_mul_of_nonneg_right he (abs_nonneg x)]

private theorem fourth_of_product {A b r C D : ℝ} (hA : 0 < A) (hC : 0 < C)
    (hm : MomentEstimate (3*A) (b/3) r C)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y Z : Ω → ℝ} (hx : Tail P A b X) (hy : Tail P A b Y) (hz : Tail P A b Z)
    {F : Ω → ℂ} (hf : Measurable F) (hCD : C ≤ D)
    (hle : ∀ ω, ‖F ω‖ ≤ Real.exp (r*|X ω|) * Real.exp (r*|Y ω|) * Real.exp (r*|Z ω|)) :
    FourthBound P F D := by
  have ht := sum_tail hA hx hy hz
  obtain ⟨hi, hI⟩ := hm Ω P _ ht.1 ht.2
  have he (ω : Ω) : ‖F ω‖^4 ≤ Real.exp (4*r*abs (|X ω| + |Y ω| + |Z ω|)) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (hle ω) 4).trans_eq ?_
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_nat_mul,
      abs_of_nonneg (by positivity : 0 ≤ |X ω| + |Y ω| + |Z ω|)]
    congr 1
    push_cast
    ring
  have hj : Integrable (fun ω => ‖F ω‖^4) P := by
    refine hi.mono' (by fun_prop) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact he ω
  exact ⟨hf, hC.le.trans hCD, hj,
    (integral_mono hj hi he).trans (hI.trans (pow_le_pow_left₀ hC.le hCD 4))⟩

/-- Choose a single radius for all cycles by applying the tail bound to
the sum of three absolute changes. Repeating an entry covers shorter cycles. -/
theorem factor_bounds {A b : ℝ} (hA : 0 < A) (hb : 0 < b) :
    ∃ r C : ℝ, 0 < r ∧ 1 ≤ C ∧ FactorBounds A b r C := by
  obtain ⟨r, C, hr, hC, hm⟩ := CMP08.exp_of_tail (by positivity : 0 < 3*A)
    (by positivity : 0 < b/3)
  let D := max 1 C
  have hd : 1 ≤ D := le_max_left _ _
  have hcd : C ≤ D := le_max_right _ _
  have h₂ : C ≤ D*D := hcd.trans (le_mul_of_one_le_right (zero_le_one.trans hd) hd)
  have h₃ : C ≤ D*D*D := h₂.trans (le_mul_of_one_le_right (hC.le.trans h₂) hd)
  have hone (x : ℝ) : 1 ≤ Real.exp (r*|x|) := Real.one_le_exp_iff.mpr (by positivity)
  refine ⟨r, D, hr, hd, ?_, ?_, ?_⟩
  · intro Ω _ P _ X p q hx hp hq
    refine fourth_of_product hA hC hm hx hx hx ((cycleWeight_meas _ _).comp hx.1) hcd ?_
    intro ω
    refine (factor_le hp hq (X ω)).trans ?_
    exact (le_mul_of_one_le_right (Real.exp_pos _).le (hone _)).trans
      (le_mul_of_one_le_right (by positivity) (hone _))
  · intro Ω _ P _ X Y p q hx hy hp hq
    refine fourth_of_product hA hC hm hx hy hy
      (((cycleWeight_meas _ _).comp hx.1).mul ((cycleWeight_meas _ _).comp hy.1)) h₂ ?_
    intro ω
    rw [norm_mul]
    exact (mul_le_mul (factor_le hp hq _) (factor_le hq hp _) (norm_nonneg _)
      (Real.exp_pos _).le).trans (le_mul_of_one_le_right (by positivity) (hone _))
  · intro Ω _ P _ X Y Z p q u hx hy hz hp hq hu
    refine fourth_of_product hA hC hm hx hy hz
      ((((cycleWeight_meas _ _).comp hx.1).mul ((cycleWeight_meas _ _).comp hy.1)).mul
        ((cycleWeight_meas _ _).comp hz.1)) h₃ ?_
    intro ω
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul (factor_le hp hq _) (factor_le hq hu _) (norm_nonneg _)
      (Real.exp_pos _).le) (factor_le hu hp _) (norm_nonneg _) (by positivity)

/-- A smaller radius or larger moment constant preserves all three bounds. -/
theorem FactorBounds.weaken {A b r C r' C' : ℝ} (H : FactorBounds A b r C)
    (hr : r' ≤ r) (hc : 0 ≤ C) (hC : C ≤ C') : FactorBounds A b r' C' := by
  have h₂ : C*C ≤ C'*C' := mul_le_mul hC hC hc (hc.trans hC)
  have h₃ : C*C*C ≤ C'*C'*C' := mul_le_mul h₂ hC hc (mul_self_nonneg _)
  constructor
  · intro Ω _ P _ X p q hx hp hq
    exact FourthBound.mono (H.single P X p q hx (hp.trans_le hr) (hq.trans_le hr)) hC
  · intro Ω _ P _ X Y p q hx hy hp hq
    exact FourthBound.mono (H.pair P X Y p q hx hy (hp.trans_le hr) (hq.trans_le hr)) h₂
  · intro Ω _ P _ X Y Z p q u hx hy hz hp hq hu
    exact FourthBound.mono (H.triple P X Y Z p q u hx hy hz
      (hp.trans_le hr) (hq.trans_le hr) (hu.trans_le hr)) h₃

section CopyIndependence
open KSZ.Window

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : ProfileLaw} {μ : Law} {h : Duration} {R : ℝ} {F : Finset ℝ} {ε : ℝ≥0∞}
  {x y z : ℝ}

private theorem group_meas (S : Strips P μ h R F id ε) (A : Finset ℝ) :
    Measurable (groupCopies S.piece A) := by
  apply Measurable.of_eval
  intro t
  unfold groupCopies
  split
  · exact S.meas t
  · exact measurable_const

/-- A window reads only the Brownian increments on its own side of a cut
and its section copy. The drift is fixed throughout the experiment. -/
private def fromBlock (hR : 1 ≤ R) (g : ℝ → ℝ) (x : ℝ)
    (w : (ℝ → ℝ) × (ℝ → Profile)) : ℝ :=
  observe hR (fun t => w.1 (x+t) + g (x+t) - (w.1 x + g x)) (restrictPath R (w.2 x))

private theorem fromBlock_meas (hR : 1 ≤ R) (g : ℝ → ℝ) (x : ℝ) :
    Measurable (fromBlock hR g x) := by
  have he (t : ℝ) : Measurable (fun w : (ℝ → ℝ) × (ℝ → Profile) => w.1 t + g t) :=
    ((measurable_pi_apply t).comp measurable_fst).add measurable_const
  exact (observe_meas hR).comp ((Measurable.of_eval (fun t : ℝ =>
    (he (x+t)).sub (he x))).prodMk
    ((restrictPath_meas R).comp ((measurable_pi_apply x).comp measurable_snd)))

private theorem fromBlock_eq (S : Strips P μ h R F id ε) (hR : 1 ≤ R) (g : ℝ → ℝ)
    {A : Finset ℝ} (hx : x ∈ A) (m : Profile → ℝ → ℝ)
    (hm : ∀ (B : Profile) (t : Segment R), m B (x+t) - m B x = B (x+t) - B x) :
    fromBlock hR g x ∘ (fun w : Profile × Ω => (m w.1, groupCopies S.piece A w.2)) =
      S.copied hR g x := by
  funext w
  simp only [Function.comp_apply, fromBlock, groupCopies, ite_eq_left hx, Strips.copied,
    driftRead, id_eq, observe]
  congr 3
  funext n
  linarith only [hm w.1 (CMP08.mesh hR n)]

/-- The two sites on the right may have overlapping windows, or even coincide. -/
private theorem copy_indep_rightPair (hw : TwoSided W) (S : Strips P μ h R F id ε)
    (hR : 1 ≤ R) (g : ℝ → ℝ) (hx : x ∈ F) (hy : y ∈ F) (hz : z ∈ F)
    (hxy : x + 2*R < y) (hxz : x + 2*R < z) :
    IndepFun (S.copied hR g x) (fun w => (S.copied hR g y w, S.copied hR g z w))
      ((W : Measure Profile).prod (P : Measure Ω)) := by
  have hs : ∀ u ∈ ({x} : Finset ℝ), ∀ v ∈ ({y,z} : Finset ℝ), 2*R < |id u - id v| := by
    simp only [Finset.mem_singleton, Finset.mem_insert, id_eq]
    rintro u rfl v (rfl | rfl) <;> apply lt_of_lt_of_le _ (neg_le_abs _) <;> linarith
  have hi := indep_join (hw.past_future (x+R))
    (S.groups {x} {y,z} (by simp [hx]) (by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact hy
      · exact hz) hs)
    (measurable_past _) (measurable_future _) (group_meas S _) (group_meas S _)
  have hl := fromBlock_eq S hR g (show x ∈ ({x} : Finset ℝ) by simp) (past (x+R))
    (fun B t => by
      rw [past, past, min_eq_left (by linarith [t.property.2]), min_eq_left (by linarith)]
      ring)
  have hr {u : ℝ} (hu : u ∈ ({y,z} : Finset ℝ)) (hxu : x + 2*R < u) :=
    fromBlock_eq S hR g hu (future (x+R)) (fun B t => by
      rw [future, future, max_eq_left (by linarith [t.property.1]), max_eq_left (by linarith)]
      ring)
  rw [← hl, ← hr (by simp : y ∈ ({y,z} : Finset ℝ)) hxy,
    ← hr (by simp : z ∈ ({y,z} : Finset ℝ)) hxz]
  exact hi.comp (fromBlock_meas hR g x) ((fromBlock_meas hR g y).prodMk
    (fromBlock_meas hR g z))

/-- The copied responses at two separated sites are independent. -/
theorem copy_indep (hw : TwoSided W) (S : Strips P μ h R F id ε)
    (hR : 1 ≤ R) (g : ℝ → ℝ) (hx : x ∈ F) (hy : y ∈ F) (hxy : x + 2*R < y) :
    IndepFun (S.copied hR g x) (S.copied hR g y)
      ((W : Measure Profile).prod (P : Measure Ω)) :=
  (copy_indep_rightPair hw S hR g hx hy hy hxy hxy).comp measurable_id measurable_fst

/-- The first response is independent of the pair at the next two sites. -/
theorem copy_indep_pair (hw : TwoSided W) (S : Strips P μ h R F id ε)
    (hR : 1 ≤ R) (g : ℝ → ℝ) (hx : x ∈ F) (hy : y ∈ F) (hz : z ∈ F)
    (hxy : x + 2*R < y) (hyz : y + 2*R < z) :
    IndepFun (S.copied hR g x) (fun w => (S.copied hR g y w, S.copied hR g z w))
      ((W : Measure Profile).prod (P : Measure Ω)) :=
  copy_indep_rightPair hw S hR g hx hy hz hxy (by linarith)

end CopyIndependence

/-- Transferring a deterministic function between the profile and drift leaves
the recentered variational change unchanged. -/
theorem change_add {B B' : Profile} {g g' : ℝ → ℝ}
    (hb : ∀ x, B x + g x = B' x + g' x) (h : Duration) (k : Kernel) (y : ℝ) :
    CMP07.change h.property false g (B, k) y =
      CMP07.change h.property false g' (B', k) y := by
  simp only [CMP07.change, CMP07.score, hb]

/-- Joint stationarity of the two consecutive increments from zero to `L` and
from `L` to `2 * L`, including the shared middle height. -/
theorem stationary {W : ProfileLaw} {μ : Law} (hw : TwoSided W)
    (he : REF06.BrownianEvolution W μ) (h : Duration) (L p : ℝ) :
    let B := fun w : LocalSample => w.1 L + p * L - w.1 0
    let D := fun w : LocalSample => w.1 (2 * L) + p * (2 * L) - (w.1 L + p * L)
    let Y := CMP07.change h.property false (fun x => p * x)
    (Window.inputLaw W μ).map (fun w => (B w, D w)) =
      (Window.inputLaw W μ).map (fun w =>
        ((B w + Y w L) - Y w 0, (D w + Y w (2 * L)) - Y w L)) := by
  intro B D Y
  let X := fun w : LocalSample => fun x : ℝ => w.1 x + p * x - w.1 0
  let Z := fun w : LocalSample => fun x : ℝ => w.1 x + p * x + Y w x - (w.1 0 + Y w 0)
  let F := fun f : ℝ → ℝ => (f L, f (2 * L) - f L)
  have hF : Measurable F :=
    (measurable_pi_apply L).prodMk ((measurable_pi_apply (2 * L)).sub (measurable_pi_apply L))
  have hev (x : ℝ) : Measurable (fun w : LocalSample => w.1 x) :=
    ((continuous_eval_const x).comp continuous_fst).measurable
  have hY (x : ℝ) : Measurable (fun w : LocalSample => Y w x) :=
    change_meas h (continuous_const.mul continuous_id) x
  have hx : Measurable X := Measurable.of_eval fun x =>
    ((hev x).add measurable_const).sub (hev 0)
  have hz : Measurable Z := Measurable.of_eval fun x =>
    (((hev x).add measurable_const).add (hY x)).sub ((hev 0).add (hY 0))
  have hXZ : (Window.inputLaw W μ).map X = (Window.inputLaw W μ).map Z :=
    increment_law hw he h p
  calc
    _ = (Window.inputLaw W μ).map (F ∘ X) := by
      apply congrArg ((Window.inputLaw W μ).map)
      funext w
      simp only [F, X, B, D, Function.comp_apply, sub_sub_sub_cancel_right]
    _ = (Window.inputLaw W μ).map (F ∘ Z) := by
      rw [← Measure.map_map hF hx, ← Measure.map_map hF hz, hXZ]
    _ = _ := by
      apply congrArg ((Window.inputLaw W μ).map)
      funext w
      simp only [F, Z, B, D, Function.comp_apply, sub_sub_sub_cancel_right]
      exact Prod.ext (by ring) (by ring)

section Transfer

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ProfileLaw} {μ : Law} {k : Ω → Kernel}

/-- The initial increment of the profile with a deterministic drift. -/
def stat (g : ℝ → ℝ) (x y : ℝ) (w : Profile × Ω) : ℝ :=
  w.1 y + g y - (w.1 x + g x)

/-- The normalized height change, reading the kernel from the second coordinate. -/
def actual (h : Duration) (k : Ω → Kernel) (g : ℝ → ℝ) (x : ℝ) (w : Profile × Ω) : ℝ :=
  CMP07.change h.property false g (w.1, k w.2) x

theorem stat_meas (g : ℝ → ℝ) (x y : ℝ) : Measurable (stat (Ω := Ω) g x y) :=
  (((ContinuousMap.measurable_eval y).comp measurable_fst).add measurable_const).sub
    (((ContinuousMap.measurable_eval x).comp measurable_fst).add measurable_const)

theorem actual_meas (h : Duration) (hk : Measurable k) {g : ℝ → ℝ}
    (hg : Continuous g) (x : ℝ) : Measurable (actual h k g x) :=
  (change_meas h hg x).comp (measurable_fst.prodMk (hk.comp measurable_snd))

private theorem drift_cancel (L p q u : ℝ) (f : Profile) (x : ℝ) :
    twoShift 0 L (2*L) (p-q) (p-u) f x + drift L p q u x = f x + p*x := by
  simp only [twoShift, Function.comp_apply, shift_apply, drift, ramp, ContinuousMap.coe_mk]
  ring

/-- Under the shifted law the two ramps cancel the slope changes pointwise.
The resulting joint law is exactly the stationary linear-drift law. -/
theorem tilt_law (hw : TwoSided W) (he : REF06.BrownianEvolution W μ)
    (hk : MeasurePreserving k P (μ : Measure Kernel)) (h : Duration) (L p q u : ℝ) :
    let ν := ((W : Measure Profile).prod P).map (Prod.map (twoShift 0 L (2*L) (p-q) (p-u)) id)
    let g := drift L p q u
    let B := stat (Ω := Ω) g 0 L
    let D := stat (Ω := Ω) g L (2*L)
    let Y := actual h k g
    ν.map (fun w => (B w, D w)) =
      ν.map (fun w => ((B w + Y L w) - Y 0 w, (D w + Y (2*L) w) - Y L w)) := by
  intro ν g B D Y
  let S := Prod.map (twoShift 0 L (2*L) (p-q) (p-u)) (@id Ω)
  let T := Prod.map (@id Profile) k
  let B₀ := fun w : LocalSample => w.1 L + p*L - w.1 0
  let D₀ := fun w : LocalSample => w.1 (2*L) + p*(2*L) - (w.1 L + p*L)
  let Y₀ := CMP07.change h.property false (fun x => p*x)
  have hS : Measurable S := (twoShift_meas _ _ _ _ _).prodMap measurable_id
  have hT : MeasurePreserving T ((W : Measure Profile).prod P) (Window.inputLaw W μ) :=
    (MeasurePreserving.id _).prod hk
  have hg : Continuous g := by unfold g drift; fun_prop
  have hB : Measurable B := stat_meas _ _ _
  have hD : Measurable D := stat_meas _ _ _
  have hY (x : ℝ) : Measurable (Y x) := actual_meas h hk.measurable hg x
  have hB₀ : Measurable B₀ := by unfold B₀; fun_prop
  have hD₀ : Measurable D₀ := by unfold D₀; fun_prop
  have hY₀ (x : ℝ) : Measurable (fun w => Y₀ w x) :=
    change_meas h (continuous_const.mul continuous_id) x
  have eB (w : Profile × Ω) : B (S w) = B₀ (T w) := by
    simp only [B, stat, g, S, Prod.map, drift_cancel, B₀, T, id_eq, mul_zero, add_zero]
  have eD (w : Profile × Ω) : D (S w) = D₀ (T w) := by
    simp only [D, stat, g, S, Prod.map, drift_cancel, D₀, T, id_eq]
  have eY (w : Profile × Ω) (x : ℝ) : Y x (S w) = Y₀ (T w) x :=
    change_add (g' := fun t => p*t) (drift_cancel L p q u w.1) h (k w.2) x
  have hst := stationary hw he h L p
  change (Window.inputLaw W μ).map (fun w => (B₀ w, D₀ w)) =
    (Window.inputLaw W μ).map (fun w =>
      (B₀ w + Y₀ w L - Y₀ w 0, D₀ w + Y₀ w (2*L) - Y₀ w L)) at hst
  have hZ₀ : Measurable (fun w => (B₀ w + Y₀ w L - Y₀ w 0, D₀ w + Y₀ w (2*L) - Y₀ w L)) :=
    ((hB₀.add (hY₀ L)).sub (hY₀ 0)).prodMk ((hD₀.add (hY₀ (2*L))).sub (hY₀ L))
  have hZ : Measurable (fun w => (B w + Y L w - Y 0 w, D w + Y (2*L) w - Y L w)) :=
    ((hB.add (hY L)).sub (hY 0)).prodMk ((hD.add (hY (2*L))).sub (hY L))
  rw [← hT.map_eq, Measure.map_map (hB₀.prodMk hD₀) hT.measurable,
    Measure.map_map hZ₀ hT.measurable] at hst
  unfold ν
  rw [Measure.map_map (hB.prodMk hD) hS, Measure.map_map hZ hS]
  simpa only [Function.comp_def, eB, eD, eY] using hst

end Transfer

section Likelihood

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ProfileLaw} {μ : Law} {k : Ω → Kernel} {L p q u : ℝ}

/-- The stationary law undoes the two slope corrections. The density below
restores them, with the normalization computed in the stationary law. -/
theorem restore (hw : TwoSided W) (P : Measure Ω) [IsProbabilityMeasure P]
    (hL : 0 < L) (p q u : ℝ) :
    let Q := (W : Measure Profile).prod P
    let ν := Q.map (Prod.map (twoShift 0 L (2*L) (p-q) (p-u)) id)
    let g := drift L p q u
    let B := stat (Ω := Ω) g 0 L
    let D := stat (Ω := Ω) g L (2*L)
    Q = ν.withDensity (fun w => ENNReal.ofReal
      (Real.exp ((q-p)*B w/2 + (u-p)*D w/2 - L*(q^2+u^2-2*p^2)/4))) := by
  intro Q ν g B D
  let f := fun w : Profile × Ω => weight 0 L (p-q) w.1 * weight L (2*L) (p-u) w.1
  let v := fun w : Profile × Ω => ENNReal.ofReal
    (Real.exp ((q-p)*B w/2 + (u-p)*D w/2 - L*(q^2+u^2-2*p^2)/4))
  have hf : Measurable f := ((weight_meas _ _ _).comp measurable_fst).mul
    ((weight_meas _ _ _).comp measurable_fst)
  have hB : Measurable B := stat_meas _ _ _
  have hD : Measurable D := stat_meas _ _ _
  have hv : Measurable v := by unfold v; fun_prop
  have hn : ν = Q.withDensity f :=
    twoShift_prod hw hL (show L < 2*L from by linarith) (p-q) (p-u) P
  have hcancel : f * v = 1 := by
    funext w
    simp only [Pi.mul_apply, Pi.one_apply, f, weight, v, B, D, stat, g, drift_zero,
      drift_one _ _ _ hL, drift_two _ _ _ hL, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add]
    convert ENNReal.ofReal_one using 2
    rw [← Real.exp_zero]
    congr 1
    ring
  change Q = ν.withDensity v
  rw [hn, ← withDensity_mul Q hf hv, hcancel, withDensity_one]

theorem triple_tilt (hw : TwoSided W) (he : REF06.BrownianEvolution W μ)
    (hk : MeasurePreserving k P (μ : Measure Kernel)) (h : Duration) (hL : 0 < L)
    (X Y Z : Reading (Profile × Ω)) (hx : X.actual = actual h k (drift L p q u) 0)
    (hy : Y.actual = actual h k (drift L p q u) L)
    (hz : Z.actual = actual h k (drift L p q u) (2*L)) :
    TripleTilt ((W : Measure Profile).prod P) X Y Z p q u := by
  let T := Prod.map (twoShift 0 L (2*L) (p-q) (p-u)) (id : Ω → Ω)
  have ht : Measurable T := (twoShift_meas _ _ _ _ _).prodMap measurable_id
  let g := drift L p q u
  refine ⟨((W : Measure Profile).prod P).map T,
    ⟨by rw [Measure.map_apply ht MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩,
    stat g 0 L, stat g L (2*L), L*(q^2+u^2-2*p^2)/4, stat_meas _ _ _, stat_meas _ _ _,
    ?_, restore hw P hL p q u⟩
  rw [hx, hy, hz]
  exact tilt_law hw he hk h L p q u

end Likelihood

/-- If the last interval has the original slope, its coefficient is zero.
Projecting to the first increment gives exactly the two-site statistic. -/
theorem pair_tilt {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X Y Z : Reading Ω}
    {p q : ℝ} (H : TripleTilt P X Y Z p q p) : PairTilt P X Y p q := by
  obtain ⟨ν,hν,B,D,c,hB,hD,he,hp⟩ := H
  refine ⟨ν,hν,B,c,hB,?_,by simpa using hp⟩
  have hh := congrArg (Measure.map (fun v : ℝ × ℝ => v.1)) he
  have hz : Measurable (fun w => (B w + Y.actual w - X.actual w,
      D w + Z.actual w - Y.actual w)) :=
    ((hB.add Y.actual_meas).sub X.actual_meas).prodMk ((hD.add Z.actual_meas).sub Y.actual_meas)
  rw [Measure.map_map measurable_fst (hB.prodMk hD), Measure.map_map measurable_fst hz] at hh
  exact hh

/-! ### Uniform control on the product space -/

/-- The same constants govern the original changes, the copied factors,
the dyadic mean and the response estimates used by the doubling argument. -/
structure Control (W : ProfileLaw) (μ : Law) (A b r C : ℝ) : Prop where
  brownian : TwoSided W
  evolution : REF06.BrownianEvolution W μ
  translation : TranslationInvariant μ
  envelope : CMP07.Bound (Window.inputLaw W μ) 5 A b
  estimates : Estimates W μ 5 r C
  diagonal : Means W μ r C
  factors : FactorBounds A b r C
  small : r ≤ 1

/-- All choices of constants precede the duration, radius, sites and slopes. -/
theorem control {A b r₀ C₀ : ℝ} (hA : 0 < A) (hb : 0 < b) (hr₀ : 0 < r₀) (hC₀ : 1 ≤ C₀) :
    ∃ r C : ℝ, 0 < r ∧ 1 ≤ C ∧ ∀ {W : ProfileLaw} {μ : Law},
      TwoSided W → REF06.BrownianEvolution W μ → TranslationInvariant μ →
      CMP07.Bound (Window.inputLaw W μ) 5 A b → Estimates W μ 5 r₀ C₀ → Control W μ A b r C := by
  obtain ⟨r₁, C₁, hr₁, hC₁, hm⟩ := means hA hb
  obtain ⟨r₂, C₂, hr₂, hC₂, hf⟩ := factor_bounds hA hb
  let r := min (min r₀ r₁) (min r₂ 1)
  let C := max (max C₀ C₁) C₂
  have hr : 0 < r := lt_min (lt_min hr₀ hr₁) (lt_min hr₂ zero_lt_one)
  have hc : C₀ ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  refine ⟨r, C, hr, hC₀.trans hc, ?_⟩
  intro W μ hw he ht H E
  exact ⟨hw, he, ht, H, E.weaken hr ((min_le_left _ _).trans (min_le_left _ _)) hc,
    (hm hw he H).weaken hr ((min_le_left _ _).trans (min_le_right _ _)) hC₁
      ((le_max_right _ _).trans (le_max_left _ _)),
    hf.weaken ((min_le_right _ _).trans (min_le_left _ _)) (zero_le_one.trans hC₂)
      (le_max_right _ _), (min_le_right _ _).trans (min_le_right _ _)⟩

theorem comparison {q : Model.Rule} {s : Model.Scales} {e : Model.Environment}
    {D c : ℝ} {μ : Law} {φ : ℕ → ℕ} (hg : CMP07.GridBoxes q s e D c) (hD : 0 < D)
    (hc : 0 < c) (hφ : StrictMono φ) (hl : Tendsto (Model.laws q s e ∘ φ) atTop (𝓝 μ))
    (ht : TranslationInvariant μ) (hs : SectionCopies.T4 μ)
    {S : IN02.SheetLaw} (dov : IN02.Source S) (dv : IN03.Source (REF01.DL dov))
    {W : ProfileLaw} (hw : TwoSided W) (he : REF06.BrownianEvolution W μ) :
    ∃ A b r C : ℝ, 0 < A ∧ 0 < b ∧ 0 < r ∧ 1 ≤ C ∧
      Control W μ A b r C ∧ Control W (REF01.DL dov) A b r C := by
  obtain ⟨A, b, hA, hb, H, H'⟩ := CMP07.comparison hg hD hc hφ hl dov hw 5
  obtain ⟨r₀, C₀, E, E'⟩ := CMP08.comparison hg hD hc hφ hl ht hs dov dv hw 5
  obtain ⟨r, C, hr, hC, f⟩ := control hA hb E.rate E.size
  exact ⟨A, b, r, C, hA, hb, hr, hC, f hw he ht H E,
    f hw (REF06.reference hw dov dv) (REF01.reference dov).1 H' E'⟩

section Readings

variable {W : ProfileLaw} {μ : Law} {A b r C R L p q u : ℝ} {h : Duration}
  {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω} {F : Finset ℝ} {ε : ℝ≥0∞}

/-- Read the resampled section and the original kernel on the same input. -/
def site (S : Strips P μ h R F id ε) (hR : 1 ≤ R) {g : ℝ → ℝ}
    (hg : LipschitzWith 5 g) (x : ℝ) : Reading (Profile × Ω) :=
  ⟨S.copied hR g x, actual h S.kernel g x, S.copied_meas hR g x,
    actual_meas h S.original.measurable hg.continuous x⟩

theorem true_tail (H : Control W μ A b r C) (S : Strips P μ h R F id ε)
    (hR : 1 ≤ R) {g : ℝ → ℝ} (hg : LipschitzWith 5 g) (x : ℝ) :
    Tail ((W : Measure Profile).prod (P : Measure Ω)) A b (site S hR hg x).actual := by
  refine ⟨(site S hR hg x).actual_meas, ?_⟩
  intro a ha
  have ht := (MeasurePreserving.id (W : Measure Profile)).prod S.original
  exact (ht.measure_preimage_le {w | a < |CMP07.change h.property false g w x|}).trans
    (change_tail H.envelope h hg x a ha)

/-- Choose the section coupling once for the requested sites. Each corner
then has the prescribed two-slope law and a per-site error bound. -/
theorem Control.sites (H : Control W μ A b r C) (h : Duration) (hR : 1 ≤ R)
    (F : Finset ℝ) {g : ℝ → ℝ} (hg : LipschitzWith 5 g) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : ProbabilityMeasure Ω) (ε : ℝ≥0∞)
      (S : Strips P μ h R F id ε), ∀ x ∈ F, ∀ p q : ℝ, |p| < r → |q| < r →
        Matches R x p q g → (site S hR hg x).Valid ((W : Measure Profile).prod (P : Measure Ω))
          R C (slopeError R r C) (siteLaw W μ h hR) p q := by
  obtain ⟨Ω, m, P, ε, S, _, hs⟩ := H.estimates.family h R hR F id
  refine ⟨Ω, m, P, ε, S, ?_⟩
  intro x hx p q hp hq hm
  refine ⟨?_, ?_, H.factors.single _ _ p q
    ⟨S.copied_meas hR g x, S.copied_tail hR H.envelope hg hx⟩ hp hq⟩
  · exact (S.copied_law hR W g hx).map_eq.trans
      (atSlopes H.brownian h hR hm (reading_preserving H.brownian H.translation h hR x))
  · exact ENNReal.toReal_le_of_le_ofReal (by unfold slopeError; positivity) (hs x hx g hg).1

theorem site_tilt (H : Control W μ A b r C) (S : Strips P μ h R F id ε)
    (hR : 1 ≤ R) (hL : 0 < L) (hg : LipschitzWith 5 (drift L p q u)) :
    let X := site S hR hg
    TripleTilt ((W : Measure Profile).prod (P : Measure Ω)) (X 0) (X L) (X (2*L)) p q u :=
  triple_tilt H.brownian H.evolution S.original h hL _ _ _ rfl rfl rfl

/-- Only the first two sites are sampled. The auxiliary second interval
has zero tilt and disappears on projection. -/
theorem Control.pair (H : Control W μ A b r C) (h : Duration) (hR : 1 ≤ R)
    (hp : |p| < r) (hq : |q| < r) :
    PairExperiment R C (slopeError R r C) (siteLaw W μ h hR) p q := by
  let L := 4*R
  have hL : 0 < L := by unfold L; linarith
  have hs : R ≤ L := by unfold L; linarith
  have hg : LipschitzWith 5 (drift L p q p) :=
    drift_lip (hp.le.trans H.small) (hq.le.trans H.small) (hp.le.trans H.small)
  obtain ⟨Ω, m, P, ε, S, hv⟩ := H.sites h hR {0,L} hg
  have hx : (0 : ℝ) ∈ ({0,L} : Finset ℝ) := by simp
  have hy : L ∈ ({0,L} : Finset ℝ) := by simp
  let X := site S hR hg
  exact ⟨Profile × Ω, inferInstance, (W : Measure Profile).prod (P : Measure Ω),
    inferInstance, X 0, X L, hv 0 hx p q hp hq (matches_zero hs),
    hv L hy q p hq hp (matches_one hs),
    copy_indep H.brownian S hR _ hx hy (by unfold L; linarith),
    pair_tilt (site_tilt H S hR hL hg),
    H.factors.pair _ _ _ p q (true_tail H S hR hg 0) (true_tail H S hR hg L) hp hq⟩

theorem Control.dyadic_pair (H : Control W μ A b r C) (h : Duration)
    (hR : 1 ≤ slopeRadius h) (n : ℕ) (hp : |p| < r) (hq : |q| < r) :
    PairExperiment (growRadius h n) C (slopeError (growRadius h n) r C) (dyadic W μ h hR n) p q :=
  H.pair h (grow_one hR n) hp hq

end Readings
end KSZ.Work.CMP11

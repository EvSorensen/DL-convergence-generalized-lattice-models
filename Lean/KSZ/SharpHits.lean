import KSZ.WindowFamily

/-!
# Counting upper contacts with separate constants

The change of law and the cover have budget A. The Gaussian failure
probability is measured at scale m. No ordering between these two
parameters is required.
-/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace KSZ.Window
variable {W : ProfileLaw} {σ : ProbabilityMeasure ℝ} {μ : Law} {δ : ℝ}

/-- The change of law for a single hit event uses only the bump norm. -/
private theorem bump_bound {P : Measure PairSample} [IsProbabilityMeasure P] {A : ℝ}
    {c : CellData} (b : Bump P A c) {E : Set PairSample} (hm : MeasurableSet E) :
    P.real (b.move ⁻¹' E) ≤ A * ((P.real E) ^ (1/12:ℝ))^11 := by
  let g := E.indicator (fun _ => (1:ℝ))
  have hc : Real.HolderConjugate 12 (12/11) := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hg : 0 ≤ᵐ[P] g := ae_of_all _ fun p => indicator_nonneg (fun _ _ => zero_le_one) p
  have hl := integral_mul_le_Lp_mul_Lq_of_nonneg hc b.nonneg hg b.lp
    ((memLp_const 1).indicator hm.nullMeasurableSet)
  have hprod : (fun p => b.density p * g p) = E.indicator b.density := by
    funext p
    by_cases hp : p ∈ E <;> simp [g,hp]
  have hgpow : (fun p => (g p) ^ (12/11:ℝ)) = g := by
    funext p
    by_cases hp : p ∈ E <;> simp [g,hp,Real.zero_rpow]
  have hge : (∫ p, g p ∂P) = P.real E := integral_indicator_one hm
  rw [hprod,integral_indicator hm,hgpow,hge] at hl
  have hr : ((P.real E) ^ (1/12:ℝ))^11 = (P.real E) ^ (1/(12/11):ℝ) := by
    rw [← Real.rpow_mul_natCast measureReal_nonneg]
    norm_num
  rw [b.change E hm,hr]
  exact hl.trans (mul_le_mul_of_nonneg_right b.norm (Real.rpow_nonneg measureReal_nonneg _))

private theorem sum_hits {P : Measure PairSample} [IsProbabilityMeasure P] {n : ℕ}
    (E : Fin n → Set PairSample) (hm : ∀ i, MeasurableSet (E i)) {A : ℝ}
    (ho : ∀ p, ∑ i, (E i).indicator (fun _ => (1:ℝ)) p ≤ A) :
    ∑ i, ((P.real (E i)) ^ (1/12:ℝ))^12 ≤ A := by
  have hr (i : Fin n) : ((P.real (E i)) ^ (1/12:ℝ))^12 =
      ∫ p, (E i).indicator (fun _ => (1:ℝ)) p ∂P := by
    rw [← Real.rpow_mul_natCast measureReal_nonneg]
    norm_num
    exact (integral_indicator_one (hm i)).symm
  simp_rw [hr]
  rw [← integral_finsetSum Finset.univ (fun i _ => (integrable_const _).indicator (hm i))]
  simpa using integral_mono_of_nonneg
    (ae_of_all P (fun p => Finset.sum_nonneg (fun i _ =>
      indicator_nonneg (fun _ _ => zero_le_one) _)))
    (integrable_const A) (ae_of_all P ho)

private theorem hit_forced (d : Window W σ) (t : Trial W μ δ)
    {P : Measure PairSample} {A : ℝ} (i : Fin d.P.n) (b : Bump P A (d.data t i)) :
    (d.data t i).upperEvent ⊆
      (b.move ⁻¹' (leftmostGap d.P.ab ⁻¹' b.D)) ∪ (d.data t i).bad := by
  intro p hp
  by_cases hb : p ∈ (d.data t i).bad
  · exact Or.inr hb
  left
  let z := leftmostGap d.P.ab (b.move p)
  change z ∈ b.D
  by_contra hn
  have hmin := leftmostGap_spec d.P.ab (b.move p)
  have hz := hmin.2 ((d.data t i).y p.1) (d.P.subset i (d.select_mem t i p.1))
  change (b.move p).1 z - (b.move p).2 z ≤ _ at hz
  rw [b.first,b.second,b.second,b.off z hn,b.large] at hz
  have hgood : -(d.data t i).η ≤ p.2 ((d.data t i).y p.1) - p.2 (d.data t i).x :=
    le_of_not_gt hb
  linarith [hp z hmin.1,show 0 < (d.data t i).η from d.pos]

private theorem sharp_sum {n : ℕ} {m A : ℝ} (hm : 1 ≤ m) (ha : 1 ≤ A)
    (hn : (n:ℝ) ≤ m^24 * A) (r v : Fin n → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hov : ∑ i, (r i)^12 ≤ A)
    (hv : ∀ i, m^22 * v i ≤ m^22 * (A * (r i)^11) + 1) :
    (∑ i, v i) ≤ 3 * m^2 * A^2 := by
  have hm0 : 0 < m := by linarith
  have ha0 : 0 < A := by linarith
  have hcell (i : Fin n) : m^22 * v i ≤ 2*A + m^24*A*(r i)^12 := by
    have hx : m^22 * (r i)^11 ≤ 1 + m^24 * (r i)^12 := by
      apply le_of_mul_le_mul_left _ hm0
      linarith [splitRoot hm (hr i)]
    linarith [hv i,mul_le_mul_of_nonneg_left hx ha0.le]
  apply le_of_mul_le_mul_left _ (pow_pos hm0 22)
  calc
    _ = ∑ i, m^22 * v i := Finset.mul_sum _ _ _
    _ ≤ ∑ i, (2*A + m^24*A*(r i)^12) := Finset.sum_le_sum fun i _ => hcell i
    _ = n*(2*A) + m^24*A*∑ i, (r i)^12 := by
      rw [Finset.sum_add_distrib,Finset.sum_const,← Finset.mul_sum]
      simp
    _ ≤ m^24*A*(2*A) + m^24*A*A :=
      add_le_add (mul_le_mul_of_nonneg_right hn (by positivity))
        (mul_le_mul_of_nonneg_left hov (by positivity))
    _ = _ := by ring

/-- Summing only the upper events leaves a factor m² with quadratic
dependence on the common budget for overlap, cell count and bump norm. -/
theorem sharp_hits (d : Window W σ) (t : Trial W μ δ) {m : ℕ} {A : ℝ}
    (hm : 1 ≤ (m:ℝ)) (ha : 1 ≤ A) (hb : bumpNorm ≤ A)
    (hn : (d.P.n:ℝ) ≤ (m:ℝ)^24 * A) (ho : 2 + 2*d.η^2/d.P.w ≤ A)
    (hg : (m:ℝ)^22 * Real.exp (-(d.η^2)/(4*d.P.w)) ≤ 1) :
    (∑ i, (d.data t i).upper) ≤ 3 * (m:ℝ)^2 * A^2 := by
  let P := (d.U : Measure Profile).prod (W : Measure Profile)
  let b (i : Fin d.P.n) : Bump P A (d.data t i) :=
    d.brownian.bump d.U (d.data t i) (d.P.ordered i) d.pos (d.select_mem t i) hb
  let E (i : Fin d.P.n) := leftmostGap d.P.ab ⁻¹' (b i).D
  have hE (i : Fin d.P.n) : MeasurableSet (E i) :=
    (leftmostGap_meas d.P.ab) measurableSet_Icc
  have hcov (p : PairSample) : ∑ i, (E i).indicator (fun _ => (1:ℝ)) p ≤ A := by
    have heq (i : Fin d.P.n) : (E i).indicator (fun _ => (1:ℝ)) p =
        (b i).D.indicator (fun _ => (1:ℝ)) (leftmostGap d.P.ab p) := by
      by_cases hx : leftmostGap d.P.ab p ∈ (b i).D
      · rw [indicator_of_mem (show p ∈ E i from hx),indicator_of_mem hx]
      · rw [indicator_of_notMem (show p ∉ E i from hx),indicator_of_notMem hx]
    simp_rw [heq]
    exact (d.P.overlap d.η _).trans ho
  refine sharp_sum hm ha hn (fun i => (P.real (E i)) ^ (1/12:ℝ))
    (fun i => (d.data t i).upper) (fun i => Real.rpow_nonneg measureReal_nonneg _)
    (sum_hits E hE hcov) ?_
  intro i
  rw [(d.data t i).upper_eq (first W μ) (d.select_meas t i)]
  have hinc := (measureReal_mono (μ := P) (hit_forced d t i (b i))
    (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  have hbad := d.brownian.bad_bound d.U (d.data t i) (d.select_meas t i) d.P.hw
    (fun u => d.P.close i (d.select_mem t i u) (d.P.center_mem i))
  have hx := mul_le_mul_of_nonneg_left
    (hinc.trans (add_le_add (bump_bound (b i) (hE i)) hbad))
    (by positivity : 0 ≤ (m:ℝ)^22)
  rw [mul_add] at hx
  exact hx.trans (add_le_add le_rfl hg)

end KSZ.Window

import KSZ.SwitchMarginal
import KSZ.SwitchGaussian
import KSZ.PaperScale

/-!
# Tightness of the two connector heights

Each connector differs from a short Brownian increment by the error
at one localized observation. This argument only uses the first marginal
of the coupling and two single-site estimates.
-/
open Filter MeasureTheory Set
noncomputable section
namespace KSZ.Window
variable {W : ProfileLaw} {σ : ProbabilityMeasure ℝ} {μ : Law} {δ : ℝ}
  {d : Window W σ} {t : Trial W μ δ} {c : Copies W μ} {F : Finset ℝ} {m : ℕ}

theorem LocalErrors.connector (h : d.LocalErrors t c F m) (hη : d.η ≤ 1)
    (hB : ∀ x y : ℝ, |x-y| ≤ d.step →
      (W : Measure Profile).real {B | d.η/10 < |B x - B y|} ≤ ((m:ℝ)^1100)⁻¹)
    {x : ℝ} (hx : x ∈ F) {y : ℝ} (hy : |d.physical x - y| ≤ d.step) :
    (c.law : Measure LocalizedSample).real
      {w | 1 < |w.2 (d.physical x) - w.1.1 y|} ≤ 3 * ((m:ℝ)^1100)⁻¹ := by
  let P := (c.law : Measure LocalizedSample)
  let ε := ((m:ℝ)^1100)⁻¹
  let z := d.physical x
  let E : Set LocalizedSample := {w | w.2 z ≠ t.Y w.1 z}
  let G : Set LocalSample := {p | d.η/10 < |t.Y p z - p.1 z|}
  let B : Set Profile := {f | d.η/10 < |f z - f y|}
  have he : P.real E ≤ ε := h.agree x hx
  have hg : P.real (Prod.fst ⁻¹' G) ≤ ε := by
    have hmg : MeasurableSet G := measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (((ContinuousMap.measurable_eval z).comp t.meas).sub
        ((ContinuousMap.measurable_eval z).comp measurable_fst)))
    have eq : P.real (Prod.fst ⁻¹' G) = (inputLaw W μ).real G :=
      congrArg ENNReal.toReal (c.base.measure_preimage hmg.nullMeasurableSet)
    exact eq.le.trans (h.change x hx)
  have hb : P.real ((fun w : LocalizedSample => w.1.1) ⁻¹' B) ≤ ε := by
    have hmb : MeasurableSet B := measurableSet_lt measurable_const
      (continuous_abs.measurable.comp
        ((ContinuousMap.measurable_eval z).sub (ContinuousMap.measurable_eval y)))
    have eq : P.real ((fun w : LocalizedSample => w.1.1) ⁻¹' B) = (W : Measure Profile).real B :=
      congrArg ENNReal.toReal (c.input_preserving.measure_preimage hmb.nullMeasurableSet)
    exact eq.le.trans (hB z y hy)
  have hs : {w : LocalizedSample | 1 < |w.2 z - w.1.1 y|} ⊆
      E ∪ (Prod.fst ⁻¹' G) ∪ ((fun w : LocalizedSample => w.1.1) ⁻¹' B) := by
    intro w hw
    by_contra hn
    have ha : w.2 z = t.Y w.1 z :=
      Classical.byContradiction fun h' => hn (Or.inl (Or.inl h'))
    have h₁ : |t.Y w.1 z - w.1.1 z| ≤ d.η/10 :=
      le_of_not_gt fun h' => hn (Or.inl (Or.inr h'))
    have h₂ : |w.1.1 z - w.1.1 y| ≤ d.η/10 :=
      le_of_not_gt fun h' => hn (Or.inr h')
    change 1 < |w.2 z - w.1.1 y| at hw
    apply not_lt_of_ge _ hw
    rw [ha]
    exact (abs_sub_le _ (w.1.1 z) _).trans (by linarith only [hη,h₁,h₂])
  have hsum : P.real (E ∪ (Prod.fst ⁻¹' G)) ≤ ε+ε :=
    (measureReal_union_le _ _).trans (add_le_add he hg)
  refine (measureReal_mono (μ := P) hs).trans ((measureReal_union_le _ _).trans
    ((add_le_add hsum hb).trans ?_))
  change ε+ε+ε ≤ 3*ε
  linarith

private theorem connector_budget (hm : 6 ≤ m) :
    3 * ((m:ℝ)^1100)⁻¹ + 3 * ((m:ℝ)^1100)⁻¹ ≤ ((m:ℝ)^200)⁻¹ := by
  have hm' : 6 ≤ (m:ℝ) := by exact_mod_cast hm
  have hpos : 0 < (m:ℝ) := by linarith
  have h6 : 6 ≤ (m:ℝ)^900 := hm'.trans (le_self_pow₀ (by linarith) (by decide))
  calc
    _ = 6 * ((m:ℝ)^1100)⁻¹ := by ring
    _ ≤ (m:ℝ)^900 * ((m:ℝ)^1100)⁻¹ := mul_le_mul_of_nonneg_right h6 (by positivity)
    _ = _ := by field_simp

private theorem connector_scale {r : ℝ} (hr : 0 < r) :
    ∀ᶠ m : ℕ in atTop, ∀ {W : ProfileLaw} {σ : ProbabilityMeasure ℝ}
      {d : Window W σ} {C : ℝ}, d.Paper (r/(m:ℝ)^36) C → d.η ≤ 1 := by
  filter_upwards [paper_scale r hr,eventually_ge_atTop (1:ℕ)] with m hs hm W σ d C hd
  have hη : d.η^2 ≤ (m:ℝ) ^ (-119/5:ℝ) := by
    rw [hd.eta]
    exact (hs d.P.w hd.width_min hd.width_max).2.1
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hu : d.η^2 ≤ 1 := hη.trans ((Real.rpow_le_rpow_of_exponent_le hm'
    (by norm_num : (-119/5:ℝ) ≤ 0)).trans_eq (Real.rpow_zero _))
  nlinarith only [hu]

/-- The two connector coordinates are in the same fixed square except on
an event of probability at most m⁻²⁰⁰. No order on the sites is needed. -/
theorem eventually_connector {r : ℝ} (hr : 0 < r) :
    ∀ᶠ m : ℕ in atTop, ∀ {W : ProfileLaw} {σ : ProbabilityMeasure ℝ}
      {d : Window W σ} {C : ℝ} {μ : Law} {t : Trial W μ (r/(m:ℝ)^36)}
      {c : Copies W μ} {F : Finset ℝ}, d.Paper (r/(m:ℝ)^36) C → d.LocalErrors t c F m →
      ∀ a ∈ F, ∀ b ∈ F, (c.law : Measure LocalizedSample).real
        {w | ((d.outputVector F a b w).1,(d.outputVector F a b w).2.2) ∉
          Set.Icc ((-1:ℝ),(-1:ℝ)) (1,1)} ≤ ((m:ℝ)^200)⁻¹ := by
  filter_upwards [eventually_ge_atTop (6:ℕ),eventually_gaussian hr,connector_scale hr]
    with m hm hB hη W σ d C μ t c F hd h a ha b hb
  have hpos := d.pos
  have h₁ := h.connector (hη hd) (hB hd) ha
    (d.physical_dist (show |a - (a-2*d.η)| ≤ 4*d.η by rw [abs_le]; constructor <;> linarith))
  have h₂ := h.connector (hη hd) (hB hd) hb
    (d.physical_dist (show |b - (b+2*d.η)| ≤ 4*d.η by rw [abs_le]; constructor <;> linarith))
  refine le_trans ?_ (connector_budget hm)
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans (add_le_add h₁ h₂))
  intro w hw
  by_contra hn
  have he : |(d.outputVector F a b w).1| ≤ 1 := le_of_not_gt fun h' => hn (Or.inl h')
  have hf : |(d.outputVector F a b w).2.2| ≤ 1 := by
    change |w.1.1 (d.physical (b+2*d.η)) - w.2 (d.physical b)| ≤ 1
    rw [abs_sub_comm]
    exact le_of_not_gt fun h' => hn (Or.inr h')
  exact hw ⟨⟨(abs_le.mp he).1,(abs_le.mp hf).1⟩,⟨(abs_le.mp he).2,(abs_le.mp hf).2⟩⟩

end KSZ.Window

import KSZ.ProbeOrder

/-!
# Integrating the unrestricted vertical pin

The countable observation event is jointly measurable in both profiles,
the pin, the initial Brownian path and the kernel. Rearranging this product
measure before taking sections avoids any finiteness assumption on the law
of observations. For almost every sample the section in the pin variable
is a closed interval, possibly empty, whose length is the positive gap.
-/

open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace KSZ.Probe

variable {W : ProfileLaw} {μ : Law}

private def gate (q : Times) : Set ((Profile × Profile) × PinInput × Kernel) :=
  {z | record (jointOutput q z.2) ∈ order z.1}

private theorem gate_meas (q : Times) : MeasurableSet (gate q) := by
  change MeasurableSet {z : (Profile × Profile) × PinInput × Kernel |
    ∀ i, level z.1 i ≤ record (jointOutput q z.2) i}
  rw [ofPred_forall]
  have hm := record_measurable.comp (jointOutput_measurable q)
  exact MeasurableSet.iInter fun i => measurableSet_le ((level_meas i).comp measurable_fst)
    ((measurable_pi_apply i).comp (hm.comp measurable_snd))

private def rearrange (z : Sample × ℝ) : (Profile × Profile) × PinInput × Kernel :=
  (z.1.2.2, (z.2, z.1.2.1), z.1.1)

/-- Permute the factors so that the last variable of a sample is the
Lebesgue pin. Group the two barrier laws as a single factor. -/
private theorem rearrange_preserving (μ : Law) (d : Test W) :
    MeasurePreserving rearrange ((sampleLaw μ d).prod (volume : Measure ℝ))
      (((d.L : Measure Profile).prod (d.V : Measure Profile)).prod
        ((pinnedLaw W).prod (μ : Measure Kernel))) := by
  let P := (d.L : Measure Profile).prod (d.V : Measure Profile)
  let K := (μ : Measure Kernel)
  let B := (W : Measure Profile)
  let C := (volume : Measure ℝ)
  have h₁ := measurePreserving_prodAssoc K (B.prod P) C
  have h₂ := Measure.measurePreserving_swap.comp h₁
  have h₃ := (((Measure.measurePreserving_swap (μ := B) (ν := P)).prod
    (MeasurePreserving.id C)).prod (MeasurePreserving.id K)).comp h₂
  have h₄ := ((measurePreserving_prodAssoc P B C).prod (MeasurePreserving.id K)).comp h₃
  have h₅ := (((MeasurePreserving.id P).prod
    (Measure.measurePreserving_swap (μ := B) (ν := C))).prod (MeasurePreserving.id K)).comp h₄
  exact (measurePreserving_prodAssoc P (C.prod B) K).comp h₅

/-- Tonelli identity independent of all path growth hypotheses. -/
theorem mixture_pins (W : ProfileLaw) (μ : Law) (q : Times) (d : Test W) :
    mixture W μ q d =
      ∫⁻ ω, volume {c : ℝ | record (jointOutput q ((c,ω.2.1),ω.1)) ∈ order ω.2.2}
        ∂sampleLaw μ d := by
  let P := (d.L : Measure Profile).prod (d.V : Measure Profile)
  have hp := rearrange_preserving μ d
  have hg := gate_meas q
  let : SFinite (pinnedLaw W) := by unfold pinnedLaw; infer_instance
  calc
    _ = (P.prod ((pinnedLaw W).prod (μ : Measure Kernel))) (gate q) := by
      rw [Measure.prod_apply hg]
      unfold mixture free
      apply lintegral_congr
      intro p
      rw [Measure.map_apply (record_measurable.comp (jointOutput_measurable q)) (order_meas p)]
      rfl
    _ = ((sampleLaw μ d).prod (volume : Measure ℝ)) (rearrange ⁻¹' gate q) :=
      (hp.measure_preimage hg.nullMeasurableSet).symm
    _ = _ := by rw [Measure.prod_apply (hp.measurable hg)]; rfl

private theorem mild_path (hw : TwoSided W) :
    ∀ᵐ (B : Profile) ∂(W : Measure Profile), Mild B := by
  have hs : ∀ᵐ c ∂(volume : Measure ℝ), ∀ᵐ B ∂(W : Measure Profile), Mild (input (c,B)) :=
    Measure.ae_ae_of_ae_prod (mild_input hw)
  obtain ⟨c,hc⟩ := hs.exists
  filter_upwards [hc] with B hB
  obtain ⟨A,hA⟩ := hB
  refine ⟨A + |c|, fun x => ?_⟩
  have h : |c + B x| ≤ A + |x|/4 := hA x
  have he : |B x| ≤ |c + B x| + |c| := by simpa using abs_sub (c + B x) c
  linarith

private theorem shift_output (q : Times) (K : Kernel) (B : Profile)
    (hc : Coercive (q.sectionAt K) B) (c y : ℝ) :
    profileOut (q.sectionAt K) (input (c,B)) y = c + profileOut (q.sectionAt K) B y := by
  have hle (x : ℝ) : input (c,B) x + q.sectionAt K x y ≤
      c + profileOut (q.sectionAt K) B y := by
    change c + B x + q.sectionAt K x y ≤ _
    rw [add_assoc]
    exact add_le_add le_rfl (le_ciSup (hc.boundedAbove y) x)
  have hb : BddAbove (range (fun x => input (c,B) x + q.sectionAt K x y)) := by
    refine ⟨c + profileOut (q.sectionAt K) B y, ?_⟩
    rintro _ ⟨x,rfl⟩
    exact hle x
  refine le_antisymm (ciSup_le hle) ?_
  rw [add_comm, ← le_sub_iff_add_le]
  apply ciSup_le
  intro x
  have hx : c + B x + q.sectionAt K x y ≤ profileOut (q.sectionAt K) (input (c,B)) y :=
    le_ciSup hb x
  linarith

private theorem extend_rat_le {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hle : ∀ z : ℚ, f z ≤ g z) (t : ℝ) : f t ≤ g t :=
  Rat.denseRange_cast.induction_on (p := fun z : ℝ => f z ≤ g z)
    t (isClosed_le hf hg) hle

/-- Continuity extends both rational inequalities. The two boundedness
hypotheses guarantee real extrema in the interval description. -/
private theorem pin_interval (q : Times) (hs : q.s = 0) (d : Test W) (ht : d.t = (q.t:ℝ))
    (K : Kernel) (B L V : Profile) (hc : Coercive (q.sectionAt K) B)
    (hl : BddAbove (range (fun x => L x - B x)))
    (hu : BddBelow (range (fun y => -V y - evolution K B d.t d.positive y))) :
    {c : ℝ | record (jointOutput q ((c,B),K)) ∈ order (L,V)} =
      Icc (⨆ x : ℝ, L x - B x) (⨅ y : ℝ, -V y - evolution K B d.t d.positive y) := by
  have hsec (x y : ℝ) : q.sectionAt K x y = K ⟨((0,x),(d.t,y)),d.positive⟩ := by
    unfold Times.sectionAt
    congr 1
    apply Subtype.ext
    simp [hs,ht]
  have he : evolution K B d.t d.positive = profileOut (q.sectionAt K) B := by
    funext y
    simp only [evolution, profileOut, hsec]
  have hcont : Continuous (evolution K B d.t d.positive) := by
    rw [he]
    exact hc.output_continuous (q.continuous K) B.continuous
  ext c
  have hshift (y : ℝ) : profileOut (q.sectionAt K) (input (c,B)) y =
      c + evolution K B d.t d.positive y := by rw [he, shift_output q K B hc]
  constructor
  · intro hp
    have h₁ (x : ℚ) : L x ≤ c + B x := hp (Sum.inl x)
    have h₂ (y : ℚ) : V y ≤ -(c + evolution K B d.t d.positive y) := by
      rw [← hshift]
      exact hp (Sum.inr y)
    constructor
    · apply ciSup_le
      intro x
      exact sub_le_iff_le_add.mpr (extend_rat_le L.continuous
        (continuous_const.add B.continuous) h₁ x)
    · apply le_ciInf
      intro y
      have hy : V y ≤ -(c + evolution K B d.t d.positive y) :=
        extend_rat_le V.continuous (continuous_const.add hcont).neg h₂ y
      linarith
  · rintro ⟨hlo,hhi⟩ (x | y)
    · change L x ≤ c + B x
      exact sub_le_iff_le_add.mp ((le_ciSup hl (x:ℝ)).trans hlo)
    · change V y ≤ -profileOut (q.sectionAt K) (input (c,B)) y
      rw [hshift]
      have hy : c ≤ -V y - evolution K B d.t d.positive y := hhi.trans (ciInf_le hu (y:ℝ))
      linarith

/-- The unrestricted two-barrier mixture is the expected positive
pin gap for the corresponding test starting at time zero. -/
theorem mixture_pairing (hw : TwoSided W) (hu : UpperLaw μ)
    (q : Times) (hs : q.s = 0) (d : Test W) (ht : d.t = (q.t:ℝ)) (hr : RegularPair μ d) :
    mixture W μ q d = ENNReal.ofReal (pairing μ d 0) := by
  have hk : ∀ᵐ ω ∂sampleLaw μ d, ParabolicUpper (q.sectionAt ω.1) :=
    Measure.quasiMeasurePreserving_fst.ae (hu q)
  have hb : ∀ᵐ ω ∂sampleLaw μ d, Mild ω.2.1 :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae (mild_path hw))
  have hn : 0 ≤ᵐ[sampleLaw μ d] (fun ω => max (pinGap d ω - 0) 0) :=
    Eventually.of_forall fun _ => le_max_right _ _
  unfold pairing
  rw [mixture_pins, ofReal_integral_eq_lintegral_ofReal (hr.integrable 0) hn]
  apply lintegral_congr_ae
  filter_upwards [hk,hb,hr.finite] with ω hK hB hf
  rw [pin_interval q hs d ht ω.1 ω.2.1 ω.2.2.1 ω.2.2.2 (coercive hK hB) hf.2.2 hf.2.1,
    Real.volume_Icc, sub_zero, ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
  rfl

end KSZ.Probe


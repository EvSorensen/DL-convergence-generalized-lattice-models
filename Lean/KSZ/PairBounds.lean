import KSZ.FiniteWindows

/-!
# Finiteness, measurability and integrability of the pin gap

On a common full-measure event, both drifted barriers fall faster than
the upper bound on the evolved profile can rise. Evaluating the two
extrema at zero cancels the initial height, leaving a deterministic
constant and a single kernel entry as the integrable upper bound.
-/

open Set MeasureTheory Filter
noncomputable section
namespace KSZ
namespace PairBounds

open Probe
variable {W : ProfileLaw} {μ : Law}

def Slow (B : Profile) : Prop := ∃ A : ℝ, ∀ x, |B x| ≤ A + |x|/8
def Fall (L : Profile) : Prop := ∃ n : ℕ, ∀ x : ℚ, L x ≤ (n:ℝ) - 7*|(x:ℝ)|/8

private theorem fall_meas : MeasurableSet {f | Fall f} := by
  simp only [Fall, ofPred_exists, ofPred_forall]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iInter fun x =>
    measurableSet_le (ContinuousMap.measurable_eval (x:ℝ)) measurable_const

theorem Fall.bound {L : Profile} (h : Fall L) :
    ∃ A : ℝ, ∀ x, L x ≤ A - 7*|x|/8 := by
  obtain ⟨n,hn⟩ := h
  refine ⟨n,fun x => ?_⟩
  exact Rat.denseRange_cast.induction_on (p := fun z : ℝ => L z ≤ (n:ℝ) - 7*|z|/8)
    x (isClosed_le L.continuous (by fun_prop)) hn

theorem slow (hw : TwoSided W) : ∀ᵐ B ∂(W : Measure Profile), Slow B := by
  filter_upwards [hw.sublinear] with B hB
  obtain ⟨n,hn⟩ := hB (1/8) (by norm_num)
  let I := Icc (-(n:ℝ)) (n:ℝ)
  obtain ⟨M,hM⟩ := (show IsCompact I from isCompact_Icc).bddAbove_image
    B.continuous.abs.continuousOn
  refine ⟨max M 1, fun x => ?_⟩
  rcases le_total (n:ℝ) |x| with hx | hx
  · linarith [hn x hx,le_max_right M (1:ℝ)]
  · have h : |B x| ≤ M := hM (mem_image_of_mem _ (show x ∈ I from abs_le.mp hx))
    linarith [le_max_left M (1:ℝ), abs_nonneg x]

/-- Domination transfers the growth event and the deterministic value of
the barrier at the origin, without a moment assumption on its offset. -/
theorem barrier (hw : TwoSided W) {L : ProfileLaw} (hd : DominatedBarrier W L) :
    ∃ c : ℝ, ∀ᵐ f ∂(L : Measure Profile), f 0 = c ∧ Fall f := by
  obtain ⟨c,C,hC⟩ := hd
  have ha : ∀ᵐ B ∂(W : Measure Profile), drift c B 0 = c ∧ Fall (drift c B) := by
    filter_upwards [slow hw, pinned_zero hw] with B hB hz
    obtain ⟨A,hA⟩ := hB
    obtain ⟨n,hn⟩ := exists_nat_gt (A+c)
    refine ⟨by simp [drift,hz], n, fun x => ?_⟩
    change B x - |(x:ℝ)| + c ≤ (n:ℝ) - 7*|(x:ℝ)|/8
    linarith [le_abs_self (B x), hA x]
  refine ⟨c, ae_iff.mpr ?_⟩
  have good : MeasurableSet {f : Profile | f 0 = c ∧ Fall f} :=
    (measurableSet_eq_fun (ContinuousMap.measurable_eval (0:ℝ)) measurable_const).inter fall_meas
  refine le_zero_iff.mp ((hC _ good.compl).trans ?_)
  have hnull : (W : Measure Profile) (drift c ⁻¹' {f : Profile | f 0 = c ∧ Fall f}ᶜ) = 0 :=
    ae_iff.mp ha
  rw [hnull, mul_zero]

private def slice (d : Test W) (K : Kernel) (x y : ℝ) :=
  K ⟨((0,x),(d.t,y)), d.positive⟩

private theorem slice_eq (q : Times) (hs : q.s = 0) (d : Test W) (ht : d.t = (q.t:ℝ))
    (K : Kernel) : slice d K = q.sectionAt K := by
  funext x y
  unfold slice Times.sectionAt
  congr 1
  apply Subtype.ext
  simp [hs,ht]

private structure Valid (d : Test W) (l v : ℝ) (ω : Sample) : Prop where
  coerc : Coercive (slice d ω.1) ω.2.1
  lower : BddBelow (range (fun y => -ω.2.2.2 y - evolution ω.1 ω.2.1 d.t d.positive y))
  upper : BddAbove (range (fun x => ω.2.2.1 x - ω.2.1 x))
  left : ω.2.2.1 0 = l
  right : ω.2.2.2 0 = v

private theorem valid (d : Test W) {l v : ℝ} (ω : Sample)
    (hk : ParabolicUpper (slice d ω.1)) (hb : Slow ω.2.1)
    (hl : ω.2.2.1 0 = l ∧ Fall ω.2.2.1) (hv : ω.2.2.2 0 = v ∧ Fall ω.2.2.2) :
    Valid d l v ω := by
  obtain ⟨A,hA⟩ := hb
  obtain ⟨L,hL⟩ := hl.2.bound
  obtain ⟨V,hV⟩ := hv.2.bound
  have hm : Mild ω.2.1 := ⟨A, fun x => by linarith [hA x, abs_nonneg x]⟩
  have hc := coercive hk hm
  refine ⟨hc, ?_, ?_, hl.1, hv.1⟩
  · obtain ⟨M,hM⟩ := hc
    refine ⟨-V-M, ?_⟩
    rintro _ ⟨y,rfl⟩
    have he : evolution ω.1 ω.2.1 d.t d.positive y ≤ M + 3*|y|/4 := by
      change profileOut (slice d ω.1) ω.2.1 y ≤ _
      exact ciSup_le (fun x => by linarith [hM x y, abs_nonneg x])
    linarith [hV y, abs_nonneg y]
  · refine ⟨L+A, ?_⟩
    rintro _ ⟨x,rfl⟩
    linarith [hL x, neg_le_abs (ω.2.1 x), hA x, abs_nonneg x]

private theorem valid_ae (hw : TwoSided W) (hu : UpperLaw μ)
    (q : Times) (hs : q.s = 0) (d : Test W) (ht : d.t = (q.t:ℝ)) :
    ∃ l v : ℝ, ∀ᵐ ω ∂sampleLaw μ d, Valid d l v ω := by
  obtain ⟨l,hl⟩ := barrier hw d.domL
  obtain ⟨v,hv⟩ := barrier hw d.domV
  have hk : ∀ᵐ ω ∂sampleLaw μ d, ParabolicUpper (q.sectionAt ω.1) :=
    Measure.quasiMeasurePreserving_fst.ae (hu q)
  have hb : ∀ᵐ ω ∂sampleLaw μ d, Slow ω.2.1 :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae (slow hw))
  have he : ∀ᵐ ω ∂sampleLaw μ d, ω.2.2.1 0 = l ∧ Fall ω.2.2.1 :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_fst.ae hl))
  have hf : ∀ᵐ ω ∂sampleLaw μ d, ω.2.2.2 0 = v ∧ Fall ω.2.2.2 :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_snd.ae hv))
  refine ⟨l,v,?_⟩
  filter_upwards [hk,hb,he,hf] with ω hK hB hL hV
  exact valid d ω (by rw [slice_eq q hs d ht]; exact hK) hB hL hV

theorem inf_rat {f : ℝ → ℝ} (hf : Continuous f) (hb : BddBelow (range f)) :
    (⨅ y : ℝ, f y) = ⨅ y : ℚ, f (y:ℝ) := by
  have hbr : BddBelow (range fun y : ℚ => f (y:ℝ)) := hb.mono (by
    rintro _ ⟨y,rfl⟩
    exact mem_range_self (y:ℝ))
  refine le_antisymm (le_ciInf fun y => ciInf_le hb (y:ℝ)) (le_ciInf ?_)
  intro y
  exact Rat.denseRange_cast.induction_on (p := fun z => (⨅ r : ℚ, f (r:ℝ)) ≤ f z)
    y (isClosed_le continuous_const hf) (ciInf_le hbr)

private def rationalGap (q : Times) (ω : Sample) :=
  (⨅ y : ℚ, -ω.2.2.2 y - atRationals q ω.2.1 ω.1 y) -
    (⨆ x : ℚ, ω.2.2.1 x - ω.2.1 x)

private theorem measurable_gap (q : Times) : Measurable (rationalGap q) := by
  have he : Measurable (fun ω : Sample => atRationals q ω.2.1 ω.1) :=
    measurable_transition_family q (f := fun ω : Sample => ω.2.1) (K := Prod.fst)
      (fun ω => ω.2.1.continuous)
      (fun x => (ContinuousMap.measurable_eval x).comp measurable_snd.fst) measurable_fst
  unfold rationalGap
  apply Measurable.sub
  · apply Measurable.iInf
    intro y
    exact ((ContinuousMap.measurable_eval (y:ℝ)).comp measurable_snd.snd.snd).neg.sub
      ((measurable_pi_apply y).comp he)
  · apply Measurable.iSup
    intro x
    exact ((ContinuousMap.measurable_eval (x:ℝ)).comp measurable_snd.snd.fst).sub
      ((ContinuousMap.measurable_eval (x:ℝ)).comp measurable_snd.fst)

private theorem Valid.eq_gap {d : Test W} {ω : Sample} {l v : ℝ} (h : Valid d l v ω)
    (q : Times) (hs : q.s = 0) (ht : d.t = (q.t:ℝ)) :
    pinGap d ω = rationalGap q ω := by
  have he : evolution ω.1 ω.2.1 d.t d.positive = profileOut (q.sectionAt ω.1) ω.2.1 := by
    rw [← slice_eq q hs d ht]
    rfl
  have hc : Continuous (evolution ω.1 ω.2.1 d.t d.positive) :=
    h.coerc.output_continuous (by rw [slice_eq q hs d ht]; exact q.continuous _) ω.2.1.continuous
  unfold pinGap
  rw [inf_rat (f := fun y => -ω.2.2.2 y - evolution ω.1 ω.2.1 d.t d.positive y)
      (ω.2.2.2.continuous.neg.sub hc) h.lower,
    sup_rational (g := fun x => ω.2.2.1 x - ω.2.1 x)
      (ω.2.2.1.continuous.sub ω.2.1.continuous), he]
  rfl

private theorem Valid.upper_gap {d : Test W} {ω : Sample} {l v : ℝ} (h : Valid d l v ω)
    (q : Times) (hs : q.s = 0) (ht : d.t = (q.t:ℝ)) :
    pinGap d ω ≤ -l-v-q.sectionAt ω.1 0 0 := by
  have hh : ω.2.1 0 + slice d ω.1 0 0 ≤ evolution ω.1 ω.2.1 d.t d.positive 0 :=
    le_ciSup (h.coerc.boundedAbove 0) 0
  rw [slice_eq q hs d ht] at hh
  unfold pinGap
  linarith only [ciInf_le h.lower 0, le_ciSup h.upper 0, hh, h.left, h.right]

end PairBounds

open PairBounds

/-- The pin-gap pairing is well-defined and finite at every real shift.
The sole kernel moment needed in this bound is the absolute first moment
at spatial coordinates zero. -/
theorem regularPair_of_upper {W : ProfileLaw} {μ : Law}
    (hw : TwoSided W) (hu : UpperLaw μ) (ho : OriginMoment μ)
    (q : Times) (hs : q.s = 0) (d : Test W) (ht : d.t = (q.t:ℝ)) : RegularPair μ d := by
  obtain ⟨l,v,hv⟩ := valid_ae hw hu q hs d ht
  refine ⟨?_,?_⟩
  · filter_upwards [hv] with ω hω
    exact ⟨hω.coerc.boundedAbove, hω.lower, hω.upper⟩
  intro s
  have hm : AEMeasurable (pinGap d) (sampleLaw μ d) := by
    apply (measurable_gap q).aemeasurable.congr
    filter_upwards [hv] with ω hω using (hω.eq_gap q hs ht).symm
  have hi : Integrable (fun ω => q.sectionAt ω.1 0 0) (sampleLaw μ d) :=
    (ho q).comp_fst ((W : Measure Profile).prod
      ((d.L : Measure Profile).prod (d.V : Measure Profile)))
  have ha : Integrable (fun ω => |-l-v-s-q.sectionAt ω.1 0 0|) (sampleLaw μ d) :=
    ((integrable_const (-l-v-s)).sub hi).abs
  apply ha.mono' ((hm.sub aemeasurable_const).max aemeasurable_const).aestronglyMeasurable
  filter_upwards [hv] with ω hω
  change ‖max (pinGap d ω - s) 0‖ ≤ |-l-v-s-q.sectionAt ω.1 0 0|
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  exact max_le (le_trans (by linarith [hω.upper_gap q hs ht]) (le_abs_self _)) (abs_nonneg _)

end KSZ


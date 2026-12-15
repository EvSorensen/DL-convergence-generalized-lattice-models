import KSZ.HybridFlow
import KSZ.PairBounds
import KSZ.HybridSup

/-!
# Intermediate times of the hybrid comparison

The parabolic bounds localize both maximizations. The resulting gap
can be computed using rational triples. Evaluating the two kernels
at zero bounds the admissible length by an integrable variable.
-/
open MeasureTheory Set Filter
noncomputable section
namespace KSZ
namespace HybridBounds
open PairBounds Probe

private theorem leg {K : ℝ → ℝ → ℝ} (hk : ParabolicUpper K) :
    ∃ A : ℝ, ∀ x y, K x y + |x-y| ≤ A + |x|/16 + |y|/16 := by
  obtain ⟨t,C,ht,hC,hK⟩ := hk
  let d := 16 * (C+1)
  have hd : 0 < d := by unfold d; positivity
  refine ⟨C * Real.log d + 1 + t/4, fun x y => ?_⟩
  let R := 2 + |x| + |y|
  have hR : 0 < R := by unfold R; positivity
  have hl : C * Real.log R ≤ C * Real.log d + R/16 := by
    have hh := Real.log_le_sub_one_of_pos (div_pos hR hd)
    rw [Real.log_div hR.ne' hd.ne'] at hh
    have hq : C*(R/d) ≤ R/16 := by
      rw [← mul_div_assoc,div_le_iff₀ hd]
      unfold d
      linarith
    linarith [mul_le_mul_of_nonneg_left hh hC]
  have hq : |x-y| - t/4 ≤ (x-y)^2/t := by
    apply (le_div_iff₀ ht).mpr
    nlinarith [sq_nonneg (2*|x-y|-t),sq_abs (x-y)]
  unfold R at hl
  linarith [hK x y]

private theorem objective_lower {L K : ℝ → ℝ → ℝ} {f V : Profile}
    (hl : ParabolicUpper L) (hk : ParabolicUpper K) (hf : Slow f) (hv : Fall V) :
    ∃ m : ℝ, ∀ x z y, m ≤ objective f L K V x z y := by
  obtain ⟨A,hA⟩ := leg hl
  obtain ⟨B,hB⟩ := leg hk
  obtain ⟨D,hD⟩ := hf
  obtain ⟨E,hE⟩ := hv.bound
  refine ⟨-A-B-D-E, fun x z y => ?_⟩
  have hx : |x| ≤ |x-z| + |z| := by simpa using abs_add_le (x-z) z
  have hz : |z| ≤ |z-y| + |y| := by simpa using abs_add_le (z-y) y
  unfold objective
  linarith [hA x z,hB z y,hD x,hE y,le_abs_self (f x),abs_nonneg y,
    abs_nonneg (x-z),abs_nonneg (z-y)]

variable {W : ProfileLaw} {μ ν : Law}
def rational (p q : Times) (ω : HybridSample) : ℝ :=
  (⨅ t : ℚ × ℚ × ℚ, objective ω.2.1 (p.sectionAt ω.1.2) (q.sectionAt ω.1.1)
    ω.2.2.2 t.1 t.2.1 t.2.2) - (⨆ x : ℚ, ω.2.2.1 x - ω.2.1 x)

theorem measurable_rational (p q : Times) : Measurable (rational p q) := by
  unfold rational
  apply Measurable.sub
  · apply Measurable.iInf
    intro t
    have e₁ : Measurable (fun ω : HybridSample => p.sectionAt ω.1.2 t.1 t.2.1) :=
      (ContinuousMap.measurable_eval
        (⟨(((p.s:ℝ), t.1), ((p.t:ℝ), t.2.1)),p.lt⟩ : Domain)).comp measurable_fst.snd
    have e₂ : Measurable (fun ω : HybridSample => q.sectionAt ω.1.1 t.2.1 t.2.2) :=
      (ContinuousMap.measurable_eval
        (⟨(((q.s:ℝ), t.2.1), ((q.t:ℝ), t.2.2)),q.lt⟩ : Domain)).comp measurable_fst.fst
    exact ((ContinuousMap.measurable_eval (t.2.2:ℝ)).comp measurable_snd.snd.snd).neg.sub
      ((((ContinuousMap.measurable_eval (t.1:ℝ)).comp measurable_snd.fst).add e₁).add e₂)
  · apply Measurable.iSup
    intro x
    exact ((ContinuousMap.measurable_eval (x:ℝ)).comp measurable_snd.snd.fst).sub
      ((ContinuousMap.measurable_eval (x:ℝ)).comp measurable_snd.fst)

private theorem flow_eq (K : Kernel) (f : ℝ → ℝ)
    (q : Times) (hs : q.s = 0) {t : ℝ} (ht : t = (q.t:ℝ)) :
    flowAt K t f = profileOut (q.sectionAt K) f := by
  have h := q.lt
  rw [hs,Rat.cast_zero,← ht] at h
  funext y
  simp only [flowAt,dite_eq_left h,profileOut]
  congr 1
  funext x
  unfold Times.sectionAt
  congr 2
  apply Subtype.ext
  simp [ht,hs]

def finite (p q : Times) (ω : HybridSample) : Prop :=
  (∀ z, BddAbove (range (fun x => ω.2.1 x + p.sectionAt ω.1.2 x z))) ∧
  (∀ y, BddAbove (range (fun z => profileOut (p.sectionAt ω.1.2) ω.2.1 z +
    q.sectionAt ω.1.1 z y))) ∧
  BddBelow (range (fun y => -ω.2.2.2 y - profileOut (q.sectionAt ω.1.1)
    (profileOut (p.sectionAt ω.1.2) ω.2.1) y)) ∧
  BddAbove (range (fun x => ω.2.2.1 x - ω.2.1 x))

private theorem gap_bound (d : Test W) (u : ℝ) (p q : Times)
    (hp : p.s = 0) (hq : q.s = 0) (ht : u = (p.t:ℝ)) (ht' : d.t-u = (q.t:ℝ))
    (ω : HybridSample) {l v : ℝ}
    (hl : ParabolicUpper (p.sectionAt ω.1.2)) (hk : ParabolicUpper (q.sectionAt ω.1.1))
    (hb : Slow ω.2.1) (hL : ω.2.2.1 0 = l ∧ Fall ω.2.2.1)
    (hV : ω.2.2.2 0 = v ∧ Fall ω.2.2.2) :
    finite p q ω ∧ hybridGap d u ω = rational p q ω ∧
      hybridGap d u ω ≤ -l-v-p.sectionAt ω.1.2 0 0-q.sectionAt ω.1.1 0 0 := by
  have hf : Mild ω.2.1 := by
    obtain ⟨A,hA⟩ := hb
    exact ⟨A,fun x => by linarith [hA x,abs_nonneg x]⟩
  have hu := (coercive hl hf).boundedAbove
  obtain ⟨hi,hj,he,hz⟩ := hybrid_sup ω.2.1.continuous (p.continuous ω.1.2)
    (q.continuous ω.1.1) ω.2.2.2.continuous hu (objective_lower hl hk hb hV.2)
  have hc : BddAbove (range (fun x => ω.2.2.1 x - ω.2.1 x)) := by
    obtain ⟨A,hA⟩ := hb
    obtain ⟨B,hB⟩ := hL.2.bound
    refine ⟨A+B,?_⟩
    rintro _ ⟨x,rfl⟩
    linarith [hB x,hA x,neg_le_abs (ω.2.1 x),abs_nonneg x]
  refine ⟨⟨hu,hi,hj,hc⟩,?_⟩
  unfold hybridGap hybridOutput
  rw [flow_eq _ _ p hp ht,flow_eq _ _ q hq ht']
  constructor
  · rw [he,sup_rational (g := fun x => ω.2.2.1 x - ω.2.1 x)
      (ω.2.2.1.continuous.sub ω.2.1.continuous)]
    rfl
  · unfold objective at hz
    have h₀ := le_ciSup hc 0
    linarith [hL.1,hV.1]

/-- Both positive durations are rational, as on the subdivision in §6. -/
theorem regular (hw : TwoSided W) (hμ : UpperLaw μ) (hν : UpperLaw ν)
    (oμ : OriginMoment μ) (oν : OriginMoment ν)
    (d : Test W) (u : ℝ) (p q : Times) (hp : p.s = 0) (hq : q.s = 0)
    (ht : u = (p.t:ℝ)) (ht' : d.t-u = (q.t:ℝ)) :
    (∀ᵐ ω ∂hybridLaw μ ν d, finite p q ω) ∧
      ∀ s : ℝ, Integrable (fun ω => max (hybridGap d u ω - s) 0) (hybridLaw μ ν d) := by
  obtain ⟨l,hl⟩ := barrier hw d.domL
  obtain ⟨v,hv⟩ := barrier hw d.domV
  have h₁ : ∀ᵐ ω ∂hybridLaw μ ν d, ParabolicUpper (p.sectionAt ω.1.2) :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_snd.ae (hν p))
  have h₂ : ∀ᵐ ω ∂hybridLaw μ ν d, ParabolicUpper (q.sectionAt ω.1.1) :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae (hμ q))
  have hb : ∀ᵐ ω ∂hybridLaw μ ν d, Slow ω.2.1 :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae (slow hw))
  have he : ∀ᵐ ω ∂hybridLaw μ ν d, ω.2.2.1 0 = l ∧ Fall ω.2.2.1 :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_fst.ae hl))
  have hf : ∀ᵐ ω ∂hybridLaw μ ν d, ω.2.2.2 0 = v ∧ Fall ω.2.2.2 :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_snd.ae hv))
  have hg : ∀ᵐ ω ∂hybridLaw μ ν d, finite p q ω ∧ hybridGap d u ω = rational p q ω ∧
      hybridGap d u ω ≤ -l-v-p.sectionAt ω.1.2 0 0-q.sectionAt ω.1.1 0 0 := by
    filter_upwards [h₁,h₂,hb,he,hf] with ω hL hK hB hlo hhi
    exact gap_bound d u p q hp hq ht ht' ω hL hK hB hlo hhi
  refine ⟨hg.mono fun _ h => h.1,?_⟩
  intro s
  have hm : AEMeasurable (hybridGap d u) (hybridLaw μ ν d) :=
    (measurable_rational p q).aemeasurable.congr (hg.mono fun _ h => h.2.1.symm)
  let P := (W : Measure Profile).prod
    ((d.L : Measure Profile).prod (d.V : Measure Profile))
  have hi : Integrable (fun ω => p.sectionAt ω.1.2 0 0) (hybridLaw μ ν d) :=
    ((oν p).comp_snd (μ : Measure Kernel)).comp_fst P
  have hj : Integrable (fun ω => q.sectionAt ω.1.1 0 0) (hybridLaw μ ν d) :=
    ((oμ q).comp_fst (ν : Measure Kernel)).comp_fst P
  have ha : Integrable (fun ω => |-l-v-s-p.sectionAt ω.1.2 0 0-q.sectionAt ω.1.1 0 0|)
      (hybridLaw μ ν d) := (((integrable_const (-l-v-s)).sub hi).sub hj).abs
  apply ha.mono' ((hm.sub aemeasurable_const).max aemeasurable_const).aestronglyMeasurable
  filter_upwards [hg] with ω h
  change ‖max (hybridGap d u ω - s) 0‖ ≤ |-l-v-s-p.sectionAt ω.1.2 0 0-q.sectionAt ω.1.1 0 0|
  rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
  exact max_le (le_trans (by linarith [h.2.2]) (le_abs_self _)) (abs_nonneg _)

theorem lipschitz (d : Test W) (u : ℝ)
    (hi : ∀ s : ℝ, Integrable (fun ω => max (hybridGap d u ω - s) 0) (hybridLaw μ ν d)) :
    LipschitzWith 1 (hybridPair μ ν d u) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  simp only [Real.dist_eq, NNReal.coe_one, one_mul, hybridPair]
  rw [← integral_sub (hi s) (hi t)]
  refine abs_integral_le_integral_abs.trans ?_
  have hb (ω : HybridSample) :
      |max (hybridGap d u ω - s) 0 - max (hybridGap d u ω - t) 0| ≤ |s-t| := by
    apply (abs_max_sub_max_le_abs _ _ _).trans
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
  have hs := ((hi s).sub (hi t)).abs
  simpa only [integral_const, probReal_univ, one_smul, Pi.sub_apply] using
    integral_mono hs (integrable_const |s-t|) hb

/-- Every subdivision point, including the two endpoints. -/
theorem switch_lipschitz (hw : TwoSided W) (hμ : UpperLaw μ) (hν : UpperLaw ν)
    (oμ : OriginMoment μ) (oν : OriginMoment ν) (d : Test W)
    (u : ℝ) (hu : u ∈ Icc 0 d.t) (hr : ∃ a : ℚ, u = (a:ℝ)) :
    LipschitzWith 1 (hybridPair μ ν d u) := by
  obtain ⟨t,ht⟩ := d.rational
  let q : Times := ⟨0,t,by rw [Rat.cast_zero,← ht]; exact d.positive⟩
  rcases hu.1.eq_or_lt with he | ha
  · subst u
    have h := regularPair_of_upper hw hμ oμ q rfl d ht
    rw [show hybridPair μ ν d 0 = pairing μ d from funext (hybridPair_zero h)]
    exact h.lipschitz
  rcases hu.2.eq_or_lt with he | hb
  · subst u
    have h := regularPair_of_upper hw hν oν q rfl d ht
    rw [show hybridPair μ ν d d.t = pairing ν d from funext (hybridPair_end h)]
    exact h.lipschitz
  obtain ⟨a,he⟩ := hr
  let p : Times := ⟨0,a,by rw [Rat.cast_zero,← he]; exact ha⟩
  have ha' : d.t-u = ((t-a:ℚ):ℝ) := by rw [Rat.cast_sub,← ht,← he]
  let r : Times := ⟨0,t-a,by rw [Rat.cast_zero,← ha']; exact sub_pos.mpr hb⟩
  exact lipschitz d u (regular hw hμ hν oμ oν d u p r rfl rfl he ha').2

/-- The smoothing integral exists at each actual intermediate time,
even for a singular smoothing distribution with bounded support. -/
theorem smoothed_integrable (hw : TwoSided W) (hμ : UpperLaw μ) (hν : UpperLaw ν)
    (oμ : OriginMoment μ) (oν : OriginMoment ν) (d : Test W)
    (σ : ProbabilityMeasure ℝ) {ε : ℝ} (hσ : ∀ᵐ s ∂(σ : Measure ℝ), |s| ≤ ε)
    {m j : ℕ} (hm : 0 < m) (hj : j ≤ m^36) :
    Integrable (hybridPair μ ν d (d.t * j / (m:ℝ)^36)) (σ : Measure ℝ) := by
  let u := d.t * j / (m:ℝ)^36
  have hu : u ∈ Icc 0 d.t := by
    have ht := d.positive
    refine ⟨by unfold u; positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hj) ht.le
  obtain ⟨t,ht⟩ := d.rational
  have hr : ∃ a : ℚ, u = (a:ℝ) := by
    refine ⟨t * j / (m:ℚ)^36,?_⟩
    unfold u
    push_cast
    rw [ht]
  let F := hybridPair μ ν d u
  have hf : LipschitzWith 1 F := switch_lipschitz hw hμ hν oμ oν d u hu hr
  refine (integrable_const (|F 0|+ε)).mono' hf.continuous.aestronglyMeasurable ?_
  filter_upwards [hσ] with s hs
  have he := hf.dist_le_mul s 0
  simp only [Real.dist_eq,NNReal.coe_one,one_mul,sub_zero] at he
  change ‖F s‖ ≤ _
  rw [Real.norm_eq_abs]
  have hh : |F s| ≤ |F s-F 0| + |F 0| := by simpa using abs_sub_le (F s) (F 0) 0
  linarith

end HybridBounds
end KSZ

import KSZ.Determine
import KSZ.Sublinear
import KSZ.Transition

/-!
# Growth of the initial and outgoing profiles in the joint measure

A logarithmic parabolic upper bound gives a coercive inequality for
inputs of small linear growth. The deterministic inequality also
localizes the supremum on compact sets of target points.
-/
open Set Filter Topology MeasureTheory
noncomputable section
namespace KSZ.Probe

def Mild (f : ℝ → ℝ) : Prop := ∃ A : ℝ, ∀ x, |f x| ≤ A + |x|/4

theorem mild_input {W : ProfileLaw} (hw : TwoSided W) :
    ∀ᵐ b ∂pinnedLaw W, Mild (input b) := by
  have hs : ∀ᵐ b ∂pinnedLaw W, ∀ r : ℝ, 0 < r → ∃ n : ℕ, ∀ x : ℝ,
      (n:ℝ) ≤ |x| → |b.2 x| ≤ r * (1+|x|) :=
    Measure.quasiMeasurePreserving_snd.ae hw.sublinear
  filter_upwards [hs] with b hb
  obtain ⟨n,hn⟩ := hb (1/4) (by norm_num)
  let I := Icc (-(n:ℝ)) (n:ℝ)
  obtain ⟨M,hM⟩ := (show IsCompact I from isCompact_Icc).bddAbove_image
    b.2.continuous.abs.continuousOn
  refine ⟨|b.1| + max M 1,fun x => ?_⟩
  refine (abs_add_le _ _).trans ?_
  rcases le_total (n:ℝ) |x| with hx | hx
  · linarith [hn x hx,le_max_right M (1:ℝ)]
  · have h : |b.2 x| ≤ M := hM (mem_image_of_mem _ (show x ∈ I from abs_le.mp hx))
    linarith [le_max_left M (1:ℝ),abs_nonneg x]

/-- A uniform one-sided estimate on the variational objective. -/
def Coercive (K : ℝ → ℝ → ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ M : ℝ, ∀ x y, f x + K x y + |x|/4 ≤ M + 3*|y|/4

theorem coercive {K : ℝ → ℝ → ℝ} {f : ℝ → ℝ} (hp : ParabolicUpper K)
    (hf : Mild f) : Coercive K f := by
  obtain ⟨t,C,ht,hC,hK⟩ := hp
  obtain ⟨A,hA⟩ := hf
  let d := 8 * (C+1)
  have hd : 0 < d := by unfold d; positivity
  refine ⟨A + C * Real.log d + 1 + t/4, fun x y => ?_⟩
  let R := 2 + |x| + |y|
  have hR : 0 < R := by unfold R; positivity
  have hl : C * Real.log R ≤ C * Real.log d + R/8 := by
    have hh := Real.log_le_sub_one_of_pos (div_pos hR hd)
    rw [Real.log_div hR.ne' hd.ne'] at hh
    have hq : C*(R/d) ≤ R/8 := by
      rw [← mul_div_assoc,div_le_iff₀ hd]
      unfold d
      linarith
    linarith [mul_le_mul_of_nonneg_left hh hC]
  have hxy : |x| ≤ |x-y| + |y| := by simpa using abs_add_le (x-y) y
  have hq : |x-y| - t/4 ≤ (x-y)^2/t := by
    apply (le_div_iff₀ ht).mpr
    nlinarith [sq_nonneg (2*|x-y|-t),sq_abs (x-y)]
  unfold R at hl
  linarith [hA x,le_abs_self (f x),hK x y,abs_nonneg (x-y),abs_nonneg y]

variable {K : ℝ → ℝ → ℝ} {f : ℝ → ℝ}

theorem Coercive.boundedAbove (h : Coercive K f) (y : ℝ) :
    BddAbove (range (fun x => f x + K x y)) := by
  obtain ⟨M,hM⟩ := h
  refine ⟨M + 3*|y|/4,?_⟩
  rintro _ ⟨x,rfl⟩
  linarith [hM x y,abs_nonneg x]

theorem Coercive.output_continuous (h : Coercive K f)
    (hk : Continuous (Function.uncurry K)) (hf : Continuous f) :
    Continuous (profileOut K f) := by
  rw [continuous_iff_continuousAt]
  intro a
  let F := fun y x => f x + K x y
  have hc : Continuous (Function.uncurry F) :=
    (hf.comp continuous_snd).add (hk.comp (continuous_snd.prodMk continuous_fst))
  have hh : Continuous (fun y => F y 0) := hc.comp (continuous_id.prodMk continuous_const)
  obtain ⟨M,hM⟩ := h
  let R := 4 * (M + |a| + 1 - F a 0 + 1)
  have hR : 0 ≤ R := by
    unfold R F
    linarith [hM 0 a,abs_nonneg (0:ℝ),abs_nonneg a]
  let I := Icc (-R) R
  have hi : IsCompact I := isCompact_Icc
  apply (hi.continuous_sSup (f := F) hc).continuousAt.congr
  filter_upwards [(hh.tendsto a).eventually_const_le (show F a 0 - 1 < F a 0 by linarith),
    (continuous_abs.tendsto a).eventually_le_const (show |a| < |a|+1 by linarith)]
    with y hy hya
  have hb : BddAbove (range (F y)) :=
    Coercive.boundedAbove (K := K) (f := f) ⟨M,hM⟩ y
  have hhI : BddAbove (F y '' I) := hb.mono (image_subset_range _ _)
  change sSup (F y '' I) = ⨆ x, F y x
  refine le_antisymm (csSup_le ?_ ?_) (ciSup_le ?_)
  · exact ⟨F y 0,mem_image_of_mem _ (show (0:ℝ) ∈ I from abs_le.mp (by simpa using hR))⟩
  · rintro _ ⟨x,_,rfl⟩
    exact le_ciSup hb x
  intro x
  by_cases hx : |x| ≤ R
  · exact le_csSup hhI (mem_image_of_mem _ (abs_le.mp hx))
  · have h₀ : (0:ℝ) ∈ I := abs_le.mp (by simpa using hR)
    refine le_trans ?_ (le_csSup hhI (mem_image_of_mem _ h₀))
    dsimp only [R,F] at hx hy ⊢
    linarith [hM x y,abs_nonneg y]

/-- A sufficient countably testable variant of regularity. -/
private def Good (v : Index → ℝ) : Prop :=
  (∃ N : ℕ, ∀ j, -(N:ℝ)-3*|pos j|/4 ≤ v j) ∧
    ∀ i, ∀ m : ℕ, ∃ n : ℕ, ∀ x : ℚ, |(x:ℝ) - pos i| < 1/((n:ℝ)+1) →
      v i - 1/((m:ℝ)+1) ≤ v (side i x)

private theorem good_measurable : MeasurableSet {v | Good v} := by
  unfold Good
  rw [ofPred_and]
  simp only [ofPred_exists,ofPred_forall]
  refine MeasurableSet.inter (MeasurableSet.iUnion fun N => MeasurableSet.iInter fun j =>
    measurableSet_le measurable_const (measurable_pi_apply j)) ?_
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun m =>
    MeasurableSet.iUnion fun n => MeasurableSet.iInter fun x => ?_
  exact MeasurableSet.iInter fun _ =>
    measurableSet_le ((measurable_pi_apply i).sub measurable_const)
      (measurable_pi_apply (side i x))

private theorem regular_of_good {v : Index → ℝ} (h : Good v) : Regular v := by
  obtain ⟨⟨N,hN⟩,hc⟩ := h
  refine ⟨⟨N,fun i => by linarith [hN i,abs_nonneg (pos i)]⟩,?_⟩
  intro i ε hε
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨n,hn⟩ := hc i m
  exact ⟨_,show 0 < 1/((n:ℝ)+1) by positivity, fun x hx =>
    (sub_le_sub_left hm.le _).trans (hn x hx)⟩

private theorem good_record {q : Times} {b : PinInput} {L : Kernel}
    (hb : Mild (input b)) (hl : ParabolicUpper (q.sectionAt L)) :
    Good (record (jointOutput q (b,L))) := by
  have hc := coercive hl hb
  have hi : Continuous (input b) := continuous_const.add b.2.continuous
  have ho := hc.output_continuous (q.continuous L) hi
  obtain ⟨A,hA⟩ := hb
  obtain ⟨M,hM⟩ := hc
  obtain ⟨N,hN⟩ := exists_nat_gt (max A M)
  have ha := (max_lt_iff.mp hN).1
  have hm := (max_lt_iff.mp hN).2
  constructor
  · refine ⟨N,?_⟩
    rintro (x | y)
    · change -(N:ℝ) - 3*|(x:ℝ)|/4 ≤ input b x
      linarith [hA x,neg_le_abs (input b x),abs_nonneg (x:ℝ)]
    · change -(N:ℝ) - 3*|(y:ℝ)|/4 ≤ -profileOut (q.sectionAt L) (input b) y
      rw [le_neg]
      apply ciSup_le
      intro x
      linarith [hM x y,abs_nonneg x]
  · intro i m
    have cont (g : ℝ → ℝ) (hg : Continuous g) (y : ℚ) :
        ∃ n : ℕ, ∀ x : ℚ, |(x:ℝ) - y| < 1/((n:ℝ)+1) →
          g y - 1/((m:ℝ)+1) ≤ g x := by
      obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := (y:ℝ)))
        (1/((m:ℝ)+1)) (by positivity)
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt hδ
      refine ⟨n,fun x hx => ?_⟩
      have he := hd (show dist (x:ℝ) (y:ℝ) < δ by rw [Real.dist_eq]; exact hx.trans hn)
      rw [Real.dist_eq,abs_lt] at he
      linarith [he.1]
    cases i with
    | inl x => exact cont _ hi x
    | inr y => exact cont _ ho.neg y

private theorem free_good {W : ProfileLaw} {μ : Law} (hw : TwoSided W) (hu : UpperLaw μ)
    (q : Times) : ∀ᵐ v ∂free W μ q, Good v := by
    apply (ae_map_iff (record_measurable.comp (jointOutput_measurable q)).aemeasurable
      good_measurable).mpr
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (mild_input hw),
      Measure.quasiMeasurePreserving_snd.ae (hu q)] with p hb hK
    exact good_record hb hK

theorem paths {W : ProfileLaw} {μ : Law} (hw : TwoSided W) (hu : UpperLaw μ)
    (q : Times) : ∀ᵐ v ∂free W μ q, Regular v :=
  (free_good hw hu q).mono fun _ hv => regular_of_good hv

theorem slack {W : ProfileLaw} {μ : Law} (hw : TwoSided W) (hu : UpperLaw μ)
    (q : Times) : ∀ᵐ v ∂free W μ q, ∃ N : ℕ, ∀ j, -(N:ℝ)-3*|pos j|/4 ≤ v j :=
  (free_good hw hu q).mono fun _ hv => hv.1

end KSZ.Probe

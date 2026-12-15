import KSZ.Window
import KSZ.PairBounds
import KSZ.Disintegrate
import KSZ.ProfileGrowth

/-!
# Measurable short evolutions

At a fixed positive rational duration we construct continuous output paths
simultaneously at every real coordinate, for Brownian input and for a
dominated barrier evolved through the transposed section. Only an upper
bound on the input is used in the second construction.
-/
open MeasureTheory Set Filter
noncomputable section
namespace KSZ
open Probe

/-- The transpose here exchanges space coordinates in a single section. -/
def transposeAt (K : Kernel) (t : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  if ht : 0 < t then ⨆ x : ℝ, f x + K ⟨((0,y),(t,x)),ht⟩ else f y

/-- The upper barrier uses the negative of the transpose evolution. -/
structure UpperTrial (V : ProfileLaw) (μ : Law) (δ : ℝ) where
  U : LocalSample → Profile
  meas : Measurable U
  eq : ∀ᵐ ω ∂((V : Measure Profile).prod (μ : Measure Kernel)),
    ∀ x, U ω x = -transposeAt ω.2 δ ω.1 x

def Trial.zero (W : ProfileLaw) (μ : Law) : Trial W μ 0 where
  Y := Prod.fst
  meas := measurable_fst
  eq := ae_of_all _ fun ω x => by rw [flowAt_zero]

def UpperTrial.zero (V : ProfileLaw) (μ : Law) : UpperTrial V μ 0 where
  U ω := -ω.1
  meas := measurable_fst.neg
  eq := ae_of_all _ fun ω x => by simp [transposeAt]

/-- A single measurable exceptional set suffices for every coordinate. -/
private theorem version {X : Type*} [MeasurableSpace X] (P : Measure X)
    (F : X → ℝ → ℝ) (hm : ∀ x, Measurable fun ω => F ω x)
    (hc : ∀ᵐ ω ∂P, Continuous (F ω)) :
    ∃ Y : X → Profile, Measurable Y ∧ ∀ᵐ ω ∂P, ∀ x, Y ω x = F ω x := by
  classical
  let A := {ω | ¬ Continuous (F ω)}
  have h0 : P A = 0 := ae_iff.mp hc
  let S := toMeasurable P A
  have hs : MeasurableSet S := measurableSet_toMeasurable _ _
  have hzero : P S = 0 := by unfold S; rw [measure_toMeasurable,h0]
  have good (ω : X) (h : ω ∉ S) : Continuous (F ω) := by
    by_contra hn
    exact h (subset_toMeasurable P A hn)
  let Y (ω : X) : Profile := ⟨fun x => if ω ∈ S then 0 else F ω x, by
    by_cases h : ω ∈ S
    · simp only [ite_eq_left h]
      exact continuous_const
    · simp only [ite_eq_right h]
      exact good ω h⟩
  refine ⟨Y, ContinuousMap.measurable_iff_eval.mpr ?_, ?_⟩
  · exact fun x => Measurable.ite hs measurable_const (hm x)
  · filter_upwards [compl_mem_ae_iff.mpr hzero] with ω hω x
    exact ite_eq_right (show ω ∉ S from hω)

private theorem output_meas (K : Kernel → ℝ → ℝ → ℝ)
    (hc : ∀ k, Continuous (Function.uncurry (K k)))
    (hm : ∀ x y, Measurable fun k => K k x y) (y : ℝ) :
    Measurable (fun ω : LocalSample => profileOut (K ω.2) ω.1 y) := by
  let g := fun (ω : LocalSample) x => ω.1 x + K ω.2 x y
  have cg (ω : LocalSample) : Continuous (g ω) := ω.1.continuous.add
    ((hc ω.2).comp (continuous_id.prodMk continuous_const))
  have eq : (fun ω : LocalSample => profileOut (K ω.2) ω.1 y) =
      (fun ω => ⨆ r : ℚ, g ω (r:ℝ)) := funext fun ω => sup_rational (cg ω)
  rw [eq]
  exact Measurable.iSup fun r =>
    ((ContinuousMap.measurable_eval (r:ℝ)).comp measurable_fst).add
      ((hm (r:ℝ) y).comp measurable_snd)

theorem ParabolicUpper.swap {K : ℝ → ℝ → ℝ} (h : ParabolicUpper K) :
    ParabolicUpper (fun x y => K y x) := by
  obtain ⟨t,C,ht,hC,hK⟩ := h
  refine ⟨t,C,ht,hC,fun x y => ?_⟩
  simpa only [show 2+|y|+|x| = 2+|x|+|y| by ring,
    show (y-x)^2 = (x-y)^2 by ring] using hK y x

theorem PairBounds.Fall.coercive_of_upper {f : Profile} (h : PairBounds.Fall f)
    {K : ℝ → ℝ → ℝ} (hp : ParabolicUpper K) : Coercive K f := by
  obtain ⟨A,hA⟩ := h.bound
  have hm : Mild (fun _ => A) := ⟨|A|,fun x => by linarith [abs_nonneg x]⟩
  obtain ⟨M,hM⟩ := coercive hp hm
  exact ⟨M,fun x y => by linarith [hM x y,hA x,abs_nonneg x]⟩

theorem Times.flowAt_eq (q : Times) (hs : q.s = 0) (K : Kernel) (f : ℝ → ℝ) :
    flowAt K q.t f = profileOut (q.sectionAt K) f := by
  have ht := q.lt
  rw [hs,Rat.cast_zero] at ht
  funext y
  simp only [flowAt,dite_eq_left ht,profileOut]
  congr 1
  funext x
  unfold Times.sectionAt
  congr 2
  apply Subtype.ext
  simp [hs]

theorem Times.transposeAt_eq (q : Times) (hs : q.s = 0) (K : Kernel) (f : ℝ → ℝ) :
    transposeAt K q.t f = profileOut (fun x y => q.sectionAt K y x) f := by
  have ht := q.lt
  rw [hs,Rat.cast_zero] at ht
  funext y
  simp only [transposeAt,dite_eq_left ht,profileOut]
  congr 1
  funext x
  unfold Times.sectionAt
  congr 2
  apply Subtype.ext
  simp [hs]

private theorem section_meas (q : Times) (x y : ℝ) :
    Measurable fun K => q.sectionAt K x y :=
  ContinuousMap.measurable_eval (⟨((q.s,x),(q.t,y)),q.lt⟩ : Domain)

variable {W V : ProfileLaw} {μ : Law}

theorem Trial.exists_of_upper (hw : TwoSided W) (hu : UpperLaw μ)
    (q : Times) (hs : q.s = 0) : Nonempty (Trial W μ (q.t:ℝ)) := by
  let P := (W : Measure Profile).prod (μ : Measure Kernel)
  have hc : ∀ᵐ ω ∂P, Continuous (profileOut (q.sectionAt ω.2) ω.1) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (PairBounds.slow hw),
      Measure.quasiMeasurePreserving_snd.ae (hu q)] with ω hf hk
    obtain ⟨A,hA⟩ := hf
    have hm : Mild ω.1 := ⟨A,fun x => by linarith [hA x,abs_nonneg x]⟩
    exact (coercive hk hm).output_continuous (q.continuous ω.2) ω.1.continuous
  obtain ⟨Y,hY,he⟩ := version P (fun ω => profileOut (q.sectionAt ω.2) ω.1)
    (output_meas _ q.continuous (section_meas q)) hc
  refine ⟨⟨Y,hY,?_⟩⟩
  filter_upwards [he] with ω hω x
  rw [q.flowAt_eq hs]
  exact hω x

theorem UpperTrial.exists_of_upper (hw : TwoSided W) (hu : UpperLaw μ)
    (hv : DominatedBarrier W V) (q : Times) (hs : q.s = 0) :
    Nonempty (UpperTrial V μ (q.t:ℝ)) := by
  obtain ⟨c,hc⟩ := PairBounds.barrier hw hv
  let K := fun (k : Kernel) x y => q.sectionAt k y x
  have ck (k) : Continuous (Function.uncurry (K k)) :=
    (q.continuous k).comp (continuous_snd.prodMk continuous_fst)
  let P := (V : Measure Profile).prod (μ : Measure Kernel)
  have ho : ∀ᵐ ω ∂P, Continuous (profileOut (K ω.2) ω.1) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hc,
      Measure.quasiMeasurePreserving_snd.ae (hu q)] with ω hf hk
    exact (hf.2.coercive_of_upper hk.swap).output_continuous (ck ω.2) ω.1.continuous
  obtain ⟨Y,hY,he⟩ := version P (fun ω => profileOut (K ω.2) ω.1)
    (output_meas K ck (fun x y => section_meas q y x)) ho
  refine ⟨⟨fun ω => -Y ω,hY.neg,?_⟩⟩
  filter_upwards [he] with ω hω x
  rw [q.transposeAt_eq hs]
  exact congrArg Neg.neg (hω x)

end KSZ

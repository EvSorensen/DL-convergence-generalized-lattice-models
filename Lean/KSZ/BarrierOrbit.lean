import KSZ.Trial

/-!
# Evolving a barrier by the transposed sections

The section semigroup is an equality of laws of countable arrays. It
requires neither a common realization of the sections nor stationarity
of any profile for the transposed evolution.
-/
open MeasureTheory Filter Set
noncomputable section
namespace KSZ
open Probe

/-- Positive rational time section, viewed with its space variables in
the order in which they occur in the original kernel. -/
def timeSlice {t : ℝ} (ht : 0 < t) (K : Kernel) (x y : ℝ) : ℝ :=
  K ⟨((0,x),(t,y)),ht⟩

abbrev SectionArray := (ℚ × ℚ) → ℝ

def sectionArray {t : ℝ} (ht : 0 < t) (K : Kernel) : SectionArray :=
  fun p => timeSlice ht K p.1 p.2

/-- The first independent sample acts first on the transposed side,
hence it contributes the later section of the forward composition. -/
def productArray {u δ : ℝ} (hu : 0 < u) (hδ : 0 < δ) (p : Kernel × Kernel) :
    SectionArray :=
  fun q => ⨆ z : ℝ, timeSlice hδ p.2 q.1 z + timeSlice hu p.1 z q.2

def SectionSemigroup (μ : Law) : Prop :=
  ∀ (u δ : ℝ) (hu : 0 < u) (hδ : 0 < δ),
    (∃ q : ℚ, u = (q:ℝ)) → (∃ q : ℚ, δ = (q:ℝ)) →
      ((μ : Measure Kernel).prod (μ : Measure Kernel)).map (productArray hu hδ) =
        (μ : Measure Kernel).map (sectionArray (add_pos hu hδ))

structure BarrierOrbit (V : ProfileLaw) (μ : Law) where
  law : ℝ → ProfileLaw
  initial : law 0 = V
  evolve : ∀ (u δ : ℝ), 0 ≤ u → ∀ (hδ : 0 < δ),
    (∃ q : ℚ, u = (q:ℝ)) → (∃ q : ℚ, δ = (q:ℝ)) →
    ∃ a : UpperTrial (law u) μ δ,
      MeasurePreserving (fun p => -a.U p)
        ((law u : Measure Profile).prod (μ : Measure Kernel))
        (law (u+δ) : Measure Profile) ∧
      (∀ᵐ p ∂((law u : Measure Profile).prod (μ : Measure Kernel)), ∀ x,
        BddAbove (Set.range (fun y => p.1 y + p.2 ⟨((0,x),(δ,y)),hδ⟩)))

namespace BarrierOrbit
variable {u δ : ℝ} {V W : ProfileLaw} {μ : Law}

private theorem slice_cont (h : 0 < u) (K : Kernel) :
    Continuous (Function.uncurry (timeSlice h K)) := by
  let D (p : ℝ × ℝ) : Domain := ⟨((0,p.1),(u,p.2)),h⟩
  exact K.continuous.comp (show Continuous D by unfold D; fun_prop)

private theorem slice_meas (h : 0 < u) (x y : ℝ) :
    Measurable fun K => timeSlice h K x y :=
  ContinuousMap.measurable_eval (⟨((0,x),(u,y)),h⟩ : Domain)

theorem measurable_sectionArray (h : 0 < u) : Measurable (sectionArray h) :=
  Measurable.of_eval fun x => slice_meas h x.1 x.2

theorem measurable_productArray (h : 0 < u) (hδ : 0 < δ) :
    Measurable (productArray h hδ) := by
  apply Measurable.of_eval
  intro q
  let g := fun (p : Kernel × Kernel) z => timeSlice hδ p.2 q.1 z + timeSlice h p.1 z q.2
  have cg (p : Kernel × Kernel) : Continuous (g p) :=
    ((slice_cont hδ p.2).comp (continuous_const.prodMk continuous_id)).add
      ((slice_cont h p.1).comp (continuous_id.prodMk continuous_const))
  have eq : (fun p => productArray h hδ p q) = (fun p => ⨆ r : ℚ, g p (r:ℝ)) :=
    funext fun p => sup_rational (cg p)
  rw [eq]
  exact Measurable.iSup fun r => ((slice_meas hδ q.1 r).comp measurable_snd).add
    ((slice_meas h r q.2).comp measurable_fst)

private theorem upper (haar : UpperLaw μ) (h : 0 < u) (hr : ∃ q : ℚ, u = (q:ℝ)) :
    ∀ᵐ K ∂(μ : Measure Kernel), ParabolicUpper (timeSlice h K) := by
  obtain ⟨q,rfl⟩ := hr
  let s : Times := ⟨0,q,by simpa using h⟩
  have he (K : Kernel) : timeSlice h K = s.sectionAt K := by
    funext x y
    unfold timeSlice Times.sectionAt
    congr 1
  filter_upwards [haar s] with K hk
  rw [he]
  exact hk

private theorem linear {K : ℝ → ℝ → ℝ} (hk : ParabolicUpper K) :
    ∃ A : ℝ, ∀ x y, K x y ≤ A + |x|/4 + |y|/4 := by
  obtain ⟨t,C,ht,hC,hK⟩ := hk
  let d := 4 * (C+1)
  have hd : 0 < d := by unfold d; positivity
  refine ⟨C * Real.log d + 1,fun x y => ?_⟩
  let R := 2 + |x| + |y|
  have hR : 0 < R := by unfold R; positivity
  have hh := Real.log_le_sub_one_of_pos (div_pos hR hd)
  rw [Real.log_div hR.ne' hd.ne'] at hh
  have hq : C*(R/d) ≤ R/4 := by
    rw [← mul_div_assoc,div_le_iff₀ hd]
    unfold d
    linarith
  have hb : C * Real.log R ≤ C * Real.log d + R/4 := by
    linarith [mul_le_mul_of_nonneg_left hh hC]
  unfold R at hb
  linarith [hK x y,div_nonneg (sq_nonneg (x-y)) ht.le]

/-- A countable test for a one-sided growth bound. It is used on the
output law after the first evolution. -/
private def Rises (f : Profile) : Prop :=
  ∃ n : ℕ, ∀ x : ℚ, f x ≤ (n:ℝ) + |(x:ℝ)|/4

private theorem rises_meas : MeasurableSet {f | Rises f} := by
  simp only [Rises, ofPred_exists, ofPred_forall]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iInter fun x =>
    measurableSet_le (ContinuousMap.measurable_eval (x:ℝ)) measurable_const

private theorem rises_of_bound {f : Profile} {A : ℝ}
    (h : ∀ x : ℝ, f x ≤ A + |x|/4) : Rises f := by
  obtain ⟨n,hn⟩ := exists_nat_gt A
  exact ⟨n,fun x => (h x).trans (add_le_add hn.le le_rfl)⟩

private theorem Rises.coerc {f : Profile} (hf : Rises f) {K : ℝ → ℝ → ℝ}
    (hk : ParabolicUpper K) : Coercive K f := by
  obtain ⟨n,hn⟩ := hf
  have h (x : ℝ) : f x ≤ (n:ℝ) + |x|/4 :=
    Rat.denseRange_cast.induction_on (p := fun z : ℝ => f z ≤ (n:ℝ) + |z|/4)
      x (isClosed_le f.continuous (by fun_prop)) hn
  have hm : Mild (fun z => (n:ℝ) + |z|/4) :=
    ⟨n,fun z => (abs_of_nonneg (by positivity : 0 ≤ (n:ℝ) + |z|/4)).le⟩
  obtain ⟨M,hM⟩ := coercive hk hm
  exact ⟨M,fun x y => by linarith [hM x y,h x]⟩

private theorem fall_rises {f : Profile} (hf : PairBounds.Fall f) : Rises f := by
  obtain ⟨A,hA⟩ := hf.bound
  exact rises_of_bound (A := A) fun x => by linarith [hA x,abs_nonneg x]

private theorem evolved_rises {f g : Profile} {L : ℝ → ℝ → ℝ} (hf : PairBounds.Fall f)
    (hl : ParabolicUpper L) (hg : ∀ x, g x = ⨆ y : ℝ, f y + L x y) : Rises g := by
  obtain ⟨A,hA⟩ := hf.bound
  obtain ⟨B,hB⟩ := linear hl
  apply rises_of_bound (A := A+B)
  intro x
  rw [hg]
  exact ciSup_le fun y => by linarith [hA y,hB x y,abs_nonneg y]

/-- Compare both iterated suprema by testing individual values. The
continuity of the first transposed section lets the last endpoint range
over rationals while the intermediate point still ranges over all reals. -/
private theorem assoc {f g : Profile} {K L : ℝ → ℝ → ℝ}
    (hf : PairBounds.Fall f) (hk : ParabolicUpper K) (hl : ParabolicUpper L)
    (ck : Continuous (Function.uncurry K)) (hg : ∀ z, g z = ⨆ y : ℝ, f y + K z y)
    (x : ℝ) :
    (⨆ z : ℝ, g z + L x z) =
      ⨆ y : ℚ, f y + ⨆ z : ℝ, L x z + K z y := by
  let A := ⨆ z : ℝ, g z + L x z
  let D := fun y : ℚ => ⨆ z : ℝ, L x z + K z y
  let B := ⨆ y : ℚ, f y + D y
  have ha : BddAbove (range fun z => g z + L x z) :=
    ((evolved_rises hf hk hg).coerc hl.swap).boundedAbove x
  have hd (y : ℚ) : BddAbove (range fun z => L x z + K z y) := by
    obtain ⟨M,hM⟩ := hl.swap.linear x
    obtain ⟨N,hN⟩ := linear hk
    refine ⟨M + N + |(y:ℝ)|/4,?_⟩
    rintro _ ⟨z,rfl⟩
    have h : L x z + 2*(1+|z|) ≤ M := hM z
    linarith [hN z y,abs_nonneg z]
  have hu (y : ℚ) : f y + D y ≤ A := by
    rw [add_comm]
    apply (le_sub_iff_add_le).mp
    apply ciSup_le
    intro z
    have h₁ : f y + K z y ≤ g z := by
      rw [hg]
      exact le_ciSup ((hf.coercive_of_upper hk.swap).boundedAbove z) (y:ℝ)
    have h₂ : g z + L x z ≤ A := le_ciSup ha z
    linarith
  have hb : BddAbove (range fun y : ℚ => f y + D y) := ⟨A,by
    rintro _ ⟨y,rfl⟩
    exact hu y⟩
  change A = B
  refine le_antisymm (ciSup_le fun z => ?_) (ciSup_le hu)
  apply (le_sub_iff_add_le).mp
  have hc : Continuous fun y => f y + K z y :=
    f.continuous.add (ck.comp (continuous_const.prodMk continuous_id))
  rw [hg,sup_rational hc]
  apply ciSup_le
  intro y
  have h₁ : L x z + K z y ≤ D y := le_ciSup (hd y) z
  have h₂ : f y + D y ≤ B := le_ciSup hb y
  linarith

private theorem path_version {X : Type*} [MeasurableSpace X] (P : Measure X)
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

private theorem path_meas (K : Kernel → ℝ → ℝ → ℝ)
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

private theorem trial (hu : UpperLaw μ) (h : 0 < u) (hr : ∃ q : ℚ, u = (q:ℝ))
    (hf : ∀ᵐ f ∂(V : Measure Profile), Rises f) :
    Nonempty (UpperTrial V μ u) := by
  let K := fun (k : Kernel) x y => timeSlice h k y x
  have ck (k) : Continuous (Function.uncurry (K k)) :=
    (slice_cont h k).comp (continuous_snd.prodMk continuous_fst)
  let P := (V : Measure Profile).prod (μ : Measure Kernel)
  have ho : ∀ᵐ ω ∂P, Continuous (profileOut (K ω.2) ω.1) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hf,
      Measure.quasiMeasurePreserving_snd.ae (upper hu h hr)] with ω hw hk
    exact (hw.coerc hk.swap).output_continuous (ck ω.2) ω.1.continuous
  obtain ⟨Y,hY,he⟩ := path_version P (fun ω => profileOut (K ω.2) ω.1)
    (path_meas K ck (fun x y => slice_meas h y x)) ho
  refine ⟨⟨fun ω => -Y ω,hY.neg,?_⟩⟩
  filter_upwards [he] with ω hω x
  simp only [transposeAt,dite_eq_left h]
  exact congrArg Neg.neg (hω x)

private def read (f : Profile) : ℚ → ℝ := fun x => f x

private theorem read_embed : MeasurableEmbedding read := by
  have h : Measurable read := Measurable.of_eval fun x => ContinuousMap.measurable_eval (x:ℝ)
  apply h.measurableEmbedding
  intro f g he
  ext x
  exact Rat.denseRange_cast.induction_on (p := fun z : ℝ => f z = g z) x
    (isClosed_eq f.continuous g.continuous) (fun q => congrFun he q)

private def act (p : Profile × SectionArray) : ℚ → ℝ :=
  fun x => ⨆ y : ℚ, p.1 y + p.2 (x,y)

private theorem act_meas : Measurable act :=
  Measurable.of_eval fun x => Measurable.iSup fun y =>
    ((ContinuousMap.measurable_eval (y:ℝ)).comp measurable_fst).add
      ((measurable_pi_apply (x,y)).comp measurable_snd)

private def out (a : UpperTrial V μ u) (p : LocalSample) : Profile := -a.U p

private theorem out_meas (a : UpperTrial V μ u) : Measurable (out a) := a.meas.neg

private theorem out_eq (a : UpperTrial V μ u) (h : 0 < u) :
    ∀ᵐ p ∂((V : Measure Profile).prod (μ : Measure Kernel)), ∀ x,
      out a p x = ⨆ y : ℝ, p.1 y + timeSlice h p.2 x y := by
  filter_upwards [a.eq] with p hp x
  change -(a.U p x) = _
  rw [hp,neg_neg]
  simp only [transposeAt,dite_eq_left h,timeSlice]

private def outputLaw (a : UpperTrial V μ u) : ProfileLaw := (V.prod μ).map (out a)

private theorem out_preserving (a : UpperTrial V μ u) :
    MeasurePreserving (out a) ((V : Measure Profile).prod (μ : Measure Kernel))
      (outputLaw a : Measure Profile) :=
  ⟨out_meas a,by rw [outputLaw,ProbabilityMeasure.toMeasure_map]; rfl⟩

private theorem read_output (a : UpperTrial V μ u) (h : 0 < u) :
    (outputLaw a : Measure Profile).map read =
      ((V : Measure Profile).prod ((μ : Measure Kernel).map (sectionArray h))).map act := by
  have hm := (MeasurePreserving.id (V : Measure Profile)).prod
    (show MeasurePreserving (sectionArray h) (μ : Measure Kernel)
      ((μ : Measure Kernel).map (sectionArray h)) from ⟨measurable_sectionArray h,rfl⟩)
  rw [← (out_preserving a).map_eq,← hm.map_eq,
    Measure.map_map read_embed.measurable (out_meas a),Measure.map_map act_meas hm.measurable]
  apply Measure.map_congr
  filter_upwards [out_eq a h] with p hp
  funext x
  change out a p x = ⨆ y : ℚ, p.1 y + timeSlice h p.2 x y
  rw [hp]
  exact sup_rational (g := fun y => p.1 y + timeSlice h p.2 x y)
    (p.1.continuous.add ((slice_cont h p.2).comp (continuous_const.prodMk continuous_id)))

/-- Evaluate the two stages on the product of the barrier law and
two independent kernel laws. Reassociating the factors produces the
product section array independently of the input. -/
private theorem read_steps (hμ : UpperLaw μ) (hv : ∀ᵐ f ∂(V : Measure Profile), PairBounds.Fall f)
    (h : 0 < u) (hδ : 0 < δ) (hr : ∃ q : ℚ, u = (q:ℝ)) (hrδ : ∃ q : ℚ, δ = (q:ℝ))
    (a : UpperTrial V μ u) (b : UpperTrial (outputLaw a) μ δ) :
    (outputLaw b : Measure Profile).map read =
      ((V : Measure Profile).prod (((μ : Measure Kernel).prod (μ : Measure Kernel)).map
        (productArray h hδ))).map act := by
  let M := (μ : Measure Kernel).prod (μ : Measure Kernel)
  have hm := ((MeasurePreserving.id (V : Measure Profile)).prod
    (show MeasurePreserving (productArray h hδ) M (M.map (productArray h hδ)) from
      ⟨measurable_productArray h hδ,rfl⟩)).comp
        (measurePreserving_prodAssoc (V : Measure Profile) (μ : Measure Kernel) (μ : Measure Kernel))
  have hs := (out_preserving a).prod (MeasurePreserving.id (μ : Measure Kernel))
  have ho := (out_preserving b).comp hs
  rw [← ho.map_eq,← hm.map_eq,
    Measure.map_map read_embed.measurable ho.measurable,Measure.map_map act_meas hm.measurable]
  apply Measure.map_congr
  filter_upwards [hs.quasiMeasurePreserving.ae (out_eq b hδ),
    Measure.quasiMeasurePreserving_fst.ae (out_eq a h),
    Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae hv),
    Measure.quasiMeasurePreserving_fst.ae
      (Measure.quasiMeasurePreserving_snd.ae (upper hμ h hr)),
    Measure.quasiMeasurePreserving_snd.ae (upper hμ hδ hrδ)] with p hb ha hf hk hl
  funext x
  exact (hb x).trans (assoc (g := out a p.1) hf hk hl (slice_cont h p.1.2) ha x)

private theorem agreement (hμ : UpperLaw μ) (hv : ∀ᵐ f ∂(V : Measure Profile), PairBounds.Fall f)
    (hs : SectionSemigroup μ)
    (h : 0 < u) (hδ : 0 < δ) (hr : ∃ q : ℚ, u = (q:ℝ)) (hrδ : ∃ q : ℚ, δ = (q:ℝ))
    (a : UpperTrial V μ u) {Y : ProfileLaw} (he : outputLaw a = Y)
    (b : UpperTrial Y μ δ) (c : UpperTrial V μ (u+δ)) :
    (outputLaw b : Measure Profile) = (outputLaw c : Measure Profile) := by
  subst Y
  apply read_embed.map_injective
  rw [read_steps hμ hv h hδ hr hrδ a b,read_output c (add_pos h hδ),hs u δ h hδ hr hrδ]

private theorem stage (hμ : UpperLaw μ) (hv : ∀ᵐ f ∂(V : Measure Profile), PairBounds.Fall f)
    (u : ℝ) : ∃ N : ProfileLaw, (u = 0 → N = V) ∧
      (∀ᵐ f ∂(N : Measure Profile), Rises f) ∧
      (0 < u → (∃ q : ℚ, u = (q:ℝ)) → ∃ a : UpperTrial V μ u, outputLaw a = N) := by
  have hrise := hv.mono fun _ hf => fall_rises hf
  by_cases ht : 0 < u ∧ ∃ q : ℚ, u = (q:ℝ)
  · obtain ⟨a⟩ := trial hμ ht.1 ht.2 hrise
    refine ⟨outputLaw a,fun h => (ht.1.ne' h).elim,?_,fun _ _ => ⟨a,rfl⟩⟩
    rw [← (out_preserving a).map_eq]
    apply (ae_map_iff (out_meas a).aemeasurable rises_meas).mpr
    filter_upwards [out_eq a ht.1, Measure.quasiMeasurePreserving_fst.ae hv,
      Measure.quasiMeasurePreserving_snd.ae (upper hμ ht.1 ht.2)] with p he hf hk
    exact evolved_rises hf hk he
  · exact ⟨V,fun _ => rfl,hrise,fun h hr => (ht ⟨h,hr⟩).elim⟩

private theorem iterated (hμ : UpperLaw μ) (hv : ∀ᵐ f ∂(V : Measure Profile), PairBounds.Fall f)
    (hs : SectionSemigroup μ)
    (h : 0 ≤ u) (hδ : 0 < δ) (hr : ∃ q : ℚ, u = (q:ℝ)) (hrδ : ∃ q : ℚ, δ = (q:ℝ))
    {Y : ProfileLaw} (hz : u = 0 → Y = V)
    (he : 0 < u → (∃ q : ℚ, u = (q:ℝ)) → ∃ a : UpperTrial V μ u, outputLaw a = Y)
    (b : UpperTrial Y μ δ) (c : UpperTrial V μ (u+δ)) :
    MeasurePreserving (out b) ((Y : Measure Profile).prod (μ : Measure Kernel))
      (outputLaw c : Measure Profile) := by
  rcases h.eq_or_lt with h0|hp
  · have heq := hz h0.symm
    subst Y
    subst u
    revert c
    rw [zero_add]
    intro c
    rw [← (out_preserving c).map_eq]
    exact ⟨out_meas b, Measure.map_congr (by
      filter_upwards [out_eq b hδ,out_eq c hδ] with p hb hc
      ext x
      rw [hb,hc])⟩
  · obtain ⟨a,ha⟩ := he hp hr
    rw [← agreement hμ hv hs hp hδ hr hrδ a ha b c]
    exact out_preserving b

end BarrierOrbit

open BarrierOrbit in
/-- Positive rational time laws are the single-section outputs. Separate
one-step outputs from these laws have the same distributions by the exact
section semigroup. Outside the nonnegative rational times no orbit
condition is imposed. -/
theorem barrierOrbit_exists {W V : ProfileLaw} {μ : Law} (hw : TwoSided W)
    (hu : UpperLaw μ) (hd : DominatedBarrier W V) (hs : SectionSemigroup μ) :
    Nonempty (BarrierOrbit V μ) := by
  obtain ⟨c,hc⟩ := PairBounds.barrier hw hd
  have hv : ∀ᵐ f ∂(V : Measure Profile), PairBounds.Fall f := hc.mono fun _ h => h.2
  choose N hN using stage hu hv
  refine ⟨⟨N,(hN 0).1 rfl,?_⟩⟩
  intro u δ h hδ hr hrδ
  have hsum : ∃ q : ℚ, u+δ = (q:ℝ) := by
    obtain ⟨r,he⟩ := hr
    obtain ⟨s,hs'⟩ := hrδ
    exact ⟨r+s,by rw [Rat.cast_add,he,hs']⟩
  obtain ⟨a,ha⟩ := (hN (u+δ)).2.2 (add_pos_of_nonneg_of_pos h hδ) hsum
  obtain ⟨b⟩ := trial hu hδ hrδ (hN u).2.1
  refine ⟨b,?_,?_⟩
  · rw [← ha]
    exact iterated hu hv hs h hδ hr hrδ (hN u).1 (hN u).2.2 b a
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hN u).2.1,
      Measure.quasiMeasurePreserving_snd.ae (upper hu hδ hrδ)] with p hf hk x
    exact (hf.coerc hk.swap).boundedAbove x

end KSZ

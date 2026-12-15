import KSZ.WalkCLT
import KSZ.WalkBlocks
import KSZ.WalkMoment
import KSZ.WalkTight
import KSZ.WalkRecover
import KSZ.BrownianIncrements
import KSZ.ApproximateLaw
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.DiracProba

/-!
# The stationary walk invariance principle

We first identify the law of increments on disjoint intervals, using
the exact rounded grid and a scalar central limit theorem. Moving
evaluation is continuous in the compact-open topology. Fourth-moment
tightness then identifies the limit on the whole real line.
-/
open MeasureTheory ProbabilityTheory Filter Topology
noncomputable section
namespace KSZ.Model.Stationary

attribute [local instance] diff_probability
variable {b : Boundary} {r : Rule} {P W : ProfileLaw} {φ : ℕ → ℕ}
  {ι : Type} [Fintype ι]

private def readBlocks (d : ι → ℝ × ℝ) (f : Profile) (i : ι) :=
  f (d i).2 - f (d i).1

private theorem moving_blocks {d : ℕ → ι → ℝ × ℝ} {a : ι → ℝ × ℝ}
    {ν : ℕ → ProfileLaw} (hd : Tendsto d atTop (𝓝 a)) (hw : Tendsto ν atTop (𝓝 P)) :
    Tendsto (fun n => (ν n).map (readBlocks (d n))) atTop (𝓝 (P.map (readBlocks a))) := by
  let F := fun p : (ι → ℝ × ℝ) × Profile => readBlocks p.1 p.2
  have hf : Continuous F := by
    apply continuous_pi
    intro i
    have h : Continuous (fun p : (ι → ℝ × ℝ) × Profile => p.1 i) := by fun_prop
    exact (continuous_snd.eval h.snd).sub (continuous_snd.eval h.fst)
  have eq (x : ι → ℝ × ℝ) (Q : ProfileLaw) :
      ((diracProba x).prod Q).map F = Q.map (readBlocks x) := by
    apply Subtype.ext
    change (((Measure.dirac x).prod (Q : Measure Profile)).map F) = _
    have hmk : Measurable (Prod.mk x : Profile → (ι → ℝ × ℝ) × Profile) :=
      measurable_const.prodMk measurable_id
    rw [Measure.dirac_prod, Measure.map_map hf.measurable hmk]
    rfl
  have hprod : Tendsto (fun k => (diracProba (d k)).prod (ν k)) atTop
      (𝓝 ((diracProba a).prod P)) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
      ((continuous_diracProba.continuousAt.tendsto.comp hd).prodMk_nhds hw)
  simpa only [eq] using ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hprod hf

theorem walk_blocks_limit (h : b.PC r) (hw : TwoSided W) (hφ : StrictMono φ)
    (hp : Tendsto (walkLaw b (b.pcScales h) ∘ φ) atTop (𝓝 P))
    (x y : ι → ℝ) (hxy : ∀ i, x i < y i)
    (hd : ∀ i j, i ≠ j → y i ≤ x j ∨ y j ≤ x i) :
    (P : Measure Profile).map (fun f i => f (y i) - f (x i)) =
    (W : Measure Profile).map (fun f i => f (y i) - f (x i)) := by
  let c := b.pcScales h
  let z := fun n t => coord c n 0 (ri c n 0 t)
  let d := fun n i => (z n (x i),z n (y i))
  let a := fun i => (x i, y i)
  let I := walkLaw b c
  let M := fun n i => (I n).map (fun f : Profile => readBlocks (d n) f i)
  let G := fun i => W.map (fun f : Profile => readBlocks a f i)
  have hm : Tendsto M atTop (𝓝 G) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have he : G i = ⟨gaussianReal 0 (2*(y i-x i)).toNNReal,inferInstance⟩ := by
      apply Subtype.ext
      have hy := (hw.increment_law (x i) (y i)).map_eq
      rw [abs_of_pos (sub_pos.mpr (hxy i))] at hy
      exact hy
    rw [he]
    exact increment_clt h (hxy i)
  have ht : Tendsto (d ∘ φ) atTop (𝓝 a) := tendsto_pi_nhds.mpr fun i =>
    (coord_lim c hφ.tendsto_atTop 0 (x i)).prodMk_nhds (coord_lim c hφ.tendsto_atTop 0 (y i))
  have hlim := moving_blocks ht hp
  have hprod : Tendsto (fun n => ProbabilityMeasure.pi (M (φ n))) atTop
      (𝓝 (ProbabilityMeasure.pi G)) :=
    ProbabilityMeasure.continuous_pi.continuousAt.tendsto.comp (hm.comp hφ.tendsto_atTop)
  have he : P.map (readBlocks a) = ProbabilityMeasure.pi G := by
    refine tendsto_nhds_unique_of_eventuallyEq hlim hprod ?_
    filter_upwards with n
    apply Subtype.ext
    exact (iIndepFun_iff_map_fun_eq_pi_map (fun i =>
      ((ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)).aemeasurable)).mp
      (rounded_independent b c (φ n) x y hxy hd)
  have hw' : W.map (readBlocks a) = ProbabilityMeasure.pi G := by
    apply Subtype.ext
    exact (iIndepFun_iff_map_fun_eq_pi_map (fun i =>
      ((ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)).aemeasurable)).mp
      (hw.increments x y (fun i => (hxy i).le) hd)
  exact congrArg ProbabilityMeasure.toMeasure (he.trans hw'.symm)

theorem donsker (h : b.PC r) (hw : TwoSided W) :
    Tendsto (walkLaw b (b.pcScales h)) atTop (𝓝 W) := by
  let c := b.pcScales h
  let I := walkLaw b c
  have hz (n : ℕ) : ∀ᵐ f ∂(I n : Measure Profile), f 0 = 0 := by
    rw [← (walk_law b c n).map_eq]
    have he : MeasurableSet {f : Profile | ¬ f 0 = 0} :=
      (isClosed_eq (continuous_eval_const _) continuous_const).measurableSet.compl
    rw [ae_iff,Measure.map_apply (walk_meas c n) he]
    simp [walk_zero]
  have hm : c.mx - c.my = ∫ z, z ∂b.diffLaw := (diff_mean b).symm
  have ht := profileTight hz (walk_moment b c hm)
  have ht' : IsTightMeasureSet {((p : ProfileLaw) : Measure Profile) | p ∈ Set.range I} := by
    refine ht.subset ?_
    rintro _ ⟨q,⟨n,rfl⟩,rfl⟩
    exact ⟨n,rfl⟩
  have hc := isCompact_closure_of_isTightMeasureSet (S := Set.range I) ht'
  refine hc.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun n => subset_closure (Set.mem_range_self n)) ?_
  intro P _ hP
  obtain ⟨φ,hφ,hL⟩ := hP.tendsto_subseq
  have hp : ∀ᵐ f ∂(P : Measure Profile), f 0 = 0 := by
    let V : Set Profile := {f | f 0 ≠ 0}
    have ho : IsOpen V := isClosed_eq (continuous_eval_const (0:ℝ)) continuous_const |>.isOpen_compl
    refine ae_iff.mpr (nonpos_iff_eq_zero.mp
      ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto hL ho).trans ?_))
    refine (liminf_le_limsup).trans (limsup_le_of_le (h := ?_))
    filter_upwards with n
    exact (ae_iff.mp (hz (φ n))).le
  have hW : ∀ᵐ f ∂(W : Measure Profile), f 0 = 0 := by
    simpa using hw.1.eval_zero_ae_eq_zero
  exact profile_eq_of_increments hp hW (fun _ _ => walk_blocks_limit h hw hφ hL)

end KSZ.Model.Stationary

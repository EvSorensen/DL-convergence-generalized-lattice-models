import KSZ.WalkCLTReindex
import Mathlib.Probability.CentralLimitTheorem

/-!
# Gaussian limit of a rounded stationary walk increment

Apply the scalar central limit theorem to the reindexed input, then
multiply by the deterministic scale at the rounded length. The
normalization of the KSZ scales gives variance exactly twice the
length of the limiting interval.
-/

open Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace KSZ.Model.Stationary

attribute [local instance] diff_probability

/-- Central limit theorem for the i.i.d. input normalized by the
square root of the number of stations. -/
theorem cltSum_limit (b : Boundary) :
    TendstoInDistribution (cltSum b) atTop id
      (fun _ => iid ℕ b.diffLaw) (gaussianReal 0 b.S.toNNReal) := by
  let X (k : ℕ) (w : ℕ → ℝ) := w k
  let P := iid ℕ b.diffLaw
  have hl (k : ℕ) : MeasurePreserving (X k) P b.diffLaw :=
    ⟨measurable_pi_apply k, Measure.infinitePi_map_eval (fun _ : ℕ => b.diffLaw) k⟩
  have hi : iIndepFun X P :=
    iIndepFun_infinitePi (P := fun _ : ℕ => b.diffLaw)
      (X := fun _ => (id : ℝ → ℝ)) (fun _ => measurable_id)
  have hd (k : ℕ) : IdentDistrib (X k) (X 0) P P :=
    ⟨(hl k).aemeasurable, (hl 0).aemeasurable, (hl k).map_eq.trans (hl 0).map_eq.symm⟩
  have hp : MemLp (X 0) 2 P := (diff_second b).comp_measurePreserving (hl 0)
  have hv : variance (X 0) P = b.S :=
    ((hl 0).variance_fun_comp measurable_id.aemeasurable).trans (diff_variance b)
  have hm : (∫ w, X 0 w ∂P) = meanOf b.μ - meanOf b.ν := by
    rw [← diff_mean, ← (hl 0).map_eq, integral_map (hl 0).aemeasurable
      (show Measurable (fun a : ℝ => a) from measurable_id).aestronglyMeasurable]
  have hy : HasLaw id (gaussianReal 0 (variance (X 0) P).toNNReal)
      (gaussianReal 0 b.S.toNNReal) := by
    rw [hv]
    exact ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have ht := tendstoInDistribution_inv_sqrt_mul_sum_sub hy hp hi hd
  rw [hm] at ht
  exact ht

private theorem rescale_gaussian (b : Boundary) {d : ℝ} (hd : 0 ≤ d) :
    (gaussianReal 0 b.S.toNNReal).map (fun z => Real.sqrt (2*d/b.S) * z) =
      gaussianReal 0 (2*d).toNNReal := by
  have hs := b.S_pos
  rw [gaussianReal_map_const_mul, mul_zero]
  congr 1
  ext
  simp only [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ hs.le,
    Real.coe_toNNReal (2*d) (by positivity), Real.sq_sqrt (by positivity : 0 ≤ 2*d/b.S)]
  exact div_mul_cancel₀ _ hs.ne'

/-- The rounded increments of the interpolated stationary walk converge
in law to the corresponding increments of variance-two Brownian motion. -/
theorem increment_clt {b : Boundary} {r : Rule} (h : b.PC r)
    {x y : ℝ} (hxy : x < y) :
    let c := b.pcScales h
    Tendsto (fun n => (walkLaw b c n).map (fun f : Profile =>
        f (coord c n 0 (ri c n 0 y)) - f (coord c n 0 (ri c n 0 x)))) atTop
      (𝓝 (⟨gaussianReal 0 (2*(y-x)).toNNReal, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  let c := b.pcScales h
  let m := steps c x y
  let P := iid ℕ b.diffLaw
  let G := gaussianReal 0 b.S.toNNReal
  let a := fun n => Real.sqrt (m n) / vertical c n
  let A := Real.sqrt (2 * (y - x) / b.S)
  have hm : Tendsto m atTop atTop := steps_tendsto c hxy
  have ha : Tendsto a atTop (𝓝 A) := steps_factor h hxy.le
  have hX : TendstoInDistribution (fun n => cltSum b (m n)) atTop id (fun _ => P) G :=
    ⟨fun n => (cltSum_meas b (m n)).aemeasurable, measurable_id.aemeasurable,
      (cltSum_limit b).tendsto.comp hm⟩
  have hY : TendstoInMeasure P (fun n _ => a n) atTop (fun _ => A) :=
    tendstoInMeasure_of_tendsto_ae (fun _ => measurable_const.aestronglyMeasurable)
      (ae_of_all _ fun _ => ha)
  have hlim := (hX.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun z : ℝ × ℝ => z.2 * z.1) (continuous_snd.mul continuous_fst) hY
    (fun _ => measurable_const.aemeasurable)).tendsto
  have he : (⟨G.map (fun z => A * z), inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨gaussianReal 0 (2*(y-x)).toNNReal, inferInstance⟩ :=
    Subtype.ext (rescale_gaussian b (sub_nonneg.mpr hxy.le))
  dsimp only
  rw [← he]
  refine hlim.congr' (Eventually.of_forall fun n => ?_)
  exact Subtype.ext (increment_reindex h hxy.le n)

end KSZ.Model.Stationary

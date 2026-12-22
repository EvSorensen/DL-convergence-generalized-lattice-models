import KSZ.Work.END04

/-!
# Short-step comparison from the exponential kernel limit

Only ordinary weak convergence of one explicit symmetric model is used
here. Obtain local copies and Brownian evolution for the reference by
applying the candidate estimates to this model. This avoids the graph
limit on the time diagonal.
-/

open MeasureTheory Filter Topology KSZ.Work KSZ.Model
open scoped NNReal
noncomputable section
namespace KSZ.Unconditional

open KSZ.Model.Exponential

def ExponentialLimit (ν : Law) : Prop :=
  Tendsto (laws rule (boundary.pcScales pc) Environment.iidUniform) atTop (𝓝 ν)

theorem symmetric_limit {ν : Law} (h : ExponentialLimit ν) : SymmetricModelLimit ν :=
  ⟨boundary,rule,Environment.iidUniform,pc,symmetric,h⟩

variable {S : IN02.SheetLaw} (dov : IN02.Source S)
  (hL : ExponentialLimit (REF01.DL dov)) {W : ProfileLaw} {μ : Law}

include hL in
theorem reference_balance (hw : TwoSided W) : ReferenceBalance W (REF01.DL dov) :=
  ((symmetric_limit hL).adjoint (REF02.square dov)).balance W hw

include hL in
theorem reference_inputs : ReferenceInputs (REF01.DL dov) :=
  ⟨(REF01.reference dov).2.2.2.2.1.semigroup (REF01.reference dov).1
    (REF01.reference dov).2.2.2.1, fun _ => reference_balance dov hL⟩

include hL in
theorem reference_copies : SectionCopies.T4 (REF01.DL dov) := by
  obtain ⟨C,d,hC,hd,h⟩ := END02.compactSharp LAT16.rains_ejs pc Environment.iidUniform
  exact CMP03.copies (φ := id) pc hC hd h tendsto_id hL

include hL in
theorem reference_evolution (hw : TwoSided W) : REF06.BrownianEvolution W (REF01.DL dov) :=
  CMP06.evolution (φ := id) LAT16.rains_ejs pc
    (LAT90.vertexSharp LAT16.rains_ejs pc Environment.iidUniform) strictMono_id hL hw

variable {q : Rule} {s : Scales} {e : Environment} {M c : ℝ} {φ : ℕ → ℕ}
    (hg : CMP07.GridBoxes q s e M c) (hM : 0 < M) (hc : 0 < c)
    (hφ : StrictMono φ) (hl : Tendsto (laws q s e ∘ φ) atTop (𝓝 μ))

include hL hg hM hc hφ hl in
private theorem finite_steps (hs : SectionCopies.T4 μ) (hw : TwoSided W)
    (he : REF06.BrownianEvolution W μ) :
    ∃ r K : ℝ, 0 < r ∧ 1 ≤ K ∧ CMP13.Both W μ (REF01.DL dov) r K := by
  have ht := translationInvariant q s e hφ hl
  have ht' := (REF01.reference dov).1
  obtain ⟨A,b,hA,hb,H,H'⟩ := CMP07.comparison hg hM hc hφ hl dov hw 5
  obtain ⟨r,C,E⟩ := CMP08.estimates hw ht hs hA hb H
  obtain ⟨r',C',E'⟩ := CMP08.estimates hw ht' (reference_copies dov hL) hA hb H'
  have hmin := lt_min E.rate E'.rate
  have hmax := E.size.trans (le_max_left C C')
  obtain ⟨a,K,ha,hK,f⟩ := CMP11.control hA hb hmin hmax
  exact ⟨a,K,ha,hK,CMP13.both
    (CMP13.finite (f hw he ht H (E.weaken hmin (min_le_left _ _) (le_max_left _ _))))
    (CMP13.finite (f hw (reference_evolution dov hL hw) ht' H'
      (E'.weaken hmin (min_le_right _ _) (le_max_right _ _))))⟩

include hL in
private theorem clock (hw : TwoSided W) (D : Test W) (N : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ (O : BarrierOrbit D.L (REF01.DL dov)) (j : ℕ), j ≤ m^36 →
      CMP15.Local W (O.law (D.clock m j)) m N := by
  have flip := REF07.flip_of_convergence (φ := id) tendsto_id hL
  have heq := (reference_balance dov hL hw).transpose hw (REF01.reference dov).1
    flip (REF02.upper dov)
  obtain ⟨C,M,k,hk,h⟩ := CMP15.transfer hw D.domL heq (REF02.uniform dov) D.positive
  filter_upwards [eventually_gt_atTop (0 : ℕ), (CMP15.width_tendsto D.positive).eventually h,
    CMP15.width_estimates D.positive hk C M N] with m hm htr hsize O j hj x
  exact ⟨_,_,htr O _ (D.clock_nonneg hm j) (CMP14.clock_le D hm hj) (D.clock_rat _ _) x,
    hsize.2.1,hsize.2.2⟩

include hL hg hM hc hφ hl in
private theorem regular (hw : TwoSided W) (he : REF06.BrownianEvolution W μ)
    (D : Test W) : CMP17.Uniform D μ (REF01.DL dov) := by
  intro σ ε hs
  obtain ⟨A,b,hA,hb,H,H'⟩ := CMP07.comparison hg hM hc hφ hl dov hw 1
  have hbal := reference_balance dov hL hw
  filter_upwards [clock dov hL hw D 1200, clock dov hL hw D 24,
    CMP16.local_tests hw H hA hb D, CMP16.local_tests hw H' hA hb D, D.duration_small,
    CMP14.comparison hg hM hc hφ hl dov hw D ε hs]
    with m hn hl' h₁ h₂ hm hext O Q j hj t u d C hd hp
  have specialize (n : ℕ) (h : CMP15.Local W (O.law (D.clock m j)) m n) :
      CMP15.Local W d.L m n := hd.left.symm ▸ h
  have hloc := specialize 1200 (hn O j hj.le)
  obtain ⟨ht,hu⟩ := hext O Q j hj t u d hd hp
  exact ⟨CMP15.Local.lower (specialize 24 (hl' O j hj.le)),
    ht.regularity (h₁ hp hloc t (CMP13.forward he hm.1 t)),
    hu.regularity (h₂ hp hloc u (hbal.forward hw hm.1 (D.duration_rat m) u))⟩

include hL hg hM hc hφ hl in
theorem comparison (hs : SectionCopies.T4 μ) (hw : TwoSided W)
    (he : REF06.BrownianEvolution W μ) : BarrierInputs μ (REF01.DL dov) := by
  obtain ⟨r,K,hr,hK,hf⟩ := finite_steps dov hL hg hM hc hφ hl hs hw he
  intro V hv D
  obtain rfl := CMP90.twoSided_unique hv hw
  exact CMP90.estimates hr hK hf (regular dov hL hg hM hc hφ hl hv he D)

end KSZ.Unconditional

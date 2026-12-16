import KSZ.Conclusion
import KSZ.Work.CMP13
import KSZ.Work.CMP17

/-!
# Barrier estimates at subsequential limits (§§6.2–6.5)

Choose the radius and moment constant before the Brownian law and test.
For each test and smoothing, intersect the two eventual estimates before
selecting the cut and either trial version. The lower transfer is part of
the regularity conclusion of CMP-17.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
noncomputable section
namespace KSZ.Work.CMP90

/-- The Brownian profile is pinned at zero and the joint laws of its disjoint
increments are products of the prescribed centered Gaussians. -/
theorem twoSided_unique {W W' : ProfileLaw} (hw : TwoSided W) (hw' : TwoSided W') : W = W' := by
  refine Model.Stationary.profile_eq_of_increments ?_ ?_ ?_
  · simpa using hw.1.eval_zero_ae_eq_zero
  · simpa using hw'.1.eval_zero_ae_eq_zero
  intro ι _ x y hxy hd
  let D (i : ι) (f : Profile) := f (y i) - f (x i)
  have hm (i : ι) : Measurable (D i) :=
    (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  have joint {V : ProfileLaw} (hv : TwoSided V) :
      (V : Measure Profile).map (fun f i => D i f) =
        Measure.pi (fun i => (V : Measure Profile).map (D i)) :=
    (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hm i).aemeasurable)).mp
      (hv.increments x y (fun i => (hxy i).le) hd)
  refine (joint hw).trans (Eq.trans ?_ (joint hw').symm)
  exact congrArg Measure.pi (funext fun i =>
    (hw.increment_law (x i) (y i)).map_eq.trans (hw'.increment_law (x i) (y i)).map_eq.symm)

variable {W : ProfileLaw} {μ ν : Law}

/-- A single choice of constants works for every admissible smoothing.
The finite data and the three path estimates refer to the same window. -/
theorem estimates {r K : ℝ} (hr : 0 < r) (hK : 1 ≤ K) (hf : CMP13.Both W μ ν r K)
    {D : Test W} (hreg : CMP17.Uniform D μ ν) : D.ProbabilityEstimates μ ν := by
  intro O Q σ ε C _ hs _ _
  refine ⟨r, K, hr, zero_le_one.trans hK, ?_⟩
  filter_upwards [hf D, hreg σ ε hs] with m hfinite hpath j hj t u d hcut hp
  obtain ⟨hL, ht, hu⟩ := hpath O Q j hj t u d hcut hp
  exact ⟨hL, ht, hu, hfinite hp t u⟩

variable {q : Model.Rule} {s : Model.Scales} {e : Model.Environment}
  {M c : ℝ} {φ : ℕ → ℕ} {S : IN02.SheetLaw}

/-- Translation invariance follows from the lattice limit. At zero drift,
the forward law for every trial version follows from the same evolution
used for the finite-data comparison. -/
theorem uniform (hg : CMP07.GridBoxes q s e M c) (hM : 0 < M) (hc : 0 < c)
    (hφ : StrictMono φ) (hl : Tendsto (Model.laws q s e ∘ φ) atTop (𝓝 μ))
    (hs : SectionCopies.T4 μ) (dov : IN02.Source S) (dv : IN03.Source (REF01.DL dov))
    (hw : TwoSided W) (he : REF06.BrownianEvolution W μ) :
    ∃ r K : ℝ, 0 < r ∧ 1 ≤ K ∧ ∀ V : ProfileLaw, TwoSided V →
      CMP13.Both V μ (REF01.DL dov) r K ∧ ∀ D : Test V, CMP17.Uniform D μ (REF01.DL dov) := by
  have ht := Model.translationInvariant q s e hφ hl
  obtain ⟨r, K, hr, hK, hf⟩ := CMP13.comparison hg hM hc hφ hl ht hs dov dv hw he
  have hforward : ForwardEquilibrium W μ := fun _ h _ t => CMP13.forward he h t
  refine ⟨r, K, hr, hK, ?_⟩
  intro V hv
  obtain rfl := twoSided_unique hv hw
  exact ⟨hf, CMP17.comparison hg hM hc hφ hl dov dv hw hforward⟩

/-- All the short-time estimates for a single candidate law. -/
theorem barrierInputs (hg : CMP07.GridBoxes q s e M c) (hM : 0 < M) (hc : 0 < c)
    (hφ : StrictMono φ) (hl : Tendsto (Model.laws q s e ∘ φ) atTop (𝓝 μ))
    (hs : SectionCopies.T4 μ) (dov : IN02.Source S) (dv : IN03.Source (REF01.DL dov))
    (hw : TwoSided W) (he : REF06.BrownianEvolution W μ) :
    BarrierInputs μ (REF01.DL dov) := by
  obtain ⟨r, K, hr, hK, H⟩ := uniform hg hM hc hφ hl hs dov dv hw he
  intro V hv D
  obtain ⟨hf, hreg⟩ := H V hv
  exact estimates hr hK hf (hreg D)

/-- The estimates argument of `Model.kszConvergence`. A single Brownian
law suffices for each limit, with no prescribed realization. -/
theorem subsequential (hg : CMP07.GridBoxes q s e M c) (hM : 0 < M) (hc : 0 < c)
    (dov : IN02.Source S) (dv : IN03.Source (REF01.DL dov))
    (copies : ∀ {μ : Law} {φ : ℕ → ℕ}, StrictMono φ →
      Tendsto (Model.laws q s e ∘ φ) atTop (𝓝 μ) → SectionCopies.T4 μ)
    (evolution : ∀ {μ : Law} {φ : ℕ → ℕ}, StrictMono φ →
      Tendsto (Model.laws q s e ∘ φ) atTop (𝓝 μ) →
        ∃ W : ProfileLaw, TwoSided W ∧ REF06.BrownianEvolution W μ) :
    ∀ μ : Law, (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (Model.laws q s e ∘ φ) atTop (𝓝 μ)) →
      BarrierInputs μ (REF01.DL dov) := by
  rintro μ ⟨φ, hφ, hl⟩
  obtain ⟨W, hw, he⟩ := evolution hφ hl
  exact barrierInputs hg hM hc hφ hl (copies hφ hl) dov dv hw he

end KSZ.Work.CMP90

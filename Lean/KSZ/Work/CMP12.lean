import KSZ.Work.CMP11

/-!
# The three-site drift cycle (§6.2)

A single coupling serves the three centers at 0, 4R and 8R. The first
copy is independent of the joint reading at the other two centers. Those
two copies are themselves independent. The moment estimate for the actual
product only uses the three marginal tails.

The dyadic handoff uses exactly the law and constants of the mean and
two-site cycle. The remaining nested-radius argument is provided by CMP-09.
-/

open MeasureTheory ProbabilityTheory Filter Topology
noncomputable section
namespace KSZ.Work.CMP12
open KSZ.SectionCopies KSZ.Work.CMP08 KSZ.Work.CMP11

variable {W : ProfileLaw} {μ : Law} {A b r C R p q u : ℝ}

/-- The outside drift is p. The two interior drifts q and u give
the ordered corners (p,q), (q,u), (u,p), with no distinctness conditions. -/
theorem triple (H : Control W μ A b r C) (h : Duration) (hR : 1 ≤ R)
    (hp : |p| < r) (hq : |q| < r) (hu : |u| < r) :
    TripleExperiment R C (slopeError R r C) (siteLaw W μ h hR) p q u := by
  let L := 4*R
  have hL : 0 < L := by unfold L; linarith
  have hs : R ≤ L := by unfold L; linarith
  have hxy : 0 + 2*R < L := by unfold L; linarith
  have hyz : L + 2*R < 2*L := by unfold L; linarith
  have hg : LipschitzWith 5 (CMP11.drift L p q u) :=
    drift_lip (hp.le.trans H.small) (hq.le.trans H.small) (hu.le.trans H.small)
  let F : Finset ℝ := {0,L,2*L}
  obtain ⟨Ω, m, P, ε, S, hv⟩ := H.sites h hR F hg
  have hx : 0 ∈ F := by simp [F]
  have hy : L ∈ F := by simp [F]
  have hz : 2*L ∈ F := by simp [F]
  let X := site S hR hg
  refine ⟨Profile × Ω, inferInstance, (W : Measure Profile).prod (P : Measure Ω),
    inferInstance, X 0, X L, X (2*L), hv 0 hx p q hp hq (matches_zero hs),
    hv L hy q u hq hu (matches_one hs), hv (2*L) hz u p hu hp (matches_two hs),
    copy_indep_pair H.brownian S hR _ hx hy hz hxy hyz,
    copy_indep H.brownian S hR _ hy hz hyz,
    site_tilt H S hR hL hg, ?_⟩
  exact H.factors.triple _ _ _ _ p q u (true_tail H S hR hg 0)
    (true_tail H S hR hg L) (true_tail H S hR hg (2*L)) hp hq hu

theorem dyadic_triple (H : Control W μ A b r C) (h : Duration)
    (hR : 1 ≤ slopeRadius h) (n : ℕ) (hp : |p| < r) (hq : |q| < r) (hu : |u| < r) :
    TripleExperiment (growRadius h n) C (slopeError (growRadius h n) r C)
      (dyadic W μ h hR n) p q u :=
  triple H h (grow_one hR n) hp hq hu

/-- All three real experiments are on the same sequence of one-site laws.
The only additional field needed by this constructor is the doubling data. -/
theorem radius_data (H : Control W μ A b r C) (h : Duration)
    (hR : 1 ≤ slopeRadius h) (hd : Doubling h r C (dyadic W μ h hR)) :
    RadiusData h r C (dyadic W μ h hR) where
  toDoubling := hd
  mean n _ hp := H.diagonal.dyadic_mean h hR n hp
  two n _ _ hp hq := H.dyadic_pair h hR n hp hq
  three n _ _ _ hp hq hu := dyadic_triple H h hR n hp hq hu

/-- The constants and site laws are fixed before the choice of finite
couplings, duration or slopes, simultaneously for both evolutions. -/
theorem comparison {q : Model.Rule} {s : Model.Scales} {e : Model.Environment}
    {D c : ℝ} {φ : ℕ → ℕ} (hg : CMP07.GridBoxes q s e D c) (hD : 0 < D)
    (hc : 0 < c) (hφ : StrictMono φ) (hl : Tendsto (Model.laws q s e ∘ φ) atTop (𝓝 μ))
    (ht : TranslationInvariant μ) (hs : SectionCopies.T4 μ)
    {S : IN02.SheetLaw} (dov : IN02.Source S) (dv : IN03.Source (REF01.DL dov))
    (hw : TwoSided W) (he : REF06.BrownianEvolution W μ) :
    ∃ r C : ℝ, 0 < r ∧ 1 ≤ C ∧
      ∀ ν ∈ ({μ, REF01.DL dov} : Set Law), Estimates W ν 5 r C ∧
        ∀ (h : Duration) (hR : 1 ≤ slopeRadius h),
          Doubling h r C (dyadic W ν h hR) → RadiusData h r C (dyadic W ν h hR) := by
  obtain ⟨A, b, r, C, _, _, hr, hC, H, H'⟩ :=
    CMP11.comparison hg hD hc hφ hl ht hs dov dv hw he
  refine ⟨r, C, hr, hC, ?_⟩
  intro ν hν
  have hv : Control W ν A b r C := by
    rcases hν with rfl | hν
    · exact H
    · rw [Set.mem_singleton_iff.mp hν]
      exact H'
  exact ⟨hv.estimates, radius_data hv⟩

end KSZ.Work.CMP12

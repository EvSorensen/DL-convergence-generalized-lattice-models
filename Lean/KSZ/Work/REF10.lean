import KSZ.Work.IN04
import KSZ.Work.REF01
import KSZ.Work.REF02
import KSZ.Characterization
import KSZ.ReferenceFar

/-!
# DZ upper semicontinuous state-space interface (REF-10)

This module builds the measurable state-space action on `KSZ.Work.IN04.State`
from continuous KSZ kernels:

* Finite rational seeds `f : IN04.NW` are mapped at equal times (`s = t`) to
  `f.state`, and at positive duration (`s < t`) to the continuous spatial
  function `wedgeVal K q f` representing `IN04.variational K q f`.
* Measurability into the compressed hypograph Borel structure on `IN04.State`
  is proved via finite piecewise-linear hat-basis approximations on `[-n, n]`
  and a Hausdorff distance estimate controlled by uniform convergence on
  compact intervals and exponential damping outside.
* Each positive-duration action factors measurably through the rational slab
  array of its own interval, including the fixed fallback off the measurable
  good-profile event.
* Subquadratic upper growth for the DOV reference law `REF01.DL dov` follows
  from `REF02.uniform dov` (via `REF02.upper dov`), and is transferred jointly
  with the whole profile law to any candidate `μ` satisfying
  `SameWedges μ (REF01.DL dov)`, yielding a single countable simultaneous event
  over all positive rational intervals and `IN04.NW` seeds.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
noncomputable section

namespace KSZ.Work.REF10

open KSZ KSZ.Work

/-! ### 1. Bridges between `IN04.NW`, `KSZ.Seed`, `Times`, `Span`, and `wedgeVal` -/

/-- Convert a finite rational seed `IN04.NW` into a `KSZ.Seed` by extending
with `0` outside its support. -/
def toSeed (f : IN04.NW) : Seed where
  sites := f.sites
  ne := f.ne
  height := fun i => if hi : i ∈ f.sites then f.height ⟨i, hi⟩ else 0

theorem toSeed_height_mem (f : IN04.NW) {i : ℚ} (hi : i ∈ f.sites) :
    (toSeed f).height i = f.height ⟨i, hi⟩ := by
  simp [toSeed, hi]

theorem toSeed_raise_height_mem (f : IN04.NW) (c : ℚ) {i : ℚ} (hi : i ∈ f.sites) :
    (toSeed (f.raise c)).height i = ((toSeed f).raise c).height i := by
  simp [toSeed, IN04.NW.raise, Seed.raise, hi]

theorem response_toSeed_raise (K : Kernel) (q : Times) (f : IN04.NW) (c y : ℚ) :
    response K q (toSeed (f.raise c)) y = response K q (toSeed f) y + (c : ℝ) := by
  have h1 : response K q (toSeed (f.raise c)) y = response K q ((toSeed f).raise c) y := by
    unfold response
    refine Finset.sup'_congr f.ne rfl fun i hi => ?_
    rw [toSeed_raise_height_mem f c hi]
  rw [h1, response_shift]

/-- Local countability of rational positive-duration time pairs (avoids duplicating `KSZ.Moving`'s
global `Countable Times` instance). -/
private local instance : Countable Times := by
  refine Function.Injective.countable (f := fun q : Times => (q.s, q.t)) ?_
  rintro ⟨s₁, t₁, h₁⟩ ⟨s₂, t₂, h₂⟩ e
  cases e
  rfl

/-- Convert a strictly positive `IN04.Span` into `KSZ.Times`. -/
def spanToTimes (q : IN04.Span) (h : q.s < q.t) : Times :=
  ⟨q.s, q.t, Rat.cast_lt.mpr h⟩

@[simp]
theorem positiveSpan_spanToTimes (q : IN04.Span) (h : q.s < q.t) :
    IN04.positiveSpan (spanToTimes q h) = q := by
  cases q
  rfl

@[simp]
theorem spanToTimes_positiveSpan (q : Times) :
    spanToTimes (IN04.positiveSpan q) (Rat.cast_lt.mp q.lt) = q := by
  cases q
  rfl

/-- The rational slab array of a kernel on a positive rational time pair. -/
def slabArray (q : Times) (K : Kernel) : ℚ × ℚ → ℝ :=
  fun z => q.sectionAt K z.1 z.2

theorem measurable_slabArray (q : Times) : Measurable (slabArray q) := by
  refine Measurable.of_eval fun z => ?_
  exact ContinuousMap.measurable_eval
    (⟨(((q.s : ℝ), (z.1 : ℝ)), ((q.t : ℝ), (z.2 : ℝ))), q.lt⟩ : Domain)

/-- Evaluate the rational response profile of a seed `f` from a rational slab array. -/
def evalArray (f : IN04.NW) (M : ℚ × ℚ → ℝ) (y : ℚ) : ℝ :=
  f.sites.sup' f.ne fun i => ((toSeed f).height i : ℝ) + M (i, y)

theorem measurable_evalArray (f : IN04.NW) : Measurable (evalArray f) := by
  refine Measurable.of_eval fun y => ?_
  unfold evalArray
  have haux : ∀ (s : Finset ℚ) (hs : s.Nonempty),
      Measurable (fun M : ℚ × ℚ → ℝ => s.sup' hs fun i => ((toSeed f).height i : ℝ) + M (i, y)) := by
    intro s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton a =>
      have heq : (fun M : ℚ × ℚ → ℝ =>
          ({a} : Finset ℚ).sup' (Finset.singleton_nonempty a) fun i =>
            ((toSeed f).height i : ℝ) + M (i, y)) =
          fun M => ((toSeed f).height a : ℝ) + M (a, y) := by
        funext M
        exact Finset.sup'_singleton _
      rw [heq]
      exact measurable_const.add (measurable_pi_apply (a, y))
    | cons a t hat ht ih =>
      have heq : (fun M : ℚ × ℚ → ℝ =>
          (t.cons a hat).sup' (Finset.cons_nonempty hat) fun i =>
            ((toSeed f).height i : ℝ) + M (i, y)) =
          fun M => max (((toSeed f).height a : ℝ) + M (a, y))
            (t.sup' ht fun i => ((toSeed f).height i : ℝ) + M (i, y)) := by
        funext M
        exact Finset.sup'_cons ht _
      rw [heq]
      exact (measurable_const.add (measurable_pi_apply (a, y))).max ih
  exact haux f.sites f.ne

/-- Continuous real-valued spatial output for a kernel, positive rational time pair,
and finite rational seed `f : IN04.NW`. -/
def wedgeVal (K : Kernel) (q : Times) (f : IN04.NW) (x : ℝ) : ℝ :=
  wedgeOut (q.sectionAt K) f.ne (fun i : ℚ => (i : ℝ)) (fun i : ℚ => ((toSeed f).height i : ℝ)) x

theorem wedgeVal_rat (K : Kernel) (q : Times) (f : IN04.NW) (y : ℚ) :
    wedgeVal K q f (y : ℝ) = response K q (toSeed f) y := rfl

theorem evalArray_slabArray (K : Kernel) (q : Times) (f : IN04.NW) (y : ℚ) :
    evalArray f (slabArray q K) y = wedgeVal K q f (y : ℝ) := rfl

theorem continuous_wedgeVal (K : Kernel) (q : Times) (f : IN04.NW) :
    Continuous (wedgeVal K q f) := by
  unfold wedgeVal wedgeOut
  refine Continuous.finset_sup'_apply f.ne fun i _ => ?_
  exact continuous_const.add ((q.continuous K).comp (continuous_const.prodMk continuous_id))

theorem wedgeVal_coe_eq_variational (K : Kernel) (q : Times) (f : IN04.NW) (x : ℝ) :
    ((wedgeVal K q f x : ℝ) : EReal) = IN04.variational K q f x := by
  apply le_antisymm
  · obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup' f.ne
      (fun j => ((toSeed f).height j : ℝ) + q.sectionAt K (j : ℝ) x)
    have hle := (IN04.variational_le_iff K q f x (IN04.variational K q f x)).mp le_rfl ⟨i, hi⟩
    simpa [wedgeVal, wedgeOut, hmax, toSeed_height_mem f hi] using hle
  · refine (IN04.variational_le_iff K q f x _).mpr fun i => ?_
    refine EReal.coe_le_coe_iff.mpr ?_
    rw [wedgeVal, wedgeOut, ← toSeed_height_mem f i.property]
    exact Finset.le_sup' (f := fun j => ((toSeed f).height j : ℝ) + q.sectionAt K (j : ℝ) x)
      i.property

/-- The rational wedge-evaluation map appearing in `SameWedges`. -/
def rationalWedge (q : Times) (f : IN04.NW) (K : Kernel) (y : ℚ) : ℝ :=
  wedgeVal K q f (y : ℝ)

theorem rationalWedge_eq_comp (q : Times) (f : IN04.NW) :
    rationalWedge q f = evalArray f ∘ slabArray q := rfl

theorem measurable_rationalWedge (q : Times) (f : IN04.NW) :
    Measurable (rationalWedge q f) :=
  (measurable_evalArray f).comp (measurable_slabArray q)

/-! ### 2. Constructing `IN04.State` from continuous functions with subquadratic growth -/

/-- Construct an `IN04.State` from a continuous real-valued function with subquadratic upper growth. -/
def stateOfCont (g : ℝ → ℝ) (hg : Continuous g)
    (hgrow : IN04.Growth (fun x => (g x : EReal))) : IN04.State where
  val := fun x => (g x : EReal)
  usc := isClosed_le continuous_snd (continuous_coe_real_ereal.comp (hg.comp continuous_fst))
  finite x := EReal.coe_ne_top (g x)
  nonempty := ⟨0, EReal.coe_ne_bot (g 0)⟩
  growth := hgrow

theorem growth_of_bddAbove {g : ℝ → ℝ} (M : ℝ) (hM : ∀ x, g x ≤ M) :
    IN04.Growth (fun x => (g x : EReal)) := by
  intro ε hε
  let A := max 0 M
  refine ⟨max 1 (A / ε), fun x hx => ?_⟩
  have h1 : (1 : ℝ) < |x| := lt_of_le_of_lt (le_max_left _ _) hx
  have h2 : A / ε < |x| := lt_of_le_of_lt (le_max_right _ _) hx
  have h3 : A < ε * |x| := by linarith [(div_lt_iff₀ hε).mp h2]
  have hA0 : 0 ≤ A := le_max_left _ _
  have hx0 : 0 ≤ |x| := abs_nonneg x
  have hsq : |x| ≤ x ^ 2 := by
    rw [← sq_abs]
    nlinarith
  have hbound : M ≤ ε * x ^ 2 := by
    have hMA : M ≤ A := le_max_right _ _
    have hmul : ε * |x| ≤ ε * x ^ 2 := mul_le_mul_of_nonneg_left hsq hε.le
    linarith
  exact EReal.coe_le_coe_iff.mpr ((hM x).trans hbound)

/-- Fixed valid fallback state (identically zero), independent of any kernel, interval, or seed. -/
def fallbackState : IN04.State :=
  stateOfCont (fun _ => 0) continuous_const (growth_of_bddAbove 0 fun _ => le_rfl)

/-! ### 3. Hausdorff-distance control for compressed hypographs -/

private def squash (z : EReal) : ℝ :=
  if z = ⊤ then (1 : ℝ) else if z = ⊥ then -1
  else z.toReal / (1 + |z.toReal|)

private theorem compress_eq (p : ℝ × EReal) :
    IN04.compress p = WithLp.toLp 2 ![p.1, Real.exp (-|p.1|) * squash p.2] := rfl

private theorem abs_squash_le_one (z : EReal) : |squash z| ≤ 1 := by
  unfold squash
  split_ifs with h1 h2
  · norm_num
  · norm_num
  · have hpos : 0 < 1 + |z.toReal| := by positivity
    rw [abs_div, abs_of_pos hpos, div_le_one hpos]
    linarith

private theorem squash_coe (r : ℝ) : squash (r : EReal) = r / (1 + |r|) := by
  simp [squash, EReal.coe_ne_top, EReal.coe_ne_bot]

private theorem abs_squash_coe_sub_le (r s : ℝ) :
    |squash (r : EReal) - squash (s : EReal)| ≤ |r - s| := by
  rw [squash_coe, squash_coe]
  have hr : 0 < 1 + |r| := by positivity
  have hs : 0 < 1 + |s| := by positivity
  by_cases h1 : 0 ≤ r
  · by_cases h2 : 0 ≤ s
    · rw [abs_of_nonneg h1, abs_of_nonneg h2]
      have hdiff : r / (1 + r) - s / (1 + s) = (r - s) / ((1 + r) * (1 + s)) := by
        field_simp
        ring
      rw [hdiff, abs_div, abs_of_pos (by positivity : 0 < (1 + r) * (1 + s))]
      exact div_le_self (abs_nonneg _) (by nlinarith)
    · push Not at h2
      have h2' : 0 ≤ -s := by linarith
      rw [abs_of_nonneg h1, abs_of_neg h2]
      have hnonneg : 0 ≤ r / (1 + r) - s / (1 + -s) := by
        have ha : 0 ≤ r / (1 + r) := by positivity
        have hb : 0 ≤ (-s) / (1 + -s) := by positivity
        linarith [show -(s / (1 + -s)) = (-s) / (1 + -s) by ring]
      rw [abs_of_nonneg hnonneg, abs_of_nonneg (by linarith : 0 ≤ r - s)]
      have hle1 : r / (1 + r) ≤ r := div_le_self h1 (by linarith)
      have hle2 : (-s) / (1 + -s) ≤ -s := div_le_self h2' (by linarith)
      linarith [show -(s / (1 + -s)) = (-s) / (1 + -s) by ring]
  · push Not at h1
    by_cases h2 : 0 ≤ s
    · have h1' : 0 ≤ -r := by linarith
      rw [abs_of_neg h1, abs_of_nonneg h2]
      have hnonpos : r / (1 + -r) - s / (1 + s) ≤ 0 := by
        have ha : 0 ≤ (-r) / (1 + -r) := by positivity
        have hb : 0 ≤ s / (1 + s) := by positivity
        linarith [show -(r / (1 + -r)) = (-r) / (1 + -r) by ring]
      rw [abs_of_nonpos hnonpos, abs_of_nonpos (by linarith : r - s ≤ 0)]
      have hle1 : (-r) / (1 + -r) ≤ -r := div_le_self h1' (by linarith)
      have hle2 : s / (1 + s) ≤ s := div_le_self h2 (by linarith)
      linarith [show -(r / (1 + -r)) = (-r) / (1 + -r) by ring]
    · push Not at h2
      have h1' : 0 < 1 + -r := by linarith
      have h2' : 0 < 1 + -s := by linarith
      rw [abs_of_neg h1, abs_of_neg h2]
      have hdiff : r / (1 + -r) - s / (1 + -s) = (r - s) / ((1 + -r) * (1 + -s)) := by
        field_simp
        ring
      rw [hdiff, abs_div, abs_of_pos (mul_pos h1' h2')]
      exact div_le_self (abs_nonneg _) (by nlinarith)

private theorem dist_compress_same_x (x : ℝ) (y₁ y₂ : EReal) :
    dist (IN04.compress (x, y₁)) (IN04.compress (x, y₂)) =
      Real.exp (-|x|) * |squash y₁ - squash y₂| := by
  rw [compress_eq, compress_eq, EuclideanSpace.dist_eq]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.dist_eq, sub_self, abs_zero, zero_pow (by decide : 2 ≠ 0), zero_add, ← mul_sub,
    abs_mul, abs_of_pos (Real.exp_pos (-|x|)), Real.sqrt_sq (by positivity :
      0 ≤ Real.exp (-|x|) * |squash y₁ - squash y₂|)]

private theorem edist_compress_same_x_le_exp (x : ℝ) (y₁ y₂ : EReal) :
    edist (IN04.compress (x, y₁)) (IN04.compress (x, y₂)) ≤
      ENNReal.ofReal (2 * Real.exp (-|x|)) := by
  rw [edist_dist, dist_compress_same_x]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : |squash y₁ - squash y₂| ≤ 2 := by
    have := abs_sub (squash y₁) (squash y₂)
    linarith [abs_squash_le_one y₁, abs_squash_le_one y₂]
  have hexp : 0 ≤ Real.exp (-|x|) := (Real.exp_pos _).le
  nlinarith

private theorem edist_compress_same_x_coe_le (x r s : ℝ) :
    edist (IN04.compress (x, (r : EReal))) (IN04.compress (x, (s : EReal))) ≤
      ENNReal.ofReal |r - s| := by
  rw [edist_dist, dist_compress_same_x]
  refine ENNReal.ofReal_le_ofReal ?_
  have hexp : Real.exp (-|x|) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg x))
  have hsq : |squash (r : EReal) - squash (s : EReal)| ≤ |r - s| := abs_squash_coe_sub_le r s
  have h1 : 0 ≤ Real.exp (-|x|) := (Real.exp_pos _).le
  have h2 : 0 ≤ |squash (r : EReal) - squash (s : EReal)| := abs_nonneg _
  nlinarith

/-- Master Hausdorff-distance estimate on `IN04.State` for real-valued states:
uniform proximity `δ` on `[-R, R]` together with exponential damping `2 e^{-R}` outside. -/
theorem edist_stateOfCont_le {F G : ℝ → ℝ} {hF : Continuous F} {hG : Continuous G}
    {gF : IN04.Growth (fun x => (F x : EReal))} {gG : IN04.Growth (fun x => (G x : EReal))}
    {R δ : ℝ} (hunif : ∀ x, |x| ≤ R → |F x - G x| ≤ δ) :
    edist (stateOfCont F hF gF) (stateOfCont G hG gG) ≤
      ENNReal.ofReal (max δ (2 * Real.exp (-R))) := by
  let S₁ := IN04.compress '' IN04.hypo (stateOfCont F hF gF).val
  let S₂ := IN04.compress '' IN04.hypo (stateOfCont G hG gG).val
  have hdir : ∀ (A B : ℝ → ℝ) (hA : Continuous A) (hB : Continuous B)
      (gA : IN04.Growth (fun x => (A x : EReal))) (gB : IN04.Growth (fun x => (B x : EReal))),
      (∀ x, |x| ≤ R → |A x - B x| ≤ δ) →
      ∀ u ∈ IN04.compress '' IN04.hypo (stateOfCont A hA gA).val,
        Metric.infEDist u (IN04.compress '' IN04.hypo (stateOfCont B hB gB).val) ≤
          ENNReal.ofReal (max δ (2 * Real.exp (-R))) := by
    intro A B hA hB gA gB hab u hu
    rcases hu with ⟨⟨x, y⟩, hy, rfl⟩
    change y ≤ (A x : EReal) at hy
    by_cases hx : |x| ≤ R
    · by_cases hyB : y ≤ (B x : EReal)
      · refine le_trans (Metric.infEDist_le_edist_of_mem ⟨(x, y), hyB, rfl⟩) ?_
        simp
      · push Not at hyB
        have htop : y ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top (A x)) hy
        have hbot : y ≠ ⊥ := ne_bot_of_gt hyB
        have hy_eq : (y.toReal : EReal) = y := EReal.coe_toReal htop hbot
        have hlt : B x < y.toReal := EReal.coe_lt_coe_iff.mp (hy_eq.symm ▸ hyB)
        have hle : y.toReal ≤ A x := EReal.coe_le_coe_iff.mp (hy_eq.symm ▸ hy)
        have hmem : IN04.compress (x, (B x : EReal)) ∈
            IN04.compress '' IN04.hypo (stateOfCont B hB gB).val :=
          ⟨(x, (B x : EReal)), show (B x : EReal) ≤ (B x : EReal) from le_rfl, rfl⟩
        refine le_trans (Metric.infEDist_le_edist_of_mem hmem) ?_
        rw [← hy_eq]
        refine (edist_compress_same_x_coe_le x y.toReal (B x)).trans (ENNReal.ofReal_le_ofReal ?_)
        have hdiff : |y.toReal - B x| ≤ |A x - B x| := by
          rw [abs_of_pos (sub_pos.mpr hlt), abs_of_pos (sub_pos.mpr (hlt.trans_le hle))]
          linarith
        exact (hdiff.trans (hab x hx)).trans (le_max_left _ _)
    · push Not at hx
      have hmem : IN04.compress (x, ⊥) ∈
          IN04.compress '' IN04.hypo (stateOfCont B hB gB).val :=
        ⟨(x, ⊥), show (⊥ : EReal) ≤ (B x : EReal) from bot_le, rfl⟩
      refine le_trans (Metric.infEDist_le_edist_of_mem hmem) ?_
      refine (edist_compress_same_x_le_exp x y ⊥).trans (ENNReal.ofReal_le_ofReal ?_)
      have hexp : Real.exp (-|x|) ≤ Real.exp (-R) :=
        Real.exp_le_exp.mpr (neg_le_neg hx.le)
      exact (mul_le_mul_of_nonneg_left hexp (by norm_num)).trans (le_max_right _ _)
  have hsymm : ∀ x, |x| ≤ R → |G x - F x| ≤ δ := fun x hx => by
    rw [abs_sub_comm]
    exact hunif x hx
  change Metric.hausdorffEDist S₁ S₂ ≤ _
  exact Metric.hausdorffEDist_le_of_infEDist (hdir F G hF hG gF gG hunif)
    (hdir G F hG hF gG gF hsymm)

theorem edist_stateOfCont_le_uniform {F G : ℝ → ℝ} {hF : Continuous F} {hG : Continuous G}
    {gF : IN04.Growth (fun x => (F x : EReal))} {gG : IN04.Growth (fun x => (G x : EReal))}
    {δ : ℝ} (hδ : 0 ≤ δ) (hunif : ∀ x, |F x - G x| ≤ δ) :
    edist (stateOfCont F hF gF) (stateOfCont G hG gG) ≤ ENNReal.ofReal δ := by
  have hlim : Tendsto (fun R : ℝ => ENNReal.ofReal (max δ (2 * Real.exp (-R)))) atTop
      (𝓝 (ENNReal.ofReal δ)) := by
    have h0 : Tendsto (fun R : ℝ => 2 * Real.exp (-R)) atTop (𝓝 (2 * 0)) :=
      tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
    rw [mul_zero] at h0
    have hmax : Tendsto (fun R : ℝ => max δ (2 * Real.exp (-R))) atTop (𝓝 (max δ 0)) :=
      tendsto_const_nhds.max h0
    rw [max_eq_left hδ] at hmax
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hmax
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R _
  exact edist_stateOfCont_le fun x _ => hunif x

/-! ### 4. Hat-basis piecewise-linear approximations on `ℚ → ℝ` -/

private def hat (k : ℤ) (y : ℝ) : ℝ :=
  max 0 (1 - |y - (k : ℝ)|)

private theorem continuous_hat (k : ℤ) : Continuous (hat k) :=
  continuous_const.max (continuous_const.sub (continuous_id.sub continuous_const).abs)

private theorem hat_nonneg (k : ℤ) (y : ℝ) : 0 ≤ hat k y := le_max_left _ _

private theorem hat_le_one (k : ℤ) (y : ℝ) : hat k y ≤ 1 :=
  max_le zero_le_one (by linarith [abs_nonneg (y - (k : ℝ))])

private theorem hat_eq_zero_of_one_le {k : ℤ} {y : ℝ} (h : 1 ≤ |y - (k : ℝ)|) :
    hat k y = 0 :=
  max_eq_left (by linarith)

private theorem sum_hat_eq_one {M : ℤ} (hM : 0 ≤ M) {y : ℝ}
    (hy : -(M : ℝ) ≤ y ∧ y ≤ (M : ℝ)) :
    ∑ k ∈ Finset.Icc (-M) M, hat k y = 1 := by
  by_cases htop : y = (M : ℝ)
  · subst htop
    have hmem : M ∈ Finset.Icc (-M) M := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    rw [Finset.sum_eq_single M]
    · simp [hat]
    · intro k hk hne
      have hkM : k ≤ M := (Finset.mem_Icc.mp hk).2
      have hlt : k < M := lt_of_le_of_ne hkM hne
      apply hat_eq_zero_of_one_le
      have hdiff : (1 : ℝ) ≤ (M : ℝ) - (k : ℝ) := by
        have : (k + 1 : ℤ) ≤ M := by omega
        exact_mod_cast (by omega : (1 : ℤ) ≤ M - k)
      rw [abs_of_nonneg (by linarith)]
      exact hdiff
    · intro h; exact (h hmem).elim
  · have hltM : y < (M : ℝ) := lt_of_le_of_ne hy.2 htop
    let j : ℤ := ⌊y⌋
    have hj_le : (j : ℝ) ≤ y := Int.floor_le y
    have hy_lt : y < (j : ℝ) + 1 := Int.lt_floor_add_one y
    have hMj : -M ≤ j := Int.le_floor.mpr (by exact_mod_cast hy.1)
    have hj1M : j + 1 ≤ M := by
      have : j < M := Int.floor_lt.mpr hltM
      omega
    have hj_mem : j ∈ Finset.Icc (-M) M := Finset.mem_Icc.mpr ⟨hMj, by omega⟩
    have hj1_mem : j + 1 ∈ Finset.Icc (-M) M := Finset.mem_Icc.mpr ⟨by omega, hj1M⟩
    have hsub : ({j, j + 1} : Finset ℤ) ⊆ Finset.Icc (-M) M := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> assumption
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair (by omega : j ≠ j + 1)]
      have h1 : hat j y = 1 - (y - (j : ℝ)) := by
        unfold hat
        rw [abs_of_nonneg (sub_nonneg.mpr hj_le), max_eq_right (by linarith)]
      have h2 : hat (j + 1) y = y - (j : ℝ) := by
        unfold hat
        push_cast
        rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]
        ring
      rw [h1, h2]
      ring
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      apply hat_eq_zero_of_one_le
      rcases lt_or_gt_of_ne hk.1 with hkj | hkj
      · have hk' : (k : ℝ) ≤ (j : ℝ) - 1 := by exact_mod_cast (by omega : k ≤ j - 1)
        rw [abs_of_nonneg (by linarith)]
        linarith
      · have hk' : (j : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast (by omega : j + 2 ≤ k)
        rw [abs_of_nonpos (by linarith)]
        linarith

private def gridIndex (n : ℕ) : Finset ℤ :=
  Finset.Icc (-((n * (n + 1) : ℕ) : ℤ)) ((n * (n + 1) : ℕ) : ℤ)

private def gridPoint (n : ℕ) (k : ℤ) : ℚ :=
  (k : ℚ) / ((n : ℚ) + 1)

private def clamp (n : ℕ) (x : ℝ) : ℝ :=
  max (-(n : ℝ)) (min (n : ℝ) x)

private theorem continuous_clamp (n : ℕ) : Continuous (clamp n) :=
  continuous_const.max (continuous_const.min continuous_id)

private theorem clamp_mem (n : ℕ) (x : ℝ) :
    -(n : ℝ) ≤ clamp n x ∧ clamp n x ≤ (n : ℝ) := by
  refine ⟨le_max_left _ _, max_le ?_ (min_le_left _ _)⟩
  linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem clamp_eq_self {n : ℕ} {x : ℝ} (hx : |x| ≤ (n : ℝ)) :
    clamp n x = x := by
  obtain ⟨h1, h2⟩ := abs_le.mp hx
  simp [clamp, min_eq_right h2, max_eq_right h1]

private def pwLinVec (n : ℕ) (v : ↥(gridIndex n) → ℝ) (x : ℝ) : ℝ :=
  ∑ k : ↥(gridIndex n), hat k.val (((n : ℝ) + 1) * clamp n x) * v k

private theorem continuous_pwLinVec (n : ℕ) (v : ↥(gridIndex n) → ℝ) :
    Continuous (pwLinVec n v) := by
  unfold pwLinVec
  have haux : ∀ s : Finset ↥(gridIndex n),
      Continuous (fun x : ℝ => ∑ k ∈ s, hat k.val (((n : ℝ) + 1) * clamp n x) * v k) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simpa using continuous_const
    | @insert a s ha ih =>
      have heq : (fun x : ℝ => ∑ k ∈ insert a s, hat k.val (((n : ℝ) + 1) * clamp n x) * v k) =
          fun x => hat a.val (((n : ℝ) + 1) * clamp n x) * v a +
            ∑ k ∈ s, hat k.val (((n : ℝ) + 1) * clamp n x) * v k := by
        funext x
        exact Finset.sum_insert ha
      rw [heq]
      exact (((continuous_hat a.val).comp (continuous_const.mul (continuous_clamp n))).mul
        continuous_const).add ih
  exact haux Finset.univ

private theorem pwLinVec_bddAbove (n : ℕ) (v : ↥(gridIndex n) → ℝ) :
    ∀ x, pwLinVec n v x ≤ ∑ k : ↥(gridIndex n), |v k| := by
  intro x
  unfold pwLinVec
  refine Finset.sum_le_sum fun k _ => ?_
  have h1 : 0 ≤ hat k.val (((n : ℝ) + 1) * clamp n x) := hat_nonneg _ _
  have h2 : hat k.val (((n : ℝ) + 1) * clamp n x) ≤ 1 := hat_le_one _ _
  have h3 : v k ≤ |v k| := le_abs_self (v k)
  have h4 : 0 ≤ |v k| := abs_nonneg (v k)
  nlinarith

private def approxStateVec (n : ℕ) (v : ↥(gridIndex n) → ℝ) : IN04.State :=
  stateOfCont (pwLinVec n v) (continuous_pwLinVec n v)
    (growth_of_bddAbove (∑ k : ↥(gridIndex n), |v k|) (pwLinVec_bddAbove n v))

private theorem continuous_approxStateVec (n : ℕ) : Continuous (approxStateVec n) := by
  rw [continuous_iff_continuousAt]
  intro v
  rw [EMetric.continuousAt_iff]
  intro ε hε
  let M := Fintype.card ↥(gridIndex n)
  have hpos : (0 : ℝ≥0∞) < min ε 1 := lt_min hε zero_lt_one
  have hreal : 0 < (min ε 1).toReal := ENNReal.toReal_pos hpos.ne' (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))
  let δ : ℝ := (min ε 1).toReal / (2 * ((M : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  refine ⟨ENNReal.ofReal δ, ENNReal.ofReal_pos.mpr hδ, fun w hw => ?_⟩
  rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hδ] at hw
  have hsum : ∀ x, |pwLinVec n w x - pwLinVec n v x| ≤ ∑ k : ↥(gridIndex n), |w k - v k| := by
    intro x
    unfold pwLinVec
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg (hat_nonneg _ _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (hat_le_one _ _)
  have hbd : ∑ k : ↥(gridIndex n), |w k - v k| ≤ (M : ℝ) * δ := by
    calc ∑ k : ↥(gridIndex n), |w k - v k|
        ≤ ∑ _k : ↥(gridIndex n), δ := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hkw : dist (w k) (v k) < δ := (dist_le_pi_dist w v k).trans_lt hw
          simpa [Real.dist_eq] using hkw.le
      _ = (M : ℝ) * δ := by simp [M]
  have hlt : (M : ℝ) * δ < (min ε 1).toReal := by
    unfold δ
    have hM1 : (M : ℝ) < 2 * ((M : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) M]
    calc (M : ℝ) * ((min ε 1).toReal / (2 * ((M : ℝ) + 1)))
        = (min ε 1).toReal * ((M : ℝ) / (2 * ((M : ℝ) + 1))) := by ring
      _ < (min ε 1).toReal * 1 := by
          refine mul_lt_mul_of_pos_left ?_ hreal
          exact (div_lt_one (by positivity)).mpr hM1
      _ = (min ε 1).toReal := mul_one _
  have hedist := edist_stateOfCont_le_uniform
    (hF := continuous_pwLinVec n w) (hG := continuous_pwLinVec n v)
    (gF := growth_of_bddAbove _ (pwLinVec_bddAbove n w))
    (gG := growth_of_bddAbove _ (pwLinVec_bddAbove n v))
    (δ := ∑ k : ↥(gridIndex n), |w k - v k|)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _) hsum
  refine hedist.trans_lt ?_
  have hlt' : ENNReal.ofReal (∑ k : ↥(gridIndex n), |w k - v k|) < ENNReal.ofReal (min ε 1).toReal :=
    ENNReal.ofReal_lt_ofReal_iff hreal |>.mpr (hbd.trans_lt hlt)
  rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))] at hlt'
  exact hlt'.trans_le (min_le_left _ _)

private def approxState (n : ℕ) (u : ℚ → ℝ) : IN04.State :=
  approxStateVec n (fun k : ↥(gridIndex n) => u (gridPoint n k.val))

private theorem measurable_approxState (n : ℕ) : Measurable (approxState n) := by
  have hproj : Measurable (fun u : ℚ → ℝ => fun k : ↥(gridIndex n) => u (gridPoint n k.val)) :=
    Measurable.of_eval fun k : ↥(gridIndex n) => measurable_pi_apply (gridPoint n k.val)
  exact (continuous_approxStateVec n).measurable.comp hproj

private theorem tendsto_approxState {g : ℝ → ℝ} (hg : Continuous g)
    (hgrow : IN04.Growth (fun x => (g x : EReal)))
    {u : ℚ → ℝ} (hu : ∀ q : ℚ, u q = g (q : ℝ)) :
    Tendsto (fun n => approxState n u) atTop (𝓝 (stateOfCont g hg hgrow)) := by
  rw [EMetric.tendsto_atTop]
  intro ε hε
  have hpos : (0 : ℝ≥0∞) < min ε 1 := lt_min hε zero_lt_one
  have hreal : 0 < (min ε 1).toReal :=
    ENNReal.toReal_pos hpos.ne' (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))
  let δ : ℝ := (min ε 1).toReal / 2
  have hδ : 0 < δ := by positivity
  -- Choose R ≥ 0 so that 2 * exp (-R) ≤ δ.
  let R : ℝ := max 0 (Real.log (2 / δ))
  have hR0 : 0 ≤ R := le_max_left _ _
  have hRexp : 2 * Real.exp (-R) ≤ δ := by
    have hlog : Real.log (2 / δ) ≤ R := le_max_right _ _
    have h1 : Real.exp (-R) ≤ Real.exp (-Real.log (2 / δ)) := Real.exp_le_exp.mpr (neg_le_neg hlog)
    rw [Real.exp_neg (Real.log (2 / δ)), Real.exp_log (by positivity : 0 < 2 / δ)] at h1
    have : 2 * (2 / δ)⁻¹ = δ := by field_simp
    linarith [mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2)]
  -- Uniform continuity of g on [-(R + 1), R + 1].
  have huc : UniformContinuousOn g (Set.Icc (-(R + 1)) (R + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨η, hη, hη_spec⟩ := huc δ hδ
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt R
  obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt (lt_min hη zero_lt_one)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have hn₁ : R ≤ (n : ℝ) := hN₁.le.trans (Nat.cast_le.mpr (le_of_max_le_left hn))
  have hn₂ : 1 / ((n : ℝ) + 1) < min η 1 :=
    (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right (le_of_max_le_right hn) 1)).trans_lt hN₂
  have hunif : ∀ x, |x| ≤ R → |pwLinVec n (fun k => u (gridPoint n k.val)) x - g x| ≤ δ := by
    intro x hx
    have hcl : clamp n x = x := clamp_eq_self (hx.trans hn₁)
    let M : ℤ := ((n * (n + 1) : ℕ) : ℤ)
    have hM0 : 0 ≤ M := Int.natCast_nonneg _
    have hy_mem : -(M : ℝ) ≤ ((n : ℝ) + 1) * x ∧ ((n : ℝ) + 1) * x ≤ (M : ℝ) := by
      have hMreal : (M : ℝ) = ((n : ℝ) + 1) * (n : ℝ) := by
        unfold M
        push_cast
        ring
      rw [hMreal]
      obtain ⟨hx1, hx2⟩ := abs_le.mp (hx.trans hn₁)
      have hn1pos : 0 ≤ (n : ℝ) + 1 := by positivity
      constructor <;> nlinarith
    have hsum1 : ∑ k : ↥(gridIndex n), hat k.val (((n : ℝ) + 1) * clamp n x) = 1 := by
      rw [hcl]
      exact (Finset.sum_coe_sort (gridIndex n) (fun k => hat k (((n : ℝ) + 1) * x))).trans
        (sum_hat_eq_one hM0 hy_mem)
    have hdiff : pwLinVec n (fun k => u (gridPoint n k.val)) x - g x =
        ∑ k : ↥(gridIndex n), hat k.val (((n : ℝ) + 1) * clamp n x) *
          (u (gridPoint n k.val) - g x) := by
      unfold pwLinVec
      calc (∑ k : ↥(gridIndex n), hat k.val (((n : ℝ) + 1) * clamp n x) * u (gridPoint n k.val)) - g x
          = (∑ k : ↥(gridIndex n), hat k.val (((n : ℝ) + 1) * clamp n x) * u (gridPoint n k.val)) -
            (∑ k : ↥(gridIndex n), hat k.val (((n : ℝ) + 1) * clamp n x)) * g x := by rw [hsum1, one_mul]
        _ = ∑ k : ↥(gridIndex n), hat k.val (((n : ℝ) + 1) * clamp n x) * (u (gridPoint n k.val) - g x) := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k _ => by ring
    rw [hdiff]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k : ↥(gridIndex n), |hat k.val (((n : ℝ) + 1) * clamp n x) * (u (gridPoint n k.val) - g x)|
        ≤ ∑ k : ↥(gridIndex n), hat k.val (((n : ℝ) + 1) * clamp n x) * δ := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul, abs_of_nonneg (hat_nonneg _ _)]
          by_cases hhat : hat k.val (((n : ℝ) + 1) * clamp n x) = 0
          · simp [hhat]
          · have hlt1 : |((n : ℝ) + 1) * x - (k.val : ℝ)| < 1 := by
              rw [hcl] at hhat
              by_contra hge
              push Not at hge
              exact hhat (hat_eq_zero_of_one_le hge)
            have hdist_q : |(gridPoint n k.val : ℝ) - x| < 1 / ((n : ℝ) + 1) := by
              have hq : (gridPoint n k.val : ℝ) = (k.val : ℝ) / ((n : ℝ) + 1) := by
                unfold gridPoint
                push_cast
                rfl
              rw [hq]
              have hpos_n : 0 < (n : ℝ) + 1 := by positivity
              have heq : (k.val : ℝ) / ((n : ℝ) + 1) - x =
                  -((n : ℝ) + 1)⁻¹ * (((n : ℝ) + 1) * x - (k.val : ℝ)) := by
                field_simp
                ring
              rw [heq, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hpos_n), one_div]
              exact (mul_lt_mul_of_pos_left hlt1 (inv_pos.mpr hpos_n)).trans_eq (mul_one _)
            have hq_mem : (gridPoint n k.val : ℝ) ∈ Set.Icc (-(R + 1)) (R + 1) := by
              have h1 : |(gridPoint n k.val : ℝ) - x| < 1 := hdist_q.trans (hn₂.trans_le (min_le_right _ _))
              have hx1 := abs_le.mp hx
              have h2 := abs_lt.mp h1
              exact ⟨by linarith, by linarith⟩
            have hx_mem : x ∈ Set.Icc (-(R + 1)) (R + 1) := by
              have hx1 := abs_le.mp hx
              exact ⟨by linarith, by linarith⟩
            have hclose : dist (gridPoint n k.val : ℝ) x < η := by
              rw [Real.dist_eq]
              exact hdist_q.trans (hn₂.trans_le (min_le_left _ _))
            have hgu : |u (gridPoint n k.val) - g x| < δ := by
              rw [hu]
              simpa [Real.dist_eq] using hη_spec _ hq_mem _ hx_mem hclose
            exact mul_le_mul_of_nonneg_left hgu.le (hat_nonneg _ _)
      _ = (∑ k : ↥(gridIndex n), hat k.val (((n : ℝ) + 1) * clamp n x)) * δ := (Finset.sum_mul _ _ _).symm
      _ = δ := by rw [hsum1, one_mul]
  have hedist : edist (approxState n u) (stateOfCont g hg hgrow) ≤
      ENNReal.ofReal (max δ (2 * Real.exp (-R))) :=
    edist_stateOfCont_le (hF := continuous_pwLinVec n _) hunif
  refine hedist.trans_lt ?_
  rw [max_eq_left hRexp]
  have hlt' : ENNReal.ofReal δ < ENNReal.ofReal (min ε 1).toReal :=
    (ENNReal.ofReal_lt_ofReal_iff hreal).mpr (by unfold δ; linarith)
  rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))] at hlt'
  exact hlt'.trans_le (min_le_left _ _)

/-! ### 5. Measurable good-profile event and Borel-measurable reconstruction `profileToState` -/

/-- Uniform continuity on every bounded rational interval (characterizes rational traces of
continuous real functions). -/
def HasContExt (u : ℚ → ℝ) : Prop :=
  ∀ M k : ℕ, ∃ m : ℕ, ∀ x y : ℚ,
    |(x : ℝ)| ≤ (M : ℝ) → |(y : ℝ)| ≤ (M : ℝ) →
    |(x : ℝ) - (y : ℝ)| < 1 / ((m : ℝ) + 1) →
    |u x - u y| ≤ 1 / ((k : ℝ) + 1)

/-- Rational subquadratic upper growth. -/
def HasRatGrowth (u : ℚ → ℝ) : Prop :=
  ∀ k : ℕ, ∃ R : ℕ, ∀ y : ℚ, (R : ℝ) < |(y : ℝ)| →
    u y ≤ (1 / ((k : ℝ) + 1)) * (y : ℝ) ^ 2

/-- The measurable set of rational profiles admitting a continuous extension to `ℝ`
with subquadratic upper growth. -/
def GoodProfile : Set (ℚ → ℝ) :=
  {u | HasContExt u ∧ HasRatGrowth u}

theorem measurableSet_hasContExt : MeasurableSet {u : ℚ → ℝ | HasContExt u} := by
  have heq : {u : ℚ → ℝ | HasContExt u} =
      ⋂ M : ℕ, ⋂ k : ℕ, ⋃ m : ℕ, ⋂ x : ℚ, ⋂ y : ℚ,
        {u : ℚ → ℝ | |(x : ℝ)| ≤ (M : ℝ) → |(y : ℝ)| ≤ (M : ℝ) →
          |(x : ℝ) - (y : ℝ)| < 1 / ((m : ℝ) + 1) → |u x - u y| ≤ 1 / ((k : ℝ) + 1)} := by
    ext u
    simp [HasContExt]
  rw [heq]
  refine MeasurableSet.iInter fun M => MeasurableSet.iInter fun k =>
    MeasurableSet.iUnion fun m => MeasurableSet.iInter fun x => MeasurableSet.iInter fun y => ?_
  by_cases h : |(x : ℝ)| ≤ (M : ℝ) ∧ |(y : ℝ)| ≤ (M : ℝ) ∧ |(x : ℝ) - (y : ℝ)| < 1 / ((m : ℝ) + 1)
  · have hset : {u : ℚ → ℝ | |(x : ℝ)| ≤ (M : ℝ) → |(y : ℝ)| ≤ (M : ℝ) →
        |(x : ℝ) - (y : ℝ)| < 1 / ((m : ℝ) + 1) → |u x - u y| ≤ 1 / ((k : ℝ) + 1)} =
        {u : ℚ → ℝ | |u x - u y| ≤ 1 / ((k : ℝ) + 1)} := by
      ext u
      simp only [Set.mem_ofPred_eq]
      exact ⟨fun H => H h.1 h.2.1 h.2.2, fun H _ _ _ => H⟩
    rw [hset]
    exact measurableSet_le
      (continuous_abs.measurable.comp
        ((measurable_pi_apply (a := x) (X := fun _ : ℚ => ℝ)).sub
          (measurable_pi_apply (a := y) (X := fun _ : ℚ => ℝ))))
      measurable_const
  · have hset : {u : ℚ → ℝ | |(x : ℝ)| ≤ (M : ℝ) → |(y : ℝ)| ≤ (M : ℝ) →
        |(x : ℝ) - (y : ℝ)| < 1 / ((m : ℝ) + 1) → |u x - u y| ≤ 1 / ((k : ℝ) + 1)} = Set.univ := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro h1 h2 h3
      exact (h ⟨h1, h2, h3⟩).elim
    rw [hset]
    exact MeasurableSet.univ

theorem measurableSet_hasRatGrowth : MeasurableSet {u : ℚ → ℝ | HasRatGrowth u} := by
  have heq : {u : ℚ → ℝ | HasRatGrowth u} =
      ⋂ k : ℕ, ⋃ R : ℕ, ⋂ y : ℚ,
        {u : ℚ → ℝ | (R : ℝ) < |(y : ℝ)| → u y ≤ (1 / ((k : ℝ) + 1)) * (y : ℝ) ^ 2} := by
    ext u
    simp [HasRatGrowth]
  rw [heq]
  refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun R => MeasurableSet.iInter fun y => ?_
  by_cases h : (R : ℝ) < |(y : ℝ)|
  · have hset : {u : ℚ → ℝ | (R : ℝ) < |(y : ℝ)| → u y ≤ (1 / ((k : ℝ) + 1)) * (y : ℝ) ^ 2} =
        {u : ℚ → ℝ | u y ≤ (1 / ((k : ℝ) + 1)) * (y : ℝ) ^ 2} := by
      ext u
      simp only [Set.mem_ofPred_eq]
      exact ⟨fun H => H h, fun H _ => H⟩
    rw [hset]
    exact measurableSet_le (measurable_pi_apply y) measurable_const
  · have hset : {u : ℚ → ℝ | (R : ℝ) < |(y : ℝ)| → u y ≤ (1 / ((k : ℝ) + 1)) * (y : ℝ) ^ 2} =
        Set.univ := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro hy
      exact (h hy).elim
    rw [hset]
    exact MeasurableSet.univ

theorem measurableSet_goodProfile : MeasurableSet GoodProfile :=
  measurableSet_hasContExt.inter measurableSet_hasRatGrowth

/-- Canonical rational approximation sequence converging to `x : ℝ`. -/
private def ratSeq (x : ℝ) (n : ℕ) : ℚ :=
  (⌊((n : ℝ) + 1) * x⌋ : ℚ) / ((n : ℚ) + 1)

private theorem ratSeq_dist_le (x : ℝ) (n : ℕ) :
    |(ratSeq x n : ℝ) - x| ≤ 1 / ((n : ℝ) + 1) := by
  have hpos : 0 < (n : ℝ) + 1 := by positivity
  have hcast : (ratSeq x n : ℝ) = (⌊((n : ℝ) + 1) * x⌋ : ℝ) / ((n : ℝ) + 1) := by
    unfold ratSeq
    push_cast
    rfl
  rw [hcast]
  have h1 : (⌊((n : ℝ) + 1) * x⌋ : ℝ) ≤ ((n : ℝ) + 1) * x := Int.floor_le _
  have h2 : ((n : ℝ) + 1) * x < (⌊((n : ℝ) + 1) * x⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  rw [abs_le]
  constructor
  · have h2' : x < ((⌊((n : ℝ) + 1) * x⌋ : ℝ) + 1) / ((n : ℝ) + 1) :=
      (lt_div_iff₀ hpos).mpr (by linarith)
    rw [add_div] at h2'
    linarith
  · have h1' : (⌊((n : ℝ) + 1) * x⌋ : ℝ) / ((n : ℝ) + 1) ≤ x := (div_le_iff₀ hpos).mpr (by linarith)
    linarith [show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity]

private theorem ratSeq_abs_le (x : ℝ) (n : ℕ) :
    |(ratSeq x n : ℝ)| ≤ |x| + 1 := by
  have h1 := ratSeq_dist_le x n
  have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  have h3 := abs_sub_le (ratSeq x n : ℝ) x 0
  simp only [sub_zero] at h3
  linarith

private theorem tendsto_ratSeq (x : ℝ) :
    Tendsto (fun n => (ratSeq x n : ℝ)) atTop (𝓝 x) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  refine (ratSeq_dist_le x n).trans_lt ?_
  refine (one_div_le_one_div_of_le (by positivity) ?_).trans_lt hN
  exact_mod_cast Nat.add_le_add_right hn 1

/-- Continuous extension of a rational profile via its limit along `ratSeq`. -/
def extCont (u : ℚ → ℝ) (x : ℝ) : ℝ :=
  limUnder atTop (fun n => u (ratSeq x n))

private theorem cauchySeq_ratSeq {u : ℚ → ℝ} (hu : HasContExt u) (x : ℝ) :
    CauchySeq (fun n => u (ratSeq x n)) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  let M : ℕ := ⌈|x|⌉₊ + 1
  obtain ⟨m, hm⟩ := hu M k
  refine ⟨2 * m + 2, fun i hi j hj => ?_⟩
  have hiM : |(ratSeq x i : ℝ)| ≤ (M : ℝ) := by
    have := ratSeq_abs_le x i
    have hceil : |x| ≤ (⌈|x|⌉₊ : ℝ) := Nat.le_ceil |x|
    push_cast [M]
    linarith
  have hjM : |(ratSeq x j : ℝ)| ≤ (M : ℝ) := by
    have := ratSeq_abs_le x j
    have hceil : |x| ≤ (⌈|x|⌉₊ : ℝ) := Nat.le_ceil |x|
    push_cast [M]
    linarith
  have hdist : |(ratSeq x i : ℝ) - (ratSeq x j : ℝ)| < 1 / ((m : ℝ) + 1) := by
    have h1 := ratSeq_dist_le x i
    have h2 := ratSeq_dist_le x j
    have htri := abs_sub_le (ratSeq x i : ℝ) x (ratSeq x j : ℝ)
    rw [abs_sub_comm x (ratSeq x j : ℝ)] at htri
    have hi' : 1 / ((i : ℝ) + 1) < 1 / (2 * ((m : ℝ) + 1)) := by
      refine one_div_lt_one_div_of_lt (by positivity) ?_
      have : 2 * m + 2 ≤ i := hi
      exact_mod_cast (by omega : 2 * (m + 1) < i + 1)
    have hj' : 1 / ((j : ℝ) + 1) < 1 / (2 * ((m : ℝ) + 1)) := by
      refine one_div_lt_one_div_of_lt (by positivity) ?_
      have : 2 * m + 2 ≤ j := hj
      exact_mod_cast (by omega : 2 * (m + 1) < j + 1)
    have hhalf : 1 / (2 * ((m : ℝ) + 1)) + 1 / (2 * ((m : ℝ) + 1)) = 1 / ((m : ℝ) + 1) := by
      field_simp
      ring
    linarith
  rw [Real.dist_eq]
  exact (hm _ _ hiM hjM hdist).trans_lt hk

private theorem tendsto_extCont {u : ℚ → ℝ} (hu : HasContExt u) (x : ℝ) :
    Tendsto (fun n => u (ratSeq x n)) atTop (𝓝 (extCont u x)) := by
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (cauchySeq_ratSeq hu x)
  have heq : extCont u x = L := hL.limUnder_eq
  rwa [heq]

theorem extCont_rat {u : ℚ → ℝ} (hu : HasContExt u) (q : ℚ) :
    extCont u (q : ℝ) = u q := by
  have hlim : Tendsto (fun n => u (ratSeq (q : ℝ) n)) atTop (𝓝 (u q)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    let M : ℕ := ⌈|(q : ℝ)|⌉₊ + 1
    obtain ⟨m, hm⟩ := hu M k
    refine ⟨m + 1, fun n hn => ?_⟩
    have hqM : |(q : ℝ)| ≤ (M : ℝ) := by
      have hceil : |(q : ℝ)| ≤ (⌈|(q : ℝ)|⌉₊ : ℝ) := Nat.le_ceil _
      push_cast [M]
      linarith
    have hnM : |(ratSeq (q : ℝ) n : ℝ)| ≤ (M : ℝ) := by
      have := ratSeq_abs_le (q : ℝ) n
      have hceil : |(q : ℝ)| ≤ (⌈|(q : ℝ)|⌉₊ : ℝ) := Nat.le_ceil _
      push_cast [M]
      linarith
    have hdist : |(ratSeq (q : ℝ) n : ℝ) - (q : ℝ)| < 1 / ((m : ℝ) + 1) := by
      refine (ratSeq_dist_le (q : ℝ) n).trans_lt ?_
      refine one_div_lt_one_div_of_lt (by positivity) ?_
      exact_mod_cast (by omega : m + 1 < n + 1)
    rw [Real.dist_eq]
    exact (hm _ _ hnM hqM hdist).trans_lt hk
  exact tendsto_nhds_unique (tendsto_extCont hu (q : ℝ)) hlim

theorem continuous_extCont {u : ℚ → ℝ} (hu : HasContExt u) :
    Continuous (extCont u) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  let M : ℕ := ⌈|x|⌉₊ + 2
  obtain ⟨m, hm⟩ := hu M k
  let δ : ℝ := min 1 (1 / (2 * ((m : ℝ) + 1)))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  refine ⟨δ, hδ, fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  have hxy1 : |y - x| < 1 := hy.trans_le (min_le_left _ _)
  have hxym : |y - x| < 1 / (2 * ((m : ℝ) + 1)) := hy.trans_le (min_le_right _ _)
  have hev : ∀ᶠ n : ℕ in atTop, |u (ratSeq y n) - u (ratSeq x n)| ≤ 1 / ((k : ℝ) + 1) := by
    filter_upwards [eventually_ge_atTop (4 * m + 4)] with n hn
    have hceil : |x| ≤ (⌈|x|⌉₊ : ℝ) := Nat.le_ceil |x|
    have hxM : |(ratSeq x n : ℝ)| ≤ (M : ℝ) := by
      have := ratSeq_abs_le x n
      push_cast [M]
      linarith
    have hyM : |(ratSeq y n : ℝ)| ≤ (M : ℝ) := by
      have h1 := ratSeq_abs_le y n
      have h2 := abs_sub_le y x 0
      simp only [sub_zero] at h2
      push_cast [M]
      linarith
    have hn' : 1 / ((n : ℝ) + 1) < 1 / (4 * ((m : ℝ) + 1)) := by
      refine one_div_lt_one_div_of_lt (by positivity) ?_
      exact_mod_cast (by omega : 4 * (m + 1) < n + 1)
    have hdist : |(ratSeq y n : ℝ) - (ratSeq x n : ℝ)| < 1 / ((m : ℝ) + 1) := by
      have h1 := ratSeq_dist_le y n
      have h2 := ratSeq_dist_le x n
      have htri1 := abs_sub_le (ratSeq y n : ℝ) y (ratSeq x n : ℝ)
      have htri2 := abs_sub_le y x (ratSeq x n : ℝ)
      rw [abs_sub_comm x (ratSeq x n : ℝ)] at htri2
      have hsum : 1 / (4 * ((m : ℝ) + 1)) + 1 / (2 * ((m : ℝ) + 1)) + 1 / (4 * ((m : ℝ) + 1)) =
          1 / ((m : ℝ) + 1) := by
        field_simp
        ring
      linarith
    exact hm _ _ hyM hxM hdist
  have hlim : Tendsto (fun n => |u (ratSeq y n) - u (ratSeq x n)|) atTop
      (𝓝 |extCont u y - extCont u x|) :=
    ((tendsto_extCont hu y).sub (tendsto_extCont hu x)).abs
  exact (le_of_tendsto hlim hev).trans_lt hk

theorem growth_extCont {u : ℚ → ℝ} (hc : HasContExt u) (hg : HasRatGrowth u) :
    IN04.Growth (fun x => (extCont u x : EReal)) := by
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨R, hR⟩ := hg k
  refine ⟨(R : ℝ), fun x hx => ?_⟩
  refine EReal.coe_le_coe_iff.mpr ?_
  have hev : ∀ᶠ n : ℕ in atTop,
      u (ratSeq x n) ≤ (1 / ((k : ℝ) + 1)) * (ratSeq x n : ℝ) ^ 2 := by
    have habs : Tendsto (fun n => |(ratSeq x n : ℝ)|) atTop (𝓝 |x|) :=
      (tendsto_ratSeq x).abs
    filter_upwards [habs.eventually (Ioi_mem_nhds hx)] with n hn
    exact hR (ratSeq x n) hn
  have hrhs : Tendsto (fun n => (1 / ((k : ℝ) + 1)) * (ratSeq x n : ℝ) ^ 2) atTop
      (𝓝 ((1 / ((k : ℝ) + 1)) * x ^ 2)) :=
    tendsto_const_nhds.mul ((tendsto_ratSeq x).pow 2)
  have hle : extCont u x ≤ (1 / ((k : ℝ) + 1)) * x ^ 2 :=
    le_of_tendsto_of_tendsto (tendsto_extCont hc x) hrhs hev
  exact hle.trans (mul_le_mul_of_nonneg_right hk.le (sq_nonneg x))

theorem hasContExt_of_cont {g : ℝ → ℝ} (hg : Continuous g) :
    HasContExt (fun q : ℚ => g (q : ℝ)) := by
  intro M k
  have huc : UniformContinuousOn g (Set.Icc (-(M : ℝ)) (M : ℝ)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ_spec⟩ := huc (1 / ((k : ℝ) + 1)) (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  refine ⟨m, fun x y hx hy hxy => ?_⟩
  have hx' : (x : ℝ) ∈ Set.Icc (-(M : ℝ)) (M : ℝ) := abs_le.mp hx
  have hy' : (y : ℝ) ∈ Set.Icc (-(M : ℝ)) (M : ℝ) := abs_le.mp hy
  have hdist : dist (x : ℝ) (y : ℝ) < δ := by
    rw [Real.dist_eq]
    exact hxy.trans hm
  simpa [Real.dist_eq] using (hδ_spec _ hx' _ hy' hdist).le

theorem hasRatGrowth_of_growth {g : ℝ → ℝ} (hgrow : IN04.Growth (fun x => (g x : EReal))) :
    HasRatGrowth (fun q : ℚ => g (q : ℝ)) := by
  intro k
  obtain ⟨R, hR⟩ := hgrow (1 / ((k : ℝ) + 1)) (by positivity)
  refine ⟨⌈max 0 R⌉₊, fun y hy => ?_⟩
  have hRy : R < |(y : ℝ)| := (le_max_right 0 R).trans_lt ((Nat.le_ceil _).trans_lt hy)
  exact EReal.coe_le_coe_iff.mp (hR (y : ℝ) hRy)

theorem goodProfile_of_cont_growth {g : ℝ → ℝ} (hg : Continuous g)
    (hgrow : IN04.Growth (fun x => (g x : EReal))) :
    (fun q : ℚ => g (q : ℝ)) ∈ GoodProfile :=
  ⟨hasContExt_of_cont hg, hasRatGrowth_of_growth hgrow⟩

theorem extCont_eq_of_cont {g : ℝ → ℝ} (hg : Continuous g) (x : ℝ) :
    extCont (fun q : ℚ => g (q : ℝ)) x = g x :=
  ((hg.tendsto x).comp (tendsto_ratSeq x)).limUnder_eq

open Classical in
/-- Borel-measurable reconstruction of an `IN04.State` from a rational profile,
returning `fallbackState` off `GoodProfile`. -/
def profileToState (u : ℚ → ℝ) : IN04.State :=
  if hu : u ∈ GoodProfile then
    stateOfCont (extCont u) (continuous_extCont hu.1) (growth_extCont hu.1 hu.2)
  else
    fallbackState

theorem profileToState_of_cont_growth {g : ℝ → ℝ} (hg : Continuous g)
    (hgrow : IN04.Growth (fun x => (g x : EReal))) :
    profileToState (fun q : ℚ => g (q : ℝ)) = stateOfCont g hg hgrow := by
  have hgood : (fun q : ℚ => g (q : ℝ)) ∈ GoodProfile := goodProfile_of_cont_growth hg hgrow
  rw [profileToState, dite_eq_left hgood]
  ext x
  change ((extCont (fun q : ℚ => g (q : ℝ)) x : ℝ) : EReal) = (g x : EReal)
  rw [extCont_eq_of_cont hg x]

theorem measurable_profileToState : Measurable profileToState := by
  classical
  let f : ℕ → (ℚ → ℝ) → IN04.State := fun n u =>
    if u ∈ GoodProfile then approxState n u else fallbackState
  have hf : ∀ n, Measurable (f n) := fun n =>
    Measurable.ite measurableSet_goodProfile (measurable_approxState n) measurable_const
  have hlim : ∀ u, Tendsto (fun n => f n u) atTop (𝓝 (profileToState u)) := by
    intro u
    by_cases hu : u ∈ GoodProfile
    · simp only [f, profileToState, ite_eq_left hu, dite_eq_left hu]
      exact tendsto_approxState (continuous_extCont hu.1) (growth_extCont hu.1 hu.2)
        (fun q => (extCont_rat hu.1 q).symm)
    · simp only [f, profileToState, ite_eq_right hu, dite_eq_right hu]
      exact tendsto_const_nhds
  let _ : TopologicalSpace.PseudoMetrizableSpace IN04.State :=
    UniformSpace.pseudoMetrizableSpace
  exact measurable_of_tendsto_metrizable hf (tendsto_pi_nhds.mpr hlim)

/-! ### 6. Slab-localized measurable operator family on `IN04.State` -/

/-- The positive-duration state operator as a deterministic measurable function of a single
rational slab array `ℚ × ℚ → ℝ` (including the fallback). -/
def slabOp (M : ℚ × ℚ → ℝ) (f : IN04.NW) : IN04.State :=
  profileToState (evalArray f M)

theorem measurable_slabOp : Measurable slabOp :=
  Measurable.of_eval fun f => measurable_profileToState.comp (measurable_evalArray f)

/-- The operator family `IN04.Operators Kernel`: returns the seed itself at equal times (`s = t`),
and the slab-localized measurable state reconstruction at positive duration (`s < t`). -/
def op : IN04.Operators Kernel := fun q K f =>
  if h : q.s < q.t then
    slabOp (slabArray (spanToTimes q h) K) f
  else
    f.state

theorem op_eq_state_of_eq {q : IN04.Span} (hq : q.s = q.t) (K : Kernel) (f : IN04.NW) :
    op q K f = f.state := by
  have hnot : ¬ q.s < q.t := by rw [hq]; exact lt_irrefl _
  simp [op, hnot]

theorem op_eq_slabOp {q : IN04.Span} (h : q.s < q.t) (K : Kernel) :
    op q K = slabOp (slabArray (spanToTimes q h) K) := by
  funext f
  simp [op, h]

theorem op_positiveSpan_eq (q : Times) (K : Kernel) (f : IN04.NW) :
    op (IN04.positiveSpan q) K f = profileToState (rationalWedge q f K) := by
  have h : (IN04.positiveSpan q).s < (IN04.positiveSpan q).t := Rat.cast_lt.mp q.lt
  simp only [op, dite_eq_left h, spanToTimes_positiveSpan, slabOp]
  rfl

theorem measurable_op (q : IN04.Span) : Measurable (op q) := by
  by_cases h : q.s < q.t
  · have heq : op q = slabOp ∘ slabArray (spanToTimes q h) := by
      funext K
      exact op_eq_slabOp h K
    rw [heq]
    exact measurable_slabOp.comp (measurable_slabArray (spanToTimes q h))
  · have heq : op q = fun _ f => f.state := by
      funext K f
      simp [op, h]
    rw [heq]
    exact measurable_const

theorem measurable_op_eval (q : IN04.Span) (f : IN04.NW) :
    Measurable (fun K => op q K f) :=
  (measurable_pi_apply f).comp (measurable_op q)

theorem op_positiveSpan_val_of_goodProfile {q : Times} {K : Kernel} {f : IN04.NW}
    (hgood : rationalWedge q f K ∈ GoodProfile) (x : ℝ) :
    (op (IN04.positiveSpan q) K f).val x = IN04.variational K q f x := by
  rw [op_positiveSpan_eq, profileToState, dite_eq_left hgood]
  change ((extCont (rationalWedge q f K) x : ℝ) : EReal) = IN04.variational K q f x
  rw [show rationalWedge q f K = fun y : ℚ => wedgeVal K q f (y : ℝ) from rfl,
    extCont_eq_of_cont (continuous_wedgeVal K q f) x, wedgeVal_coe_eq_variational]

/-! ### 7. Reference subquadratic growth, `SameWedges` transfer, and countable simultaneous event -/

theorem growth_variational_of_parabolicUpper {K : Kernel} {q : Times}
    (hp : ParabolicUpper (q.sectionAt K)) (f : IN04.NW) :
    IN04.Growth (IN04.variational K q f) := by
  obtain ⟨h, C, hh, hC, hK⟩ := hp
  intro ε hε
  let M_sites : ℝ := f.sites.sup' f.ne fun i =>
    max 0 (((toSeed f).height i : ℝ) + C * (1 + |(i : ℝ)|))
  have hM0 : 0 ≤ M_sites := by
    obtain ⟨i, hi⟩ := f.ne
    exact (le_max_left _ _).trans (Finset.le_sup' (f := fun j =>
      max 0 (((toSeed f).height j : ℝ) + C * (1 + |(j : ℝ)|))) hi)
  refine ⟨max 1 ((M_sites + C) / ε), fun y hy => ?_⟩
  have h1 : (1 : ℝ) < |y| := lt_of_le_of_lt (le_max_left _ _) hy
  have h2 : (M_sites + C) / ε < |y| := lt_of_le_of_lt (le_max_right _ _) hy
  have h3 : M_sites + C < ε * |y| := by linarith [(div_lt_iff₀ hε).mp h2]
  rw [← wedgeVal_coe_eq_variational]
  refine EReal.coe_le_coe_iff.mpr ?_
  unfold wedgeVal wedgeOut
  refine (Finset.sup'_le_iff f.ne _).mpr fun i hi => ?_
  have hlog : Real.log (2 + |(i : ℝ)| + |y|) ≤ 1 + |(i : ℝ)| + |y| := by
    have hpos : 0 < 2 + |(i : ℝ)| + |y| := by linarith [abs_nonneg (i : ℝ), abs_nonneg y]
    linarith [Real.log_le_sub_one_of_pos hpos]
  have hquad : 0 ≤ ((i : ℝ) - y) ^ 2 / h := div_nonneg (sq_nonneg _) hh.le
  have hKi : q.sectionAt K (i : ℝ) y ≤ C * (1 + |(i : ℝ)| + |y|) := by
    have hKi' := hK (i : ℝ) y
    have hmul := mul_le_mul_of_nonneg_left hlog hC
    linarith
  have hiM : ((toSeed f).height i : ℝ) + C * (1 + |(i : ℝ)|) ≤ M_sites :=
    (le_max_right _ _).trans (Finset.le_sup' (f := fun j =>
      max 0 (((toSeed f).height j : ℝ) + C * (1 + |(j : ℝ)|))) hi)
  have hlin : ((toSeed f).height i : ℝ) + q.sectionAt K (i : ℝ) y ≤ M_sites + C * |y| := by
    linarith
  have hMy : M_sites ≤ M_sites * |y| := by nlinarith
  have hfinal : (M_sites + C) * |y| ≤ ε * y ^ 2 := by
    have hsq : |y| * |y| = y ^ 2 := by rw [← sq, sq_abs]
    have hmul : (M_sites + C) * |y| ≤ (ε * |y|) * |y| :=
      mul_le_mul_of_nonneg_right h3.le (abs_nonneg y)
    linarith [show (ε * |y|) * |y| = ε * y ^ 2 by rw [mul_assoc, hsq]]
  linarith

theorem goodProfile_of_parabolicUpper {K : Kernel} {q : Times}
    (hp : ParabolicUpper (q.sectionAt K)) (f : IN04.NW) :
    rationalWedge q f K ∈ GoodProfile := by
  refine goodProfile_of_cont_growth (continuous_wedgeVal K q f) ?_
  simpa only [wedgeVal_coe_eq_variational] using growth_variational_of_parabolicUpper hp f

theorem ae_goodProfile_of_upperLaw {DL : Law} (hu : UpperLaw DL) (q : Times) (f : IN04.NW) :
    ∀ᵐ K ∂(DL : Measure Kernel), rationalWedge q f K ∈ GoodProfile := by
  filter_upwards [hu q] with K hK
  exact goodProfile_of_parabolicUpper hK f

theorem ae_goodProfile_of_boxes {DL : Law} (hb : ReferenceBoxes DL) (q : Times) (f : IN04.NW) :
    ∀ᵐ K ∂(DL : Measure Kernel), rationalWedge q f K ∈ GoodProfile :=
  ae_goodProfile_of_upperLaw hb.dyadic.upperLaw q f

theorem ae_goodProfile_of_uniformBoxes {DL : Law} (hb : UniformReferenceBoxes DL)
    (q : Times) (f : IN04.NW) :
    ∀ᵐ K ∂(DL : Measure Kernel), rationalWedge q f K ∈ GoodProfile :=
  ae_goodProfile_of_boxes hb.boxes q f

/-- Transfer `GoodProfile` (hence continuity + subquadratic upper growth) from `DL` to any
candidate law `μ` satisfying `SameWedges μ DL`, with no extra hypothesis on `μ`. -/
theorem ae_goodProfile_of_sameWedges {μ DL : Law} (hu : UpperLaw DL)
    (hw : SameWedges μ DL) (q : Times) (f : IN04.NW) :
    ∀ᵐ K ∂(μ : Measure Kernel), rationalWedge q f K ∈ GoodProfile := by
  have hmap : (μ : Measure Kernel).map (rationalWedge q f) =
      (DL : Measure Kernel).map (rationalWedge q f) :=
    hw q f.sites f.ne (toSeed f).height
  rw [ae_iff]
  have hmeas : Measurable (rationalWedge q f) := measurable_rationalWedge q f
  have hDL : (DL : Measure Kernel) ((rationalWedge q f) ⁻¹' GoodProfileᶜ) = 0 :=
    ae_iff.mp (ae_goodProfile_of_upperLaw hu q f)
  calc (μ : Measure Kernel) {K | ¬ rationalWedge q f K ∈ GoodProfile}
      = (μ : Measure Kernel) ((rationalWedge q f) ⁻¹' GoodProfileᶜ) := rfl
    _ = ((μ : Measure Kernel).map (rationalWedge q f)) GoodProfileᶜ :=
        (Measure.map_apply hmeas measurableSet_goodProfile.compl).symm
    _ = ((DL : Measure Kernel).map (rationalWedge q f)) GoodProfileᶜ := by rw [hmap]
    _ = (DL : Measure Kernel) ((rationalWedge q f) ⁻¹' GoodProfileᶜ) :=
        Measure.map_apply hmeas measurableSet_goodProfile.compl
    _ = 0 := hDL

/-- Simultaneous probability-1 event for all positive rational intervals and all `IN04.NW` seeds. -/
def SimultaneousGood (K : Kernel) : Prop :=
  ∀ (q : Times) (f : IN04.NW),
    rationalWedge q f K ∈ GoodProfile ∧
    IN04.Growth (IN04.variational K q f) ∧
    ∀ x : ℝ, (op (IN04.positiveSpan q) K f).val x = IN04.variational K q f x

theorem ae_simultaneousGood_of_ae_goodProfile {μ : Law}
    (h : ∀ (q : Times) (f : IN04.NW), ∀ᵐ K ∂(μ : Measure Kernel),
      rationalWedge q f K ∈ GoodProfile) :
    ∀ᵐ K ∂(μ : Measure Kernel), SimultaneousGood K := by
  have hall : ∀ᵐ K ∂(μ : Measure Kernel), ∀ (q : Times) (f : IN04.NW),
      rationalWedge q f K ∈ GoodProfile :=
    ae_all_iff.mpr fun q => ae_all_iff.mpr fun f => h q f
  filter_upwards [hall] with K hK q f
  have hgood := hK q f
  have hgrow : IN04.Growth (IN04.variational K q f) := by
    have hg := growth_extCont hgood.1 hgood.2
    have heq : (fun x => (extCont (rationalWedge q f K) x : EReal)) = IN04.variational K q f := by
      funext x
      rw [show rationalWedge q f K = fun y : ℚ => wedgeVal K q f (y : ℝ) from rfl,
        extCont_eq_of_cont (continuous_wedgeVal K q f) x, wedgeVal_coe_eq_variational]
    rwa [heq] at hg
  exact ⟨hgood, hgrow, op_positiveSpan_val_of_goodProfile hgood⟩

theorem ae_simultaneousGood_of_upperLaw {DL : Law} (hu : UpperLaw DL) :
    ∀ᵐ K ∂(DL : Measure Kernel), SimultaneousGood K :=
  ae_simultaneousGood_of_ae_goodProfile (ae_goodProfile_of_upperLaw hu)

theorem ae_simultaneousGood_of_uniformBoxes {DL : Law} (hb : UniformReferenceBoxes DL) :
    ∀ᵐ K ∂(DL : Measure Kernel), SimultaneousGood K :=
  ae_simultaneousGood_of_upperLaw hb.boxes.dyadic.upperLaw

theorem ae_simultaneousGood_of_sameWedges {μ DL : Law} (hu : UpperLaw DL)
    (hw : SameWedges μ DL) :
    ∀ᵐ K ∂(μ : Measure Kernel), SimultaneousGood K :=
  ae_simultaneousGood_of_ae_goodProfile (ae_goodProfile_of_sameWedges hu hw)

theorem ae_simultaneousGood_of_uniformBoxes_sameWedges {μ DL : Law}
    (hb : UniformReferenceBoxes DL) (hw : SameWedges μ DL) :
    ∀ᵐ K ∂(μ : Measure Kernel), SimultaneousGood K :=
  ae_simultaneousGood_of_sameWedges hb.boxes.dyadic.upperLaw hw

/-- Transfer the entire `IN04.State`-valued profile law for any positive rational interval
and any seed `f : IN04.NW` through `SameWedges`. -/
theorem identDistrib_op_of_sameWedges {μ DL : Law} (hw : SameWedges μ DL)
    (q : Times) (f : IN04.NW) :
    IdentDistrib (fun K => op (IN04.positiveSpan q) K f)
      (fun L => op (IN04.positiveSpan q) L f)
      (μ : Measure Kernel) (DL : Measure Kernel) := by
  have hcomp : (fun K => op (IN04.positiveSpan q) K f) =
      profileToState ∘ rationalWedge q f := by
    funext K
    exact op_positiveSpan_eq q K f
  refine ⟨(measurable_op_eval (IN04.positiveSpan q) f).aemeasurable,
    (measurable_op_eval (IN04.positiveSpan q) f).aemeasurable, ?_⟩
  have hmap : (μ : Measure Kernel).map (rationalWedge q f) =
      (DL : Measure Kernel).map (rationalWedge q f) :=
    hw q f.sites f.ne (toSeed f).height
  rw [hcomp, ← Measure.map_map measurable_profileToState (measurable_rationalWedge q f),
    ← Measure.map_map measurable_profileToState (measurable_rationalWedge q f), hmap]

/-- Reference specialization for `REF01.DL dov` using `REF02.upper dov`: every positive
rational interval and `IN04.NW` seed almost surely lies in `GoodProfile`. -/
theorem ae_goodProfile_DL {A : IN02.SheetLaw} (dov : IN02.Source A)
    (q : Times) (f : IN04.NW) :
    ∀ᵐ L ∂(REF01.DL dov : Measure Kernel), rationalWedge q f L ∈ GoodProfile :=
  ae_goodProfile_of_uniformBoxes (REF02.uniform dov) q f

/-- Simultaneous probability-1 event under the DOV reference law `REF01.DL dov`. -/
theorem ae_simultaneousGood_DL {A : IN02.SheetLaw} (dov : IN02.Source A) :
    ∀ᵐ L ∂(REF01.DL dov : Measure Kernel), SimultaneousGood L :=
  ae_simultaneousGood_of_uniformBoxes (REF02.uniform dov)

/-- Simultaneous probability-1 event under any candidate law `μ` satisfying
`SameWedges μ (REF01.DL dov)`, with no additional growth or tail hypothesis on `μ`. -/
theorem ae_simultaneousGood_of_sameWedges_DL {A : IN02.SheetLaw} (dov : IN02.Source A)
    {μ : Law} (hw : SameWedges μ (REF01.DL dov)) :
    ∀ᵐ K ∂(μ : Measure Kernel), SimultaneousGood K :=
  ae_simultaneousGood_of_uniformBoxes_sameWedges (REF02.uniform dov) hw

/-- Combined reference and candidate simultaneous event for the DOV reference law `REF01.DL dov`. -/
theorem ae_simultaneousGood_reference {A : IN02.SheetLaw} (dov : IN02.Source A)
    {μ : Law} (hw : SameWedges μ (REF01.DL dov)) :
    (∀ᵐ L ∂(REF01.DL dov : Measure Kernel), SimultaneousGood L) ∧
    (∀ᵐ K ∂(μ : Measure Kernel), SimultaneousGood K) :=
  ⟨ae_simultaneousGood_DL dov, ae_simultaneousGood_of_sameWedges_DL dov hw⟩

end KSZ.Work.REF10

import KSZ.ConnectorIndep
import KSZ.IndependentNoise
import KSZ.StripIndep
import KSZ.FrequencyScale
import KSZ.PaperWindow

/-!
# Gaussian smoothing of the observed switching vector

The local output at every observed site is computable from the copies
and from the increments between the outer edges of the response windows.
The two exterior pieces of the Brownian input give independent Gaussian
increments. They enter additively in the two connector coordinates only.
-/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace KSZ.Window
open Endpoints

variable {W : ProfileLaw} {σ : ProbabilityMeasure ℝ} {μ : Law}
  {d : Window W σ} {c : Copies W μ} {F : Finset ℝ} {a b : ℝ}

namespace CopyModel
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω} (M : d.CopyModel c F P)

/-- Scores measured from the left edge of the interior. -/
private def score (x : ℝ) (w : (ℝ → ℝ) × Ω) :=
  w.1 (d.physical x) + M.response x (d.nearby x w.1, M.copy x w.2)

private theorem score_meas {x : ℝ} (hx : x ∈ F) : Measurable (M.score x) :=
  ((measurable_pi_apply _).comp measurable_fst).add ((M.response_meas x hx).comp
    (((d.measurable_nearby x).comp measurable_fst).prodMk ((M.copy_meas x hx).comp measurable_snd)))

private def residual (a b B : ℝ) (w : (ℝ → ℝ) × Ω) : OutputVector :=
  (M.score a w,
    fun x => if x ∈ F ∧ x ∈ Icc a b then M.score x w - M.score a w else 0,
    w.1 B - M.score b w)

private theorem residual_meas (ha : a ∈ F) (hb : b ∈ F) (B : ℝ) :
    Measurable (M.residual a b B) := by
  refine (M.score_meas ha).prodMk (Measurable.prodMk ?_
    (((measurable_pi_apply B).comp measurable_fst).sub (M.score_meas hb)))
  apply Measurable.of_eval
  intro x
  by_cases hx : x ∈ F ∧ x ∈ Icc a b
  · simp only [ite_eq_left hx]
    exact (M.score_meas hx.1).sub (M.score_meas ha)
  · simp only [ite_eq_right hx]
    exact measurable_const

private theorem score_eq (p : Profile × Ω)
    (hp : ∀ x ∈ F, M.output p (d.physical x) =
      p.1 (d.physical x) + M.response x (d.nearby x p.1,M.copy x p.2))
    {x : ℝ} (hx : x ∈ F) (hx' : x ∈ Icc a b) :
    M.score x (inside (d.physical (a-d.η/2)) (d.physical (b+d.η/2)) p.1,p.2) =
      M.output p (d.physical x) - p.1 (d.physical (a-d.η/2)) := by
  let A := d.physical (a-d.η/2)
  let B := d.physical (b+d.η/2)
  have mono : Monotone d.physical := fun _ _ h =>
    add_le_add le_rfl (mul_le_mul_of_nonneg_left h d.scale_pos.le)
  have hval (y : ℝ) (hy : y ∈ Icc (x-d.η/2) (x+d.η/2)) :
      inside A B p.1 (d.physical y) = p.1 (d.physical y) - p.1 A := by
    have hy' : d.physical y ∈ Icc A B := ⟨mono (by linarith [hy.1,hx'.1]),
      mono (by linarith [hy.2,hx'.2])⟩
    exact ite_eq_left hy'
  have hmid := hval x ⟨by linarith [d.pos],by linarith [d.pos]⟩
  have hnear : d.nearby x (inside A B p.1) = d.nearby x p.1 := by
    funext y
    unfold nearby
    split
    · next hy => rw [hval y hy,hmid]; ring
    · rfl
  change M.score x (inside A B p.1,p.2) = M.output p (d.physical x) - p.1 A
  simp only [score, hmid, hnear, hp x hx]
  ring

end CopyModel

/-- The smoothing variance is twice the length of either unused part of
the input. This representation holds for every finite choice of sites,
including coincident endpoints. -/
theorem LocalCopies.smooth {δ C : ℝ} (h : d.LocalCopies c F) (hd : d.Paper δ C)
    (ha : a ∈ F) (hb : b ∈ F) (hab : a ≤ b) :
    ∃ M : Endpoints.Residual, Endpoints.Smooth (c.law : Measure LocalizedSample)
      (d.outputVector F a b) (Endpoints.variance δ) M := by
  obtain ⟨Ω,inst,P,⟨M⟩⟩ := h
  let l := d.physical (a-2*d.η)
  let A := d.physical (a-d.η/2)
  let B := d.physical (b+d.η/2)
  let r := d.physical (b+2*d.η)
  have hscale : Endpoints.variance δ = 3/4*d.step := by rw [hd.step, Endpoints.variance]; ring
  have hv : 0 < Endpoints.variance δ := by
    rw [hscale]
    exact mul_pos (by norm_num) (d.P.hw.trans_le d.rough)
  have hl : 2*(A-l) = Endpoints.variance δ := by
    rw [hscale]
    unfold A l physical
    linarith only [d.scale_mul]
  have hr : 2*(r-B) = Endpoints.variance δ := by
    rw [hscale]
    unfold r B physical
    linarith only [d.scale_mul]
  have hi : A ≤ B :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith [d.pos]) d.scale_pos.le)
  let Q := (W : Measure Profile).prod (P : Measure Ω)
  let q := fun w : Profile × Ω => outside l A B r w.1
  let z := fun w : Profile × Ω => M.residual a b B (inside A B w.1,w.2)
  have hz : Measurable z := (M.residual_meas ha hb B).comp
    (((measurable_inside A B).comp measurable_fst).prodMk measurable_snd)
  let N : Residual := (W.prod P).map z
  have hn : MeasurePreserving z Q (N : Measure OutputVector) := ⟨hz,rfl⟩
  have hq : MeasurePreserving q Q
      ((gaussianReal 0 (Endpoints.variance δ).toNNReal).prod
        (gaussianReal 0 (Endpoints.variance δ).toNNReal)) :=
    (show MeasurePreserving (outside l A B r) (W : Measure Profile) _ from
      ⟨measurable_outside _ _ _ _,outside_law d.brownian hl hi hr hv⟩).comp measurePreserving_fst
  have hind : IndepFun q z Q := by
    have h₁ := outside_indep d.brownian (show l ≤ A by linarith) hi (show B ≤ r by linarith)
    have h₂ : IndepFun (fun _ : Ω => ()) (id : Ω → Ω) (P : Measure Ω) := indepFun_const_left () _
    exact (indep_join h₁ h₂ (measurable_outside _ _ _ _) (measurable_inside _ _)
      measurable_const measurable_id).comp measurable_fst (M.residual_meas ha hb B)
  refine ⟨N, smooth_of_map M.law (d.outputVector_meas F a b)
    (smooth_of_indep hv hn hq hind ?_)⟩
  filter_upwards [M.local_eq] with p hp
  have hscore (x : ℝ) (hx : x ∈ F) (hx' : x ∈ Icc a b) :
      M.score x (inside A B p.1,p.2) = M.output p (d.physical x) - p.1 A :=
    M.score_eq p hp hx hx'
  have hleft := hscore a ha (left_mem_Icc.mpr hab)
  have hright := hscore b hb (right_mem_Icc.mpr hab)
  have hend : inside A B p.1 B = p.1 B - p.1 A := ite_eq_left (right_mem_Icc.mpr hi)
  apply Prod.ext
  · change M.output p (d.physical a) - p.1 l = p.1 A - p.1 l + M.score a (inside A B p.1,p.2)
    rw [hleft]
    ring
  apply Prod.ext
  · funext x
    change (if x ∈ F ∧ x ∈ Icc a b then
      M.output p (d.physical x) - M.output p (d.physical a) else 0) =
      (if x ∈ F ∧ x ∈ Icc a b then
        M.score x (inside A B p.1,p.2) - M.score a (inside A B p.1,p.2) else 0)
    split
    · next hx => rw [hscore x hx.1 hx.2,hleft]; ring
    · rfl
  · change p.1 r - M.output p (d.physical b) =
      p.1 r - p.1 B + (inside A B p.1 B - M.score b (inside A B p.1,p.2))
    rw [hend,hright]
    ring

end KSZ.Window


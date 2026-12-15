import KSZ.PastFuture
import KSZ.Strip
import KSZ.SwitchLaw

/-!
# Independence of a localized strip and the following observations

The auxiliary space carries the section copies and the original kernel.
The Brownian input is sampled independently. Only the finitely many
specified output coordinates need a local formula. Relative heights
remove the common vertical shift and the exterior pin.
-/
open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
namespace KSZ.Window
open Switch

variable {W : ProfileLaw} {σ : ProbabilityMeasure ℝ} {μ : Law}
variable (d : Window W σ) (c : Copies W μ) (F : Finset ℝ)

/-- Increments in the normalized window, centered at its middle.
A local formula may ignore any part of this interval. -/
def nearby (x : ℝ) (B : ℝ → ℝ) (y : ℝ) : ℝ :=
  if y ∈ Icc (x-d.η/2) (x+d.η/2) then B (d.physical y) - B (d.physical x) else 0

theorem measurable_nearby (x : ℝ) : Measurable (d.nearby x) := by
  apply Measurable.of_eval
  intro y
  unfold nearby
  split
  · exact (measurable_pi_apply _).sub (measurable_pi_apply _)
  · exact measurable_const

/-- The tuple of copies in a finite group, padded by a deterministic zero elsewhere. -/
def groupCopies {Ω : Type} (copy : ℝ → Ω → Profile) (A : Finset ℝ)
    (ω : Ω) (x : ℝ) : Profile := if x ∈ A then copy x ω else 0

/-- A section copy may be continuously extended beyond its interval.
The response can, for example, take a clipped supremum over a smaller
window. Only its measurability and dependence on these local data matter. -/
structure CopyModel {Ω : Type} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω) where
  kernel : Ω → Kernel
  copy : ℝ → Ω → Profile
  output : Profile × Ω → (ℝ → ℝ)
  response : ℝ → ((ℝ → ℝ) × Profile) → ℝ
  copy_meas : ∀ x ∈ F, Measurable (copy x)
  response_meas : ∀ x ∈ F, Measurable (response x)
  groups : ∀ A B : Finset ℝ, A ⊆ F → B ⊆ F →
    (∀ x ∈ A, ∀ y ∈ B, d.η < |x-y|) →
      IndepFun (groupCopies copy A) (groupCopies copy B) (P : Measure Ω)
  law : MeasurePreserving (fun p : Profile × Ω => ((p.1,kernel p.2),output p))
    ((W : Measure Profile).prod (P : Measure Ω)) (c.law : Measure LocalizedSample)
  local_eq : ∀ᵐ p ∂((W : Measure Profile).prod (P : Measure Ω)), ∀ x ∈ F,
    output p (d.physical x) = p.1 (d.physical x) + response x (d.nearby x p.1,copy x p.2)

/-- The coupling can depend on the finite collection of sites. -/
def LocalCopies : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : ProbabilityMeasure Ω),
    Nonempty (d.CopyModel c F P)

private theorem phys_mono : Monotone d.physical := by
  intro x y h
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h d.scale_pos.le)

private theorem near_past (B : Profile) {v x : ℝ} (hx : x+d.η/2 ≤ v) :
    d.nearby x (past (d.physical v) B) = d.nearby x B := by
  funext y
  unfold nearby
  split
  · next hy =>
      rw [past, past, min_eq_left (d.phys_mono (hy.2.trans hx)),
        min_eq_left (d.phys_mono (show x ≤ v by linarith [d.pos]))]
      ring
  · rfl

private theorem near_future (B : Profile) {v x : ℝ} (hx : v ≤ x-d.η/2) :
    d.nearby x (future (d.physical v) B) = d.nearby x B := by
  funext y
  unfold nearby
  split
  · next hy =>
      rw [future, future, max_eq_left (d.phys_mono (hx.trans hy.1)),
        max_eq_left (d.phys_mono (show v ≤ x by linarith [d.pos]))]
      ring
  · rfl

private theorem push_indep {Ω X A B : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace B]
    {P : Measure Ω} {Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {u : Ω → X} {f : X → A} {g : X → B}
    (hu : MeasurePreserving u P Q) (hf : Measurable f) (hg : Measurable g)
    (h : IndepFun (f ∘ u) (g ∘ u) P) : IndepFun f g Q := by
  rw [indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable,
    ← hu.map_eq, Measure.map_map (hf.prodMk hg) hu.measurable,
    Measure.map_map hf hu.measurable, Measure.map_map hg hu.measurable]
  exact h.map_prod_eq_prod_map_map (hf.comp hu.measurable).aemeasurable
    (hg.comp hu.measurable).aemeasurable

private theorem strip_meas (S : Finset ℝ) (L U : Profile) (s z : ℝ) (m : Mode) (a b : ℝ) :
    Measurable (fun w => ((d.procedure c S L U s z).read w).strip F m a b) := by
  have hf (x : ℝ) : Measurable (fun w => ((d.procedure c S L U s z).read w).f x) :=
    ((ContinuousMap.measurable_eval _).comp measurable_fst.fst).add
      (measurable_const.sub ((ContinuousMap.measurable_eval _).comp measurable_fst.fst))
  have hy (x : ℝ) : Measurable (fun w => ((d.procedure c S L U s z).read w).Y x) :=
    ((measurable_pi_apply _).comp measurable_snd).add
      (measurable_const.sub ((ContinuousMap.measurable_eval _).comp measurable_fst.fst))
  unfold Data.strip
  refine Measurable.prodMk (Measurable.of_eval fun x => ?_)
    ((hf (splitAt d.η b m)).sub (hf (source d.η a m)))
  by_cases hx : x ∈ F ∧ x ∈ Icc a b
  · simp only [ite_eq_left hx, Data.readAt]
    cases m
    · exact (hf x).sub (hf (source d.η a .input))
    · exact (hy x).sub (hf (source d.η a .output))
  · simp only [ite_eq_right hx]
    exact measurable_const

private theorem remainder_meas (S : Finset ℝ) (L U : Profile) (s z v : ℝ) :
    Measurable (fun w => ((d.procedure c S L U s z).read w).remainder F v) := by
  simp only [Data.remainder,procedure,add_sub_add_right_eq_sub]
  apply Measurable.prodMk
  · apply Measurable.of_eval
    intro x
    split
    · exact ((ContinuousMap.measurable_eval _).comp measurable_fst.fst).sub
        ((ContinuousMap.measurable_eval _).comp measurable_fst.fst)
    · exact measurable_const
  · apply Measurable.of_eval
    intro x
    split
    · exact ((measurable_pi_apply _).comp measurable_snd).sub
        ((ContinuousMap.measurable_eval _).comp measurable_fst.fst)
    · exact measurable_const

namespace CopyModel
variable {d c F} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    (M : d.CopyModel c F P)

private abbrev Reading := (ℝ → ℝ) × (ℝ → Profile)

private def change (x : ℝ) (p : Reading) := M.response x (d.nearby x p.1,p.2 x)

private theorem change_meas {x : ℝ} (hx : x ∈ F) : Measurable (M.change x) :=
  (M.response_meas x hx).comp (((d.measurable_nearby x).comp measurable_fst).prodMk
    ((measurable_pi_apply x).comp measurable_snd))

private def left (m : Mode) (a b : ℝ) (p : Reading) : Strip :=
  (fun x => if x ∈ F ∧ x ∈ Icc a b then
      p.1 (d.physical x) + (if m = .input then 0 else M.change x p) -
        p.1 (d.physical (source d.η a m)) else 0,
    -p.1 (d.physical (source d.η a m)))

private def right (v : ℝ) (p : Reading) : Remainder :=
  (fun x => if v ≤ x then p.1 (d.physical x) else 0,
   fun x => if x ∈ F ∧ v+2*d.η ≤ x then p.1 (d.physical x) + M.change x p else 0)

private theorem group_meas {A : Finset ℝ} (ha : A ⊆ F) :
    Measurable (groupCopies M.copy A) := by
  apply Measurable.of_eval
  intro x
  unfold groupCopies
  split
  · next hx => exact M.copy_meas _ (ha hx)
  · exact measurable_const

private theorem eval_meas (x : ℝ) : Measurable (fun p : Reading => p.1 x) :=
  (measurable_pi_apply x).comp measurable_fst

private theorem left_meas (m : Mode) (a b : ℝ) : Measurable (M.left m a b) := by
  unfold left
  refine Measurable.prodMk (Measurable.of_eval fun x => ?_) (eval_meas _).neg
  by_cases hx : x ∈ F ∧ x ∈ Icc a b
  · simp only [ite_eq_left hx]
    refine Measurable.sub ((eval_meas _).add ?_) (eval_meas _)
    cases m
    · exact measurable_const
    · exact M.change_meas hx.1
  · simp only [ite_eq_right hx]
    exact measurable_const

private theorem right_meas (v : ℝ) : Measurable (M.right v) := by
  unfold right
  apply Measurable.prodMk
  · apply Measurable.of_eval
    intro x
    split
    · exact eval_meas _
    · exact measurable_const
  · apply Measurable.of_eval
    intro x
    by_cases hx : x ∈ F ∧ v+2*d.η ≤ x
    · simp only [ite_eq_left hx]
      exact (eval_meas _).add (M.change_meas hx.1)
    · simp only [ite_eq_right hx]
      exact measurable_const

private def asSample (p : Profile × Ω) : LocalizedSample :=
  ((p.1,M.kernel p.2),M.output p)

private def before (v : ℝ) (p : Profile × Ω) : Reading :=
  (past (d.physical v) p.1,groupCopies M.copy (F.filter (· ≤ v)) p.2)

private def after (v : ℝ) (p : Profile × Ω) : Reading :=
  (future (d.physical v) p.1,groupCopies M.copy (F.filter (v+2*d.η ≤ ·)) p.2)

private theorem split_indep (v : ℝ) :
    IndepFun (M.before v) (M.after v) ((W : Measure Profile).prod (P : Measure Ω)) := by
  have ha := Finset.filter_subset (· ≤ v) F
  have hb := Finset.filter_subset (v+2*d.η ≤ ·) F
  have hi := M.groups _ _ ha hb (by
    intro x hx y hy
    linarith only [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2,
      d.pos, neg_le_abs (x-y)])
  exact indep_join (d.brownian.past_future (d.physical v)) hi
    (measurable_past _) (measurable_future _) (M.group_meas ha) (M.group_meas hb)

private theorem left_eq (S : Finset ℝ) (L U : Profile) (s z : ℝ)
    (m : Mode) (a b : ℝ) (hab : a ≤ b) :
    M.left m a b ∘ M.before (splitAt d.η b m) =ᵐ[
      (W : Measure Profile).prod (P : Measure Ω)]
      (fun w => ((d.procedure c S L U s z).read w).strip F m a b) ∘ M.asSample := by
  filter_upwards [M.local_eq] with p hp
  have hsrc : source d.η a m ≤ splitAt d.η b m := by
    cases m <;> simp [source, splitAt] <;> linarith [d.pos]
  have hin {x v : ℝ} (hx : x ≤ v) :
      past (d.physical v) p.1 (d.physical x) = p.1 (d.physical x) - p.1 (d.physical v) := by
    rw [past,min_eq_left (d.phys_mono hx)]
  apply Prod.ext
  · funext x
    simp only [Function.comp_apply, left, before, Data.strip, procedure, asSample, hin hsrc]
    by_cases hx : x ∈ F ∧ x ∈ Icc a b
    · rw [ite_eq_left hx, ite_eq_left hx]
      cases m
      · simp only [Data.readAt, splitAt, ↓reduceIte, hin hx.2.2]
        ring
      · have hxv : x ≤ b + 2*d.η := by linarith [d.pos, hx.2.2]
        have hx' : x + d.η/2 ≤ b + 2*d.η := by linarith [d.pos, hx.2.2]
        have hmem : x ∈ F.filter (· ≤ b+2*d.η) := Finset.mem_filter.mpr ⟨hx.1,hxv⟩
        simp only [Data.readAt, splitAt, ite_eq_right (show Mode.output ≠ .input by decide),
          hin hxv,
          change, d.near_past _ hx', groupCopies, ite_eq_left hmem, hp x hx.1]
        ring
    · rw [ite_eq_right hx, ite_eq_right hx]
  · simp only [Function.comp_apply, left, before, Data.strip, procedure, asSample, hin hsrc]
    ring

private theorem right_eq (S : Finset ℝ) (L U : Profile) (s z v : ℝ) :
    M.right v ∘ M.after v =ᵐ[(W : Measure Profile).prod (P : Measure Ω)]
      (fun w => ((d.procedure c S L U s z).read w).remainder F v) ∘ M.asSample := by
  filter_upwards [M.local_eq] with p hp
  have hout {x : ℝ} (hx : v ≤ x) :
      future (d.physical v) p.1 (d.physical x) = p.1 (d.physical x) - p.1 (d.physical v) := by
    rw [future,max_eq_left (d.phys_mono hx)]
  apply Prod.ext
  · funext x
    simp only [Function.comp_apply, right, after, Data.remainder, procedure, asSample,
      add_sub_add_right_eq_sub]
    by_cases hx : v ≤ x
    · rw [ite_eq_left hx, ite_eq_left hx,hout hx]
    · rw [ite_eq_right hx, ite_eq_right hx]
  · funext x
    simp only [Function.comp_apply, right, after, Data.remainder, procedure, asSample,
      add_sub_add_right_eq_sub]
    by_cases hx : x ∈ F ∧ v+2*d.η ≤ x
    · have hxv : v ≤ x := by linarith [d.pos, hx.2]
      have hx' : v ≤ x-d.η/2 := by linarith [d.pos, hx.2]
      have hmem : x ∈ F.filter (v+2*d.η ≤ ·) := Finset.mem_filter.mpr hx
      simp only [ite_eq_left hx,hout hxv,change,d.near_future _ hx',groupCopies,
        ite_eq_left hmem,hp x hx.1]
      ring
    · rw [ite_eq_right hx, ite_eq_right hx]

end CopyModel

namespace LocalCopies
variable {d c F}

/-- A stretch up to any candidate endpoint is independent of the
remaining observations relative to the connecting input height. -/
theorem indep (h : d.LocalCopies c F) (S : Finset ℝ) (L U : Profile) (s z : ℝ)
    (m : Mode) (a b : ℝ) (hab : a ≤ b) :
    IndepFun (fun w => ((d.procedure c S L U s z).read w).strip F m a b)
      (fun w => ((d.procedure c S L U s z).read w).remainder F (splitAt d.η b m))
      (c.law : Measure LocalizedSample) := by
  obtain ⟨Ω,inst,P,⟨M⟩⟩ := h
  have hi := (M.split_indep (splitAt d.η b m)).comp (M.left_meas m a b)
    (M.right_meas (splitAt d.η b m))
  exact push_indep M.law (d.strip_meas c F S L U s z m a b)
    (d.remainder_meas c F S L U s z _) (hi.congr
      (M.left_eq S L U s z m a b hab) (M.right_eq S L U s z _))

/-- An input start reads the height at zero from the exterior anchor.
Only the connecting height of the initial input strip is used. -/
theorem initial (h : d.LocalCopies c F) (S : Finset ℝ) (L U : Profile) (s z : ℝ)
    (hp : d.pin = d.P.a - d.step/2) :
    IndepFun (fun w : LocalizedSample => w.1.1 d.P.a + (z - w.1.1 d.pin))
      (fun w => ((d.procedure c S L U s z).read w).remainder F 0)
      (c.law : Measure LocalizedSample) := by
  have hi := (h.indep S L U s z .input (0-2*d.η) 0 (by linarith [d.pos])).comp
    (show Measurable (fun p : Strip => p.2 + z) from measurable_snd.add measurable_const)
    measurable_id
  refine hi.congr (ae_of_all _ fun w => ?_) (ae_of_all _ fun _ => rfl)
  simp only [Function.comp_apply, Data.strip, procedure, source, splitAt, ↓reduceIte,
    d.physical_zero, d.physical_anchor hp]
  ring

end LocalCopies
end KSZ.Window


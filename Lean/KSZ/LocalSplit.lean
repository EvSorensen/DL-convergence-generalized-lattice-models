import KSZ.StripIndep

/-!
# Localized observations on either side of a split

The two readings are centered at the same Brownian input height.
Their output sites are chosen before sampling. Each response window
must remain on its own side of the cut, and the copy groups must be
strictly separated.
-/
open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
namespace KSZ.Window
variable {W : ProfileLaw} {σ : ProbabilityMeasure ℝ} {μ : Law}
variable (d : Window W σ)

abbrev Side := (ℝ → ℝ) × (ℝ → ℝ)

def beforeCut (v : ℝ) (A : Finset ℝ) (w : LocalizedSample) : Side :=
  (fun x => if x ≤ v then w.1.1 (d.physical x) - w.1.1 (d.physical v) else 0,
   fun x => if x ∈ A then w.2 (d.physical x) - w.1.1 (d.physical v) else 0)

def afterCut (v : ℝ) (B : Finset ℝ) (w : LocalizedSample) : Side :=
  (fun x => if v ≤ x then w.1.1 (d.physical x) - w.1.1 (d.physical v) else 0,
   fun x => if x ∈ B then w.2 (d.physical x) - w.1.1 (d.physical v) else 0)

private theorem side_meas (v : ℝ) (A : Finset ℝ) (p : ℝ → Prop) [DecidablePred p] :
    Measurable (fun w : LocalizedSample =>
      (fun x => if p x then w.1.1 (d.physical x) - w.1.1 (d.physical v) else 0,
       fun x => if x ∈ A then w.2 (d.physical x) - w.1.1 (d.physical v) else 0)) := by
  have hm (x : ℝ) : Measurable fun w : LocalizedSample => w.1.1 (d.physical x) :=
    (ContinuousMap.measurable_eval _).comp measurable_fst.fst
  apply Measurable.prodMk
  · apply Measurable.of_eval
    intro x
    split
    · exact (hm x).sub (hm v)
    · exact measurable_const
  · apply Measurable.of_eval
    intro x
    split
    · exact ((measurable_pi_apply _).comp measurable_snd).sub (hm v)
    · exact measurable_const

theorem beforeCut_meas (v : ℝ) (A : Finset ℝ) : Measurable (d.beforeCut v A) :=
  d.side_meas v A (· ≤ v)

theorem afterCut_meas (v : ℝ) (B : Finset ℝ) : Measurable (d.afterCut v B) :=
  d.side_meas v B (v ≤ ·)

private theorem physical_order : Monotone d.physical := fun _ _ h =>
  add_le_add le_rfl (mul_le_mul_of_nonneg_left h d.scale_pos.le)

variable {d} {c : Copies W μ} {F A B : Finset ℝ} {v : ℝ}
namespace CopyModel
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω} (M : d.CopyModel c F P)

/-- On a specified side, the only needed inputs are the relative
Brownian heights and the copies belonging to the specified group. -/
private def sideFrom (p : ℝ → Prop) [DecidablePred p] (A : Finset ℝ)
    (w : (ℝ → ℝ) × (ℝ → Profile)) : Side :=
  (fun x => if p x then w.1 (d.physical x) else 0,
   fun x => if x ∈ A then
     w.1 (d.physical x) + M.response x (d.nearby x w.1, w.2 x) else 0)

private theorem sideFrom_meas (p : ℝ → Prop) [DecidablePred p] (ha : A ⊆ F) :
    Measurable (M.sideFrom p A) := by
  unfold sideFrom
  apply Measurable.prodMk
  · apply Measurable.of_eval
    intro x
    split
    · exact (measurable_pi_apply _).comp measurable_fst
    · exact measurable_const
  · apply Measurable.of_eval
    intro x
    split
    · next hx =>
        exact ((measurable_pi_apply _).comp measurable_fst).add
          ((M.response_meas x (ha hx)).comp
            (((d.measurable_nearby x).comp measurable_fst).prodMk
              ((measurable_pi_apply x).comp measurable_snd)))
    · exact measurable_const

private theorem copies_meas (ha : A ⊆ F) : Measurable (groupCopies M.copy A) := by
  apply Measurable.of_eval
  intro x
  unfold groupCopies
  split
  · next hx => exact M.copy_meas _ (ha hx)
  · exact measurable_const

private theorem sideFrom_eq (p : ℝ → Prop) [DecidablePred p] (ha : A ⊆ F)
    (hwin : ∀ x ∈ A, ∀ y ∈ Icc (x-d.η/2) (x+d.η/2), p y)
    (g : Profile → ℝ → ℝ) (hg : ∀ w : Profile, ∀ y, p y →
      g w (d.physical y) = w (d.physical y) - w (d.physical v)) :
    M.sideFrom p A ∘ (fun w : Profile × Ω => (g w.1,groupCopies M.copy A w.2)) =ᵐ[
      (W : Measure Profile).prod (P : Measure Ω)]
    (fun w => (fun x => if p x then w.1 (d.physical x) - w.1 (d.physical v) else 0,
       fun x => if x ∈ A then M.output w (d.physical x) - w.1 (d.physical v) else 0)) := by
  filter_upwards [M.local_eq] with w hw
  apply Prod.ext
  · funext x
    simp only [sideFrom,Function.comp_apply]
    split
    · next hx => exact hg w.1 x hx
    · rfl
  · funext x
    simp only [sideFrom,Function.comp_apply]
    split
    · next hx =>
        have hx' := hwin x hx x ⟨by linarith [d.pos],by linarith [d.pos]⟩
        have he : d.nearby x (g w.1) = d.nearby x w.1 := by
          funext y
          unfold nearby
          split
          · next hy => rw [hg _ _ (hwin x hx y hy),hg _ _ hx']; ring
          · rfl
        rw [hg _ _ hx', he, groupCopies, ite_eq_left hx, hw x (ha hx)]
        ring
    · rfl

end CopyModel

/-- Each side sees the input up to the common split, and the stipulated
outputs. Independence holds for these entire observations. -/
theorem LocalCopies.split (h : d.LocalCopies c F) (ha : A ⊆ F) (hb : B ⊆ F)
    (ha' : ∀ x ∈ A, x+d.η/2 ≤ v) (hb' : ∀ x ∈ B, v ≤ x-d.η/2)
    (hab : ∀ x ∈ A, ∀ y ∈ B, d.η < |x-y|) :
    IndepFun (d.beforeCut v A) (d.afterCut v B) (c.law : Measure LocalizedSample) := by
  obtain ⟨Ω,inst,P,⟨M⟩⟩ := h
  let f := fun w : Profile × Ω => ((w.1,M.kernel w.2),M.output w)
  have hi := indep_join (d.brownian.past_future (d.physical v)) (M.groups A B ha hb hab)
    (measurable_past _) (measurable_future _) (M.copies_meas ha) (M.copies_meas hb)
  have hp := M.sideFrom_eq (v := v) (· ≤ v) ha
    (fun x hx _ hy => hy.2.trans (ha' x hx)) (past (d.physical v))
    (fun _ _ hy => by rw [past,min_eq_left (d.physical_order hy)])
  have hf := M.sideFrom_eq (v := v) (v ≤ ·) hb
    (fun x hx _ hy => (hb' x hx).trans hy.1) (future (d.physical v))
    (fun _ _ hy => by rw [future,max_eq_left (d.physical_order hy)])
  have hi' : IndepFun (d.beforeCut v A ∘ f) (d.afterCut v B ∘ f)
      ((W : Measure Profile).prod (P : Measure Ω)) :=
    (hi.comp (M.sideFrom_meas (· ≤ v) ha) (M.sideFrom_meas (v ≤ ·) hb)).congr hp hf
  have hm := d.beforeCut_meas v A
  have hn := d.afterCut_meas v B
  rw [indepFun_iff_map_prod_eq_prod_map_map hm.aemeasurable hn.aemeasurable, ← M.law.map_eq,
    Measure.map_map (hm.prodMk hn) M.law.measurable, Measure.map_map hm M.law.measurable,
    Measure.map_map hn M.law.measurable]
  exact hi'.map_prod_eq_prod_map_map (hm.comp M.law.measurable).aemeasurable
    (hn.comp M.law.measurable).aemeasurable

end KSZ.Window


import KSZ.OuterBlocks
import KSZ.LocalSplit

/-!
# Independence of the exterior blocks

A fixed cut at either of the inner endpoints isolates the corresponding
exterior output. The middle vector only involves differences.
-/
open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
namespace KSZ.Window
open Endpoints

variable {W : ProfileLaw} {σ : ProbabilityMeasure ℝ} {μ : Law}
variable (d : Window W σ)

private def readLeft (a : ℝ) (p : Side) : Plane :=
  (p.1 (d.innerLeft a) - p.1 (d.outerLeft a),p.1 (d.innerLeft a) - p.2 (d.outerLeft a))

private def readRight (b : ℝ) (p : Side) : Plane :=
  (p.1 (d.outerRight b) - p.1 (d.innerRight b),p.2 (d.outerRight b) - p.1 (d.innerRight b))

private def readInterior (F : Finset ℝ) (a b : ℝ) (p : Side) : OutputVector :=
  (p.2 a - p.1 (d.innerLeft a),
    fun x => if x ∈ F ∧ x ∈ Icc a b then p.2 x - p.2 a else 0,
    p.1 (d.innerRight b) - p.2 b)

private theorem one (x : ℝ) : Measurable fun p : Side => p.1 x :=
  (measurable_pi_apply _).comp measurable_fst
private theorem two (x : ℝ) : Measurable fun p : Side => p.2 x :=
  (measurable_pi_apply _).comp measurable_snd

private theorem readLeft_meas (a : ℝ) : Measurable (d.readLeft a) :=
  ((one _).sub (one _)).prodMk ((one _).sub (two _))

private theorem readRight_meas (b : ℝ) : Measurable (d.readRight b) :=
  ((one _).sub (one _)).prodMk ((two _).sub (one _))

private theorem readInterior_meas (F : Finset ℝ) (a b : ℝ) :
    Measurable (d.readInterior F a b) := by
  refine ((two _).sub (one _)).prodMk (Measurable.prodMk ?_ ((one _).sub (two _)))
  apply Measurable.of_eval
  intro x
  by_cases h : x ∈ F ∧ x ∈ Icc a b
  · simp only [ite_eq_left h]
    exact (two _).sub (two _)
  · simp only [ite_eq_right h]
    exact measurable_const

variable {d} {F : Finset ℝ} {c : Copies W μ} {a b : ℝ}

private theorem recover_interior (w : LocalizedSample) (p : Side) (z : ℝ)
    (ha : a ∈ F) (hb : b ∈ F) (hab : a ≤ b)
    (hl : p.1 (d.innerLeft a) = w.1.1 (d.physical (d.innerLeft a)) - z)
    (hr : p.1 (d.innerRight b) = w.1.1 (d.physical (d.innerRight b)) - z)
    (hy : ∀ x ∈ watched F a b, p.2 x = w.2 (d.physical x) - z) :
    d.readInterior F a b p = d.interior F a b w := by
  have hA := hy a (Finset.mem_filter.mpr ⟨ha,left_mem_Icc.mpr hab⟩)
  have hB := hy b (Finset.mem_filter.mpr ⟨hb,right_mem_Icc.mpr hab⟩)
  simp only [readInterior,interior,outputVector,hl,hr,hA,hB,sub_sub_sub_cancel_right]
  congr 2
  funext x
  split
  · next hx => rw [hy x (Finset.mem_filter.mpr hx),sub_sub_sub_cancel_right]
  · rfl

theorem inner_le (d : Window W σ) (hab : a ≤ b) : d.innerLeft a ≤ d.innerRight b := by
  unfold innerLeft innerRight outerLeft outerRight
  linarith [d.pos]

theorem outer_le (d : Window W σ) (a : ℝ) : d.outerLeft a ≤ d.innerLeft a := by
  unfold innerLeft
  linarith [d.pos]

theorem le_outer (d : Window W σ) (b : ℝ) : d.innerRight b ≤ d.outerRight b := by
  unfold innerRight
  linarith [d.pos]

theorem LocalCopies.left_indep (h : d.LocalCopies c (d.expanded F))
    (ha : a ∈ F) (hb : b ∈ F) (hab : a ≤ b) :
    IndepFun (d.leftPair a) (fun w => (d.interior F a b w,d.rightPair b w))
      (c.law : Measure LocalizedSample) := by
  let A : Finset ℝ := {d.outerLeft a}
  let B := insert (d.outerRight b) (watched F a b)
  have hA : A ⊆ d.expanded F := Finset.singleton_subset_iff.mpr (d.outerLeft_mem ha)
  have hB : B ⊆ d.expanded F := Finset.insert_subset (d.outerRight_mem hb)
    ((Finset.filter_subset _ _).trans (d.subset_expanded _))
  have hx (x : ℝ) (hx : x ∈ A) : x = a-2*d.η := Finset.mem_singleton.mp hx
  have hy (y : ℝ) (hy : y ∈ B) : a ≤ y := by
    rcases Finset.mem_insert.mp hy with rfl | hy
    · unfold outerRight
      linarith [d.pos]
    · exact (Finset.mem_filter.mp hy).2.1
  have hi := h.split (v := d.innerLeft a) hA hB
    (fun x h => by rw [hx x h]; exact le_rfl)
    (fun y h => by unfold innerLeft outerLeft; linarith [hy y h,d.pos])
    (fun x h₁ y h₂ => by linarith [hx x h₁,hy y h₂,d.pos,neg_le_abs (x-y)])
  refine (hi.comp (d.readLeft_meas a)
    ((d.readInterior_meas F a b).prodMk (d.readRight_meas b))).congr
      (ae_of_all _ fun w => ?_) (ae_of_all _ fun w => ?_)
  · simp only [Function.comp_apply,readLeft,beforeCut,le_refl,d.outer_le,
      A,Finset.mem_singleton,ite_true,leftPair,sub_sub_sub_cancel_right]
  · apply Prod.ext
    · exact recover_interior w (d.afterCut (d.innerLeft a) B w)
        (w.1.1 (d.physical (d.innerLeft a))) ha hb hab
        (ite_eq_left le_rfl) (ite_eq_left (d.inner_le hab))
        (fun x hx => ite_eq_left (Finset.mem_insert_of_mem hx))
    · have he := (d.inner_le hab).trans (d.le_outer b)
      simp only [Function.comp_apply,readRight,afterCut,B,Finset.mem_insert_self,
        d.inner_le hab,he,ite_true,rightPair,sub_sub_sub_cancel_right]

theorem LocalCopies.right_indep (h : d.LocalCopies c (d.expanded F))
    (ha : a ∈ F) (hb : b ∈ F) (hab : a ≤ b) :
    IndepFun (d.interior F a b) (d.rightPair b) (c.law : Measure LocalizedSample) := by
  let A := watched F a b
  let B : Finset ℝ := {d.outerRight b}
  have hA : A ⊆ d.expanded F := (Finset.filter_subset _ _).trans (d.subset_expanded _)
  have hB : B ⊆ d.expanded F := Finset.singleton_subset_iff.mpr (d.outerRight_mem hb)
  have hx (x : ℝ) (hx : x ∈ A) : x ≤ b := (Finset.mem_filter.mp hx).2.2
  have hy (y : ℝ) (hy : y ∈ B) : y = b+2*d.η := Finset.mem_singleton.mp hy
  have hi := h.split (v := d.innerRight b) hA hB
    (fun x h => by unfold innerRight outerRight; linarith [hx x h,d.pos])
    (fun y h => by rw [hy y h]; exact le_rfl)
    (fun x h₁ y h₂ => by linarith [hx x h₁,hy y h₂,d.pos,neg_le_abs (x-y)])
  refine (hi.comp (d.readInterior_meas F a b) (d.readRight_meas b)).congr
    (ae_of_all _ fun w => ?_) (ae_of_all _ fun w => ?_)
  · exact recover_interior w (d.beforeCut (d.innerRight b) A w)
      (w.1.1 (d.physical (d.innerRight b))) ha hb hab
      (ite_eq_left (d.inner_le hab)) (ite_eq_left le_rfl)
      (fun x hx => ite_eq_left hx)
  · simp only [Function.comp_apply,readRight,afterCut,le_refl,d.le_outer,
      B,Finset.mem_singleton,ite_true,rightPair,sub_sub_sub_cancel_right]

end KSZ.Window

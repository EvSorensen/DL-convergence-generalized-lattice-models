import KSZ.PastFuture
import KSZ.FourierGaussian

/-!
# Gaussian increments outside an observation interval

The two exterior increments form a Gaussian pair independent of the
whole interior path of relative heights. Both common endpoints are
allowed. The pair law uses the variance-two normalization.
-/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace KSZ.Endpoints

def inside (a b : ℝ) (B : Profile) (x : ℝ) :=
  if x ∈ Icc a b then B x - B a else 0

def outside (l a b r : ℝ) (B : Profile) : Plane := (B a - B l, B r - B b)

theorem measurable_inside (a b : ℝ) : Measurable (inside a b) := by
  apply Measurable.of_eval
  intro x
  unfold inside
  split
  · exact (ContinuousMap.measurable_eval x).sub (ContinuousMap.measurable_eval a)
  · exact measurable_const

theorem measurable_outside (l a b r : ℝ) : Measurable (outside l a b r) :=
  ((ContinuousMap.measurable_eval a).sub (ContinuousMap.measurable_eval l)).prodMk
    ((ContinuousMap.measurable_eval r).sub (ContinuousMap.measurable_eval b))

variable {W : ProfileLaw}

private theorem ordered_cov (hw : TwoSided W) {s t x y : ℝ}
    (hs : s ≤ t) (ht : t ≤ x) (hx : x ≤ y) :
    covariance (fun B : Profile => B t - B s) (fun B : Profile => B y - B x)
      (W : Measure Profile) = 0 := by
  rw [hw.covariance_increments,
    abs_of_nonpos (sub_nonpos.mpr ht),
    abs_of_nonpos (sub_nonpos.mpr (hs.trans (ht.trans hx))),
    abs_of_nonpos (sub_nonpos.mpr (ht.trans hx)),
    abs_of_nonpos (sub_nonpos.mpr (hs.trans ht))]
  ring

/-- The intervals indexed by one family may overlap arbitrarily.
Only the cross-covariances between the two families are relevant. -/
private theorem disjoint_families (hw : TwoSided W) {ι κ : Type*}
    (a b : ι → ℝ) (c d : κ → ℝ) (hl : ∀ i, a i ≤ b i) (hr : ∀ j, c j ≤ d j)
    (h : ∀ i j, b i ≤ c j ∨ d j ≤ a i) :
    IndepFun (fun (B : Profile) i => B (b i) - B (a i))
      (fun (B : Profile) j => B (d j) - B (c j)) (W : Measure Profile) := by
  apply IsGaussianProcess.indepFun_of_covariance_eq_zero
  · let s := Sum.elim a c
    let t := Sum.elim b d
    have he : Sum.elim (fun i (B : Profile) => B (b i) - B (a i))
        (fun j (B : Profile) => B (d j) - B (c j)) =
        (fun k (B : Profile) => B (t k) - B (s k)) := by
      funext k
      cases k <;> rfl
    rw [he]
    apply hw.isGaussianProcess.of_isGaussianProcess
    intro i
    exact ⟨{s i,t i},
      { toFun v := v ⟨t i, by simp⟩ - v ⟨s i, by simp⟩
        map_add' x y := by simp; ring
        map_smul' u x := by simp; ring }, by simp⟩
  · exact fun _ =>
      ((ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)).aemeasurable
  · exact fun _ =>
      ((ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)).aemeasurable
  intro i j
  rcases h i j with hij | hij
  · exact ordered_cov hw (hl i) hij (hr j)
  · rw [covariance_comm]
    exact ordered_cov hw (hr j) hij (hl i)

theorem outside_indep (hw : TwoSided W) {l a b r : ℝ} (hl : l ≤ a) (hab : a ≤ b)
    (hr : b ≤ r) : IndepFun (outside l a b r) (inside a b) (W : Measure Profile) := by
  let s : Bool → ℝ := fun i => if i then l else b
  let t : Bool → ℝ := fun i => if i then a else r
  let y : ℝ → ℝ := fun x => if x ∈ Icc a b then x else a
  have hy (x : ℝ) : y x ∈ Icc a b := by
    unfold y
    split
    · assumption
    · exact left_mem_Icc.mpr hab
  have hi := disjoint_families hw s t (fun _ : ℝ => a) y
    (by rintro (_|_); exact hr; exact hl) (fun x => (hy x).1)
    (by rintro (_|_) x; exact Or.inr (hy x).2; exact Or.inl le_rfl)
  have he : inside a b = fun (B : Profile) x => B (y x) - B a := by
    funext B x
    by_cases hx : x ∈ Icc a b <;> simp only [inside,y,hx,ite_true,ite_false,sub_self]
  rw [he]
  exact hi.comp (show Measurable (fun f : Bool → ℝ => (f true, f false)) from
    (measurable_pi_apply true).prodMk (measurable_pi_apply false)) measurable_id

theorem outside_law (hw : TwoSided W) {l a b r v : ℝ} (hl : 2*(a-l) = v)
    (hab : a ≤ b) (hr : 2*(r-b) = v) (hv : 0 < v) :
    (W : Measure Profile).map (outside l a b r) =
      (gaussianReal 0 v.toNNReal).prod (gaussianReal 0 v.toNNReal) := by
  have hla : l ≤ a := by linarith
  have hbr : b ≤ r := by linarith
  have hi : IndepFun (fun B : Profile => B a - B l) (fun B : Profile => B r - B b)
      (W : Measure Profile) :=
    (hw.independentBlocks (fun _ : Unit => l) (fun _ => a) (fun _ : Unit => b) (fun _ => r)
      a (fun _ => ⟨hla,le_rfl⟩) (fun _ => ⟨hab,hab.trans hbr⟩)).comp
      (measurable_pi_apply ()) (measurable_pi_apply ())
  have h₁ := hw.increment_law l a
  have h₂ := hw.increment_law b r
  rw [abs_of_nonneg (sub_nonneg.mpr hla),hl] at h₁
  rw [abs_of_nonneg (sub_nonneg.mpr hbr),hr] at h₂
  exact (hi.map_prod_eq_prod_map_map h₁.aemeasurable h₂.aemeasurable).trans
    (by rw [h₁.map_eq,h₂.map_eq])

end KSZ.Endpoints


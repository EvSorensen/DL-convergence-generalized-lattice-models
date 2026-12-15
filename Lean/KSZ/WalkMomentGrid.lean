import KSZ.WalkMomentSum

/-!
# Fourth moments on integer station intervals

Independence of the final summand and the preceding partial sum yields
the exact quadratic dependence on the number of stations.
-/

open MeasureTheory ProbabilityTheory
noncomputable section
namespace KSZ.Model.Stationary

attribute [local instance] diff_probability

namespace WalkMoment

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem centered_sum {ι : Type*} {X : ι → Ω → ℝ} {a b : ℝ}
    (h : ∀ k, Centered μ (X k) a b) (hi : iIndepFun X μ) (s : Finset ι) :
    Centered μ (∑ k ∈ s, X k) (s.card*a)
      (s.card*b + 3*(s.card:ℝ)*(s.card-1)*a^2) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty,Finset.sum_empty,Nat.cast_zero,zero_mul,mul_zero,zero_add]
    exact ⟨measurable_const,memLp_const 0,by simp,by simp,by simp⟩
  | @insert i s his ih =>
    have he := ih.add (h i) (hi.indepFun_finsetSum_of_notMem (fun k => (h k).meas) his)
    rw [Finset.sum_insert his,add_comm (X i),Finset.card_insert_of_notMem his,Nat.cast_succ]
    convert he using 1 <;> ring

/-- The integral and fourth moment of each summand are the corresponding
integrals under the one-site law. -/
theorem centered_coordinate (b : Boundary) (c : Scales)
    (hmean : c.mx - c.my = ∫ z, z ∂b.diffLaw) (k : ℤ) :
    Centered (iid ℤ b.diffLaw) (fun A => A k - (c.mx-c.my))
      (∫ z, (z - (c.mx-c.my))^2 ∂b.diffLaw)
      (∫ z, (z - (c.mx-c.my))^4 ∂b.diffLaw) := by
  have he : MeasurePreserving (fun A : Layer => A k) (iid ℤ b.diffLaw) b.diffLaw :=
    measurePreserving_eval_infinitePi (fun _ => b.diffLaw) k
  refine ⟨(measurable_pi_apply k).sub measurable_const,
    ((diff_fourth b).comp_measurePreserving he).sub (memLp_const _),?_,?_,?_⟩
  · have hi : Integrable id b.diffLaw := (diff_fourth b).integrable (by norm_num)
    have hx : Integrable (fun A : Layer => A k) (iid ℤ b.diffLaw) :=
      he.integrable_comp_of_integrable hi
    rw [integral_sub hx (integrable_const _),← integral_map he.aemeasurable
      (f := fun x : ℝ => x) measurable_id.aestronglyMeasurable,he.map_eq,hmean]
    simp
  · rw [← integral_map he.aemeasurable (f := fun z => (z - (c.mx-c.my))^2)
      (by fun_prop),he.map_eq]
  · rw [← integral_map he.aemeasurable (f := fun z => (z - (c.mx-c.my))^4)
      (by fun_prop),he.map_eq]

end WalkMoment

/-- Uniform fourth-moment bound for sums over any finite set of starts. -/
theorem walk_sum_moment (b : Boundary) (c : Scales) (hmean : c.mx - c.my = ∫ z, z ∂b.diffLaw) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : Finset ℤ,
      Integrable (fun A : Layer => (∑ i ∈ s, (A i - (c.mx-c.my)))^4) (iid ℤ b.diffLaw) ∧
      (∫ A : Layer, (∑ i ∈ s, (A i - (c.mx-c.my)))^4 ∂iid ℤ b.diffLaw) ≤ C * (s.card:ℝ)^2 := by
  let v := ∫ z, (z - (c.mx-c.my))^2 ∂b.diffLaw
  let q := ∫ z, (z - (c.mx-c.my))^4 ∂b.diffLaw
  have hq : 0 ≤ q := integral_nonneg (fun z => by positivity)
  refine ⟨1 + q + 3*v^2,by positivity,?_⟩
  intro s
  let X := fun (i : ℤ) (A : Layer) => A i - (c.mx-c.my)
  have hi : iIndepFun X (iid ℤ b.diffLaw) :=
    iIndepFun_infinitePi (X := fun (_ : ℤ) (x : ℝ) => x - (c.mx-c.my)) (by fun_prop)
  have hs : WalkMoment.Centered (iid ℤ b.diffLaw) (∑ i ∈ s, X i)
      (s.card*v) (s.card*q + 3*(s.card:ℝ)*(s.card-1)*v^2) :=
    WalkMoment.centered_sum (WalkMoment.centered_coordinate b c hmean) hi s
  have h4 := hs.fourth
  have hi4 := hs.int (n := 4) (by decide)
  simp only [Finset.sum_apply, X] at h4 hi4
  refine ⟨hi4,h4.le.trans ?_⟩
  have hc : (s.card:ℝ) ≤ (s.card:ℝ)^2 := by
    exact_mod_cast (show s.card ≤ s.card^2 by nlinarith)
  linarith [mul_le_mul_of_nonneg_right hc hq,sq_nonneg (s.card:ℝ),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) s.card) (sq_nonneg v)]

end KSZ.Model.Stationary


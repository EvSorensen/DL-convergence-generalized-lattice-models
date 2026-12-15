import KSZ.WalkMomentGrid
import KSZ.WalkMomentLin

/-!
# Fourth moments of the scaled two-sided walk

The square of the spatial scale and the fourth power of the vertical
scale grow at the same rate. After interpolation the bound holds
simultaneously for every pair of real positions and every mesh.
-/

open MeasureTheory
noncomputable section
namespace KSZ.Model.Stationary

attribute [local instance] diff_probability

namespace WalkMoment

private theorem scaling (c : Scales) (n : ℕ) (C x y : ℝ) :
    64*((vertical c n)⁻¹ ^ 4 * C) * (space c n * y - space c n * x)^2 =
      (64*C*c.β^2/c.α^4) * |y-x|^2 := by
  have hn : 0 < N n := by unfold N; positivity
  have he : N n ^ (2/3 : ℝ) = (N n ^ (1/3 : ℝ))^2 := by
    rw [← Real.rpow_mul_natCast hn.le]
    norm_num
  unfold space vertical
  rw [he,sq_abs]
  have ht := Real.rpow_pos_of_pos hn (1/3:ℝ)
  have ha := c.ha
  field_simp

theorem forward (b : Boundary) (c : Scales) (n : ℕ) {C : ℝ} (hc : 0 < C)
    (hs : ∀ s : Finset ℤ,
      Integrable (fun A : Layer => (∑ i ∈ s, (A i - (c.mx-c.my)))^4) (iid ℤ b.diffLaw) ∧
      (∫ A : Layer, (∑ i ∈ s, (A i - (c.mx-c.my)))^4 ∂iid ℤ b.diffLaw) ≤ C * (s.card:ℝ)^2)
    (x y : ℝ) (hxy : x ≤ y) :
    Bound (iid ℤ b.diffLaw) (fun A => walk c n A y - walk c n A x)
      ((64*C*c.β^2/c.α^4) * |y-x|^2) := by
  let F := fun (A : Layer) (i : ℤ) => (pinned A i - (c.mx-c.my)*i) / vertical c n
  have hg : ∀ i j : ℤ, i ≤ j → Bound (iid ℤ b.diffLaw) (fun w => F w j - F w i)
      ((vertical c n)⁻¹ ^ 4 * C * ((j:ℝ)-i)^2) := by
    intro i j hij
    have hsum := hs (Finset.Ioc i j)
    have hcard : ((Finset.Ioc i j).card : ℝ) = (j:ℝ) - i := by
      rw [Int.card_Ioc]
      simpa only [Int.cast_natCast,Int.cast_sub] using
        congrArg (fun z : ℤ => (z:ℝ)) (Int.toNat_of_nonneg (sub_nonneg.mpr hij))
    rw [hcard] at hsum
    have hu : Bound (iid ℤ b.diffLaw)
        (fun A => ∑ k ∈ Finset.Ioc i j, (A k - (c.mx-c.my))) (C * ((j:ℝ)-i)^2) :=
      ⟨by fun_prop,hsum.1,hsum.2⟩
    have he : (fun w => F w j - F w i) =
        (fun A => (vertical c n)⁻¹ * ∑ k ∈ Finset.Ioc i j, (A k - (c.mx-c.my))) := by
      funext A
      unfold F
      rw [← walk_at,← walk_at,walk_sub _ _ _ hij,div_eq_inv_mul]
    rw [he,mul_assoc]
    exact hu.scale _
  have hsp : 0 < space c n :=
    mul_pos c.hb (Real.rpow_pos_of_pos (by unfold N; positivity) _)
  rw [← scaling c n C x y]
  exact linear_bound F (by positivity) hg _ _ (mul_le_mul_of_nonneg_left hxy hsp.le)

end WalkMoment

/-- Fourth moments of all increments in the compact-open profile law.
In particular neither endpoint needs to be at an integer station. -/
theorem walk_moment (b : Boundary) (c : Scales)
    (hmean : c.mx - c.my = ∫ z, z ∂(b.diffLaw : Measure ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (x y : ℝ),
      Integrable (fun f : Profile => (f x - f y)^4) (walkLaw b c n : Measure Profile) ∧
      (∫ f : Profile, (f x - f y)^4 ∂(walkLaw b c n : Measure Profile)) ≤ C * |x-y|^2 := by
  obtain ⟨C,hc,hs⟩ := walk_sum_moment b c hmean
  have ha := c.ha
  have hb := c.hb
  refine ⟨64*C*c.β^2/c.α^4,by positivity,?_⟩
  intro n x y
  have hm : Measurable (fun f : Profile => (f x - f y)^4) :=
    ((ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)).pow_const _
  have hf := walk_law b c n
  rw [← hf.map_eq,integrable_map_measure hm.aestronglyMeasurable hf.aemeasurable,
    integral_map hf.aemeasurable hm.aestronglyMeasurable]
  simp only [Function.comp_def]
  rcases le_total y x with h | h
  · have hB := WalkMoment.forward b c n hc hs y x h
    exact ⟨hB.int,hB.bound⟩
  · have hB := WalkMoment.forward b c n hc hs x y h
    have he (A : Layer) : (walk c n A x - walk c n A y)^4 =
        (walk c n A y - walk c n A x)^4 := by ring
    simp_rw [he,abs_sub_comm x y]
    exact ⟨hB.int,hB.bound⟩

end KSZ.Model.Stationary


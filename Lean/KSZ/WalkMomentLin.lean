import KSZ.Walk

/-!
# Fourth-moment estimates for linear interpolation

Within one grid cell an increment acquires a fourth power of the
fraction traversed. Across cells, split at the first and last integer
in the interval. The estimate requires no independence of these parts.
-/

open MeasureTheory
noncomputable section
namespace KSZ.Model.Stationary.WalkMoment

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X Y : Ω → ℝ} {a b : ℝ}

structure Bound (μ : Measure Ω) (X : Ω → ℝ) (a : ℝ) : Prop where
  meas : Measurable X
  int : Integrable (fun w => X w ^ 4) μ
  bound : (∫ w, X w ^ 4 ∂μ) ≤ a

theorem Bound.mono (hx : Bound μ X a) (hab : a ≤ b) : Bound μ X b :=
  ⟨hx.meas,hx.int,hx.bound.trans hab⟩

theorem Bound.scale (hx : Bound μ X a) (t : ℝ) :
    Bound μ (fun w => t * X w) (t^4 * a) := by
  refine ⟨measurable_const.mul hx.meas,?_,?_⟩
  · simp_rw [mul_pow]
    exact hx.int.const_mul _
  · simp_rw [mul_pow]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hx.bound (by positivity)

private theorem sum_fourth (x y : ℝ) : (x+y)^4 ≤ 8 * (x^4+y^4) := by
  have h : (x+y)^2 ≤ 2*(x^2+y^2) := by linarith [sq_nonneg (x-y)]
  have he := pow_le_pow_left₀ (sq_nonneg (x+y)) h 2
  linarith [sq_nonneg (x^2-y^2)]

theorem Bound.add (hx : Bound μ X a) (hy : Bound μ Y b) :
    Bound μ (fun w => X w + Y w) (8 * (a+b)) := by
  have hm : Measurable (fun w => X w + Y w) := hx.meas.add hy.meas
  have hi : Integrable (fun w => X w^4 + Y w^4) μ := hx.int.add hy.int
  have hs : Integrable (fun w => (X w + Y w)^4) μ := by
    apply (hi.const_mul 8).mono' (hm.pow_const (4:ℕ)).aestronglyMeasurable
    apply ae_of_all
    intro w
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (X w + Y w)^4)]
    exact sum_fourth _ _
  refine ⟨hm,hs,?_⟩
  apply (integral_mono hs (hi.const_mul 8) (fun w => sum_fourth _ _)).trans
  rw [integral_const_mul,integral_add hx.int hy.int]
  exact mul_le_mul_of_nonneg_left (add_le_add hx.bound hy.bound) (by norm_num)

private theorem cell_formula (f : ℤ → ℝ) (i : ℤ) (x : ℝ)
    (hl : (i:ℝ) ≤ x) (hu : x ≤ (i:ℝ)+1) :
    lin f x = f i + (x-i)*(f (i+1) - f i) := by
  rcases hu.eq_or_lt with he | ht
  · rw [show x = ↑(i+1:ℤ) by push_cast; exact he,lin_at]
    push_cast
    ring
  · unfold lin
    rw [Int.floor_eq_iff.mpr ⟨hl,ht⟩]

private theorem cell_bound (F : Ω → ℤ → ℝ) {C : ℝ} (hc : 0 ≤ C)
    (hg : ∀ i j : ℤ, i ≤ j →
      Bound μ (fun w => F w j - F w i) (C * ((j:ℝ)-i)^2))
    (i : ℤ) (x y : ℝ) (hl : (i:ℝ) ≤ x) (hxy : x ≤ y) (hu : y ≤ (i:ℝ)+1) :
    Bound μ (fun w => lin (F w) y - lin (F w) x) (C * (y-x)^2) := by
  have he : (fun w => lin (F w) y - lin (F w) x) =
      (fun w => (y-x)*(F w (i+1) - F w i)) := by
    funext w
    rw [cell_formula _ i y (hl.trans hxy) hu,cell_formula _ i x hl (hxy.trans hu)]
    ring
  have hs := hg i (i+1) (by omega)
  rw [show ((i+1:ℤ):ℝ)-i = 1 by push_cast; ring,one_pow,mul_one] at hs
  rw [he]
  apply (hs.scale (y-x)).mono
  rw [mul_comm C]
  have hz := sub_nonneg.mpr hxy
  have ht : y-x ≤ 1 := by linarith
  apply mul_le_mul_of_nonneg_right _ hc
  have hh : (y-x)^2 ≤ 1 := by simpa using pow_le_pow_left₀ hz ht 2
  nlinarith [sq_nonneg (y-x)]

private theorem join {F : Ω → ℝ → ℝ} {C x y z : ℝ} (hc : 0 ≤ C)
    (hxy : x ≤ y) (hyz : y ≤ z)
    (h : Bound μ (fun w => F w y - F w x) (C * (y-x)^2))
    (g : Bound μ (fun w => F w z - F w y) (C * (z-y)^2)) :
    Bound μ (fun w => F w z - F w x) (8*C * (z-x)^2) := by
  have he : (fun w => F w z - F w x) =
      (fun w => (F w y - F w x) + (F w z - F w y)) := by
    funext w
    ring
  rw [he]
  apply (h.add g).mono
  linarith [mul_nonneg hc (mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hyz))]

theorem linear_bound (F : Ω → ℤ → ℝ) {C : ℝ} (hc : 0 ≤ C)
    (hg : ∀ i j : ℤ, i ≤ j →
      Bound μ (fun w => F w j - F w i) (C * ((j:ℝ)-i)^2))
    (x y : ℝ) (hxy : x ≤ y) :
    Bound μ (fun w => lin (F w) y - lin (F w) x) (64*C * (y-x)^2) := by
  let i := ⌊x⌋
  let j := ⌊y⌋
  have hx : (i:ℝ) ≤ x := Int.floor_le x
  have hx' : x ≤ (i:ℝ)+1 := (Int.lt_floor_add_one x).le
  have hy : (j:ℝ) ≤ y := Int.floor_le y
  have hy' : y ≤ (j:ℝ)+1 := (Int.lt_floor_add_one y).le
  rcases (Int.floor_mono hxy).eq_or_lt with he | ht
  · change i = j at he
    rw [← he] at hy'
    apply (cell_bound F hc hg i x y hx hxy hy').mono
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  · have hij : i+1 ≤ j := by change i < j at ht; omega
    have ht' : ((i+1:ℤ):ℝ) ≤ (j:ℝ) := by exact_mod_cast hij
    have hx'' : x ≤ ((i+1:ℤ):ℝ) := by push_cast; exact hx'
    have h₁ := cell_bound F hc hg i x ((i+1:ℤ):ℝ) hx hx'' (by push_cast; exact le_rfl)
    have h₂ : Bound μ (fun w => lin (F w) j - lin (F w) (i+1:ℤ))
        (C * ((j:ℝ)-((i+1:ℤ):ℝ))^2) := by
      simp only [lin_at]
      exact hg _ _ hij
    have h₃ := cell_bound F hc hg j (j:ℝ) y le_rfl hy hy'
    have h₁₂ := join (F := fun w => lin (F w)) hc hx'' ht' h₁ h₂
    have h₃' := h₃.mono (b := 8*C * (y-j)^2)
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
    have hh := join (F := fun w => lin (F w)) (by positivity : 0 ≤ 8*C)
      (hx''.trans ht') hy h₁₂ h₃'
    rw [show 8*(8*C) = 64*C by ring] at hh
    exact hh

end KSZ.Model.Stationary.WalkMoment


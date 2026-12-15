import KSZ.ReferenceTail
import KSZ.BarrierOrbit

/-!
# Uniform far-endpoint estimate for the reference kernel

The translated unit-box bound is assumed uniformly over positive
rational durations up to each t. First sum the bound with a threshold
growing linearly in the distance from the central box. Outside a large
interval the parabola absorbs that linear error, a Lipschitz barrier,
and a fixed fraction of the squared distance.
-/

open Filter MeasureTheory
open scoped ENNReal
noncomputable section
namespace KSZ

def UniformReferenceBoxes (DL : Law) : Prop :=
  ∀ t : ℝ, 0 < t → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ q : Times, (q.t : ℝ) - q.s ≤ t → ∀ (i j a : ℝ), 1 ≤ a →
    (DL : Measure Kernel) {K | ∃ x ∈ Set.Icc i (i + 1), ∃ y ∈ Set.Icc j (j + 1),
      C * a < |q.sectionAt K x y + (x-y)^2 / ((q.t : ℝ) - q.s)|} ≤
        ENNReal.ofReal (C * Real.exp (-c * a))

namespace UniformReferenceBoxes
variable {DL : Law}

theorem boxes (h : UniformReferenceBoxes DL) : ReferenceBoxes DL := by
  intro q
  obtain ⟨C,c,hC,hc,hb⟩ := h _ (sub_pos.mpr q.lt)
  exact ⟨C,c,hC,hc,fun i j => hb q le_rfl i j⟩

private def excess {u : ℝ} (hu : 0 < u) (i j z : ℝ) : Set Kernel :=
  {K | ∃ y ∈ Set.Icc i (i+1), ∃ v ∈ Set.Icc j (j+1),
    z < |timeSlice hu K y v + (y-v)^2 / u|}

/-- A linear error bound valid for all second endpoints. -/
def linearExcess {u : ℝ} (hu : 0 < u) (x C A : ℝ) : Set Kernel :=
  {K | ∃ y ∈ Set.Icc (x-1) (x+1), ∃ v : ℝ,
    C * (A + |v-x|) < |timeSlice hu K y v + (y-v)^2 / u|}

private theorem linear_bound {u C c A : ℝ} (hu : 0 < u) (hC : 0 < C) (hc : 0 < c)
    (hb : ∀ i j a : ℝ, 1 ≤ a →
      (DL : Measure Kernel) (excess hu i j (C*a)) ≤ ENNReal.ofReal (C * Real.exp (-c*a)))
    (x : ℝ) (hA : 1 ≤ A) :
    (DL : Measure Kernel).real (linearExcess hu x C A) ≤
      4 * C * (1 - Real.exp (-c))⁻¹ * Real.exp (-c*A) := by
  let E (n : ℕ) (i j : ℝ) := excess hu i j (C * (A + n))
  let D (n : ℕ) (i : ℝ) := E n i (x + n) ∪ E n i (x - n - 1)
  let B (n : ℕ) := D n (x-1) ∪ D n x
  have hs : linearExcess hu x C A ⊆ ⋃ n, B n := by
    rintro K ⟨y,hy,v,hv⟩
    let n := ⌊|v-x|⌋₊
    have hlo : (n : ℝ) ≤ |v-x| := Nat.floor_le (abs_nonneg _)
    have hhi : |v-x| < (n : ℝ) + 1 := Nat.lt_floor_add_one _
    have hh := lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add_right hlo A) hC.le) hv
    have hD (i : ℝ) (hi : y ∈ Set.Icc i (i+1)) : K ∈ D n i := by
      rcases le_total x v with h | h
      · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hlo hhi
        exact Or.inl ⟨y,hi,v,⟨by linarith, by linarith⟩,hh⟩
      · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hlo hhi
        exact Or.inr ⟨y,hi,v,⟨by linarith, by linarith⟩,hh⟩
    apply Set.mem_iUnion.mpr
    refine ⟨n,?_⟩
    rcases le_total y x with h | h
    · exact Or.inl (hD _ ⟨hy.1, by linarith⟩)
    · exact Or.inr (hD _ ⟨h,hy.2⟩)
  have hr : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc)
  let L := 4 * C * Real.exp (-c*A)
  have hL : 0 < L := by unfold L; positivity
  have hB (n : ℕ) : (DL : Measure Kernel) (B n) ≤ ENNReal.ofReal (L * Real.exp (-c)^n) := by
    have hN : 1 ≤ A + n := hA.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
    let b := C * Real.exp (-c*(A+n))
    have hd (i : ℝ) : (DL : Measure Kernel) (D n i) ≤ ENNReal.ofReal b + ENNReal.ofReal b :=
      (measure_union_le _ _).trans (add_le_add (hb _ _ _ hN) (hb _ _ _ hN))
    have h0 : 0 ≤ b := by unfold b; positivity
    refine ((measure_union_le _ _).trans (add_le_add (hd (x-1)) (hd x))).trans_eq ?_
    rw [← ENNReal.ofReal_add h0 h0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    unfold b L
    rw [mul_add, Real.exp_add, mul_comm (-c) (n : ℝ), Real.exp_nat_mul]
    ring
  have hr' := sub_pos.mpr hr
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).mp
  refine (measure_mono hs).trans ((measure_iUnion_le _).trans ((tsum_le_tsum hB).trans_eq ?_))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
    ((summable_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left L),
    tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hr]
  unfold L
  ring_nf

/-- The same constants work for every center and every permitted duration. -/
theorem linear (h : UniformReferenceBoxes DL) (t : ℝ) (ht : 0 < t) :
    ∃ C M k : ℝ, 0 < C ∧ 0 < M ∧ 0 < k ∧
      ∀ x u : ℝ, ∀ hu : 0 < u, u ≤ t → (∃ q : ℚ, u = (q : ℝ)) →
      ∀ A : ℝ, 1 ≤ A → (DL : Measure Kernel).real (linearExcess hu x C A) ≤
        M * Real.exp (-k*A) := by
  obtain ⟨C,c,hC,hc,hb⟩ := h t ht
  have hr : 0 < 1 - Real.exp (-c) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc))
  refine ⟨C,4*C*(1-Real.exp (-c))⁻¹,c,hC,by positivity,hc,?_⟩
  rintro x u hu hut ⟨q,rfl⟩ A hA
  let p : Times := ⟨0,q,by simpa using hu⟩
  have h₁ : (p.t : ℝ) - p.s ≤ t := by simpa [p] using hut
  refine linear_bound hu hC hc ?_ x hA
  intro i j a ha
  simpa only [p,Times.sectionAt, Rat.cast_zero, sub_zero, excess, timeSlice]
    using hb p h₁ i j a ha

private theorem outrun {t u C c a x y v : ℝ} (ht : 0 < t) (hu : 0 < u)
    (hut : u ≤ t) (hC : 0 < C) (hc : c = 1 / (16*t)) (ha : 2 ≤ a)
    (ha' : 2*(C+1) ≤ c*a) (hy : y ∈ Set.Icc (x-1) (x+1)) (hv : a < |v-x|) :
    C * (c/C * a^2 + |y-x|) + C * (c/C * a^2 + |v-x|) +
      |v-y| + c*(v-x)^2 ≤ (y-v)^2 / u := by
  have hp : 0 < c := by rw [hc]; positivity
  have hh : |y-x| ≤ 1 := abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have hd : 2 ≤ |v-x| := ha.trans hv.le
  have he : |v-y| ≤ 2*|v-x| := by linarith [abs_sub_le v x y, abs_sub_comm x y]
  have hf : |v-x| ≤ 2*|y-v| := by linarith [abs_sub_le v y x, abs_sub_comm v y]
  have hlin : C * (|y-x| + |v-x|) + |v-y| ≤ c * |v-x|^2 := by
    have hb := ha'.trans (mul_le_mul_of_nonneg_left hv.le hp.le)
    linarith [mul_le_mul_of_nonneg_right hb (abs_nonneg (v-x)),
      mul_le_mul_of_nonneg_left (show |y-x| ≤ |v-x| by linarith) hC.le]
  have hsq : c * a^2 ≤ c * |v-x|^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hv.le 2) hp.le
  have hpar : 4*c*|v-x|^2 ≤ (y-v)^2 / t := by
    rw [hc]
    have hh' := pow_le_pow_left₀ (abs_nonneg _) hf 2
    rw [mul_pow, sq_abs (y-v)] at hh'
    field_simp
    linarith
  have hx : C * (c / C * a^2) = c * a^2 := by field_simp
  rw [mul_add C, mul_add C, hx, ← sq_abs (v-x)]
  exact le_trans (by linarith : _ ≤ (y-v)^2 / t)
    (div_le_div_of_nonneg_left (sq_nonneg _) hu hut)

/-- Uniform control of the event that a distant endpoint beats the
diagonal even after adding a linear and a quadratic allowance. -/
theorem far (h : UniformReferenceBoxes DL) (t : ℝ) (ht : 0 < t) :
    ∃ c M k : ℝ, 0 < c ∧ 0 < M ∧ 0 < k ∧ ∀ᶠ a : ℝ in atTop,
      ∀ x u : ℝ, ∀ hu : 0 < u, u ≤ t → (∃ q : ℚ, u = (q : ℝ)) →
      (DL : Measure Kernel).real {K | ∃ y ∈ Set.Icc (x-1) (x+1), ∃ v : ℝ,
        a < |v-x| ∧ timeSlice hu K y y < timeSlice hu K y v + |v-y| + c*(v-x)^2} ≤
        M * Real.exp (-k*a^2) := by
  obtain ⟨C,M,k,hC,hM,hk,hb⟩ := h.linear t ht
  let c := 1 / (16*t)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,M,k*(c/C),hc,hM,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ), eventually_ge_atTop (2*(C+1)/c),
    eventually_ge_atTop (1/(c/C))] with a ha ha' ha'' x u hu hut hq
  have hl : 2*(C+1) ≤ c*a := by simpa [mul_comm] using (div_le_iff₀ hc).mp ha'
  have hA : 1 ≤ c/C*a^2 := by
    have hd := (div_le_iff₀ (div_pos hc hC)).mp ha''
    rw [mul_comm] at hd
    exact hd.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
  refine (measureReal_mono ?_).trans ((hb x u hu hut hq _ hA).trans_eq ?_)
  · rintro K ⟨y,hy,v,hv,hs⟩
    by_contra hbad
    have hh (z : ℝ) : |timeSlice hu K y z + (y-z)^2 / u| ≤ C*(c/C*a^2 + |z-x|) :=
      le_of_not_gt fun hgt => hbad ⟨y,hy,z,hgt⟩
    have hlow := (abs_le.mp (hh y)).1
    simp only [sub_self, zero_pow (by decide : 2 ≠ 0), zero_div, add_zero] at hlow
    have hhigh := (abs_le.mp (hh v)).2
    have hdet := outrun ht hu hut hC (show c = _ from rfl) ha hl hy hv
    linarith only [hlow, hhigh, hdet, hs]
  · rw [neg_mul, neg_mul, mul_assoc k]

end UniformReferenceBoxes
end KSZ

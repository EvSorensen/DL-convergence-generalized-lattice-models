import KSZ.ExponentialRule

/-!
# Moments and the symmetric boundary

The two boundary rates are one half. Integrating monomials against
the exponential density yields the mean, variance and third cumulant.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace KSZ.Model.Exponential

theorem exp_integrable {r t : ℝ} (hr : 0 < r) (ht : t < r) :
    Integrable (fun x : ℝ => Real.exp (t*x)) (expMeasure r) := by
  have hme : Measurable (fun x : ℝ => ENNReal.ofReal (r * Real.exp (-r*x))) := by fun_prop
  rw [expMeasure,integrable_withDensity_iff_integrable_smul' hme
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have he (x : ℝ) : (ENNReal.ofReal (r * Real.exp (-r*x))).toReal • Real.exp (t*x) =
      r * Real.exp (-(r-t)*x) := by
    rw [smul_eq_mul, ENNReal.toReal_ofReal (mul_pos hr (Real.exp_pos _)).le,
      mul_assoc, ← Real.exp_add, show -r*x+t*x = -(r-t)*x by ring]
  simp only [he]
  exact Integrable.const_mul (exp_neg_integrableOn_Ioi 0 (sub_pos.mpr ht)) r

theorem raw {r : ℝ} (hr : 0 < r) (n : ℕ) :
    (∫ x : ℝ, x^n ∂expMeasure r) = r * ((1/r)^(n+1) * (n.factorial : ℝ)) := by
  have hme : Measurable (fun x : ℝ => ENNReal.ofReal (r * Real.exp (-r*x))) := by fun_prop
  rw [expMeasure,integral_withDensity_eq_integral_toReal_smul hme
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have he (x : ℝ) : (ENNReal.ofReal (r * Real.exp (-r*x))).toReal • x^n =
      r * (x^n * Real.exp (-(r*x))) := by
    rw [smul_eq_mul, ENNReal.toReal_ofReal (mul_pos hr (Real.exp_pos _)).le, neg_mul]
    ring
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (show 0 < (n:ℝ)+1 by positivity) hr
  rw [Real.Gamma_nat_eq_factorial, ← Nat.cast_add_one, Real.rpow_natCast] at h
  simp only [Nat.cast_add_one,add_sub_cancel_right,Real.rpow_natCast] at h
  simp only [he]
  rw [integral_const_mul,h]

def edge : ProbabilityMeasure ℝ := ⟨expMeasure (1/2), exp_probability (by norm_num)⟩

theorem edge_moments : ExpMoments edge := by
  refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
    (Iio_mem_nhds (show (0:ℝ) < 1/2 by norm_num)) ?_)
  intro t ht
  exact exp_integrable (r := 1/2) (by norm_num) ht

theorem edge_mean : meanOf edge = 2 := by
  change (∫ x : ℝ, x ∂expMeasure (1/2)) = 2
  have h := raw (show (0:ℝ) < 1/2 by norm_num) 1
  norm_num [Nat.factorial] at h
  exact h

private theorem edge_pow (n : ℕ) : Integrable (fun x : ℝ => x^n) (edge : Measure ℝ) :=
  integrable_pow_of_mem_interior_integrableExpSet edge_moments n

private theorem edge_two : (∫ x : ℝ, x^2 ∂(edge : Measure ℝ)) = 8 := by
  change (∫ x : ℝ, x^2 ∂expMeasure (1/2)) = 8
  rw [raw (by norm_num)]
  norm_num [Nat.factorial]

private theorem edge_three : (∫ x : ℝ, x^3 ∂(edge : Measure ℝ)) = 48 := by
  change (∫ x : ℝ, x^3 ∂expMeasure (1/2)) = 48
  rw [raw (by norm_num)]
  norm_num [Nat.factorial]

theorem edge_variance : varOf edge = 4 := by
  have h1 : Integrable (fun x : ℝ => x) (edge : Measure ℝ) := edge_moments.integrable
  have hm : (∫ x : ℝ, x ∂(edge : Measure ℝ)) = 2 := edge_mean
  rw [varOf_eq,edge_mean]
  have he (x : ℝ) : (x-2)^2 = x^2 - 4*x + 4 := by ring
  simp only [he]
  have hd : Integrable (fun x : ℝ => x^2 - 4*x) (edge : Measure ℝ) :=
    (edge_pow 2).sub (h1.const_mul 4)
  rw [integral_add hd (integrable_const (4:ℝ)),
    integral_sub (edge_pow 2) (h1.const_mul 4), integral_const_mul, hm, edge_two]
  norm_num

theorem edge_third : thirdOf edge = 16 := by
  have h1 : Integrable (fun x : ℝ => x) (edge : Measure ℝ) := edge_moments.integrable
  have hm : (∫ x : ℝ, x ∂(edge : Measure ℝ)) = 2 := edge_mean
  rw [thirdOf_eq,edge_mean]
  have he (x : ℝ) : (x-2)^3 = x^3 - 6*x^2 + 12*x - 8 := by ring
  simp only [he]
  have hd : Integrable (fun x : ℝ => x^3 - 6*x^2) (edge : Measure ℝ) :=
    (edge_pow 3).sub ((edge_pow 2).const_mul 6)
  have he' : Integrable (fun x : ℝ => x^3 - 6*x^2 + 12*x) (edge : Measure ℝ) :=
    hd.add (h1.const_mul 12)
  rw [integral_sub he' (integrable_const (8:ℝ)),
    integral_add hd (h1.const_mul 12), integral_sub (edge_pow 3) ((edge_pow 2).const_mul 6),
    integral_const_mul, integral_const_mul, hm, edge_two, edge_three]
  norm_num

def boundary : Boundary where
  μ := edge
  ν := edge
  hμ := edge_moments
  hν := edge_moments
  hA := by rw [edge_variance]; norm_num
  hB := by rw [edge_variance]; norm_num

theorem symmetric : boundary.μ = boundary.ν := rfl

end KSZ.Model.Exponential


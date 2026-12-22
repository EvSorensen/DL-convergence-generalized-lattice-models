import KSZ.ExponentialRule
import Mathlib.Probability.ProductMeasure

/-! # Independent exponential clocks

Resampling one coordinate preserves the product law. The memoryless
property is stated as an equality of restricted measures so it can
later be applied to arbitrary events in the clock array.
-/

open MeasureTheory Set KSZ.Model.Exponential
open scoped ENNReal Classical
noncomputable section
namespace KSZ.Unconditional.Clocks

local instance : IsProbabilityMeasure (expMeasure 1) := exp_probability zero_lt_one

def survival (s : ℝ) := ENNReal.ofReal (Real.exp (-s))

theorem memoryless {s : ℝ} (hs : 0 ≤ s) :
    (expMeasure 1).restrict (Ioi s) =
      survival s • (expMeasure 1).map (fun x => x+s) := by
  let F := (expMeasure 1).map (fun x => x+s)
  have hm : Measurable (fun x : ℝ => x+s) := by fun_prop
  have htotal : (survival s • F) univ = survival s := by
    rw [smul_apply,smul_eq_mul,show F univ = 1 by
      unfold F
      rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ,measure_univ],
      mul_one]
  have _ : IsFiniteMeasure (survival s • F) :=
    ⟨by rw [htotal]; exact ENNReal.ofReal_lt_top⟩
  have hu : (expMeasure 1).restrict (Ioi s) univ = survival s := by
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,exp_Ioi zero_lt_one,max_eq_left hs,
      one_mul]
    rfl
  change _ = survival s • F
  apply Measure.ext_of_Iic
  intro t
  rw [← compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top _ _),
    measure_compl measurableSet_Ioi (measure_ne_top _ _), hu, htotal]
  have he : (fun x : ℝ => x+s) ⁻¹' Ioi t = Ioi (t-s) := by
    ext x
    change t < x + s ↔ t - s < x
    exact sub_lt_iff_lt_add.symm
  unfold F survival
  rw [Measure.restrict_apply measurableSet_Ioi, Ioi_inter_Ioi,exp_Ioi zero_lt_one,
    smul_apply, smul_eq_mul, Measure.map_apply hm measurableSet_Ioi, he,
    exp_Ioi zero_lt_one, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  suffices -(1 * max (max t s) 0) = -s + -(1 * max (t-s) 0) by rw [this]
  rcases le_total t s with ht | ht
  · rw [max_eq_right ht,max_eq_right (sub_nonpos.mpr ht)]
    simp [hs]
  · rw [max_eq_left ht,max_eq_left (sub_nonneg.mpr ht),max_eq_left (hs.trans ht)]
    ring

def law (α : Type) : Measure (α → ℝ) := Measure.infinitePi (fun _ : α => expMeasure 1)

instance (α : Type) : IsProbabilityMeasure (law α) := by unfold law; infer_instance

variable {α : Type}

def put (i : α) (p : ℝ × (α → ℝ)) (j : α) : ℝ :=
  if j = i then p.1 else p.2 j

theorem measurable_put (i : α) : Measurable (put i) := by
  apply Measurable.of_eval
  intro j
  unfold put
  by_cases h : j = i
  · simp only [ite_eq_left h]; exact measurable_fst
  · simp only [ite_eq_right h]; exact (measurable_pi_apply _).comp measurable_snd

theorem refresh (i : α) :
    MeasurePreserving (put i) ((expMeasure 1).prod (law α)) (law α) := by
  refine ⟨measurable_put i,?_⟩
  unfold law
  apply Measure.eq_infinitePi
  intro s t ht
  let U := if i ∈ s then t i else univ
  have he : put i ⁻¹' Set.pi (↑s) t =
      U ×ˢ Set.pi (↑(s.erase i)) t := by
    ext p
    constructor
    · intro h
      constructor
      · unfold U
        split
        next hi => simpa [put] using (h i hi)
        next => exact mem_univ _
      · intro j hj
        obtain ⟨hne,hj'⟩ := Finset.mem_erase.mp hj
        simpa [put,hne] using (h j hj')
    · rintro ⟨hx,hw⟩ j hj
      by_cases h : j = i
      · subst j
        simpa [U,put,show i ∈ s from hj] using hx
      · simpa [put,h] using hw j (Finset.mem_erase.mpr ⟨h,hj⟩)
  rw [Measure.map_apply (measurable_put i) (.pi s.countable_toSet fun i _ => ht i),
    he, Measure.prod_prod, Measure.infinitePi_pi _ (fun j _ => ht j)]
  by_cases h : i ∈ s
  · rw [show U = t i from ite_eq_left h, Finset.mul_prod_erase _ (fun j => expMeasure 1 (t j)) h]
  · simp [U,h]

end KSZ.Unconditional.Clocks

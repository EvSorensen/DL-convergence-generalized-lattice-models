import KSZ.Window
import KSZ.Measured
import KSZ.CellRegular
import KSZ.BadBound
import KSZ.BumpDensity

/-!
# Counting near contacts for the actual independent laws

The upper profile has an arbitrary probability law. A single measurable
minimizer is shared by all cells. Each change of measure acts only on
the Brownian input, leaving the upper profile fixed.
-/
open MeasureTheory Set Filter
noncomputable section
namespace KSZ.Window

variable {W : ProfileLaw} {σ : ProbabilityMeasure ℝ} {μ : Law} {δ m : ℝ}
variable (d : Window W σ) (t : Trial W μ δ)

theorem select_meas (i : Fin d.P.n) :
    Measurable (fun u : Profile => ((d.data t i).y u).val) :=
  leftmost_meas (d.P.ordered i)

theorem select_mem (i : Fin d.P.n) (u : Profile) :
    ((d.data t i).y u).val ∈ d.P.cell i :=
  (leftmost_spec (d.P.ordered i) u).1

theorem regular (i : Fin d.P.n) : (d.data t i).Regular :=
  (d.data t i).regular_of_profiles isCompact_Icc (d.select_meas t i) t.Y t.meas
    (fun _ _ => rfl)

theorem charge_integrable (i : Fin d.P.n) :
    Integrable (d.charge t i) (d.law μ) :=
  (d.data t i).mass_integrable isCompact_Icc (d.select_meas t i) t.Y t.meas
    (fun _ _ => rfl)

theorem total_integrable : Integrable (d.total t) (d.law μ) :=
  integrable_finsetSum _ fun i _ => d.charge_integrable t i

theorem total_cost : (∫ p, d.total t p ∂d.law μ) = ∑ i, (d.data t i).cost := by
  unfold total
  rw [integral_finsetSum _ (fun i _ => d.charge_integrable t i)]
  exact Finset.sum_congr rfl fun i _ =>
    ((d.data t i).cost_eq isCompact_Icc (d.select_meas t i) t.Y t.meas (fun _ _ => rfl)).symm

/-- Deterministic parameter inequalities for the cell estimate. -/
structure Scaled (m : ℝ) : Prop where
  count : (d.P.n:ℝ) ≤ m^25
  overlap : 2 + 2*d.η^2/d.P.w ≤ m
  norm : bumpNorm ≤ m
  gaussian : m^22 * Real.exp (-(d.η^2)/(4*d.P.w)) ≤ 1
  width : m^23 * (169*d.c*d.η^2) ≤ 1

def hitCount (h : d.Scaled m) : HitCount m (d.data t) where
  P := (d.U : Measure Profile).prod (W : Measure Profile)
  prob := inferInstance
  pick := leftmostGap d.P.ab
  bump i := d.brownian.bump d.U (d.data t i) (d.P.ordered i) d.pos
    (d.select_mem t i) h.norm
  near i := (d.data t i).upper_eq (first W μ) (d.select_meas t i)
  osc i := by
    have hb := d.brownian.bad_bound d.U (d.data t i) (d.select_meas t i) d.P.hw
      (fun u => d.P.close i (d.select_mem t i u) (d.P.center_mem i))
    exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ m^22)).trans h.gaussian
  pos _ := d.pos
  center i := d.P.subset i (d.P.center_mem i)
  inside i u := d.P.subset i (d.select_mem t i u)
  minimum _ p := leftmostGap_spec d.P.ab p
  meas _ := (leftmostGap_meas d.P.ab) measurableSet_Icc
  cover z := (d.P.overlap d.η z).trans h.overlap

end KSZ.Window

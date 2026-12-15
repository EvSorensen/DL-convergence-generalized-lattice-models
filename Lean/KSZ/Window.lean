import KSZ.PinLength
import KSZ.Partition
import KSZ.HybridFlow
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-!
# Data for one comparison on a time interval

The barriers, the independent vertical shift and the input/short-kernel
pair are sampled separately. Both short evolutions use the same barrier
laws, interval and meshes.
-/
open MeasureTheory Set Filter
noncomputable section
namespace KSZ

/-- A measurable version of the short-time evolution on Brownian input. -/
structure Trial (W : ProfileLaw) (μ : Law) (δ : ℝ) where
  Y : LocalSample → Profile
  meas : Measurable Y
  eq : ∀ᵐ ω ∂((W : Measure Profile).prod (μ : Measure Kernel)),
    ∀ x, Y ω x = flowAt ω.2 δ ω.1 x

/-- Fixed parameters at one subdivision point. -/
structure Window (W : ProfileLaw) (σ : ProbabilityMeasure ℝ) where
  brownian : TwoSided W
  L : ProfileLaw
  U : ProfileLaw
  P : Partition
  Q : Partition
  same : P.J = Q.J
  zero : (0:ℝ) ∈ P.J
  η : ℝ
  fine : ℝ
  c : ℝ
  pin : ℝ
  radius : ℝ
  step : ℝ
  pos : 0 < η
  cpos : 0 ≤ c
  fpos : 0 ≤ fine
  rpos : 0 ≤ radius
  rough : P.w ≤ step
  density : Cell.IntervalBound (σ : Measure ℝ) c

abbrev WindowSample := (Profile × Profile) × LocalSample × ℝ
namespace Window
variable {W : ProfileLaw} {σ : ProbabilityMeasure ℝ} {μ : Law} {δ : ℝ}

def inputs (W : ProfileLaw) (μ : Law) : ProbabilityMeasure LocalSample := W.prod μ

theorem first (W : ProfileLaw) (μ : Law) :
    ((inputs W μ : ProbabilityMeasure LocalSample) : Measure LocalSample).map Prod.fst =
      (W : Measure Profile) :=
  Measure.fst_prod

variable (d : Window W σ)

def barriers := (d.L : Measure Profile).prod (d.U : Measure Profile)
def law (μ : Law) : Measure WindowSample :=
  d.barriers.prod (((inputs W μ : ProbabilityMeasure LocalSample) : Measure LocalSample).prod
    (σ : Measure ℝ))

instance : IsProbabilityMeasure d.barriers := by unfold barriers; infer_instance
instance (μ : Law) : IsProbabilityMeasure (d.law μ) := by unfold law; infer_instance

def data (t : Trial W μ δ) (i : Fin d.P.n) : CellData where
  D := d.P.D
  A := d.P.neighborhood i
  J := d.P.J
  x := ⟨d.P.center i,d.P.inner (d.P.subset i (d.P.center_mem i))⟩
  y := leftmostIn (d.P.ordered i) ((d.P.subset i).trans d.P.inner)
  hA := nonempty_Icc.mpr (by linarith)
  hJ := ⟨0,d.zero⟩
  ha := d.P.neigh i
  hj := d.P.inner
  input := inputs W μ
  left := d.L
  right := d.U
  shift := σ
  Y ω x := t.Y ω x
  η := d.η
  C := d.c
  hη := d.pos.le
  hC := d.cpos
  density := d.density
  motion := ⟨W,d.brownian,first W μ⟩

/-- The integral in the one-step comparison is over all admissible pins. -/
def full (t : Trial W μ δ) (p : WindowSample) :=
  pinLength univ p.1.1 p.1.2 p.2.1.1 (t.Y p.2.1) p.2.2

def value (t : Trial W μ δ) := ∫ p, full t p ∂d.law μ

def charge (t : Trial W μ δ) (i : Fin d.P.n) (p : WindowSample) :=
  (d.data t i).mass p.1.1 p.1.2 p.2.1 p.2.2

def total (t : Trial W μ δ) (p : WindowSample) := ∑ i, d.charge t i p

theorem total_nonneg (t : Trial W μ δ) (p : WindowSample) : 0 ≤ d.total t p :=
  Finset.sum_nonneg fun _ _ => measureReal_nonneg

theorem charge_le_total (t : Trial W μ δ) (p : WindowSample) (i : Fin d.P.n) :
    d.charge t i p ≤ d.total t p :=
  Finset.single_le_sum (f := fun j => d.charge t j p) (fun _ _ => measureReal_nonneg)
    (Finset.mem_univ i)

end Window
end KSZ

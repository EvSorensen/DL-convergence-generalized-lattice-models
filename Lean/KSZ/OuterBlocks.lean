import KSZ.CopySubset
import KSZ.Convolution

/-!
# Splitting off the two exterior blocks

The first entry of each block is the unmodified Brownian increment.
The second entry makes the same measurement using the local output
at the exterior endpoint. The middle observations are unchanged.
-/
open MeasureTheory Set
noncomputable section
namespace KSZ.Window
open Endpoints

variable {W : ProfileLaw} {σ : ProbabilityMeasure ℝ} {μ : Law}
variable (d : Window W σ)

def outerLeft (a : ℝ) := a - 2*d.η
def outerRight (b : ℝ) := b + 2*d.η
def innerLeft (a : ℝ) := d.outerLeft a + d.η/2
def innerRight (b : ℝ) := d.outerRight b - d.η/2

def leftPair (a : ℝ) (w : LocalizedSample) : Plane :=
  (w.1.1 (d.physical (d.innerLeft a)) - w.1.1 (d.physical (d.outerLeft a)),
   w.1.1 (d.physical (d.innerLeft a)) - w.2 (d.physical (d.outerLeft a)))

def rightPair (b : ℝ) (w : LocalizedSample) : Plane :=
  (w.1.1 (d.physical (d.outerRight b)) - w.1.1 (d.physical (d.innerRight b)),
   w.2 (d.physical (d.outerRight b)) - w.1.1 (d.physical (d.innerRight b)))

def interior (F : Finset ℝ) (a b : ℝ) (w : LocalizedSample) : OutputVector :=
  (w.2 (d.physical a) - w.1.1 (d.physical (d.innerLeft a)),
   (d.outputVector F a b w).2.1,
   w.1.1 (d.physical (d.innerRight b)) - w.2 (d.physical b))

private theorem B_meas (x : ℝ) : Measurable fun w : LocalizedSample => w.1.1 (d.physical x) :=
  (ContinuousMap.measurable_eval _).comp measurable_fst.fst

private theorem Y_meas (x : ℝ) : Measurable fun w : LocalizedSample => w.2 (d.physical x) :=
  (measurable_pi_apply _).comp measurable_snd

theorem leftPair_meas (a : ℝ) : Measurable (d.leftPair a) :=
  ((d.B_meas _).sub (d.B_meas _)).prodMk ((d.B_meas _).sub (d.Y_meas _))

theorem rightPair_meas (b : ℝ) : Measurable (d.rightPair b) :=
  ((d.B_meas _).sub (d.B_meas _)).prodMk ((d.Y_meas _).sub (d.B_meas _))

theorem interior_meas (F : Finset ℝ) (a b : ℝ) : Measurable (d.interior F a b) :=
  ((d.Y_meas _).sub (d.B_meas _)).prodMk (((d.outputVector_meas F a b).snd.fst).prodMk
    ((d.B_meas _).sub (d.Y_meas _)))

def watched (F : Finset ℝ) (a b : ℝ) := F.filter fun x => x ∈ Icc a b

variable {d} {F : Finset ℝ} {a b : ℝ}
theorem outerLeft_mem (d : Window W σ) (ha : a ∈ F) : d.outerLeft a ∈ d.expanded F :=
  Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha))

theorem outerRight_mem (d : Window W σ) (hb : b ∈ F) : d.outerRight b ∈ d.expanded F :=
  Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb))

end KSZ.Window

import KSZ.FullCycle
import KSZ.TiltedReading
import KSZ.CycleLimit
import KSZ.Doubling

/-!
# Comparing tilted changes on real cycles

Changes are coupled under the input tilt determined by the real cycle.
Only the localized changes are required to be independent. The true
product has mean one by equality in law of the two normalized weights
before the tilt. The diagonal reads the mean of a single true change.
-/
open MeasureTheory ProbabilityTheory Filter Topology
noncomputable section
namespace KSZ

structure Reading (Ω : Type) [MeasurableSpace Ω] where
  copy : Ω → ℝ
  actual : Ω → ℝ
  copy_meas : Measurable copy
  actual_meas : Measurable actual

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {A : SlopeLaw}
variable {R C e p q u : ℝ}

namespace Reading

def localFactor (X : Reading Ω) (p q : ℝ) (w : Ω) := cycleWeight p q (X.copy w)
def trueFactor (X : Reading Ω) (p q : ℝ) (w : Ω) := cycleWeight p q (X.actual w)

structure Valid (X : Reading Ω) (P : Measure Ω) (R C e : ℝ) (A : SlopeLaw)
    (p q : ℝ) : Prop where
  tilted : AtSlopes P X.copy R A p q
  error : P.real {w | X.copy w ≠ X.actual w} ≤ e
  cost : FourthBound P (X.localFactor p q) C

theorem true_meas (X : Reading Ω) (p q : ℝ) : Measurable (X.trueFactor p q) :=
  (cycleWeight_meas p q).comp X.actual_meas

theorem Valid.factor {X : Reading Ω} (h : X.Valid P R C e A p q) :
    (∫ w, X.localFactor p q w ∂P) = localTransform R A p q :=
  h.tilted.transform X.copy_meas

theorem Valid.bad [IsProbabilityMeasure P] {X : Reading Ω} (h : X.Valid P R C e A p q) :
    P.real {w | X.localFactor p q w ≠ X.trueFactor p q w} ≤ e := by
  refine le_trans (measureReal_mono ?_) h.error
  exact fun _ hne he => hne (congrArg (cycleWeight p q) he)

end Reading

/-- For the two-site cycle we only use the law of the increment.
The output increment adds the true change at the second site and
subtracts that at the first. -/
def PairTilt (P : Measure Ω) (X Y : Reading Ω) (p q : ℝ) : Prop :=
  ∃ (ν : Measure Ω), IsProbabilityMeasure ν ∧ ∃ (B : Ω → ℝ) (c : ℝ), Measurable B ∧
    ν.map B = ν.map (fun w => (B w + Y.actual w) - X.actual w) ∧
    P = ν.withDensity (fun w => ENNReal.ofReal (Real.exp ((q-p)*B w/2 - c)))

def TripleTilt (P : Measure Ω) (X Y Z : Reading Ω) (p q u : ℝ) : Prop :=
  ∃ (ν : Measure Ω), IsProbabilityMeasure ν ∧ ∃ (B D : Ω → ℝ) (c : ℝ), Measurable B ∧ Measurable D ∧
    ν.map (fun w => (B w,D w)) =
      ν.map (fun w => ((B w + Y.actual w) - X.actual w,(D w + Z.actual w) - Y.actual w)) ∧
    P = ν.withDensity (fun w => ENNReal.ofReal
      (Real.exp ((q-p)*B w/2 + (u-p)*D w/2 - c)))

theorem PairTilt.balance [IsProbabilityMeasure P] {X Y : Reading Ω} (h : PairTilt P X Y p q) :
    BalancedTilt P (fun w => X.trueFactor p q w * Y.trueFactor q p w) := by
  obtain ⟨ν,hν,B,c,hB,he,hp⟩ := h
  refine BalancedTilt.of_statistic hB ((hB.add Y.actual_meas).sub X.actual_meas)
    he (ℓ := fun x => (q-p)*x/2 - c) (by fun_prop) hp ?_
  filter_upwards with w
  unfold Reading.trueFactor cycleWeight
  rw [← Complex.exp_add]
  congr 1
  simp only [Pi.add_apply,Pi.sub_apply]
  push_cast
  ring

theorem TripleTilt.balance [IsProbabilityMeasure P] {X Y Z : Reading Ω}
    (h : TripleTilt P X Y Z p q u) :
    BalancedTilt P (fun w => X.trueFactor p q w * Y.trueFactor q u w * Z.trueFactor u p w) := by
  obtain ⟨ν,hν,B,D,c,hB,hD,he,hp⟩ := h
  refine BalancedTilt.of_statistic (hB.prodMk hD) (((hB.add Y.actual_meas).sub X.actual_meas).prodMk
    ((hD.add Z.actual_meas).sub Y.actual_meas)) he
    (ℓ := fun x => (q-p)*x.1/2 + (u-p)*x.2/2 - c) (by fun_prop) hp ?_
  filter_upwards with w
  unfold Reading.trueFactor cycleWeight
  rw [← Complex.exp_add,← Complex.exp_add]
  congr 1
  simp only [Pi.add_apply,Pi.sub_apply]
  push_cast
  ring

def PairExperiment (R C e : ℝ) (A : SlopeLaw) (p q : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P ∧
    ∃ X Y : Reading Ω, X.Valid P R C e A p q ∧ Y.Valid P R C e A q p ∧
      IndepFun X.copy Y.copy P ∧
      PairTilt P X Y p q ∧
      FourthBound P (fun w => X.trueFactor p q w * Y.trueFactor q p w) (C*C)

def TripleExperiment (R C e : ℝ) (A : SlopeLaw) (p q u : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P ∧
    ∃ X Y Z : Reading Ω, X.Valid P R C e A p q ∧ Y.Valid P R C e A q u ∧
      Z.Valid P R C e A u p ∧ IndepFun X.copy (fun w => (Y.copy w,Z.copy w)) P ∧
      IndepFun Y.copy Z.copy P ∧
      TripleTilt P X Y Z p q u ∧
      FourthBound P (fun w => X.trueFactor p q w * Y.trueFactor q u w * Z.trueFactor u p w)
        (C*C*C)

def MeanExperiment (R C e : ℝ) (A : SlopeLaw) (p : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P ∧
    ∃ X : Reading Ω, AtSlopes P X.copy R A p p ∧ P.real {w | X.copy w ≠ X.actual w} ≤ e ∧
      FourthBound P (fun w => (X.copy w : ℂ)) C ∧
      FourthBound P (fun w => (X.actual w : ℂ)) C ∧
      (∫ w, (X.actual w : ℂ) ∂P) = (p:ℂ)^2/4

def tiltedMean (R : ℝ) (A : SlopeLaw) (p : ℝ) :=
  ∫ s, tiltWeight R p p s * (s.2.2:ℂ) ∂(A : Measure SlopeSample)

theorem MeanExperiment.approx (h : MeanExperiment R C e A p) :
    ApproxMoment (tiltedMean R A p) ((p:ℂ)^2/4) C e := by
  obtain ⟨Ω,inst,P,hP,X,hx,he,h₁,h₂,hm⟩ := h
  refine ApproxMoment.of_coupling h₁ h₂ (hx.mean X.copy_meas) hm ?_
  simpa using he

theorem PairExperiment.approx (h : PairExperiment R C e A p q) :
    ApproxMoment (localTransform R A p q * localTransform R A q p) 1 (C*C) (e+e) := by
  obtain ⟨Ω,inst,P,hP,X,Y,hx,hy,hi,ht,hg⟩ := h
  have hi' : IndepFun (X.localFactor p q) (Y.localFactor q p) P :=
    hi.comp (cycleWeight_meas _ _) (cycleWeight_meas _ _)
  exact ApproxMoment.cycle₂ hx.cost hy.cost le_rfl hg hi' hx.factor hy.factor
    (ht.balance.integral hg.meas) hx.bad hy.bad

theorem TripleExperiment.approx (h : TripleExperiment R C e A p q u) :
    ApproxMoment (localTransform R A p q * localTransform R A q u * localTransform R A u p)
      1 (C*C*C) (e+e+e) := by
  obtain ⟨Ω,inst,P,hP,X,Y,Z,hx,hy,hz,hi,hj,ht,hg⟩ := h
  have hi' : IndepFun (X.localFactor p q) (fun w => Y.localFactor q u w * Z.localFactor u p w) P :=
    hi.comp (cycleWeight_meas p q) (((cycleWeight_meas q u).comp measurable_fst).mul
      ((cycleWeight_meas u p).comp measurable_snd))
  have hj' : IndepFun (Y.localFactor q u) (Z.localFactor u p) P :=
    hj.comp (cycleWeight_meas _ _) (cycleWeight_meas _ _)
  exact ApproxMoment.cycle₃ hx.cost hy.cost hz.cost le_rfl hg hi' hj' hx.factor hy.factor
    hz.factor (ht.balance.integral hg.meas) hx.bad hy.bad hz.bad

end KSZ

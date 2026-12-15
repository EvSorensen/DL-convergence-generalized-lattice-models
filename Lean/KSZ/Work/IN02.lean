import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import KSZ.Limit

/-!
# DOV inputs in the coordinates of the source

Dauvergne–Ortmann–Virág, *The directed landscape*, arXiv:1812.00309,
Definition 10.1, Lemma 10.2, Corollary 10.7 and Theorem 10.9.
Both endpoints are in (space, time) order throughout this file.

`Source A` is a theorem parameter for the **specified** unit Airy sheet
law A. It is not asserted for arbitrary A. Consumers should use the
same witness of `Source.obtain_law` for all four inputs. Coordinate
transport, translated boxes and Brownian balance are separate proofs.
-/

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace KSZ.Work.IN02

abbrev Point := {p : (ℝ × ℝ) × (ℝ × ℝ) // p.1.2 < p.2.2}

instance : LocallyCompactSpace Point :=
  IsOpen.locallyCompactSpace (isOpen_lt continuous_fst.snd continuous_snd.snd)

abbrev Landscape := C(Point, ℝ)
abbrev Sheet := C(ℝ × ℝ, ℝ)

scoped instance : MeasurableSpace Landscape := borel Landscape
scoped instance : BorelSpace Landscape := ⟨rfl⟩
scoped instance : MeasurableSpace Sheet := borel Sheet
scoped instance : BorelSpace Sheet := ⟨rfl⟩

abbrev NativeLaw := ProbabilityMeasure Landscape
abbrev SheetLaw := ProbabilityMeasure Sheet

def increment {t u : ℝ} (h : t < u) (L : Landscape) : Sheet :=
  ⟨fun z => L ⟨((z.1,t),(z.2,u)),h⟩, L.continuous.comp
    (show Continuous (fun z : ℝ × ℝ => (⟨((z.1,t),(z.2,u)),h⟩ : Point)) by fun_prop)⟩

theorem increment_cont {t u : ℝ} (h : t < u) : Continuous (increment h) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_fst.eval
    (show Continuous (fun z : Landscape × ℝ × ℝ =>
      (⟨((z.2.1,t),(z.2.2,u)),h⟩ : Point)) by fun_prop)

/-- Airy sheet of scale a, as defined before DOV Proposition 9.2. -/
def scaledSheet (a : ℝ) (F : Sheet) : Sheet :=
  ⟨fun z => a * F (z.1/a^2,z.2/a^2), continuous_const.mul (F.continuous.comp
    (show Continuous (fun z : ℝ × ℝ => (z.1/a^2,z.2/a^2)) by fun_prop))⟩

theorem scaledSheet_cont (a : ℝ) : Continuous (scaledSheet a) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_const.mul (continuous_fst.eval
    (show Continuous (fun z : Sheet × ℝ × ℝ => (z.2.1/a^2,z.2.2/a^2)) by fun_prop))

/-- Definition 10.1(III). The maximum belongs to the range. -/
def Composes (L : Landscape) : Prop :=
  ∀ (r s t : ℝ) (hrs : r < s) (hst : s < t) (x y : ℝ),
    IsGreatest (range fun z : ℝ => increment hrs L (x,z) + increment hst L (z,y))
      (increment (hrs.trans hst) L (x,y))

/-- Definition 10.1(I–III). Adjacent intervals may share an endpoint.
The independence concerns random continuous functions of both sites. -/
structure IsLandscape (A : SheetLaw) (P : NativeLaw) : Prop where
  marginal : ∀ (t a : ℝ) (ha : 0 < a),
    (P : Measure Landscape).map (increment (show t < t+a^3 by linarith [pow_pos ha 3])) =
      (A : Measure Sheet).map (scaledSheet a)
  indep : ∀ (n : ℕ) (t u : Fin n → ℝ) (h : ∀ i, t i < u i),
    (∀ i j, i ≠ j → u i ≤ t j ∨ u j ≤ t i) →
      iIndepFun (fun i => increment (h i)) (P : Measure Landscape)
  composition : ∀ᵐ L ∂(P : Measure Landscape), Composes L

def duration (p : Point) := p.val.2.2 - p.val.1.2

theorem duration_pos (p : Point) : 0 < duration p := sub_pos.mpr p.property

def shiftTime (r : ℝ) (L : Landscape) : Landscape :=
  L.comp ⟨fun p => ⟨((p.val.1.1,p.val.1.2+r),(p.val.2.1,p.val.2.2+r)),
    add_lt_add_left p.property r⟩, by fun_prop⟩

def shiftSpace (c : ℝ) (L : Landscape) : Landscape :=
  L.comp ⟨fun p => ⟨((p.val.1.1+c,p.val.1.2),(p.val.2.1+c,p.val.2.2)),p.property⟩,
    by fun_prop⟩

def flip (L : Landscape) : Landscape :=
  L.comp ⟨fun p => ⟨((-p.val.2.1,-p.val.2.2),(-p.val.1.1,-p.val.1.2)),
    neg_lt_neg p.property⟩, by fun_prop⟩

def shearPoint (c : ℝ) (p : Point) : Point :=
  ⟨((p.val.1.1+c*p.val.1.2,p.val.1.2),(p.val.2.1+c*p.val.2.2,p.val.2.2)),p.property⟩

def shear (c : ℝ) (L : Landscape) : Landscape :=
  ⟨fun p => L (shearPoint c p) +
    ((p.val.1.1-p.val.2.1-duration p*c)^2 - (p.val.1.1-p.val.2.1)^2) / duration p, by
    apply Continuous.add (L.continuous.comp (by unfold shearPoint; fun_prop))
    have hc : Continuous duration := by unfold duration; fun_prop
    have hd : Continuous (fun p : Point => p.val.1.1 - p.val.2.1) := by fun_prop
    exact (((hd.sub (hc.mul continuous_const)).pow 2).sub (hd.pow 2)).div hc
      (fun p => (duration_pos p).ne')⟩

def dilatePoint {q : ℝ} (hq : 0 < q) (p : Point) : Point :=
  ⟨((p.val.1.1/q^2,p.val.1.2/q^3),(p.val.2.1/q^2,p.val.2.2/q^3)),
    div_lt_div_of_pos_right p.property (pow_pos hq 3)⟩

def dilate {q : ℝ} (hq : 0 < q) (L : Landscape) : Landscape :=
  ⟨fun p => q * L (dilatePoint hq p),
    continuous_const.mul (L.continuous.comp (by unfold dilatePoint; fun_prop))⟩

/-- Lemma 10.2, equalities of laws on the whole continuous field. -/
structure Symmetries (P : NativeLaw) : Prop where
  time : ∀ r, (P : Measure Landscape).map (shiftTime r) = P
  space : ∀ c, (P : Measure Landscape).map (shiftSpace c) = P
  reversal : (P : Measure Landscape).map flip = P
  skew : ∀ c, (P : Measure Landscape).map (shear c) = P
  scaling : ∀ (q : ℝ) (hq : 0 < q), (P : Measure Landscape).map (dilate hq) = P

theorem shiftTime_meas (r : ℝ) : Measurable (shiftTime r) :=
  ContinuousMap.measurable_iff_eval.mpr fun _ => ContinuousMap.measurable_eval _

theorem shiftSpace_meas (c : ℝ) : Measurable (shiftSpace c) :=
  ContinuousMap.measurable_iff_eval.mpr fun _ => ContinuousMap.measurable_eval _

theorem flip_meas : Measurable flip :=
  ContinuousMap.measurable_iff_eval.mpr fun _ => ContinuousMap.measurable_eval _

theorem shear_meas (c : ℝ) : Measurable (shear c) :=
  ContinuousMap.measurable_iff_eval.mpr fun p =>
    (ContinuousMap.measurable_eval (shearPoint c p)).add measurable_const

theorem dilate_meas {q : ℝ} (hq : 0 < q) : Measurable (dilate hq) :=
  ContinuousMap.measurable_iff_eval.mpr fun p =>
    measurable_const.mul (ContinuousMap.measurable_eval (dilatePoint hq p))

/-- Under the shear the restored field has no additive correction. -/
theorem shear_corrected (c : ℝ) (L : Landscape) (p : Point) :
    shear c L p + (p.val.1.1-p.val.2.1)^2/duration p =
      L (shearPoint c p) + ((shearPoint c p).val.1.1-(shearPoint c p).val.2.1)^2 /
        duration p := by
  simp only [shear, ContinuousMap.coe_mk, shearPoint, duration]
  ring

/-- On the section from t to u use the affine spatial translation that
takes values a and b at the two ends. This is a map of the whole field. -/
def moveEnds {t u : ℝ} (_h : t < u) (a b : ℝ) (L : Landscape) : Landscape :=
  let c := (b-a)/(u-t)
  shear c (shiftSpace (a-c*t) L)

theorem Symmetries.moveEnds_preserving {P : NativeLaw} (hs : Symmetries P)
    {t u : ℝ} (h : t < u) (a b : ℝ) :
    MeasurePreserving (moveEnds h a b) (P : Measure Landscape) (P : Measure Landscape) := by
  let c := (b-a)/(u-t)
  have ht : MeasurePreserving (shiftSpace (a-c*t)) (P : Measure Landscape)
      (P : Measure Landscape) := ⟨shiftSpace_meas _,hs.space _⟩
  exact MeasurePreserving.comp ⟨shear_meas c,hs.skew c⟩ ht

/-- After restoring the parabola, each spatial coordinate can be moved
separately on the same section. No extra symmetry is assumed. -/
theorem moveEnds_corrected {t u : ℝ} (h : t < u) (a b x y : ℝ) (L : Landscape) :
    increment h (moveEnds h a b L) (x,y) + (x-y)^2/(u-t) =
      increment h L (x+a,y+b) + ((x+a)-(y+b))^2/(u-t) := by
  let c := (b-a)/(u-t)
  have hc : c*(u-t) = b-a := div_mul_cancel₀ _ (sub_ne_zero.mpr h.ne')
  have hx : x+c*t+(a-c*t) = x+a := by ring
  have hy : y+c*u+(a-c*t) = y+b := by linarith
  refine (shear_corrected c (shiftSpace (a-c*t) L) ⟨((x,t),(y,u)),h⟩).trans ?_
  simp only [shearPoint,shiftSpace,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
    duration,increment,hx,hy]
  rw [show x+c*t-(y+c*u) = x+a-(y+b) by linarith]

/-- Euclidean norm in the four source coordinates, not the product sup norm. -/
def radius (p : Point) : ℝ :=
  Real.sqrt (p.val.1.1^2 + p.val.1.2^2 + p.val.2.1^2 + p.val.2.2^2)

def weight (p : Point) : ℝ :=
  let z := radius p + 2
  duration p ^ (1/3 : ℝ) * Real.log (2*z/duration p) ^ (4/3 : ℝ) *
    Real.log z ^ (2/3 : ℝ)

def excess (L : Landscape) (p : Point) : ℝ :=
  |L p + (p.val.1.1-p.val.2.1)^2 / duration p|

theorem weight_nonneg (p : Point) : 0 ≤ weight p := by
  have h := duration_pos p
  have hr : 0 ≤ radius p := Real.sqrt_nonneg _
  have he : duration p ≤ 2 * radius p := by
    have hh : (radius p)^2 =
        p.val.1.1^2 + p.val.1.2^2 + p.val.2.1^2 + p.val.2.2^2 :=
      Real.sq_sqrt (by positivity)
    unfold duration
    nlinarith [sq_nonneg p.val.1.1, sq_nonneg p.val.2.1, sq_nonneg (p.val.1.2+p.val.2.2)]
  have h₁ := Real.log_nonneg (show 1 ≤ 2*(radius p+2)/duration p by
    rw [le_div_iff₀ h]; linarith)
  have h₂ := Real.log_nonneg (show 1 ≤ radius p+2 by linarith)
  unfold weight
  dsimp only
  positivity

/-- Corollary 10.7 as a joint law. This permits a random constant on
the original probability space, without requiring a choice on path space. -/
def RandomBound (P : NativeLaw) : Prop :=
  ∃ (Q : ProbabilityMeasure (Landscape × ℝ)) (c d : ℝ), 0 < c ∧ 0 < d ∧
    (Q : Measure (Landscape × ℝ)).map Prod.fst = P ∧
    (∀ᵐ z ∂(Q : Measure (Landscape × ℝ)), ∀ p, excess z.1 p ≤ z.2 * weight p) ∧
    ∀ m : ℝ, 0 < m → (Q : Measure (Landscape × ℝ)) {z | m < z.2} ≤
      ENNReal.ofReal (c * Real.exp (-d * m ^ (3/2 : ℝ)))

def Tail (P : NativeLaw) : Prop :=
  ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ m : ℝ, 0 < m →
    (P : Measure Landscape) {L | ∃ p, m * weight p < excess L p} ≤
      ENNReal.ofReal (c * Real.exp (-d * m ^ (3/2 : ℝ)))

theorem RandomBound.tail {P : NativeLaw} (h : RandomBound P) : Tail P := by
  obtain ⟨Q,c,d,hc,hd,hP,hbound,ht⟩ := h
  refine ⟨c,d,hc,hd,fun m hm => ?_⟩
  have ho : IsOpen {L | ∃ p, m * weight p < excess L p} := by
    simp only [ofPred_exists]
    exact isOpen_iUnion fun p => isOpen_lt continuous_const
      (((continuous_eval_const p).add continuous_const).abs)
  rw [← hP, Measure.map_apply measurable_fst ho.measurableSet]
  refine (measure_mono_ae ?_).trans (ht m hm)
  filter_upwards [hbound] with z hz hbad
  obtain ⟨p,hp⟩ := hbad
  exact lt_of_not_ge fun hle => hp.not_ge
    ((hz p).trans (mul_le_mul_of_nonneg_right hle (weight_nonneg p)))

/-- The DOV results used in the project for the specified unit Airy
sheet. The first field is Theorem 10.9 with Definition 10.1. -/
structure Source (A : SheetLaw) : Prop where
  unique : ∃! P : NativeLaw, IsLandscape A P
  symmetries : ∀ P, IsLandscape A P → Symmetries P
  bound : ∀ P, IsLandscape A P → RandomBound P

/-- Use one witness for the symmetries, the tail and the increment laws.
The uniqueness clause identifies every other realization with this one. -/
theorem Source.obtain_law {A : SheetLaw} (h : Source A) :
    ∃ P : NativeLaw, IsLandscape A P ∧ Symmetries P ∧ Tail P ∧
      ∀ Q : NativeLaw, IsLandscape A Q → Q = P := by
  obtain ⟨P,hP,hu⟩ := h.unique
  exact ⟨P,hP,h.symmetries P hP,(h.bound P hP).tail,hu⟩

end KSZ.Work.IN02

import KSZ.BarrierBalance

/-!
# Moving a single kernel across the upper constraint

The transposed section is evaluated on the old upper barrier with
its sign changed. This is a pathwise operation on the original sample.
-/
open MeasureTheory Set Filter
noncomputable section
namespace KSZ
open Window Bridge Probe

namespace Bridge

theorem regroup {X Y Z T : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableSpace T]
    (P : Measure X) (Q : Measure Y) (R : Measure Z) (S : Measure T)
    [SFinite P] [SFinite Q] [SFinite R] [SFinite S] :
    MeasurePreserving (fun p : (X × Y) × Z × T => ((p.1.1,p.1.2,p.2.2),p.2.1))
      ((P.prod Q).prod (R.prod S)) ((P.prod (Q.prod S)).prod R) :=
  ((measurePreserving_prodAssoc P Q S).prod (MeasurePreserving.id R)).comp
    ((MeasurePreserving.symm _ (measurePreserving_prodAssoc (P.prod Q) S R)).comp
      ((MeasurePreserving.id (P.prod Q)).prod Measure.measurePreserving_swap))

theorem transpose_pins (L V B Y U : Profile) (K : ℝ → ℝ → ℝ) (s : ℝ)
    (hy : ∀ y, Y y = ⨆ x, B x + K x y) (hu : ∀ x, U x = -(⨆ y, V y + K x y))
    (hf : ∀ y, BddAbove (range (fun x => B x + K x y)))
    (hg : ∀ x, BddAbove (range (fun y => V y + K x y))) :
    passes univ L (-V) B Y s = passes univ L U B B s := by
  ext c
  constructor
  · intro h x hx
    refine ⟨(h x hx).1,?_⟩
    have flip (a b : ℝ) : a ≤ -b ↔ b ≤ -a := by constructor <;> intro hp <;> linarith
    rw [hu,flip]
    apply ciSup_le
    intro y
    have hh : Y y + c ≤ -V y := (h y (mem_univ _)).2
    rw [hy] at hh
    linarith [le_ciSup (hf y) x]
  · intro h y hy'
    refine ⟨(h y hy').1,?_⟩
    change Y y + c ≤ -V y
    rw [hy,← le_sub_iff_add_le]
    apply ciSup_le
    intro x
    have hh := (h x (mem_univ _)).2
    rw [hu] at hh
    linarith [le_ciSup (hg x) y]

end Bridge

variable {W L V R : ProfileLaw} {μ : Law} {δ : ℝ}

theorem Trial.finite (hw : TwoSided W) (hu : UpperLaw μ)
    (hδ : 0 < δ) (hr : ∃ q : ℚ, δ = (q:ℝ)) :
    ∀ᵐ p ∂inputLaw W μ, ∀ y,
      BddAbove (range (fun x => p.1 x + p.2 ⟨((0,x),(δ,y)),hδ⟩)) := by
  obtain ⟨q,rfl⟩ := hr
  let r : Times := ⟨0,q,by simpa using hδ⟩
  have hb : ∀ᵐ p ∂inputLaw W μ, PairBounds.Slow p.1 :=
    Measure.quasiMeasurePreserving_fst.ae (PairBounds.slow hw)
  have hk : ∀ᵐ p ∂inputLaw W μ, ParabolicUpper (r.sectionAt p.2) :=
    Measure.quasiMeasurePreserving_snd.ae (hu r)
  filter_upwards [hb,hk] with p hp hK y
  obtain ⟨A,hA⟩ := hp
  have hm : Mild p.1 := ⟨A,fun x => by linarith [hA x,abs_nonneg x]⟩
  simpa only [Times.sectionAt,r,Rat.cast_zero] using (coercive hK hm).boundedAbove y

theorem Trial.move (t : Trial W μ δ) (hw : TwoSided W) (hu : UpperLaw μ)
    (hδ : 0 < δ) (hr : ∃ q : ℚ, δ = (q:ℝ))
    (a : UpperTrial V μ δ)
    (ha : MeasurePreserving (fun p => -a.U p) (inputLaw V μ) (R : Measure Profile))
    (hg : ∀ᵐ p ∂inputLaw V μ, ∀ x,
      BddAbove (range (fun y => p.1 y + p.2 ⟨((0,x),(δ,y)),hδ⟩)))
    (L : ProfileLaw) (s : ℝ) : t.test L V s = stationary W L R s := by
  let P := ((L : Measure Profile).prod (V : Measure Profile)).prod (inputLaw W μ)
  have h₁ := regroup (L : Measure Profile) (V : Measure Profile)
    (W : Measure Profile) (μ : Measure Kernel)
  have h₂ := ((MeasurePreserving.id (L : Measure Profile)).prod ha).prod
    (MeasurePreserving.id (W : Measure Profile))
  have h₃ : MeasurePreserving (fun p : (Profile × Profile) × LocalSample => (p.1.2,p.2.2))
      P (inputLaw V μ) :=
    measurePreserving_snd.comp (measurePreserving_fst.comp h₁)
  have hm : Measurable (fun p : (Profile × Profile) × Profile => score s (p.1,p.2,p.2)) :=
    (score_meas s).comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_snd))
  refine Eq.trans ?_ (transport (h₂.comp h₁) hm)
  apply integral_congr_ae
  have hb : MeasurePreserving Prod.snd P (inputLaw W μ) := measurePreserving_snd
  filter_upwards [hb.quasiMeasurePreserving.ae t.eq,
    hb.quasiMeasurePreserving.ae (Trial.finite hw hu hδ hr),
    h₃.quasiMeasurePreserving.ae a.eq,h₃.quasiMeasurePreserving.ae hg]
    with p hy hf hv hv'
  change pinLength univ p.1.1 (-p.1.2) p.2.1 (t.Y p.2) s =
    pinLength univ p.1.1 (- -a.U (p.1.2,p.2.2)) p.2.1 p.2.1 s
  rw [neg_neg]
  unfold pinLength
  exact congrArg volume.real (transpose_pins _ _ _ _ _
    (fun x y => p.2.2 ⟨((0,x),(δ,y)),hδ⟩) s
    (fun y => by simpa only [flowAt,dite_eq_left hδ] using hy y)
    (fun x => by simpa only [transposeAt,dite_eq_left hδ] using hv x) hf hv')

end KSZ

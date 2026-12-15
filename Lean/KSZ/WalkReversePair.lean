import KSZ.WalkOutput

/-!
# Concatenating stationary reversals with a height displacement

A stage records its terminal gradient profile and its gain at the new pin.
Reversing a record exchanges and negates the endpoint gradients, keeping
the gain. At a common intermediate layer the two conditional experiments
use independent innovations. The gains add in either order.
-/

open MeasureTheory
noncomputable section
namespace KSZ.Model.Stationary.Reversal

abbrev Stage (X : Type) := Layer × X → Layer × ℝ
abbrev Record := Layer × Layer × ℝ

def record {X : Type} (f : Stage X) (w : Layer × X) : Record := (w.1, f w)
def turn (v : Record) : Record := (-v.2.1, -v.1, v.2.2)

theorem turn_meas : Measurable turn := by
  unfold turn
  fun_prop

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {P : Measure Layer} {M : Measure X} {N : Measure Y}

def Dual (P : Measure Layer) (M : Measure X) (f g : Stage X) : Prop :=
  (P.prod M).map (record f) = (P.prod M).map (turn ∘ record g)

theorem record_meas {f : Stage X} (hf : Measurable f) : Measurable (record f) :=
  measurable_fst.prodMk hf

theorem Dual.symm {f g : Stage X} (h : Dual P M f g) (hf : Measurable f) (hg : Measurable g) :
    Dual P M g f := by
  unfold Dual at *
  have he := congrArg (Measure.map turn) h
  rw [Measure.map_map turn_meas (record_meas hf),
    Measure.map_map turn_meas (turn_meas.comp (record_meas hg))] at he
  have ht : turn ∘ turn ∘ record g = record g := by
    funext w
    simp [turn, record]
  rw [ht] at he
  exact he.symm

def chain (f : Stage X) (g : Stage Y) : Stage (X × Y) := fun w =>
  let p := f (w.1,w.2.1)
  let q := g (p.1,w.2.2)
  (q.1,p.2 + q.2)

theorem chain_meas {f : Stage X} {g : Stage Y} (hf : Measurable f) (hg : Measurable g) :
    Measurable (chain f g) := by
  have h1 : Measurable (fun w : Layer × X × Y => f (w.1,w.2.1)) :=
    hf.comp (measurable_fst.prodMk measurable_snd.fst)
  have h2 := hg.comp (h1.fst.prodMk measurable_snd.snd)
  exact h2.fst.prodMk (h1.snd.add h2.snd)

/-- Read the two segments outwards from their common middle layer. -/
def outward (f : Stage X) (g : Stage Y) (w : Layer × X × Y) : Record :=
  let p := f (w.1,w.2.1)
  let q := g (-w.1,w.2.2)
  (-p.1,q.1,p.2 + q.2)

theorem outward_meas {f : Stage X} {g : Stage Y} (hf : Measurable f) (hg : Measurable g) :
    Measurable (outward f g) := by
  have h1 : Measurable (fun w : Layer × X × Y => f (w.1,w.2.1)) :=
    hf.comp (measurable_fst.prodMk measurable_snd.fst)
  have h2 : Measurable (fun w : Layer × X × Y => g (-w.1,w.2.2)) :=
    hg.comp (measurable_fst.neg.prodMk measurable_snd.snd)
  exact h1.fst.neg.prodMk (h2.fst.prodMk (h1.snd.add h2.snd))

variable [IsProbabilityMeasure M] [IsProbabilityMeasure N]

/-- Reversing just the first stage exhibits two independent blocks of
innovations at the common pin. -/
theorem Dual.outward_law {f f' : Stage X} {g : Stage Y} (h : Dual P M f f')
    (hf : Measurable f) (hf' : Measurable f') (hg : Measurable g) (N : Measure Y)
    [IsProbabilityMeasure N] :
    (P.prod (M.prod N)).map (record (chain f g)) =
      (P.prod (M.prod N)).map (outward f' g) := by
  let append (w : Record × Y) : Record :=
    let q := g (w.1.2.1,w.2)
    (w.1.1,q.1,w.1.2.2 + q.2)
  have ha : Measurable append := by
    have hq : Measurable (fun w : Record × Y => g (w.1.2.1,w.2)) :=
      hg.comp (measurable_fst.snd.fst.prodMk measurable_snd)
    exact measurable_fst.fst.prodMk (hq.fst.prodMk (measurable_fst.snd.snd.add hq.snd))
  have hm (k : Layer × X → Record) (hk : Measurable k) :
      (((P.prod M).map k).prod N).map append =
        (P.prod (M.prod N)).map (fun w => append (k (w.1,w.2.1),w.2.2)) := by
    have he := Measure.map_prod_map (P.prod M) N hk measurable_id
    rw [Measure.map_id] at he
    rw [he, Measure.map_map ha (hk.prodMap measurable_id)]
    have hr := measurePreserving_prodAssoc P M N
    have hq : Measurable (fun w : Layer × X × Y => append (k (w.1,w.2.1),w.2.2)) :=
      ha.comp ((hk.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd)
    rw [← hr.map_eq, Measure.map_map hq hr.measurable]
    rfl
  unfold Dual at h
  exact ((hm _ (record_meas hf)).symm.trans
    (congrArg (fun m : Measure Record => (m.prod N).map append) h)).trans
      (hm _ (turn_meas.comp (record_meas hf')))

theorem Dual.chain_law [IsProbabilityMeasure P] {f f' : Stage X} {g g' : Stage Y}
    (h : Dual P M f f') (j : Dual P N g g')
    (hf : Measurable f) (hf' : Measurable f') (hg : Measurable g) (hg' : Measurable g')
    (hn : MeasurePreserving (fun A : Layer => -A) P P) :
    (P.prod (M.prod N)).map (record (chain f g)) =
      (P.prod (N.prod M)).map (turn ∘ record (chain g' f')) := by
  have he := (j.symm hg hg').outward_law hg' hg hf' M
  rw [h.outward_law hf hf' hg N, ← Measure.map_map turn_meas
    (record_meas (chain_meas hg' hf')), he, Measure.map_map turn_meas (outward_meas hg hf')]
  have hs := hn.prod (Measure.measurePreserving_swap (μ := M) (ν := N))
  rw [← hs.map_eq, Measure.map_map (turn_meas.comp (outward_meas hg hf')) hs.measurable]
  congr 1
  funext w
  change outward f' g w = turn (outward g f' (-w.1,w.2.2,w.2.1))
  simp [outward, turn, add_comm]

end KSZ.Model.Stationary.Reversal

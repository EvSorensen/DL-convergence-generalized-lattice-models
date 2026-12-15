import KSZ.ReflectedIncrements

/-!
# Past and future increments at a deterministic split

Both paths are based at the splitting point. The increment on either
side is extended by zero to the other half-line. The product lemma
allows each side to include a second independent source of observations.
-/
open MeasureTheory ProbabilityTheory
noncomputable section
namespace KSZ

def past (v : ℝ) (B : Profile) (x : ℝ) := B (min x v) - B v
def future (v : ℝ) (B : Profile) (x : ℝ) := B (max x v) - B v

theorem measurable_past (v : ℝ) : Measurable (past v) :=
  Measurable.of_eval fun x =>
    (ContinuousMap.measurable_eval (min x v)).sub (ContinuousMap.measurable_eval v)

theorem measurable_future (v : ℝ) : Measurable (future v) :=
  Measurable.of_eval fun x =>
    (ContinuousMap.measurable_eval (max x v)).sub (ContinuousMap.measurable_eval v)

/-- Independence holds for the entire two families of increments, with
arbitrary overlap among intervals belonging to the same family. -/
theorem TwoSided.past_future {W : ProfileLaw} (hw : TwoSided W) (v : ℝ) :
    IndepFun (past v) (future v) (W : Measure Profile) :=
  hw.independentBlocks (fun _ => v) (fun x => min x v)
    (fun _ => v) (fun x => max x v) v
    (fun x => ⟨le_rfl, min_le_right x v⟩) (fun x => ⟨le_rfl, le_max_right x v⟩)

section
variable {A B C D : Type*}
  [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]

private theorem transpose_prod (a : Measure A) (b : Measure B) (c : Measure C) (d : Measure D)
    [SFinite a] [SFinite b] [SFinite c] [SFinite d] :
    MeasurePreserving
      (fun p : (A × B) × (C × D) => ((p.1.1,p.2.1),p.1.2,p.2.2))
      ((a.prod b).prod (c.prod d)) ((a.prod c).prod (b.prod d)) := by
  have h₁ := (measurePreserving_prodAssoc b c d).symm MeasurableEquiv.prodAssoc
  have h₂ := ((Measure.measurePreserving_swap (μ := b) (ν := c)).prod
    (MeasurePreserving.id d)).comp h₁
  have h₃ := (measurePreserving_prodAssoc c b d).comp h₂
  have h₄ := ((MeasurePreserving.id a).prod h₃).comp (measurePreserving_prodAssoc a b (c.prod d))
  exact ((measurePreserving_prodAssoc a c (b.prod d)).symm MeasurableEquiv.prodAssoc).comp h₄

/-- Two independent sources of observations, each split into independent
left and right parts, give independent pairs on the left and right. -/
theorem indep_join {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f : Ω → A} {g : Ω → B} {h : Ξ → C} {k : Ξ → D}
    (hfg : IndepFun f g P) (hhk : IndepFun h k Q)
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) (hk : Measurable k) :
    IndepFun (fun z : Ω × Ξ => (f z.1,h z.2)) (fun z => (g z.1,k z.2)) (P.prod Q) := by
  have hp : MeasurePreserving (fun x => (f x,g x)) P ((P.map f).prod (P.map g)) :=
    ⟨hf.prodMk hg, hfg.map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable⟩
  have hq : MeasurePreserving (fun y => (h y,k y)) Q ((Q.map h).prod (Q.map k)) :=
    ⟨hh.prodMk hk, hhk.map_prod_eq_prod_map_map hh.aemeasurable hk.aemeasurable⟩
  have ht := (transpose_prod (P.map f) (P.map g) (Q.map h) (Q.map k)).comp (hp.prod hq)
  change IndepFun (Prod.map f h) (Prod.map g k) (P.prod Q)
  rw [indepFun_iff_map_prod_eq_prod_map_map (hf.prodMap hh).aemeasurable
    (hg.prodMap hk).aemeasurable, ← Measure.map_prod_map P Q hf hh,
    ← Measure.map_prod_map P Q hg hk]
  exact ht.map_eq

end
end KSZ


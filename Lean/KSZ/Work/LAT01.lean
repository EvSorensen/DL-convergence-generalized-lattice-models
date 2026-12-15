import KSZ.Work.IN01
import KSZ.StationaryGrid

/-!
# Stationary quadrants from a whole layer (§3.3)

Split the initial differences about the apex. To read the horizontal axis,
one corner update emits the first horizontal edge of a half-line and
keeps the remaining differences. On the vertical side the roles reverse.
Both updates preserve a product with the unused differences. The two
triangles of marks used in these scans miss the strict quadrant interior.

A finite lower set describes the cells already swept. At each flip the
staircase retains its product law jointly with all strictly interior marks
outside that set, including those beyond the rectangle. The mixed transform
uses separately tilted independent boundaries and the original noise,
without a stationarity restriction.
-/

open MeasureTheory ProbabilityTheory KSZ.Model KSZ.Model.Stationary
noncomputable section
namespace KSZ.Work.LAT01

attribute [local instance] diff_probability

private theorem uniform_prob : IsProbabilityMeasure Boundary.uniform where
  measure_univ := by
    rw [Boundary.uniform,Measure.restrict_apply_univ,Real.volume_Ioo]
    simp

attribute [local instance] uniform_prob

section AxisNoise
variable {ι α β δ : Type}

private theorem pair_iid (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {f : α → ι} {g : β → ι} (hf : Function.Injective f) (hg : Function.Injective g)
    (hd : ∀ a b, f a ≠ g b) :
    MeasurePreserving (fun w : ι → ℝ => ((fun a => w (f a)),(fun b => w (g b))))
      (iid ι μ) ((iid α μ).prod (iid β μ)) := by
  have hi : iIndepFun (fun i (w : ι → ℝ) => w i) (iid ι μ) :=
    iIndepFun_infinitePi (P := fun _ : ι => μ) (X := fun _ => (id : ℝ → ℝ))
      (fun _ => measurable_id)
  have hdis : Disjoint (Set.range f) (Set.range g) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨a,rfl⟩ ⟨b,hb⟩
    exact hd a b hb.symm
  have h₁ : Measurable (fun w : ι → ℝ => fun a => w (f a)) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have h₂ : Measurable (fun w : ι → ℝ => fun b => w (g b)) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have hij : IndepFun (fun w : ι → ℝ => fun a => w (f a)) (fun w => fun b => w (g b))
      (iid ι μ) :=
    (hi.indepFun_set _ _ hdis (fun i => measurable_pi_apply i)).comp
      (show Measurable (fun v : Set.range f → ℝ => fun a => v ⟨f a,a,rfl⟩) from
        Measurable.of_eval fun _ => measurable_pi_apply _)
      (show Measurable (fun v : Set.range g → ℝ => fun b => v ⟨g b,b,rfl⟩) from
        Measurable.of_eval fun _ => measurable_pi_apply _)
  refine ⟨h₁.prodMk h₂,(hij.map_prod_eq_prod_map_map h₁.aemeasurable h₂.aemeasurable).trans ?_⟩
  unfold iid
  rw [Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ι => μ) hf,
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ι => μ) hg]

private theorem triple_iid (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {f : α → ι} {g : β → ι} {k : δ → ι} (hf : Function.Injective f)
    (hg : Function.Injective g) (hk : Function.Injective k)
    (hfg : ∀ a b, f a ≠ g b) (hfk : ∀ a d, f a ≠ k d) (hgk : ∀ b d, g b ≠ k d) :
    MeasurePreserving
      (fun w : ι → ℝ => ((fun a => w (f a)),(fun b => w (g b)),(fun d => w (k d))))
      (iid ι μ) ((iid α μ).prod ((iid β μ).prod (iid δ μ))) := by
  have hi : Function.Injective (Sum.elim g k) := by
    rintro (a|a) (b|b) h
    · exact congrArg Sum.inl (hg h)
    · exact (hgk a b h).elim
    · exact (hgk b a h.symm).elim
    · exact congrArg Sum.inr (hk h)
  have hd : ∀ a b, f a ≠ Sum.elim g k b := by
    rintro a (b|b)
    · exact hfg a b
    · exact hfk a b
  have hs := pair_iid μ (ι := β ⊕ δ) (f := Sum.inl) (g := Sum.inr)
    Sum.inl_injective Sum.inr_injective (fun _ _ => by simp)
  exact ((MeasurePreserving.id _).prod hs).comp (pair_iid μ hf hi hd)

/-- The initial increments on opposite sides of the pin. -/
private theorem split_starts (B : Boundary) (x : ℤ) :
    MeasurePreserving (fun v : Layer => ((fun i : ℕ => v (x+i+1)),(fun i : ℕ => v (x-i))))
      (iid ℤ B.diffLaw) ((iid ℕ B.diffLaw).prod (iid ℕ B.diffLaw)) := by
  apply pair_iid B.diffLaw (f := fun i : ℕ => x+i+1) (g := fun i : ℕ => x-i)
  · intro i j h; dsimp at h; omega
  · intro i j h; dsimp at h; omega
  · intro i j; dsimp; omega

private def rightPos (x y : ℤ) (t i : ℕ) : Site := (x+t+i+1, y-i)

private def leftPos (x y : ℤ) (t i : ℕ) : Site := (x-i, y+t+i+1)

/-- All strict interior uniforms, without a finite cutoff. -/
def interiorMarks (x y : ℤ) (ω : Noise) (z : ℕ × ℕ) :=
  ω (x+z.1+1,y+z.2+1)

/-- Cell (i,j) uses the mark at displacement (i+1,j+1) from the apex. -/
def cellIndex (m n : ℕ) : (Fin m × Fin n) ↪ ℕ × ℕ :=
  ⟨fun z => (z.1.val,z.2.val),fun _ _ he =>
    Prod.ext (Fin.ext (congrArg Prod.fst he)) (Fin.ext (congrArg Prod.snd he))⟩

private theorem trim_marks (m n : ℕ) :
    MeasurePreserving (fun w : ℕ × ℕ → ℝ => fun i : Fin m × Fin n => w (i.1.val,i.2.val))
      (iid (ℕ × ℕ) Boundary.uniform) (iid (Fin m × Fin n) Boundary.uniform) :=
  ⟨Measurable.of_eval fun _ => measurable_pi_apply _,
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ × ℕ => Boundary.uniform)
      (cellIndex m n).injective⟩

def inside (x y : ℤ) (m n : ℕ) (ω : Noise) (z : Fin m × Fin n) :=
  ω (x+z.1.val+1,y+z.2.val+1)

/-- At an arbitrary apex the two exterior mark families and the strictly
interior marks are disjoint. This includes rectangles with an empty side. -/
private theorem split_noise (e : Environment) (x y : ℤ) (m n : ℕ) :
    MeasurePreserving (fun ω : Noise => ((fun (t : Fin m) (i : ℕ) => ω (rightPos x y t.val i)),
      (fun (t : Fin n) (i : ℕ) => ω (leftPos x y t.val i)), interiorMarks x y ω))
      (e.law : Measure Noise) ((iid (Fin m) (iid ℕ Boundary.uniform)).prod
        ((iid (Fin n) (iid ℕ Boundary.uniform)).prod (iid (ℕ × ℕ) Boundary.uniform))) := by
  have hω : (e.law : Measure Noise) = iid Site Boundary.uniform := by
    have hq := e.independent.map_fun_eq_infinitePi_map (fun p => measurable_pi_apply p)
    have hid : (fun ω : Noise => fun p => ω p) = id := rfl
    rw [hid, Measure.map_id] at hq
    simp_rw [e.uniform] at hq
    exact hq
  let f := fun a : Fin m × ℕ => rightPos x y a.1.val a.2
  let g := fun b : Fin n × ℕ => leftPos x y b.1.val b.2
  let k := fun d : ℕ × ℕ => (x+d.1+1,y+d.2+1)
  have hf : Function.Injective f := by
    rintro ⟨t,i⟩ ⟨u,j⟩ h
    simp only [f, rightPos, Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext (by dsimp; omega)) (by dsimp; omega)
  have hg : Function.Injective g := by
    rintro ⟨t,i⟩ ⟨u,j⟩ h
    simp only [g, leftPos, Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext (by dsimp; omega)) (by dsimp; omega)
  have hk : Function.Injective k := by
    rintro ⟨i,j⟩ ⟨a,b⟩ h
    simp only [k, Prod.mk.injEq] at h
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  have hd := triple_iid Boundary.uniform hf hg hk
    (by intro a b h; simp only [f,g,rightPos,leftPos,Prod.mk.injEq] at h; omega)
    (by intro a b h; simp only [f,k,rightPos,Prod.mk.injEq] at h; omega)
    (by intro a b h; simp only [g,k,leftPos,Prod.mk.injEq] at h; omega)
  have hc (l : ℕ) : MeasurePreserving (MeasurableEquiv.curry (Fin l) ℕ ℝ)
      (iid (Fin l × ℕ) Boundary.uniform) (iid (Fin l) (iid ℕ Boundary.uniform)) :=
    ⟨(MeasurableEquiv.curry _ _ _).measurable,
      Measure.infinitePi_map_curry (fun (_ : Fin l) (_ : ℕ) => Boundary.uniform)⟩
  rw [hω]
  exact ((hc m).prod ((hc n).prod (MeasurePreserving.id _))).comp hd

end AxisNoise

section HalfLine

private abbrev Ray := ℕ → ℝ

/-- Read the horizontal edge at one end and regroup all the other
horizontal edges with the vertical edges one site nearer the axis. -/
private def rightStep (r : Rule) (p : Ray × Ray) : ℝ × Ray :=
  (r.θ (p.2 0) (p.1 0), regroup r Nat.succ id p)

/-- The other ray exposes the vertical edge at its end instead. -/
private def leftStep (r : Rule) (p : Ray × Ray) : ℝ × Ray :=
  (r.θ (p.2 0) (p.1 0) - p.1 0, regroup r id Nat.succ p)

private theorem head_tail (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun X : Ray => (X 0,fun i => X (i+1))) (iid ℕ μ) (μ.prod (iid ℕ μ)) := by
  let f := fun (i : ℕ) (X : Ray) => X i
  let g := fun (X : Ray) (i : ℕ) => X (i+1)
  have hf (i : ℕ) : Measurable (f i) := measurable_pi_apply i
  have hg : Measurable g := Measurable.of_eval fun i => hf (i+1)
  have hi : iIndepFun f (iid ℕ μ) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => μ)
      (X := fun _ => (id : ℝ → ℝ)) (fun _ => measurable_id)
  let S : Set ℕ := {0}
  let T : Set ℕ := {i | i ≠ 0}
  have hd : Disjoint S T := by simp [S,T]
  have h : IndepFun (f 0) g (iid ℕ μ) :=
    (hi.indepFun_set S T hd hf).comp
      (measurable_pi_apply (⟨0,rfl⟩ : S))
      (Measurable.of_eval fun i : ℕ => measurable_pi_apply (⟨i+1,Nat.succ_ne_zero _⟩ : T))
  refine ⟨(hf 0).prodMk hg,?_⟩
  have he : (iid ℕ μ).map (f 0) = μ := Measure.infinitePi_map_eval (fun _ : ℕ => μ) 0
  have he' : (iid ℕ μ).map g = iid ℕ μ :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => μ) Nat.succ_injective
  exact ((indepFun_iff_map_prod_eq_prod_map_map (hf 0).aemeasurable hg.aemeasurable).mp h).trans
    (by rw [he,he'])

/-- Obtain the law of the difference array directly from the established
corner and regrouping identities. -/
private theorem difference_ray {B : Boundary} {r : Rule} (h : B.ConditionalQuantile r) :
    MeasurePreserving (fun p : Ray × Ray => fun i => p.1 i - p.2 i)
      ((iid ℕ (B.μ : Measure ℝ)).prod (iid ℕ (B.ν : Measure ℝ))) (iid ℕ B.diffLaw) := by
  let F := fun p : Ray × Ray => fun i => p.1 i - p.2 i
  have hf : Measurable F := by unfold F; fun_prop
  have ha := edge_arrays ℕ h
  refine ⟨hf, ?_⟩
  rw [← ha.map_eq,Measure.map_map hf ha.measurable]
  exact (regroup_law (κ := ℕ) (ι := ℕ) (a := id) (d := id)
    Function.injective_id Function.injective_id h).map_eq

private theorem rightStep_law {B : Boundary} {r : Rule} (h : B.ConditionalQuantile r) :
    MeasurePreserving (rightStep r) ((iid ℕ B.diffLaw).prod (iid ℕ Boundary.uniform))
      ((B.μ : Measure ℝ).prod (iid ℕ B.diffLaw)) := by
  let μ := (B.μ : Measure ℝ)
  let ν := (B.ν : Measure ℝ)
  have hp := (head_tail μ).prod (MeasurePreserving.id (iid ℕ ν))
  have ha := measurePreserving_prodAssoc μ (iid ℕ μ) (iid ℕ ν)
  have hd := (MeasurePreserving.id μ).prod (difference_ray h)
  exact hd.comp (ha.comp (hp.comp (edge_arrays ℕ h)))

private theorem leftStep_law {B : Boundary} {r : Rule} (h : B.ConditionalQuantile r) :
    MeasurePreserving (leftStep r) ((iid ℕ B.diffLaw).prod (iid ℕ Boundary.uniform))
      ((B.ν : Measure ℝ).prod (iid ℕ B.diffLaw)) := by
  let μ := (B.μ : Measure ℝ)
  let ν := (B.ν : Measure ℝ)
  have hp := (head_tail ν).prod (MeasurePreserving.id (iid ℕ μ))
  have ha := measurePreserving_prodAssoc ν (iid ℕ ν) (iid ℕ μ)
  have hd := (MeasurePreserving.id ν).prod ((difference_ray h).comp Measure.measurePreserving_swap)
  exact hd.comp (ha.comp (hp.comp (Measure.measurePreserving_swap.comp (edge_arrays ℕ h))))

end HalfLine

private def scan (step : Ray × Ray → ℝ × Ray) : (m : ℕ) → Ray × (Fin m → Ray) → Fin m → ℝ
  | 0, _ => Fin.elim0
  | m+1, p => Fin.cons (step (p.1,p.2 0)).1
      (scan step m ((step (p.1,p.2 0)).2, fun t => p.2 t.succ))

def quadrant (r : Rule) (x y : ℤ) (p : Layer × Noise) (i j : ℕ) :=
  H r p (x+y) (i+j) (x+i) - pinned p.1 x

section AxisHeights

private theorem scan_run (step : Ray × Ray → ℝ × Ray) (V W : ℕ → Ray) (Z : ℕ → ℝ)
    (hs : ∀ t, step (V t,W t) = (Z t,V (t+1))) (m t : ℕ) (i : Fin m) :
    scan step m (V t,fun j => W (t+j.val)) i = Z (t+i.val) := by
  induction m generalizing t with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rw [scan]
    simp only [Fin.val_zero, Nat.add_zero, hs]
    cases i using Fin.cases with
    | zero => simp
    | succ i =>
      simp only [Fin.cons_succ,Fin.val_succ]
      simpa only [Nat.add_right_comm t 1, Nat.add_assoc] using ih (t+1) i

private theorem step_gradient (r : Rule) (p : Layer × Noise) (k : ℤ) (t : ℕ) (z : ℤ) :
    increments (H r p k (t+1)) z =
      update r (increments (H r p k t),fun i => p.2 (i,k + (↑(t+1 : ℕ) : ℤ) - i)) z := by
  simpa only [increments,H_step] using!
    (gradient_update r (H r p k t) (fun i => p.2 (i,k + (↑(t+1 : ℕ) : ℤ) - i)) z).symm

/-- Read the eastward axis increments by peeling the right half of the
starting layer. Only innovations at or below the horizontal axis are used. -/
private theorem right_scan (r : Rule) (x y : ℤ) (p : Layer × Noise) (m : ℕ) (i : Fin m) :
    scan (rightStep r) m ((fun k : ℕ => p.1 (x+k+1)),
      (fun t k => p.2 (rightPos x y t.val k))) i =
      quadrant r x y p (i.val+1) 0 - quadrant r x y p i.val 0 := by
  let V := fun (t k : ℕ) => increments (H r p (x+y) t) (x+t+k+1)
  let W := fun (t k : ℕ) => p.2 (rightPos x y t k)
  let Z := fun t => quadrant r x y p (t+1) 0 - quadrant r x y p t 0
  have hs (t : ℕ) : rightStep r (V t,W t) = (Z t,V (t+1)) := by
    apply Prod.ext
    · simp only [rightStep,V,W,Z,quadrant,rightPos,H_step,
        Int.natCast_zero,Int.natCast_add,Int.natCast_one,add_zero,sub_zero,
        ← add_assoc,add_sub_cancel_right,sub_sub_sub_cancel_right,add_sub_cancel_left]
      ring_nf
    · funext k
      simp only [rightStep,V,W,step_gradient,update,regroup,id_eq,rightPos]
      simp only [Nat.cast_succ]
      ring_nf
  simpa only [V,W,Z,H_zero,increments_pinned,Int.natCast_zero,add_zero,Nat.zero_add] using
    scan_run _ _ _ _ hs m 0 i

/-- Read the northward axis increments from the complementary half of
the initial layer. Every innovation used lies on or left of the vertical axis. -/
private theorem left_scan (r : Rule) (x y : ℤ) (p : Layer × Noise) (m : ℕ) (i : Fin m) :
    scan (leftStep r) m ((fun k : ℕ => p.1 (x-k)),
      (fun t k => p.2 (leftPos x y t.val k))) i =
      quadrant r x y p 0 (i.val+1) - quadrant r x y p 0 i.val := by
  let V := fun (t k : ℕ) => increments (H r p (x+y) t) (x-k)
  let W := fun (t k : ℕ) => p.2 (leftPos x y t k)
  let Z := fun t => quadrant r x y p 0 (t+1) - quadrant r x y p 0 t
  have hs (t : ℕ) : leftStep r (V t,W t) = (Z t,V (t+1)) := by
    apply Prod.ext
    · simp only [leftStep,V,W,Z,quadrant,leftPos,Nat.zero_add,H_step,
        Int.natCast_zero,add_zero,sub_zero,sub_sub_sub_cancel_right]
      rw [show x + y + (↑(t+1 : ℕ) : ℤ) - x = y + t + 1 by omega]
      unfold increments
      ring
    · funext k
      simp only [leftStep,V,W,step_gradient,update,regroup,id_eq,leftPos]
      simp only [Nat.cast_succ]
      ring_nf
  simpa only [V,W,Z,H_zero,increments_pinned,Nat.zero_add] using
    scan_run _ _ _ _ hs m 0 i

end AxisHeights


private theorem exchange {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (μ : Measure X) (ν : Measure Y) (ρ : Measure Z)
    [SFinite μ] [SFinite ν] [SFinite ρ] :
    MeasurePreserving (fun p : X × Y × Z => (p.2.1,p.1,p.2.2))
      (μ.prod (ν.prod ρ)) (ν.prod (μ.prod ρ)) :=
  (measurePreserving_prodAssoc ν μ ρ).comp
    ((Measure.measurePreserving_swap.prod (MeasurePreserving.id ρ)).comp
      ((measurePreserving_prodAssoc μ ν ρ).symm MeasurableEquiv.prodAssoc))

private theorem organize {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableSpace W]
    (μ : Measure X) (ν : Measure Y) (ρ : Measure Z) (σ : Measure W)
    [SFinite μ] [SFinite ν] [SFinite ρ] [SFinite σ] :
    MeasurePreserving (fun p : (X × Y) × Z × W => ((p.1.1,p.2.1),p.1.2,p.2.2))
      ((μ.prod ν).prod (ρ.prod σ)) ((μ.prod ρ).prod (ν.prod σ)) :=
  ((measurePreserving_prodAssoc μ ρ (ν.prod σ)).symm MeasurableEquiv.prodAssoc).comp
    (((MeasurePreserving.id μ).prod (exchange ν ρ σ)).comp
      (measurePreserving_prodAssoc μ ν (ρ.prod σ)))

private theorem split_front {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (m : ℕ) :
    MeasurePreserving (fun w : Fin (m+1) → X => (w 0,fun i : Fin m => w i.succ))
      (iid (Fin (m+1)) μ) (μ.prod (iid (Fin m) μ)) := by
  simp only [iid,Measure.infinitePi_eq_pi]
  exact measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => μ) 0

private theorem cons_law (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℕ) :
    MeasurePreserving (fun w : ℝ × (Fin m → ℝ) => (Fin.cons w.1 w.2 : Fin (m+1) → ℝ))
      (μ.prod (iid (Fin m) μ)) (iid (Fin (m+1)) μ) := by
  simp only [iid,Measure.infinitePi_eq_pi]
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => ℝ) 0
  have he : (fun w : ℝ × (Fin m → ℝ) => (Fin.cons w.1 w.2 : Fin (m+1) → ℝ)) = e.symm := by
    funext w
    apply e.injective
    rw [e.apply_symm_apply]
    apply Prod.ext
    · change (Fin.cons w.1 w.2 : Fin (m+1) → ℝ) 0 = w.1
      simp
    · funext i
      change (Fin.cons w.1 w.2 : Fin (m+1) → ℝ) i.succ = w.2 i
      simp
  rw [he]
  exact (measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => μ) 0).symm e

private theorem scan_law (δ μ : Measure ℝ) [IsProbabilityMeasure δ] [IsProbabilityMeasure μ]
    {step : Ray × Ray → ℝ × Ray}
    (h : MeasurePreserving step ((iid ℕ δ).prod (iid ℕ Boundary.uniform)) (μ.prod (iid ℕ δ)))
    (m : ℕ) :
    MeasurePreserving (scan step m)
      ((iid ℕ δ).prod (iid (Fin m) (iid ℕ Boundary.uniform))) (iid (Fin m) μ) := by
  induction m with
  | zero =>
    have he : scan step 0 = (fun _ => (0 : Fin 0 → ℝ)) := by
      funext _ i
      exact Fin.elim0 i
    rw [he]
    refine ⟨measurable_const,?_⟩
    have hz : (fun _ => (0 : Fin 0 → ℝ)) = (id : (Fin 0 → ℝ) → Fin 0 → ℝ) :=
      funext fun _ => Subsingleton.elim _ _
    rw [Measure.map_const,measure_univ,one_smul]
    conv_rhs => rw [← Measure.map_id (μ := iid (Fin 0) μ),← hz,Measure.map_const,measure_univ,one_smul]
  | succ m ih =>
    let V := iid ℕ δ
    let U := iid ℕ Boundary.uniform
    let T := iid (Fin m) U
    have h₁ := (MeasurePreserving.id V).prod (split_front U m)
    have h₂ := (measurePreserving_prodAssoc V U T).symm MeasurableEquiv.prodAssoc
    have h₃ := h.prod (MeasurePreserving.id T)
    have h₄ := measurePreserving_prodAssoc μ V T
    have h₅ := (MeasurePreserving.id μ).prod ih
    exact (cons_law μ m).comp (h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁))))

variable {B : Boundary} {r : Rule} {a b s : ℝ}

/-- The finite axis increments and the full rectangular array of interior marks. -/
def input (r : Rule) (x y : ℤ) (m n : ℕ) (p : Layer × Noise) : IN01.Input m n :=
  (fun i => quadrant r x y p (i.val+1) 0 - quadrant r x y p i.val 0,
   fun j => quadrant r x y p 0 (j.val+1) - quadrant r x y p 0 j.val,
   inside x y m n p.2)

def baseLaw (B : Boundary) (m n : ℕ) : Measure (IN01.Input m n) :=
  (iid (Fin m) (B.μ : Measure ℝ)).prod ((iid (Fin n) (B.ν : Measure ℝ)).prod
    (iid (Fin m × Fin n) Boundary.uniform))

/-- Independence along both axes and from all strictly interior uniforms. -/
theorem full_input_law (h : B.ConditionalQuantile r) (e : Environment) (x y : ℤ) (m n : ℕ) :
    MeasurePreserving (fun p => ((input r x y m n p).1, (input r x y m n p).2.1,
      interiorMarks x y p.2))
      ((iid ℤ B.diffLaw).prod (e.law : Measure Noise))
      ((iid (Fin m) (B.μ : Measure ℝ)).prod ((iid (Fin n) (B.ν : Measure ℝ)).prod
        (iid (ℕ × ℕ) Boundary.uniform))) := by
  let V := iid ℕ B.diffLaw
  let W := iid ℕ Boundary.uniform
  let U := iid (ℕ × ℕ) Boundary.uniform
  let R := iid (Fin m) W
  let L := iid (Fin n) W
  have h₁ := (split_starts B x).prod (split_noise e x y m n)
  have h₂ := organize V V R (L.prod U)
  have h₃ := (MeasurePreserving.id (V.prod R)).prod
    ((measurePreserving_prodAssoc V L U).symm MeasurableEquiv.prodAssoc)
  have h₄ := (scan_law _ _ (rightStep_law h) m).prod
    ((scan_law _ _ (leftStep_law h) n).prod (MeasurePreserving.id U))
  have hx := h₄.comp (h₃.comp (h₂.comp h₁))
  convert hx using 1
  funext p
  exact Prod.ext (funext (right_scan r x y p m)).symm
    (Prod.ext (funext (left_scan r x y p n)).symm rfl)

/-- Independence along both axes and from the rectangle of interior uniforms. -/
theorem input_law (h : B.ConditionalQuantile r) (e : Environment) (x y : ℤ) (m n : ℕ) :
    MeasurePreserving (input r x y m n)
      ((iid ℤ B.diffLaw).prod (e.law : Measure Noise)) (baseLaw B m n) := by
  have hm := (MeasurePreserving.id (iid (Fin m) (B.μ : Measure ℝ))).prod
    ((MeasurePreserving.id (iid (Fin n) (B.ν : Measure ℝ))).prod (trim_marks m n))
  exact hm.comp (full_input_law h e x y m n)

theorem tilted_input (pc : B.PC r) (hs : B.TiltDomain s) (e : Environment)
    (x y : ℤ) (m n : ℕ) :
    MeasurePreserving (input r x y m n)
      ((iid ℤ (B.tilt hs).diffLaw).prod (e.law : Measure Noise)) (IN01.law B s (-s) m n) :=
  input_law (pc.tilt hs).toConditionalQuantile e x y m n

theorem solves (r : Rule) (x y : ℤ) (m n : ℕ) (p : Layer × Noise) :
    IN01.Solves r (input r x y m n p) (quadrant r x y p) := by
  constructor
  · simp [quadrant]
  · intro i
    simp [input]
  · intro j
    simp [input]
  · intro i j
    simp only [input,quadrant,inside]
    rw [show i.val + 1 + (j.val + 1) = i.val + (j.val + 1) + 1 by omega,
      H_step, increments]
    rw [show x + (↑(i.val+1 : ℕ):ℤ) - 1 = x + i.val by omega,
      show x + y + (↑(i.val + (j.val+1) + 1 : ℕ):ℤ) - (x + (↑(i.val+1 : ℕ):ℤ)) =
        y + j.val + 1 by omega,
      show x + (↑(i.val+1 : ℕ):ℤ) = x + i.val + 1 by omega,
      show i.val + 1 + j.val = i.val + (j.val + 1) by omega, sub_sub_sub_cancel_right]
    ring

theorem quadrant_eq (r : Rule) (x y : ℤ) (m n : ℕ) (p : Layer × Noise)
    {i j : ℕ} (hi : i ≤ m) (hj : j ≤ n) :
    quadrant r x y p i j = IN01.fieldAt r (input r x y m n p) i j :=
  (solves r x y m n p).unique (IN01.solves_fieldAt _ _) hi hj

/-- Joint law on the whole finite rectangle, including both boundaries. -/
theorem pinned_law (pc : B.PC r) (hs : B.TiltDomain s) (e : Environment)
    (x y : ℤ) (m n : ℕ) :
    let read := fun (f : ℕ → ℕ → ℝ) (z : Fin (m+1) × Fin (n+1)) => f z.1.val z.2.val
    ((iid ℤ (B.tilt hs).diffLaw).prod (e.law : Measure Noise)).map
        (fun p => read (quadrant r x y p)) =
      (IN01.law B s (-s) m n).map (fun u => read (IN01.fieldAt r u)) := by
  intro read
  have hm : Measurable (fun u : IN01.Input m n => read (IN01.fieldAt r u)) :=
    Measurable.of_eval fun z => IN01.fieldAt_meas r z.1.val z.2.val
  have hx := tilted_input pc hs e x y m n
  rw [← hx.map_eq,Measure.map_map hm hx.measurable]
  exact Measure.map_congr (Filter.Eventually.of_forall fun p => funext fun z =>
    quadrant_eq r x y m n p (Nat.le_of_lt_succ z.1.isLt) (Nat.le_of_lt_succ z.2.isLt))

section SingleFlip

abbrev Edges (m n : ℕ) := (Fin m → ℝ) × (Fin n → ℝ)

def edgeLaw (B : Boundary) (m n : ℕ) :=
  (iid (Fin m) (B.μ : Measure ℝ)).prod (iid (Fin n) (B.ν : Measure ℝ))

def flip {m n : ℕ} (r : Rule) (i : Fin m) (j : Fin n) (p : Edges m n × ℝ) : Edges m n :=
  let v := p.1.1 i - p.1.2 j
  let x := r.θ p.2 v
  (Function.update p.1.1 i x, Function.update p.1.2 j (x-v))

private theorem switch_last {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (a : Measure α) (b : Measure β) (c : Measure γ)
    [IsProbabilityMeasure a] [IsProbabilityMeasure b] [IsProbabilityMeasure c] :
    MeasurePreserving (fun x : (α × β) × γ => ((x.1.1,x.2),x.1.2))
      ((a.prod b).prod c) ((a.prod c).prod b) := by
  have h := (MeasurePreserving.id a).prod (Measure.measurePreserving_swap (μ := b) (ν := c))
  exact ((measurePreserving_prodAssoc a c b).symm MeasurableEquiv.prodAssoc).comp
    (h.comp (measurePreserving_prodAssoc a b c))

private def group_edges {m n : ℕ} (i : Fin (m+1)) (j : Fin (n+1)) :
    Edges (m+1) (n+1) ≃ᵐ (ℝ × ℝ) × Edges m n :=
  ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).prodCongr
      (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) j)).trans
    { toFun := fun p => ((p.1.1,p.2.1),p.1.2,p.2.2)
      invFun := fun p => ((p.1.1,p.2.1),p.1.2,p.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      measurable_toFun := (measurable_fst.fst.prodMk measurable_snd.fst).prodMk
        (measurable_fst.snd.prodMk measurable_snd.snd)
      measurable_invFun := (measurable_fst.fst.prodMk measurable_snd.fst).prodMk
        (measurable_fst.snd.prodMk measurable_snd.snd) }

private theorem group_edges_law {m n : ℕ} (B : Boundary) (i : Fin (m+1)) (j : Fin (n+1)) :
    MeasurePreserving (group_edges i j) (edgeLaw B (m+1) (n+1))
      (B.incoming.prod (edgeLaw B m n)) := by
  let μ := (B.μ : Measure ℝ)
  let ν := (B.ν : Measure ℝ)
  let X := iid (Fin m) μ
  let Y := iid (Fin n) ν
  have hx : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i)
      (iid (Fin (m+1)) μ) (μ.prod X) := by
    simp only [X, iid, Measure.infinitePi_eq_pi]
    exact measurePreserving_piFinSuccAbove (fun _ => μ) i
  have hy : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) j)
      (iid (Fin (n+1)) ν) (ν.prod Y) := by
    simp only [Y, iid, Measure.infinitePi_eq_pi]
    exact measurePreserving_piFinSuccAbove (fun _ => ν) j
  have h₁ := (measurePreserving_prodAssoc (μ.prod X) ν Y).symm MeasurableEquiv.prodAssoc
  have h₂ := (switch_last μ X ν).prod (MeasurePreserving.id Y)
  have h₃ := measurePreserving_prodAssoc (μ.prod ν) X Y
  exact h₃.comp (h₂.comp (h₁.comp (hx.prod hy)))

theorem flip_law {m n : ℕ} {B : Boundary} {r : Rule} (h : B.ConditionalQuantile r)
    (i : Fin m) (j : Fin n) :
    MeasurePreserving (flip r i j) ((edgeLaw B m n).prod Boundary.uniform)
      (edgeLaw B m n) := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
  cases n with
  | zero => exact Fin.elim0 j
  | succ n =>
  have hin : IsProbabilityMeasure B.incoming := by unfold Boundary.incoming; infer_instance
  have he : IsProbabilityMeasure (edgeLaw B m n) := by unfold edgeLaw; infer_instance
  have he' : IsProbabilityMeasure (edgeLaw B (m+1) (n+1)) := by unfold edgeLaw; infer_instance
  have hf : MeasurePreserving (Boundary.flip r) (B.incoming.prod Boundary.uniform) B.incoming := by
    have hd : Measurable (fun p : (ℝ × ℝ) × ℝ => p.1.1 - p.1.2) :=
      measurable_fst.fst.sub measurable_fst.snd
    have ht := r.hθ.comp (measurable_snd.prodMk hd)
    exact ⟨ht.prodMk (ht.sub hd),B.flip_product h⟩
  let e := group_edges i j
  let G := fun p : Edges (m+1) (n+1) × ℝ =>
    (Boundary.flip r ((e p.1).1,p.2),(e p.1).2)
  have hg := group_edges_law B i j
  have hG : MeasurePreserving G ((edgeLaw B (m+1) (n+1)).prod Boundary.uniform)
      (B.incoming.prod (edgeLaw B m n)) :=
    (hf.prod (MeasurePreserving.id _)).comp
      ((switch_last B.incoming (edgeLaw B m n) Boundary.uniform).comp
        (hg.prod (MeasurePreserving.id _)))
  have eq : flip r i j = e.symm ∘ G := by
    funext p
    apply e.injective
    rw [Function.comp_apply, e.apply_symm_apply]
    change (((flip r i j p).1 i, (flip r i j p).2 j),
      (fun k => (flip r i j p).1 (i.succAbove k)), fun k => (flip r i j p).2 (j.succAbove k)) =
      (Boundary.flip r ((p.1.1 i,p.1.2 j),p.2), (fun k => p.1.1 (i.succAbove k)),
        fun k => p.1.2 (j.succAbove k))
    simp [flip, Boundary.flip, Boundary.difference, Fin.succAbove_ne]
  rw [eq]
  exact (hg.symm e).comp hG

end SingleFlip

section Unused

/-- Restrict the innovations to the sites not yet flipped. -/
def unused {T : Type} (S : Finset T) (ω : T → ℝ) (i : {i : T // i ∉ S}) : ℝ := ω i.val

private theorem initial_unused {T : Type} :
    MeasurePreserving (unused (∅ : Finset T)) (iid T Boundary.uniform)
      (iid {i : T // i ∉ (∅ : Finset T)} Boundary.uniform) :=
  ⟨Measurable.of_eval fun i => measurable_pi_apply i.val,
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : T => Boundary.uniform)
      (show Function.Injective (fun i : {i : T // i ∉ (∅ : Finset T)} => i.val) from
        Subtype.val_injective)⟩

/-- Choosing one fresh innovation leaves an independent array on the remaining sites. -/
private theorem take_mark {T : Type} [DecidableEq T] (S : Finset T) (z : T) (hz : z ∉ S) :
    MeasurePreserving
      (fun w : {i : T // i ∉ S} → ℝ =>
        (w ⟨z,hz⟩,fun i : {i : T // i ∉ insert z S} =>
          w ⟨i.val, fun hi => i.property (Finset.mem_insert_of_mem hi)⟩))
      (iid {i : T // i ∉ S} Boundary.uniform)
      (Boundary.uniform.prod (iid {i : T // i ∉ insert z S} Boundary.uniform)) := by
  let f := fun _ : Unit => (⟨z,hz⟩ : {i : T // i ∉ S})
  let g := fun i : {i : T // i ∉ insert z S} =>
    (⟨i.val,fun hi => i.property (Finset.mem_insert_of_mem hi)⟩ : {i : T // i ∉ S})
  have hf : Function.Injective f := fun _ _ _ => Subsingleton.elim _ _
  have hg : Function.Injective g := by
    intro i j he
    have he' := congrArg Subtype.val he
    exact Subtype.ext he'
  have hd : ∀ a b, f a ≠ g b := by
    intro a b he
    have he' : z = b.val := congrArg Subtype.val he
    exact b.property (Finset.mem_insert.mpr (Or.inl he'.symm))
  have h₁ := measurePreserving_eval_infinitePi (fun _ : Unit => Boundary.uniform) ()
  exact (h₁.prod (MeasurePreserving.id _)).comp (pair_iid Boundary.uniform hf hg hd)

end Unused

/-- A finite staircase in the rectangle. At each flip, u and v record the
current heights of the horizontal steps and the positions of the vertical
steps, while S records the cells whose marks have been used. -/
inductive Route {m n : ℕ} :
    (Fin m → ℕ) → (Fin n → ℕ) → Finset (Fin m × Fin n) → Prop where
  | start : Route (fun _ => 0) (fun _ => 0) ∅
  | step {u v S} (h : Route u v S) (i : Fin m) (j : Fin n)
      (hu : u i = j.val) (hv : v j = i.val) (hf : (i,j) ∉ S) :
      Route (Function.update u i (j.val+1)) (Function.update v j (i.val+1)) (insert (i,j) S)

private theorem route_downset {m n : ℕ} (S : Finset (Fin m × Fin n))
    (h : ∀ ⦃a b⦄, b ∈ S → a ≤ b → a ∈ S) :
    Route (fun i => (Finset.univ.filter (fun j : Fin n => (i,j) ∈ S)).card)
      (fun j => (Finset.univ.filter (fun i : Fin m => (i,j) ∈ S)).card) S := by
  induction S using Finset.strongInductionOn
  rename_i S ih
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simpa using (Route.start (m := m) (n := n))
  obtain ⟨⟨i,j⟩,hp,hmax⟩ := Finset.exists_maximal hS
  let T := S.erase (i,j)
  have ht : ∀ ⦃a b⦄, b ∈ T → a ≤ b → a ∈ T := by
    intro a b hb hab
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hb
    refine Finset.mem_erase.mpr ⟨?_,h hm hab⟩
    rintro rfl
    exact hne (le_antisymm (hmax hm hab) hab)
  have hu : Finset.univ.filter (fun k : Fin n => (i,k) ∈ S) = Finset.Iic j := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
    refine ⟨fun h' => ?_,fun h' => h hp ⟨le_rfl,h'⟩⟩
    exact (le_total k j).elim id fun hk => (hmax h' ⟨le_rfl,hk⟩).2
  have hv : Finset.univ.filter (fun k : Fin m => (k,j) ∈ S) = Finset.Iic i := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
    refine ⟨fun h' => ?_,fun h' => h hp ⟨h',le_rfl⟩⟩
    exact (le_total k i).elim id fun hk => (hmax h' ⟨hk,le_rfl⟩).1
  have hu' : Finset.univ.filter (fun k : Fin n => (i,k) ∈ T) = Finset.Iio j := by
    ext k
    have he := Finset.ext_iff.mp hu k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic] at he
    simp [T,he,lt_iff_le_and_ne,and_comm]
  have hv' : Finset.univ.filter (fun k : Fin m => (k,j) ∈ T) = Finset.Iio i := by
    ext k
    have he := Finset.ext_iff.mp hv k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic] at he
    simp [T,he,lt_iff_le_and_ne,and_comm]
  have hr := (ih T (Finset.erase_ssubset hp) ht).step i j
    (by rw [hu',Fin.card_Iio]) (by rw [hv',Fin.card_Iio]) (Finset.notMem_erase _ _)
  have hei : insert (i,j) T = S := Finset.insert_erase hp
  rw [hei] at hr
  convert hr using 1
  · funext k
    by_cases hk : k = i
    · subst k
      rw [Function.update_self,hu,Fin.card_Iic]
    · rw [Function.update_of_ne hk]
      simp [T,hk]
  · funext k
    by_cases hk : k = j
    · subst k
      rw [Function.update_self,hv,Fin.card_Iic]
    · rw [Function.update_of_ne hk]
      simp [T,hk]

/-- All down-right staircases encoded by bounded nonincreasing column heights. -/
theorem staircase_route {m n : ℕ} (u : Fin m → ℕ) (hu : Antitone u) (hn : ∀ i, u i ≤ n) :
    Route u (fun j : Fin n => (Finset.univ.filter (fun i => j.val < u i)).card)
      (Finset.univ.filter (fun p : Fin m × Fin n => p.2.val < u p.1)) := by
  let S := Finset.univ.filter (fun p : Fin m × Fin n => p.2.val < u p.1)
  have hr := route_downset S (by
    intro a b hb hab
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      lt_of_le_of_lt (show a.2.val ≤ b.2.val from hab.2)
        ((Finset.mem_filter.mp hb).2.trans_le (hu hab.1))⟩)
  convert hr using 1
  · funext i
    by_cases h : u i = n
    · have he : Finset.univ.filter (fun j : Fin n => (i,j) ∈ S) = Finset.univ := by
        ext j
        simp [S,h]
      rw [he,Finset.card_fin,h]
    · let k : Fin n := ⟨u i,lt_of_le_of_ne (hn i) h⟩
      have he : Finset.univ.filter (fun j : Fin n => (i,j) ∈ S) = Finset.Iio k := by
        ext j
        simp [S,k,Fin.lt_def]
      rw [he,Fin.card_Iio]
  · simp [S]

/-- Sweeping the full rectangle includes both possible empty sides. -/
theorem top_right_route (m n : ℕ) :
    Route (m := m) (n := n) (fun _ => n) (fun _ => m) Finset.univ := by
  simpa using route_downset (m := m) (n := n) Finset.univ (by simp)

variable {m n : ℕ}

/-- Read every edge in its positive coordinate direction. -/
def edges (F : ℕ → ℕ → ℝ) (u : Fin m → ℕ) (v : Fin n → ℕ) : Edges m n :=
  (fun i => F (i.val+1) (u i) - F i.val (u i),
   fun j => F (v j) (j.val+1) - F (v j) j.val)

private theorem edges_step {F : ℕ → ℕ → ℝ} {X : IN01.Input m n}
    (hf : IN01.Solves r X F) {u : Fin m → ℕ} {v : Fin n → ℕ}
    (i : Fin m) (j : Fin n) (hu : u i = j.val) (hv : v j = i.val) :
    edges F (Function.update u i (j.val+1)) (Function.update v j (i.val+1)) =
      flip r i j (edges F u v, X.2.2 (i,j)) := by
  apply Prod.ext
  · funext k
    by_cases h : k = i
    · subst k
      simp only [edges,flip,Function.update_self,hu,hv,sub_sub_sub_cancel_right,hf.cell]
      ring
    · simp only [edges,flip,Function.update_of_ne h]
  · funext k
    by_cases h : k = j
    · subst k
      simp only [edges,flip,Function.update_self,hu,hv,sub_sub_sub_cancel_right,hf.cell]
      ring
    · simp only [edges,flip,Function.update_of_ne h]

/-- The rectangle may draw its innovations from a larger independent family.
Each flip consumes just the mark of its cell in that family. -/
private theorem marked_route {T : Type} [DecidableEq T] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → IN01.Input m n} {F : Ω → ℕ → ℕ → ℝ}
    (h : B.ConditionalQuantile r) (ι : (Fin m × Fin n) ↪ T) (W : Ω → T → ℝ)
    (hx : MeasurePreserving (fun w => ((X w).1, (X w).2.1, W w)) P
      ((iid (Fin m) (B.μ : Measure ℝ)).prod
        ((iid (Fin n) (B.ν : Measure ℝ)).prod (iid T Boundary.uniform))))
    (hw : ∀ w z, (X w).2.2 z = W w (ι z))
    (hf : ∀ w, IN01.Solves r (X w) (F w))
    {u : Fin m → ℕ} {v : Fin n → ℕ} {S : Finset (Fin m × Fin n)} (hr : Route u v S) :
    MeasurePreserving (fun w => (edges (F w) u v,unused (S.map ι) (W w))) P
      ((edgeLaw B m n).prod (iid {z : T // z ∉ S.map ι} Boundary.uniform)) := by
  let : IsProbabilityMeasure (edgeLaw B m n) := by unfold edgeLaw; infer_instance
  induction hr with
  | start =>
    rw [Finset.map_empty]
    have h₁ := (measurePreserving_prodAssoc (iid (Fin m) (B.μ : Measure ℝ))
      (iid (Fin n) (B.ν : Measure ℝ)) (iid T Boundary.uniform)).symm
        MeasurableEquiv.prodAssoc
    have h₂ := (MeasurePreserving.id (edgeLaw B m n)).prod
      (initial_unused (T := T))
    convert h₂.comp (h₁.comp hx) using 1
    funext w
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · funext i
      change F w (i.val+1) 0 - F w i.val 0 = (X w).1 i
      rw [(hf w).bottom,add_sub_cancel_left]
    · funext j
      change F w 0 (j.val+1) - F w 0 j.val = (X w).2.1 j
      rw [(hf w).left,add_sub_cancel_left]
  | @step u v S _ i j hu hv fresh ih =>
    rw [Finset.map_insert]
    have hnew : ι (i,j) ∉ S.map ι := by simpa using fresh
    let R := iid {z : T // z ∉ insert (ι (i,j)) (S.map ι)} Boundary.uniform
    have h₁ := (MeasurePreserving.id (edgeLaw B m n)).prod (take_mark (S.map ι) _ hnew)
    have h₂ := (measurePreserving_prodAssoc (edgeLaw B m n) Boundary.uniform R).symm
      MeasurableEquiv.prodAssoc
    have h₃ := (flip_law h i j).prod (MeasurePreserving.id R)
    convert h₃.comp (h₂.comp (h₁.comp ih)) using 1
    funext w
    have he := edges_step (hf w) i j hu hv
    rw [hw] at he
    exact Prod.ext he rfl

/-- The marked staircase law. At each flip exactly one of the unused sites
is read. The remaining marks stay independent of the full new edge vector. -/
theorem route_law {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → IN01.Input m n} {F : Ω → ℕ → ℕ → ℝ}
    (h : B.ConditionalQuantile r) (hx : MeasurePreserving X P (baseLaw B m n))
    (hf : ∀ w, IN01.Solves r (X w) (F w))
    {u : Fin m → ℕ} {v : Fin n → ℕ} {S : Finset (Fin m × Fin n)} (hr : Route u v S) :
    MeasurePreserving (fun w => (edges (F w) u v,unused S (X w).2.2)) P
      ((edgeLaw B m n).prod (iid {z : Fin m × Fin n // z ∉ S} Boundary.uniform)) := by
  have hfull := marked_route (X := X) (F := F) h (Function.Embedding.refl _)
    (fun w => (X w).2.2) hx (fun _ _ => rfl) hf hr
  have he : S.map (Function.Embedding.refl _) = S := by ext z; simp
  rw [he] at hfull
  exact hfull

/-- After any fixed finite staircase, all unused innovations in the strict
quadrant interior, even beyond the rectangle, remain an independent product
jointly independent of the staircase increments. -/
theorem full_staircase_law (pc : B.PC r) (hs : B.TiltDomain s) (e : Environment)
    (x y : ℤ) {u : Fin m → ℕ} {v : Fin n → ℕ} {S : Finset (Fin m × Fin n)}
    (hr : Route u v S) :
    MeasurePreserving (fun p => (edges (quadrant r x y p) u v,
        unused (S.map (cellIndex m n)) (interiorMarks x y p.2)))
      ((iid ℤ (B.tilt hs).diffLaw).prod (e.law : Measure Noise))
      ((edgeLaw (B.tilt hs) m n).prod
        (iid {z : ℕ × ℕ // z ∉ S.map (cellIndex m n)} Boundary.uniform)) :=
  marked_route (X := input r x y m n) (F := quadrant r x y)
    (pc.tilt hs).toConditionalQuantile (cellIndex m n) (fun p => interiorMarks x y p.2)
    (full_input_law (pc.tilt hs).toConditionalQuantile e x y m n)
    (fun _ _ => rfl) (solves r x y m n) hr

theorem staircase_law (pc : B.PC r) (hs : B.TiltDomain s) (e : Environment)
    (x y : ℤ) {u : Fin m → ℕ} {v : Fin n → ℕ} {S : Finset (Fin m × Fin n)}
    (hr : Route u v S) :
    MeasurePreserving (fun p => (edges (quadrant r x y p) u v,unused S (inside x y m n p.2)))
      ((iid ℤ (B.tilt hs).diffLaw).prod (e.law : Measure Noise))
      ((edgeLaw (B.tilt hs) m n).prod (iid {z : Fin m × Fin n // z ∉ S} Boundary.uniform)) :=
  route_law (F := quadrant r x y) (pc.tilt hs).toConditionalQuantile
    (input_law (pc.tilt hs).toConditionalQuantile e x y m n) (solves r x y m n) hr

theorem top_right (pc : B.PC r) (hs : B.TiltDomain s) (e : Environment)
    (x y : ℤ) (m n : ℕ) :
    MeasurePreserving (fun p => edges (quadrant r x y p) (fun _ => n) (fun _ => m))
      ((iid ℤ (B.tilt hs).diffLaw).prod (e.law : Measure Noise)) (edgeLaw (B.tilt hs) m n) :=
  measurePreserving_fst.comp (staircase_law pc hs e x y (top_right_route m n))

section AxisMean

private theorem mean_of_edge_sum {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {μ : ProbabilityMeasure ℝ} {X : Ω → Fin m → ℝ} (he : ExpMoments μ)
    (hx : MeasurePreserving X P (iid (Fin m) (μ : Measure ℝ))) :
    Integrable (fun w => ∑ i, X w i) P ∧
      (∫ w, ∑ i, X w i ∂P) = (m:ℝ) * meanOf μ := by
  have hp (i : Fin m) : MeasurePreserving (fun w => X w i) P (μ : Measure ℝ) :=
    (measurePreserving_eval_infinitePi (fun _ : Fin m => (μ : Measure ℝ)) i).comp hx
  have hi (i : Fin m) (_ : i ∈ Finset.univ) : Integrable (fun w => X w i) P :=
    (hp i).integrable_comp_of_integrable he.integrable
  have hm (i : Fin m) : (∫ w, X w i ∂P) = meanOf μ :=
    (hp i).hasLaw.integral_comp (f := id) measurable_id.aestronglyMeasurable
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi]
  simp [hm,nsmul_eq_mul]

private theorem telescope (g : ℕ → ℝ) (m : ℕ) :
    (∑ i : Fin m, (g (i.val+1) - g i.val)) = g m - g 0 :=
  (Fin.sum_univ_eq_sum_range (fun i => g (i+1) - g i) m).trans (Finset.sum_range_sub g m)

/-- Telescope along the bottom and then the right side. The two sides
need not be jointly independent, and either side can have length zero. -/
theorem stationary_mean {B : Boundary} {r : Rule} {m n : ℕ} {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → IN01.Input m n} {F : Ω → ℕ → ℕ → ℝ}
    (hf : ∀ w, IN01.Solves r (X w) (F w))
    (hb : MeasurePreserving (fun w => (X w).1) P (iid (Fin m) (B.μ : Measure ℝ)))
    (hr : MeasurePreserving (fun w (j : Fin n) => F w m (j.val+1) - F w m j.val) P
      (iid (Fin n) (B.ν : Measure ℝ))) :
    Integrable (fun w => F w m n) P ∧
      (∫ w, F w m n ∂P) = (m:ℝ) * meanOf B.μ + (n:ℝ) * meanOf B.ν := by
  obtain ⟨hbi,hbe⟩ := mean_of_edge_sum B.hμ hb
  obtain ⟨hri,hre⟩ := mean_of_edge_sum B.hν hr
  have eq : (fun w => F w m n) = fun w =>
      (∑ i : Fin m, (X w).1 i) + ∑ j : Fin n, (F w m (j.val+1) - F w m j.val) := by
    funext w
    have he (i : Fin m) : (X w).1 i = F w (i.val+1) 0 - F w i.val 0 := by
      rw [(hf w).bottom i,add_sub_cancel_left]
    simp_rw [he]
    rw [telescope (fun i => F w i 0),telescope (F w m),(hf w).apex]
    ring
  rw [eq]
  exact ⟨hbi.add hri,(integral_add hbi hri).trans (congrArg₂ (· + ·) hbe hre)⟩

end AxisMean

theorem quadrant_mean (pc : B.PC r) (hs : B.TiltDomain s) (e : Environment)
    (x y : ℤ) (m n : ℕ) :
    let P := (iid ℤ (B.tilt hs).diffLaw).prod (e.law : Measure Noise)
    Integrable (fun p => quadrant r x y p m n) P ∧
      (∫ p, quadrant r x y p m n ∂P) =
        (m:ℝ) * meanOf (B.tilt hs).μ + (n:ℝ) * meanOf (B.tilt hs).ν := by
  intro P
  exact stationary_mean (B := B.tilt hs) (P := P) (F := quadrant r x y)
    (X := input r x y m n) (solves r x y m n)
    (measurePreserving_fst.comp (input_law (pc.tilt hs).toConditionalQuantile e x y m n))
    (measurePreserving_snd.comp (top_right pc hs e x y m n))

section Mixed

/-- Independently tilted axes and a full ambient noise field. Only sites
strictly above and to the right of the translated apex are read. -/
def mixedLaw (B : Boundary) (a b : ℝ) (m n : ℕ) (e : Environment) :
    Measure ((Fin m → ℝ) × (Fin n → ℝ) × Noise) :=
  (iid (Fin m) (expTilt (B.μ : Measure ℝ) a)).prod
    ((iid (Fin n) (expTilt (B.ν : Measure ℝ) b)).prod (e.law : Measure Noise))

def mixedInput (x y : ℤ) (w : (Fin m → ℝ) × (Fin n → ℝ) × Noise) : IN01.Input m n :=
  (w.1,w.2.1,inside x y m n w.2.2)

def mixedField (r : Rule) (x y : ℤ) (w : (Fin m → ℝ) × (Fin n → ℝ) × Noise) :=
  IN01.fieldAt r (mixedInput x y w)

theorem inside_law (e : Environment) (x y : ℤ) (m n : ℕ) :
    MeasurePreserving (inside x y m n) (e.law : Measure Noise)
      (iid (Fin m × Fin n) Boundary.uniform) :=
  (trim_marks m n).comp
    (measurePreserving_snd.comp (measurePreserving_snd.comp (split_noise e x y m n)))

theorem mixedInput_law (ha : IN01.Admissible B a b) (e : Environment)
    (x y : ℤ) (m n : ℕ) :
    MeasurePreserving (mixedInput x y) (mixedLaw B a b m n e) (IN01.law B a b m n) := by
  let := expTilt_probability ha.bottom
  let := expTilt_probability ha.left
  exact (MeasurePreserving.id (iid (Fin m) (expTilt (B.μ : Measure ℝ) a))).prod
    ((MeasurePreserving.id (iid (Fin n) (expTilt (B.ν : Measure ℝ) b))).prod
      (inside_law e x y m n))

/-- Proposition 3.2 transferred to the ambient environment. The tilted
boundaries need not be a stationary pair. -/
theorem mixed (src : IN01.Source) (pc : B.PC r) (ha : IN01.Admissible B a b)
    (e : Environment) (x y : ℤ) (m n : ℕ) :
    (∫ w, Real.exp (-(a+b) * mixedField r x y w m n) ∂mixedLaw B a b m n e) =
      Real.exp (IN01.exponent B a b m n) :=
  IN01.mixed_of_solves (H := mixedField r x y) src pc ha (mixedInput_law ha e x y m n).hasLaw
    (Filter.Eventually.of_forall fun _ => IN01.solves_fieldAt _ _)

theorem mixed_integrable (src : IN01.Source) (pc : B.PC r) (ha : IN01.Admissible B a b)
    (e : Environment) (x y : ℤ) (m n : ℕ) :
    Integrable (fun w => Real.exp (-(a+b) * mixedField r x y w m n)) (mixedLaw B a b m n e) := by
  by_contra he
  exact (Real.exp_pos _).ne' ((mixed src pc ha e x y m n).symm.trans (integral_undef he))

theorem log_mixed (src : IN01.Source) (pc : B.PC r) (ha : IN01.Admissible B a b)
    (e : Environment) (x y : ℤ) (m n : ℕ) :
    Real.log (∫ w, Real.exp (-(a+b) * mixedField r x y w m n) ∂mixedLaw B a b m n e) =
      (m:ℝ) * (cgf id (B.μ : Measure ℝ) (-b) - cgf id (B.μ : Measure ℝ) a) +
      (n:ℝ) * (cgf id (B.ν : Measure ℝ) (-a) - cgf id (B.ν : Measure ℝ) b) := by
  rw [mixed src pc ha e x y,Real.log_exp]
  rfl

end Mixed

end KSZ.Work.LAT01

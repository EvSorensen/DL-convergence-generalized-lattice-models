import KSZ.Work.IN02
import KSZ.ReferenceCuts
import Mathlib.Probability.Independence.InfinitePi

/-!
# The DOV law and time slabs (§6.1)

Use one native DOV sample for all endpoints. A fixed increment is a sheet,
whereas a slab restriction also observes every subinterval of the slab.
To pass from sheets to slabs we refine finite lists of observations at
all their endpoint times and reconstruct each observation by composition.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology KSZ.Work.IN02
noncomputable section
namespace KSZ.Work.REF01

variable {P : NativeLaw} {A : SheetLaw}

/-- Swap time and space at both endpoints, leaving the orientation intact. -/
def coordinates : Point ≃ₜ Domain where
  toFun p := ⟨(p.val.1.swap,p.val.2.swap),p.property⟩
  invFun p := ⟨(p.val.1.swap,p.val.2.swap),p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def toKernel : Landscape ≃ₜ Kernel :=
  coordinates.arrowCongr (Homeomorph.refl ℝ)

theorem toKernel_apply (L : Landscape) (p : Domain) :
    toKernel L p = L ⟨(p.val.1.swap,p.val.2.swap),p.property⟩ := rfl

def law (P : NativeLaw) : Law := P.map toKernel

theorem preserves (P : NativeLaw) :
    MeasurePreserving toKernel (P : Measure Landscape) (law P : Measure Kernel) :=
  ⟨toKernel.continuous.measurable,rfl⟩

theorem preserves_inv (P : NativeLaw) :
    MeasurePreserving toKernel.symm (law P : Measure Kernel) (P : Measure Landscape) := by
  refine ⟨toKernel.symm.continuous.measurable,?_⟩
  rw [← (preserves P).map_eq,
    Measure.map_map toKernel.symm.continuous.measurable (preserves P).measurable]
  simp

theorem translation (hs : Symmetries P) : TranslationInvariant (law P) := by
  intro d
  have he : translate d ∘ toKernel = toKernel ∘ (shiftSpace d.2 ∘ shiftTime d.1) := rfl
  rw [← (preserves P).map_eq,Measure.map_map (translate_meas d) (preserves P).measurable,
    he, ← Measure.map_map (preserves P).measurable
      ((shiftSpace_meas _).comp (shiftTime_meas _)),
    ← Measure.map_map (shiftSpace_meas _) (shiftTime_meas _),hs.time,hs.space]

/-- All real cuts, including attainment of the supremum, on one event. -/
def RealComposition (μ : Law) : Prop :=
  ∀ᵐ K ∂(μ : Measure Kernel), ∀ (r s t : ℝ) (hrs : r < s) (hst : s < t) (x y : ℝ),
    IsGreatest (range fun z : ℝ => K ⟨((r,x),(s,z)),hrs⟩ + K ⟨((s,z),(t,y)),hst⟩)
      (K ⟨((r,x),(t,y)),hrs.trans hst⟩)

theorem composition (h : IsLandscape A P) : RealComposition (law P) :=
  (preserves_inv P).quasiMeasurePreserving.ae h.composition

theorem rational_cuts {μ : Law} (h : RealComposition μ) : ReferenceComposition μ := by
  filter_upwards [h] with K hK p q r hp hs ht x y
  rcases p with ⟨a,b,hab⟩
  rcases q with ⟨c,d,hcd⟩
  rcases r with ⟨u,v,huv⟩
  dsimp only at hp hs ht
  subst c u v
  exact (hK a b d hab hcd x y).isLUB

/-- Transport independence through the coordinate change. -/
private theorem transfer {n : ℕ} {T : Fin n → Type} [∀ i, MeasurableSpace (T i)]
    (F : ∀ i, Kernel → T i) (hm : ∀ i, Measurable (F i))
    (hi : iIndepFun (fun i => F i ∘ toKernel) (P : Measure Landscape)) :
    iIndepFun F (law P : Measure Kernel) := by
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hm i).aemeasurable)).mpr
  rw [← (preserves P).map_eq, Measure.map_map (Measurable.of_eval hm) (preserves P).measurable]
  refine (hi.map_fun_eq_pi_map (fun i => ((hm i).comp (preserves P).measurable).aemeasurable)).trans ?_
  congrm Measure.pi fun i => ?_
  exact (Measure.map_map (hm i) (preserves P).measurable).symm

theorem rational_indep (h : IsLandscape A P) : SlabIndependent (law P) := by
  intro n q hq
  refine transfer _ (fun _ => Measurable.of_eval fun _ => ContinuousMap.measurable_eval _) ?_
  have hd : ∀ i j, i ≠ j →
      ((q i).t:ℝ) ≤ (q j).s ∨ ((q j).t:ℝ) ≤ (q i).s := by
    intro i j hij
    exact_mod_cast hq i j hij
  exact (h.indep n _ _ (fun i => (q i).lt) hd).comp
    (fun _ (F : Sheet) (z : ℚ × ℚ) => F (z.1,z.2))
    (fun _ => Measurable.of_eval fun _ => ContinuousMap.measurable_eval _)

theorem semigroup (h : IsLandscape A P) (hs : Symmetries P) : SectionSemigroup (law P) :=
  (rational_cuts (composition h)).semigroup (translation hs) (rational_indep h)

/-! ### Reconstructing subintervals from a finite partition -/

section SlabRecover

private def readSheet (f : Sheet) : SectionArray := fun q => f (q.1,q.2)

private theorem readSheet_embedding : MeasurableEmbedding readSheet := by
  have hm : Measurable readSheet :=
    Measurable.of_eval fun q => ContinuousMap.measurable_eval ((q.1 : ℝ),(q.2 : ℝ))
  apply hm.measurableEmbedding
  intro f g he
  have hd : DenseRange ((↑) : ℚ → ℝ) := Rat.denseRange_cast
  ext p
  exact (hd.prodMap hd).induction_on (p := fun z => f z = g z) p
    (isClosed_eq f.continuous g.continuous) (fun q => congrFun he q)

/-- Spatial suprema on composable sheets are measurable in the two sheets.
The Borel extension of the inverse to the rational readings is used only
off the range of genuine continuous outputs. -/
private theorem compose_meas {X : Type} [MeasurableSpace X] {r s t : ℝ} (hrs : r < s) (hst : s < t)
    (F G : X → Sheet) (hf : Measurable F) (hg : Measurable G) :
    ∃ H : X → Sheet, Measurable H ∧ ∀ x (L : Landscape), Composes L →
      F x = increment hrs L → G x = increment hst L → H x = increment (hrs.trans hst) L := by
  obtain ⟨back,hback,hid⟩ :=
    readSheet_embedding.exists_measurable_extend (measurable_id (α := Sheet)) (fun _ => ⟨0⟩)
  let R := fun x => SectionLaw.compose (readSheet (G x), readSheet (F x))
  have hR : Measurable R := SectionLaw.compose_meas.comp
    ((readSheet_embedding.measurable.comp hg).prodMk (readSheet_embedding.measurable.comp hf))
  refine ⟨back ∘ R,hback.comp hR,?_⟩
  intro x L hL hF hG
  have he : R x = readSheet (increment (hrs.trans hst) L) := by
    funext q
    have h := (hL r s t hrs hst q.1 q.2).isLUB.csSup_eq (range_nonempty _)
    simp only [R, hF, hG, SectionLaw.compose, readSheet]
    refine Eq.trans (sup_rational (g := fun z : ℝ =>
      increment hrs L (q.1,z) + increment hst L (z,q.2)) ?_).symm h
    exact ((increment hrs L).continuous.comp (continuous_const.prodMk continuous_id)).add
      ((increment hst L).continuous.comp (continuous_id.prodMk continuous_const))
  rw [Function.comp_apply, he]
  exact congrFun hid _

end SlabRecover

/-- Disjoint elementary sheets remain independent when grouped by slab.
As in KSZ.Model.Slabs.group_sites, curry the factorization of the joint law.
The groups themselves need not have the same size and may be empty. -/
private theorem group_indep {A : SheetLaw} {P : NativeLaw} (h : IsLandscape A P)
    {n : ℕ} {T : Fin n → Type} [∀ i, Fintype (T i)] (s t : ∀ i, T i → ℝ)
    (hlt : ∀ i a, s i a < t i a)
    (hd : ∀ i j a b, (Sigma.mk i a : Σ i, T i) ≠ Sigma.mk j b →
      t i a ≤ s j b ∨ t j b ≤ s i a) :
    iIndepFun (fun i (L : Landscape) a => increment (hlt i a) L) (P : Measure Landscape) := by
  let μ := (P : Measure Landscape)
  let X := fun i a => increment (hlt i a)
  let e := (Fintype.equivFin (Σ i, T i)).symm
  have hi : iIndepFun (fun z : Σ i, T i => X z.1 z.2) μ := by
    apply iIndepFun.of_precomp e.surjective
    refine h.indep _ (fun k => s (e k).1 (e k).2) (fun k => t (e k).1 (e k).2)
      (fun k => hlt (e k).1 (e k).2) ?_
    intro k l hkl
    exact hd _ _ _ _ (e.injective.ne hkl)
  have hi' (i : Fin n) : iIndepFun (X i) μ :=
    hi.precomp (show Function.Injective (Sigma.mk i : T i → Σ j, T j) by
      intro a b hab
      simpa using hab)
  have hm (i : Fin n) (a : T i) : Measurable (X i a) := (increment_cont (hlt i a)).measurable
  let curry := MeasurableEquiv.piCurry (fun (i : Fin n) (_ : T i) => Sheet)
  have eq : curry ∘ (fun L (z : Σ i, T i) => X z.1 z.2 L) = (fun L i a => X i a L) := rfl
  have hj := (iIndepFun_iff_map_fun_eq_infinitePi_map
    (X := fun (z : Σ i, T i) L => X z.1 z.2 L) (P := μ) (fun z => hm z.1 z.2)).mp hi
  change iIndepFun (fun i L a => X i a L) μ
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map
    (fun i => Measurable.of_eval (hm i)), ← eq, ← Measure.map_map curry.measurable
      (Measurable.of_eval (fun z => hm z.1 z.2)), hj]
  unfold curry
  rw [Measure.infinitePi_map_piCurry (fun i a => μ.map (X i a))]
  congrm Measure.infinitePi fun i => ?_
  exact ((iIndepFun_iff_map_fun_eq_infinitePi_map (X := X i) (P := μ) (hm i)).mp (hi' i)).symm

private theorem indep_processes {n : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : Fin n → Type} (F : ∀ i, Ω → T i → ℝ)
    (hm : ∀ i t, Measurable (fun ω => F i ω t))
    (hi : ∀ S : ∀ i, Finset (T i), iIndepFun (fun i ω (z : ↥(S i)) => F i ω z) μ) :
    iIndepFun F μ := by
  refine iIndepFun.iIndepFun_process (X := fun i t ω => F i ω t) hm ?_
  intro I J
  let S (i : Fin n) : Finset (T i) := if h : i ∈ I then J ⟨i,h⟩ else ∅
  have he : (fun i : I => S i.val) = J := by
    funext i
    simp [S, i.property]
  rw [← he]
  exact (hi S).restrict I

private def cuts (S : Finset ℝ) (s t : ℝ) : Finset ℝ :=
  S.filter (fun u => s < u ∧ u < t)

private def cells (S : Finset ℝ) : Finset (ℝ × ℝ) :=
  (S ×ˢ S).filter (fun p => p.1 < p.2 ∧ cuts S p.1 p.2 = ∅)

private theorem endpoints {S : Finset ℝ} (a : ↥(cells S)) :
    (a.val.1 ∈ S ∧ a.val.2 ∈ S) ∧ a.val.1 < a.val.2 ∧ cuts S a.val.1 a.val.2 = ∅ := by
  obtain ⟨hm,he⟩ := Finset.mem_filter.mp a.property
  exact ⟨Finset.mem_product.mp hm,he⟩

private theorem no_split {S : Finset ℝ} (a : ↥(cells S)) {x : ℝ} (hx : x ∈ S)
    (hl : a.val.1 < x) : a.val.2 ≤ x := by
  by_contra! h
  have hm : x ∈ cuts S a.val.1 a.val.2 := Finset.mem_filter.mpr ⟨hx,hl,h⟩
  rw [(endpoints a).2.2] at hm
  exact Finset.notMem_empty x hm

private theorem apart {S : Finset ℝ} {a b : ↥(cells S)} (hne : a ≠ b) :
    a.val.2 ≤ b.val.1 ∨ b.val.2 ≤ a.val.1 := by
  rcases lt_trichotomy a.val.1 b.val.1 with h|h|h
  · exact Or.inl (no_split a (endpoints b).1.1 h)
  · apply False.elim
    apply hne
    refine Subtype.ext (Prod.ext h (le_antisymm ?_ ?_))
    · exact no_split a (endpoints b).1.2 (h ▸ (endpoints b).2.1)
    · exact no_split b (endpoints a).1.2 (h ▸ (endpoints a).2.1)
  · exact Or.inr (no_split b (endpoints a).1.1 h)

private def pieces (S : Finset ℝ) (L : Landscape) (a : ↥(cells S)) : Sheet :=
  increment (endpoints a).2.1 L

/-- Induct on the number of intervening cuts. The reconstruction maps
are Borel everywhere and agree with the original sheets on composing fields. -/
private theorem recover (S : Finset ℝ) {s t : ℝ} (hs : s ∈ S) (ht : t ∈ S) (hlt : s < t) :
    ∃ H : (↥(cells S) → Sheet) → Sheet, Measurable H ∧
      ∀ L : Landscape, Composes L → H (pieces S L) = increment hlt L := by
  generalize hm : (cuts S s t).card = m
  induction m using Nat.strong_induction_on generalizing s t with
  | ind m ih =>
    rcases (cuts S s t).eq_empty_or_nonempty with he|⟨u,hu⟩
    · let a : ↥(cells S) :=
        ⟨(s,t),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs,ht⟩,hlt,he⟩⟩
      exact ⟨_,measurable_pi_apply a,fun _ _ => rfl⟩
    obtain ⟨hus,hsu,hut⟩ := Finset.mem_filter.mp hu
    have hleft : cuts S s u ⊂ cuts S s t := by
      refine ⟨?_,fun h => ?_⟩
      · intro x hx
        obtain ⟨h₁,h₂,h₃⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨h₁,h₂,h₃.trans hut⟩
      · exact lt_irrefl _ (Finset.mem_filter.mp (h hu)).2.2
    have hright : cuts S u t ⊂ cuts S s t := by
      refine ⟨?_,fun h => ?_⟩
      · intro x hx
        obtain ⟨h₁,h₂,h₃⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨h₁,hsu.trans h₂,h₃⟩
      · exact lt_irrefl _ (Finset.mem_filter.mp (h hu)).2.1
    obtain ⟨F,hF,hf⟩ := ih _ ((Finset.card_lt_card hleft).trans_eq hm) hs hus hsu rfl
    obtain ⟨G,hG,hg⟩ := ih _ ((Finset.card_lt_card hright).trans_eq hm) hus ht hut rfl
    obtain ⟨H,hH,hh⟩ := compose_meas hsu hut F G hF hG
    exact ⟨H,hH,fun L hL => hh _ L hL (hf L hL) (hg L hL)⟩

/-! ### Restrictions as continuous random fields -/

/-- Both endpoints of an observed increment lie in the closed slab. -/
def window (s t : ℝ) : Set Domain := {p | s ≤ p.val.1.1 ∧ p.val.2.1 ≤ t}

instance (s t : ℝ) : LocallyCompactSpace ↥(window s t) :=
  IsClosed.locallyCompactSpace ((isClosed_le continuous_const continuous_subtype_val.fst.fst).inter
    (isClosed_le continuous_subtype_val.snd.fst continuous_const))

abbrev Restricted (s t : ℝ) := C(↥(window s t), ℝ)

scoped instance (s t : ℝ) : MeasurableSpace (Restricted s t) := borel _
scoped instance (s t : ℝ) : BorelSpace (Restricted s t) := ⟨rfl⟩

def restrictTo (s t : ℝ) (K : Kernel) : Restricted s t :=
  K.comp ⟨Subtype.val,continuous_subtype_val⟩

theorem restrictTo_cont (s t : ℝ) : Continuous (restrictTo s t) :=
  ContinuousMap.continuous_precomp _

private def times {s t : ℝ} (D : Finset ↥(window s t)) : Finset ℝ :=
  D.image (fun p => p.val.val.1.1) ∪ D.image (fun p => p.val.val.2.1)

private theorem time_mem {s t : ℝ} {D : Finset ↥(window s t)} {x : ℝ}
    (hx : x ∈ times D) : s ≤ x ∧ x ≤ t := by
  rcases Finset.mem_union.mp hx with h|h
  · obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨p.property.1,le_trans (le_of_lt p.val.property) p.property.2⟩
  · obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨le_trans p.property.1 (le_of_lt p.val.property),p.property.2⟩

private theorem readings {s t : ℝ} (D : Finset ↥(window s t)) :
    ∃ F : (↥(cells (times D)) → Sheet) → (↥D → ℝ), Measurable F ∧
      ∀ L : Landscape, Composes L → ∀ p : ↥D, F (pieces (times D) L) p = toKernel L p.val.val := by
  have aux (p : ↥D) : ∃ f : (↥(cells (times D)) → Sheet) → ℝ, Measurable f ∧
      ∀ L : Landscape, Composes L → f (pieces (times D) L) = toKernel L p.val.val := by
    have h₁ : p.val.val.val.1.1 ∈ times D :=
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p.val,p.property,rfl⟩)
    have h₂ : p.val.val.val.2.1 ∈ times D :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p.val,p.property,rfl⟩)
    obtain ⟨F,hF,he⟩ := recover (times D) h₁ h₂ p.val.val.property
    let z := (p.val.val.val.1.2,p.val.val.val.2.2)
    refine ⟨fun u => F u z,(ContinuousMap.measurable_eval z).comp hF,?_⟩
    intro L hL
    exact DFunLike.congr_fun (he L hL) z
  choose f hf he using aux
  exact ⟨fun u p => f p u,Measurable.of_eval hf,fun L hL p => he p L hL⟩

private theorem indep_readings (h : IsLandscape A P) {n : ℕ} (s t : Fin n → ℝ)
    (hd : ∀ i j, i ≠ j → t i ≤ s j ∨ t j ≤ s i)
    (D : ∀ i, Finset ↥(window (s i) (t i))) :
    iIndepFun (fun i (L : Landscape) (p : ↥(D i)) => toKernel L p.val.val)
      (P : Measure Landscape) := by
  let T (i : Fin n) := ↥(cells (times (D i)))
  have hi : iIndepFun (fun i (L : Landscape) => pieces (times (D i)) L)
      (P : Measure Landscape) := by
    refine group_indep (T := T) h (fun _ a => a.val.1) (fun _ a => a.val.2)
      (fun _ a => (endpoints a).2.1) ?_
    intro i j a b hab
    by_cases hij : i = j
    · subst j
      exact apart (fun he => hab (by rw [he]))
    rcases hd i j hij with he|he
    · exact Or.inl ((time_mem (endpoints a).1.2).2.trans
        (he.trans (time_mem (endpoints b).1.1).1))
    · exact Or.inr ((time_mem (endpoints b).1.2).2.trans
        (he.trans (time_mem (endpoints a).1.1).1))
  choose F hf he using fun i => readings (D i)
  exact (hi.comp F hf).congr fun i => h.composition.mono fun L hL => funext (he i L hL)

/-- Independent continuous restrictions, including every real subinterval
and every real spatial pair. A shared boundary time is allowed. -/
def SlabRestrictions (μ : Law) : Prop :=
  ∀ (n : ℕ) (s t : Fin n → ℝ), (∀ i, s i < t i) →
    (∀ i j, i ≠ j → t i ≤ s j ∨ t j ≤ s i) →
    iIndepFun (fun i => restrictTo (s i) (t i)) (μ : Measure Kernel)

theorem slab_restrictions (h : IsLandscape A P) : SlabRestrictions (law P) := by
  intro n s t _ hd
  refine transfer _ (fun i => (restrictTo_cont (s i) (t i)).measurable) ?_
  let F := fun i (L : Landscape) (p : ↥(window (s i) (t i))) => toKernel L p.val
  have hm (i) (p : ↥(window (s i) (t i))) : Measurable (fun L => F i L p) :=
    (ContinuousMap.measurable_eval p.val).comp (preserves P).measurable
  have hi := indep_processes F hm (indep_readings h s t hd)
  apply (iIndepFun_iff_iIndep _ _ _).mpr
  refine iIndep_of_iIndep_of_le hi.iIndep fun i => ?_
  let m := MeasurableSpace.comap (F i) inferInstance
  have hf : Measurable[m] (F i) := Measurable.of_comap_le le_rfl
  have hh : Measurable[m] (restrictTo (s i) (t i) ∘ toKernel) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro p
    exact (measurable_pi_apply p).comp hf
  exact hh.comap_le

/-! ### One witness for the reference law -/

/-- Choose the native law once for the specified Airy sheet. -/
def native (h : Source A) : NativeLaw := h.obtain_law.choose

def DL (h : Source A) : Law := law (native h)

theorem native_spec (h : Source A) :
    IsLandscape A (native h) ∧ Symmetries (native h) ∧ Tail (native h) ∧
      ∀ Q : NativeLaw, IsLandscape A Q → Q = native h :=
  h.obtain_law.choose_spec

theorem law_eq (h : Source A) (hp : IsLandscape A P) : law P = DL h :=
  congrArg law ((native_spec h).2.2.2 P hp)

/-- The real-time assertions and the specializations used in the KSZ library. -/
theorem reference (h : Source A) :
    TranslationInvariant (DL h) ∧ SlabRestrictions (DL h) ∧ RealComposition (DL h) ∧
      SlabIndependent (DL h) ∧ ReferenceComposition (DL h) ∧ SectionSemigroup (DL h) := by
  obtain ⟨hp,hs,_⟩ := native_spec h
  exact ⟨translation hs,slab_restrictions hp,composition hp,rational_indep hp,
    rational_cuts (composition hp),semigroup hp hs⟩

end KSZ.Work.REF01

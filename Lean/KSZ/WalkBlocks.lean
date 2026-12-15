import KSZ.WalkCLTScale

/-!
# Independent increments at rounded stations

Disjoint real intervals select disjoint half-open blocks of the i.i.d.
input even when an endpoint is shared or a block becomes empty.
-/

open Filter MeasureTheory ProbabilityTheory
noncomputable section
namespace KSZ.Model.Stationary

attribute [local instance] diff_probability

/-- Regroup the input by blocks. Injectivity on the disjoint union
identifies the joint law with the product of the block laws. -/
theorem independent_blocks (b : Boundary) {ι : Type} (S : ι → Finset ℤ)
    (hd : ∀ i j, i ≠ j → Disjoint (S i) (S j)) :
    iIndepFun (fun i (A : Layer) (z : S i) => A z) (iid ℤ b.diffLaw) := by
  let T := fun i => ↥(S i)
  let f := fun z : (i : ι) × T i => (z.2 : ℤ)
  have hf : Function.Injective f := by
    rintro ⟨i,u⟩ ⟨j,v⟩ he
    change (u : ℤ) = (v : ℤ) at he
    have hij : i = j := by
      by_contra hn
      have hm : (v : ℤ) ∈ S i := he ▸ u.property
      exact Finset.disjoint_left.mp (hd i j hn) hm v.property
    subst j
    rw [show u = v from Subtype.ext he]
  have hr : MeasurePreserving (fun A : Layer => fun z => A (f z))
      (iid ℤ b.diffLaw) (iid ((i : ι) × T i) b.diffLaw) :=
    ⟨Measurable.of_eval fun z => measurable_pi_apply (f z),
      Measure.map_infinitePi_infinitePi_of_inj (P := fun _ => b.diffLaw) hf⟩
  let curry := MeasurableEquiv.piCurry (fun (i : ι) (_ : T i) => ℝ)
  have hc : MeasurePreserving curry (iid ((i : ι) × T i) b.diffLaw)
      (Measure.infinitePi fun i => iid (T i) b.diffLaw) :=
    ⟨curry.measurable, Measure.infinitePi_map_piCurry (fun _ _ => b.diffLaw)⟩
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map
    (X := fun i (A : Layer) (z : S i) => A z)
    (fun i => Measurable.of_eval fun z => measurable_pi_apply (z : ℤ))).mpr
  refine (hc.comp hr).map_eq.trans ?_
  congrm Measure.infinitePi fun i => ?_
  exact (Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℤ => b.diffLaw)
    (show Function.Injective (fun z : T i => (z : ℤ)) from Subtype.val_injective)).symm

theorem rounded_independent (b : Boundary) (c : Scales) (n : ℕ) {ι : Type} [Fintype ι]
    (x y : ι → ℝ) (hxy : ∀ i, x i < y i)
    (hd : ∀ i j, i ≠ j → y i ≤ x j ∨ y j ≤ x i) :
    iIndepFun (fun i (f : Profile) => f (coord c n 0 (ri c n 0 (y i))) -
      f (coord c n 0 (ri c n 0 (x i)))) (walkLaw b c n : Measure Profile) := by
  let S := fun i => Finset.Ioc (ri c n 0 (x i)) (ri c n 0 (y i))
  have hS (i j : ι) (hij : i ≠ j) : Disjoint (S i) (S j) := by
    apply Finset.disjoint_left.mpr
    intro k hi hj
    obtain ⟨hix,hiy⟩ := Finset.mem_Ioc.mp hi
    obtain ⟨hjx,hjy⟩ := Finset.mem_Ioc.mp hj
    rcases hd i j hij with h | h
    · exact (not_lt_of_ge (hiy.trans (ri_mono c n 0 h))) hjx
    · exact (not_lt_of_ge (hjy.trans (ri_mono c n 0 h))) hix
  let F (i : ι) (f : Profile) :=
    f (coord c n 0 (ri c n 0 (y i))) - f (coord c n 0 (ri c n 0 (x i)))
  have hm (i : ι) : Measurable (F i) :=
    (continuous_eval_const _).measurable.sub (continuous_eval_const _).measurable
  let G (i : ι) (w : S i → ℝ) :=
    (∑ z, (w z - (c.mx-c.my))) / vertical c n
  have hg (i : ι) : Measurable (G i) := by unfold G; fun_prop
  have hi : iIndepFun (fun i => F i ∘ walk c n) (iid ℤ b.diffLaw) := by
    refine ((independent_blocks b S hS).comp G hg).congr fun i => Eventually.of_forall fun A => ?_
    change (∑ z : S i, (A z - (c.mx-c.my))) / vertical c n =
      walk c n A (coord c n 0 (ri c n 0 (y i))) - walk c n A (coord c n 0 (ri c n 0 (x i)))
    rw [zero_coord, zero_coord, walk_sub c n A (ri_mono c n 0 (hxy i).le)]
    congr 1
    exact Finset.sum_attach (S i) (fun z => A z - (c.mx-c.my))
  change iIndepFun F (walkLaw b c n : Measure Profile)
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hm i).aemeasurable)).mpr
  rw [← (walk_law b c n).map_eq, Measure.map_map (Measurable.of_eval hm) (walk_meas c n)]
  refine (hi.map_fun_eq_pi_map (fun i => ((hm i).comp (walk_meas c n)).aemeasurable)).trans ?_
  congrm Measure.pi fun i => ?_
  exact (Measure.map_map (hm i) (walk_meas c n)).symm

end KSZ.Model.Stationary

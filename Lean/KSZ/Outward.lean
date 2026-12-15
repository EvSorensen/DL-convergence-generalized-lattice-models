import KSZ.Continuum
import KSZ.Limit
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Outward increments on a finite grid

Sort the union of the two grids together with the contact center.
Negate precisely those adjacent increments lying to the left of the
center. The new increments remain independent and every sampled height
relative to the center is an increasing function of them.
-/

open MeasureTheory ProbabilityTheory
noncomputable section
namespace KSZ.Continuum

/-- The iterated products used by the Harris estimate can realize any
finite product of real laws by a monotone, measure-preserving map. -/
private theorem realizeProduct {m : ℕ} (P : Fin m → ProbabilityMeasure ℝ) :
    ∃ (p : ProbabilityMeasure ℝ) (ps : List (ProbabilityMeasure ℝ))
      (g : (independent p ps).space → Fin m → ℝ), Monotone g ∧
      MeasurePreserving g (independent p ps).law (Measure.pi fun i => (P i : Measure ℝ)) := by
  induction m with
  | zero =>
    let p : ProbabilityMeasure ℝ := ⟨Measure.dirac 0, inferInstance⟩
    refine ⟨p, [], fun _ => 0, monotone_const, measurable_const, ?_⟩
    ext s hs
    by_cases h : s = ∅
    · simp [h]
    · obtain ⟨x,hx⟩ := Set.nonempty_iff_ne_empty.mpr h
      have he : s = Set.univ := Set.eq_univ_of_forall fun y => by
        rw [Subsingleton.elim y x]
        exact hx
      rw [Measure.map_apply measurable_const hs, he, Set.preimage_univ,
        measure_univ, measure_univ]
  | succ m ih =>
    let k : Fin (m+1) := 0
    obtain ⟨p,ps,g,hg,hP⟩ := ih (fun i => P (k.succAbove i))
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => ℝ) k
    have hmono : Monotone e.symm := by
      intro a b hab
      change ∀ j, e.symm a j ≤ e.symm b j
      rw [k.forall_iff_succAbove]
      exact ⟨by simpa [e] using hab.1, fun j => by simpa [e] using hab.2 j⟩
    have he := (measurePreserving_piFinSuccAbove
      (α := fun _ : Fin (m+1) => ℝ) (fun i => (P i : Measure ℝ)) k).symm
    refine ⟨p, P k :: ps, e.symm ∘ Prod.map id g, ?_,
      he.comp ((MeasurePreserving.id _).prod hP)⟩
    intro a b hab
    exact hmono (show Prod.map id g a ≤ Prod.map id g b from ⟨hab.1,hg hab.2⟩)

private def orient {m : ℕ} (k : Fin (m+1)) (i : Fin m) (z : ℝ) : ℝ :=
  if i.castSucc < k then -z else z

private theorem orient_meas {m : ℕ} (k : Fin (m+1)) (i : Fin m) :
    Measurable (orient k i) := by
  unfold orient
  by_cases hi : i.castSucc < k
  · simp only [ite_eq_left hi]
    exact measurable_id.neg
  · simp only [ite_eq_right hi]
    exact measurable_id

private def increments {m : ℕ} (z : Fin (m+1) → ℝ) (k : Fin (m+1))
    (w : Profile) (i : Fin m) :=
  orient k i (w (z i.succ) - w (z i.castSucc))

/-- Starting from the center, recover heights by adding the outward
increments on the right and on the left, respectively. -/
private theorem recover {m : ℕ} (z : Fin (m+1) → ℝ) (k j : Fin (m+1)) :
    ∃ g : (Fin m → ℝ) → ℝ, Measurable g ∧ Monotone g ∧
      ∀ w : Profile, g (increments z k w) = w (z j) - w (z k) := by
  let R (l : Fin (m+1)) := ∃ g : (Fin m → ℝ) → ℝ, Measurable g ∧ Monotone g ∧
    ∀ w : Profile, g (increments z k w) = w (z l) - w (z k)
  have hk : R k := ⟨fun _ => 0, measurable_const, monotone_const, fun w => (sub_self _).symm⟩
  have right : ∀ l, k ≤ l → R l := by
    intro l
    induction l using Fin.induction with
    | zero =>
      intro h
      rwa [le_antisymm (Fin.zero_le k) h]
    | succ i ih =>
      intro h
      rcases h.eq_or_lt with he | hl
      · rwa [← he]
      have hi : k ≤ i.castSucc := Nat.le_of_lt_succ (show k.val < i.val + 1 from hl)
      obtain ⟨g,hg,hgm,he⟩ := ih hi
      refine ⟨fun a => g a + a i, hg.add (measurable_pi_apply i),
        fun _ _ hab => add_le_add (hgm hab) (hab i), ?_⟩
      intro w
      dsimp only
      rw [he]
      simp only [increments, orient, ite_eq_right (not_lt.mpr hi)]
      ring
  have left : ∀ l, l ≤ k → R l := by
    intro l
    induction l using Fin.reverseInduction with
    | last =>
      intro h
      rwa [le_antisymm h (Fin.le_last k)]
    | cast i ih =>
      intro h
      rcases h.eq_or_lt with he | hl
      · rwa [he]
      obtain ⟨g,hg,hgm,he⟩ := ih (show i.val + 1 ≤ k.val from hl)
      refine ⟨fun a => g a + a i, hg.add (measurable_pi_apply i),
        fun _ _ hab => add_le_add (hgm hab) (hab i), ?_⟩
      intro w
      dsimp only
      rw [he]
      simp only [increments, orient, ite_eq_left hl]
      ring
  exact (le_total k j).elim (right j) (left j)

/-- Finite independence of increments over intervals with disjoint interiors
suffices for the product representation in the continuum Harris bound.
A common endpoint is allowed. No Gaussian calculation is needed here. -/
theorem finiteOutward_of_increments {W : ProfileLaw}
    (h : ∀ {ι : Type} [Fintype ι] (a b : ι → ℝ), (∀ i, a i ≤ b i) →
      (∀ i j, i ≠ j → b i ≤ a j ∨ b j ≤ a i) →
        iIndepFun (fun i (w : Profile) => w (b i) - w (a i)) (W : Measure Profile))
    (x : ℝ) : FiniteOutward (W : Measure Profile) id x := by
  intro n a b
  let S := insert x (Finset.univ.image a ∪ Finset.univ.image b)
  have hx : x ∈ S := Finset.mem_insert_self _ _
  have hs := Finset.card_pos.mpr (show S.Nonempty from ⟨x,hx⟩)
  let m := S.card - 1
  have hm : S.card = m+1 := by dsimp [m]; omega
  let z : Fin (m+1) ↪o ℝ := S.orderEmbOfFin hm
  have hr : Set.range z = ↑S := S.range_orderEmbOfFin hm
  obtain ⟨k,hk⟩ : ∃ k, z k = x := by
    change x ∈ Set.range z
    rw [hr]
    exact hx
  have hadj := h (fun i : Fin m => z i.castSucc) (fun i => z i.succ)
    (fun i => z.monotone (show i.val ≤ i.val + 1 from Nat.le_succ _)) (by
      intro i j hij
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact Or.inl (z.monotone (show i.val + 1 ≤ j.val from hlt))
      · exact Or.inr (z.monotone (show j.val + 1 ≤ i.val from hgt)))
  have hi : iIndepFun (fun i (w : Profile) => increments z k w i) (W : Measure Profile) :=
    hadj.comp (γ := fun _ => ℝ) (orient k) (orient_meas k)
  have heval (y : ℝ) : Measurable (fun w : Profile => w y) :=
    (continuous_eval_const y).measurable
  have hmeas (i : Fin m) : Measurable (fun w : Profile => increments z k w i) :=
    (orient_meas k i).comp ((heval _).sub (heval _))
  have hmap : (W : Measure Profile).map (increments z k) =
      Measure.pi (fun i => (W : Measure Profile).map (fun w => increments z k w i)) :=
    hi.map_fun_eq_pi_map (fun i => (hmeas i).aemeasurable)
  let P (i : Fin m) : ProbabilityMeasure ℝ := W.map (fun w => increments z k w i)
  obtain ⟨p,ps,g,hgm,hg⟩ := realizeProduct P
  have law : (W : Measure Profile).map (increments z k) = (independent p ps).law.map g := by
    rw [hmap, hg.map_eq]
    rfl
  have recov (y : ℝ) (hy : y ∈ S) :
      ∃ f : (Fin m → ℝ) → ℝ, Measurable f ∧ Monotone f ∧
        ∀ w : Profile, f (increments z k w) = w y - w x := by
    obtain ⟨j,hj⟩ : ∃ j, z j = y := by
      change y ∈ Set.range z
      rw [hr]
      exact hy
    rw [← hj, ← hk]
    exact recover z k j
  have ha (i : Fin n) : a i ∈ S := Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hb (i : Fin n) : b i ∈ S := Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  choose A hA hmA heA using fun i => recov _ (ha i)
  choose B hB hmB heB using fun i => recov _ (hb i)
  let F (v : Fin m → ℝ) : Grid n := (fun i => A i v, fun i => B i v)
  have hF : Measurable F := (Measurable.of_eval hA).prodMk (Measurable.of_eval hB)
  have hmF : Monotone F := fun _ _ hle => ⟨fun i => hmA i hle, fun i => hmB i hle⟩
  have he : sample id x a b = F ∘ increments z k := by
    funext w
    exact Prod.ext (funext fun i => (heA i w).symm) (funext fun i => (heB i w).symm)
  refine ⟨p,ps,F ∘ g,hF.comp hg.measurable,hmF.comp hgm,?_⟩
  rw [he, ← Measure.map_map hF (Measurable.of_eval hmeas), law, Measure.map_map hF hg.measurable]

end KSZ.Continuum


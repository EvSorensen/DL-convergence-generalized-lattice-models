import KSZ.Stationary
import KSZ.FiniteSources
import KSZ.GridCut

/-!
# The variational bound for stationary heights

To evaluate one site of the stationary evolution it suffices to keep the
initial stations in its finite backward cone. On that cone every update
of the truncated recursion uses the actual stationary increments. The
finite-source comparison then gives a logarithmic error independent of
the initial heights.
-/
open MeasureTheory
noncomputable section
namespace KSZ.Model.Stationary

/-- The full stationary height at elapsed time t from initial layer k. -/
def H (r : Rule) (p : Layer × Noise) (k : ℤ) (t : ℕ) : Layer :=
  evolve r t (pinned p.1) (innovations k t p.2)

/-- Subtract the plane relative to the site (0,k) of the initial layer. -/
def scaled (c : Scales) (n t : ℕ) (f : Layer) (i : ℤ) :=
  (f i - (c.mx * i + c.my * ((t:ℝ) - i))) / vertical c n

private theorem evolve_last (r : Rule) (t : ℕ) (f : Layer) (U : Fin (t+1) → Layer) :
    evolve r (t+1) f U =
      advance r (evolve r t f (fun j => U j.castSucc)) (U (Fin.last t)) := by
  induction t generalizing f with
  | zero => rfl
  | succ t ih =>
    change evolve r (t+1) (advance r f (U 0)) (fun j => U j.succ) = _
    exact ih (advance r f (U 0)) (fun j => U j.succ)

@[simp] theorem H_zero (r : Rule) (p : Layer × Noise) (k : ℤ) :
    H r p k 0 = pinned p.1 := rfl

theorem H_step (r : Rule) (p : Layer × Noise) (k : ℤ) (t : ℕ) (i : ℤ) :
    H r p k (t+1) i = H r p k t (i-1) +
      r.θ (p.2 (i,k + (↑(t+1 : ℕ):ℤ) - i)) (increments (H r p k t) i) := by
  unfold H
  rw [evolve_last]
  simp only [advance,innovations,increments,Fin.val_last,Nat.cast_succ,← add_assoc]
  rfl

variable {b : Boundary} {r : Rule} {γ : ℝ} {p : Layer × Noise}

def ValidLayer (b : Boundary) (r : Rule) (p : Layer × Noise) : Prop :=
  ∀ k t i, increments (H r p k t) i ∈ b.I

/-- All stationary gradients used by the height recursion are valid
simultaneously, including those on the initial layer. -/
theorem valid_layer (e : Environment) (h : b.PC r) :
    ∀ᵐ p ∂((iid ℤ b.diffLaw).prod (e.law : Measure Noise)), ValidLayer b r p := by
  have hm : Measurable Boundary.difference := measurable_fst.sub measurable_snd
  let : IsProbabilityMeasure b.diffLaw :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr
      (show IsProbabilityMeasure b.incoming by unfold Boundary.incoming; infer_instance)
  unfold ValidLayer
  simp only [ae_all_iff]
  intro k t i
  have he : MeasurePreserving (fun v : Layer => v i) (iid ℤ b.diffLaw) b.diffLaw :=
    ⟨measurable_pi_apply i, Measure.infinitePi_map_eval (fun _ : ℤ => b.diffLaw) i⟩
  exact (he.comp (stationary_heights e h.toConditionalQuantile k t)).quasiMeasurePreserving.ae
    (ae_I b)

/-- On the backward cone no boundary convention of the finite recursion
is used. Equality holds for any finite superset of the required starts. -/
theorem finite_cone (h : b.PC r) (hg : Rate b r γ) (hm : Marks b r p.2)
    (hl : ValidLayer b r p) (k : ℤ) (s : Finset ℤ) (t : ℕ) (i : ℤ)
    (hs : Finset.Icc (i-t) i ⊆ s) :
    FiniteSources.evolve b r γ p.2 k s (pinned p.1) t i = Real.exp (γ * H r p k t i) := by
  induction t generalizing i with
  | zero =>
    have hi : i ∈ s := hs (Finset.mem_Icc.mpr (by omega))
    rw [FiniteSources.evolve,ite_eq_left hi,H_zero]
  | succ t ih =>
    have hw : Finset.Icc (i-1-t) (i-1) ⊆ s := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      exact hs (Finset.mem_Icc.mpr (by omega))
    have hv : Finset.Icc (i-t) i ⊆ s := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      exact hs (Finset.mem_Icc.mpr (by omega))
    rw [FiniteSources.evolve,ih (i-1) hw,ih i hv,H_step]
    exact FiniteSources.update_bulk (hm.good _) h hg (hl k t i)

theorem stationary_height (h : b.PC r) (hg : Rate b r γ) (hv : Gradients b r p.2)
    (hm : Marks b r p.2) (hl : ValidLayer b r p) (k : ℤ) (t : ℕ) (i : ℤ) :
    let score := fun j => pinned p.1 j + height r p.2 (j,k-j) t (i-j).toNat
    (∀ j ∈ Finset.Icc (i-t) i, score j ≤ H r p k t i) ∧
      ∃ j ∈ Finset.Icc (i-t) i, H r p k t i ≤ score j + Real.log ((t:ℝ)+1)/γ := by
  intro score
  let s := Finset.Icc (i-t) i
  have he : FiniteSources.eligible s t i = s := by
    ext j
    simp only [FiniteSources.eligible,Finset.mem_filter,s,Finset.mem_Icc]
    omega
  have hc : (FiniteSources.eligible s t i).card = t+1 := by
    rw [he,Int.card_Icc]
    omega
  have hs : (FiniteSources.eligible s t i).Nonempty := by
    rw [he]
    exact ⟨i,Finset.mem_Icc.mpr (by omega)⟩
  have herr := FiniteSources.height_error h hg hv hm k s (pinned p.1) t i hs
  have heq := finite_cone h hg hm hl k s t i (by exact Finset.Subset.refl _)
  have hh : Real.log (FiniteSources.evolve b r γ p.2 k s (pinned p.1) t i)/γ =
      H r p k t i := by
    rw [heq, Real.log_exp, mul_div_cancel_left₀ _ hg.pos.ne']
  dsimp only [FiniteSources.best] at herr
  rw [hh,hc,Nat.cast_add,Nat.cast_one] at herr
  obtain ⟨j,hj,hmax⟩ := Finset.exists_mem_eq_sup' hs score
  constructor
  · intro l hl'
    exact (Finset.le_sup' score (show l ∈ FiniteSources.eligible s t i by
      rw [he]; exact hl')).trans (sub_nonneg.mp herr.1)
  · refine ⟨j,(Finset.mem_filter.mp hj).1,?_⟩
    rw [hmax] at herr
    linarith only [herr.2]

/-- The two deterministic affine planes cancel at every feasible
starting site, leaving the same logarithmic error as for a point cut. -/
theorem stationary_grid_pointwise (h : b.PC r) (hg : Rate b r γ) (hv : Gradients b r p.2)
    (hm : Marks b r p.2) (hl : ValidLayer b r p)
    (c : Scales) (n : ℕ) (k : ℤ) (t : ℕ) (i : ℤ) :
    let u := scaled c n t (H r p k t) i
    let score := fun j => scaled c n 0 (pinned p.1) j + grid r c n p.2 k j (k+t) i
    (∀ j ∈ Finset.Icc (i-t) i, score j ≤ u) ∧
      ∃ j ∈ Finset.Icc (i-t) i, u ≤ score j + cutError c γ n t := by
  intro u score
  obtain ⟨hlo,hhi⟩ := stationary_height h hg hv hm hl k t i
  have hin (j : ℤ) (hj : j ∈ Finset.Icc (i-t) i) : j ≤ i ∧ k-j ≤ k+t-i := by
    rw [Finset.mem_Icc] at hj
    omega
  have ht : (k+(t:ℤ)-k).toNat = t := by omega
  have hd : 0 < vertical c n :=
    mul_pos c.ha (Real.rpow_pos_of_pos (by unfold N; positivity) _)
  constructor
  · intro j hj
    simp only [score,u,scaled,grid,ite_eq_left (hin j hj),ht]
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ hd.le
    push_cast
    linarith only [hlo j hj]
  · obtain ⟨j,hj,hv'⟩ := hhi
    refine ⟨j,hj,?_⟩
    simp only [score,u,scaled,grid,ite_eq_left (hin j hj),ht,cutError]
    rw [← add_div,← add_div]
    apply div_le_div_of_nonneg_right _ hd.le
    push_cast
    linarith only [hv']

/-- One event works for every scaling, layer pair and endpoint.
Only the original interval of the conditional quantile is needed. -/
theorem stationary_grid (e : Environment) (h : b.PC r) :
    ∃ γ, Rate b r γ ∧
      ∀ᵐ p ∂((iid ℤ b.diffLaw).prod (e.law : Measure Noise)),
        ∀ (n : ℕ) (k : ℤ) (t : ℕ) (i : ℤ),
          let c := b.pcScales h
          let u := scaled c n t (H r p k t) i
          let score := fun j =>
            scaled c n 0 (pinned p.1) j + grid r c n p.2 k j (k+t) i
          (∀ j ∈ Finset.Icc (i-t) i, score j ≤ u) ∧
          ∃ j ∈ Finset.Icc (i-t) i, u ≤ score j + cutError c γ n t := by
  obtain ⟨γ,hg⟩ := h.rate
  refine ⟨γ,hg,?_⟩
  filter_upwards [valid_layer e h,Measure.quasiMeasurePreserving_snd.ae (valid_of_PC b r e h),
    Measure.quasiMeasurePreserving_snd.ae (marks_ae b r e h)] with p hl hv hm
  exact stationary_grid_pointwise h hg hv hm hl (b.pcScales h)

end KSZ.Model.Stationary

import KSZ.Evaluate

/-!
# Evolution from finitely many sources

The exponential recursion uses the supremum over nonnegative supporting
forms, even when the ratio of the two positive parents falls outside
the exponential of the support. A separate comparison with each
single-source solution gives the maximum and sum bounds. Starting
again at an intermediate layer gives the corresponding cut estimate.
-/

open MeasureTheory
noncomputable section
namespace KSZ.Model.FiniteSources

variable {b : Boundary} {r : Rule} {γ u x y z : ℝ} {ω : Noise}

/-- The same set of nonnegative linear forms is used for all input ratios.
No extrapolation of the conditional quantile is needed. -/
def values (b : Boundary) (r : Rule) (γ u x y : ℝ) : Set ℝ :=
  {z | ∃ c d, Minor b r γ u c d ∧ c*x + d*y = z}

def update (b : Boundary) (r : Rule) (γ u x y : ℝ) : ℝ :=
  sSup (values b r γ u x y)

private theorem values_zero : 0 ∈ values b r γ u x y := by
  refine ⟨0, 0, ⟨le_rfl, le_rfl, (Real.exp_pos _).le, (Real.exp_pos _).le, ?_⟩, by ring⟩
  intro v _
  simpa using (Real.exp_pos (γ * r.θ u v)).le

private theorem values_bounded : BddAbove (values b r γ u x y) := by
  refine ⟨Real.exp (γ * r.a u) * |x| + Real.exp (γ * r.b u) * |y|, ?_⟩
  rintro _ ⟨c, d, hm, rfl⟩
  exact add_le_add
    ((mul_le_mul_of_nonneg_left (le_abs_self x) hm.west).trans
      (mul_le_mul_of_nonneg_right hm.left (abs_nonneg x)))
    ((mul_le_mul_of_nonneg_left (le_abs_self y) hm.south).trans
      (mul_le_mul_of_nonneg_right hm.right (abs_nonneg y)))

theorem update_nonneg : 0 ≤ update b r γ u x y := le_csSup values_bounded values_zero

theorem update_eq (he : Evaluates b r γ u x y z) : update b r γ u x y = z := by
  refine le_antisymm (csSup_le ⟨0, values_zero⟩ ?_) (le_csSup values_bounded he.2)
  rintro _ ⟨c, d, hm, rfl⟩
  exact he.1 c d hm

theorem update_zero (hu : GoodMark b r u) (hg : Rate b r γ) :
    update b r γ u 0 0 = 0 := update_eq (hu.zero hg)

theorem update_west (hu : GoodMark b r u) (hg : Rate b r γ) (hx : 0 ≤ x) :
    update b r γ u x 0 = x * Real.exp (γ * r.a u) := update_eq (hu.horizontal hg hx)

theorem update_south (hu : GoodMark b r u) (hg : Rate b r γ) (hy : 0 ≤ y) :
    update b r γ u 0 y = y * Real.exp (γ * r.b u) := update_eq (hu.vertical hg hy)

theorem update_bulk (hu : GoodMark b r u) (h : b.PC r) (hg : Rate b r γ)
    (hxy : y - x ∈ b.I) :
    update b r γ u (Real.exp (γ*x)) (Real.exp (γ*y)) =
      Real.exp (γ*(x + r.θ u (y-x))) := update_eq (hu.interior h hg hxy)

/-- Initial data on layer k. A missing source or predecessor has zero
exponential weight, corresponding to height minus infinity. -/
def evolve (b : Boundary) (r : Rule) (γ : ℝ) (ω : Noise) (k : ℤ)
    (s : Finset ℤ) (a : ℤ → ℝ) : ℕ → ℤ → ℝ
  | 0, i => if i ∈ s then Real.exp (γ * a i) else 0
  | t+1, i =>
      update b r γ (ω (i,k + (↑(t+1 : ℕ) : ℤ) - i))
        (evolve b r γ ω k s a t (i-1)) (evolve b r γ ω k s a t i)

theorem evolve_nonneg (b : Boundary) (r : Rule) (γ : ℝ) (ω : Noise) (k : ℤ)
    (s : Finset ℤ) (a : ℤ → ℝ) (t : ℕ) (i : ℤ) : 0 ≤ evolve b r γ ω k s a t i := by
  cases t with
  | zero =>
    rw [evolve]
    split
    · exact (Real.exp_pos _).le
    · exact le_rfl
  | succ t => exact update_nonneg

/-- Exponential contribution of the single source at station j. -/
def weight (r : Rule) (γ : ℝ) (ω : Noise) (k : ℤ) (a : ℤ → ℝ)
    (t : ℕ) (i j : ℤ) : ℝ :=
  Real.exp (γ * a j) * Z r γ ω (j,k-j) t (i-j)

private theorem weight_step (h : b.PC r) (hg : Rate b r γ)
    (hv : Gradients b r ω) (hm : Marks b r ω) (k : ℤ) (a : ℤ → ℝ)
    (t : ℕ) (i j : ℤ) :
    Evaluates b r γ (ω (i,k + (↑(t+1 : ℕ) : ℤ) - i))
      (weight r γ ω k a t (i-1) j) (weight r γ ω k a t i j) (weight r γ ω k a (t+1) i j) := by
  have he := evaluation h hg hv hm (j,k-j) t (i-j)
  have hp : point (j,k-j) (t+1) (i-j) = (i,k + (↑(t+1 : ℕ) : ℤ) - i) := by
    ext <;> simp only [point] <;> omega
  rw [hp] at he
  unfold weight
  rw [show i-1-j = i-j-1 by omega]
  constructor
  · intro c d hd
    rw [mul_left_comm c, mul_left_comm d, ← mul_add]
    exact mul_le_mul_of_nonneg_left (he.1 c d hd) (Real.exp_pos _).le
  · obtain ⟨c,d,hd,heq⟩ := he.2
    exact ⟨c, d, hd, by rw [mul_left_comm c, mul_left_comm d, ← mul_add, heq]⟩

/-- The full nonlinear recursion dominates each separate contribution and
is bounded above by their sum at every site, reachable or otherwise. -/
theorem sandwich (h : b.PC r) (hg : Rate b r γ)
    (hv : Gradients b r ω) (hm : Marks b r ω) (k : ℤ) (s : Finset ℤ) (a : ℤ → ℝ)
    (t : ℕ) (i : ℤ) :
    (∀ j ∈ s, weight r γ ω k a t i j ≤ evolve b r γ ω k s a t i) ∧
    evolve b r γ ω k s a t i ≤ ∑ j ∈ s, weight r γ ω k a t i j := by
  induction t generalizing i with
  | zero =>
    have hz (j : ℤ) (hj : j ≠ i) : weight r γ ω k a 0 i j = 0 := by
      simp [weight, Z_zero, sub_ne_zero.mpr (Ne.symm hj)]
    rw [evolve]
    by_cases hi : i ∈ s
    · rw [ite_eq_left hi, Finset.sum_eq_single i (fun j _ hj => hz j hj)
        (fun h' => (h' hi).elim)]
      have hwi : weight r γ ω k a 0 i i = Real.exp (γ*a i) := by simp [weight, Z_zero]
      rw [hwi]
      refine ⟨?_, le_rfl⟩
      intro j _
      rcases eq_or_ne j i with rfl | hj
      · exact hwi.le
      · rw [hz j hj]
        exact (Real.exp_pos _).le
    · have hz' (j : ℤ) (hj : j ∈ s) := hz j (by rintro rfl; exact hi hj)
      rw [ite_eq_right hi, Finset.sum_eq_zero hz']
      exact ⟨fun j hj => (hz' j hj).le, le_rfl⟩
  | succ t ih =>
    have hw := weight_step h hg hv hm k a t i
    rw [evolve]
    constructor
    · intro j hj
      obtain ⟨c,d,hd,he⟩ := (hw j).2
      rw [← he]
      exact (add_le_add (mul_le_mul_of_nonneg_left ((ih (i-1)).1 j hj) hd.west)
        (mul_le_mul_of_nonneg_left ((ih i).1 j hj) hd.south)).trans
        (le_csSup values_bounded ⟨c,d,hd,rfl⟩)
    · apply csSup_le ⟨0, values_zero⟩
      rintro _ ⟨c,d,hd,rfl⟩
      refine (add_le_add (mul_le_mul_of_nonneg_left (ih (i-1)).2 hd.west)
        (mul_le_mul_of_nonneg_left (ih i).2 hd.south)).trans ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => (hw j).1 c d hd

/-- The finite set of initial stations inside the backward cone. -/
def eligible (s : Finset ℤ) (t : ℕ) (i : ℤ) : Finset ℤ :=
  s.filter fun j => 0 ≤ i-j ∧ i-j ≤ t

/-- The greatest initial height plus point-source score over feasible starts. -/
def best (r : Rule) (ω : Noise) (k : ℤ) (s : Finset ℤ) (a : ℤ → ℝ)
    (t : ℕ) (i : ℤ) (hs : (eligible s t i).Nonempty) : ℝ :=
  (eligible s t i).sup' hs fun j => a j + height r ω (j,k-j) t (i-j).toNat

private theorem eligible_weight (r : Rule) (γ : ℝ) (ω : Noise) (k : ℤ) {s : Finset ℤ}
    (a : ℤ → ℝ) {t : ℕ} {i j : ℤ} (hj : j ∈ eligible s t i) :
    weight r γ ω k a t i j = Real.exp (γ*(a j + height r ω (j,k-j) t (i-j).toNat)) := by
  rw [weight, Z, ite_eq_left (Finset.mem_filter.mp hj).2, mul_add, Real.exp_add]

private theorem weight_sum (r : Rule) (γ : ℝ) (ω : Noise) (k : ℤ) (s : Finset ℤ)
    (a : ℤ → ℝ) (t : ℕ) (i : ℤ) :
    (∑ j ∈ s, weight r γ ω k a t i j) = ∑ j ∈ eligible s t i, weight r γ ω k a t i j := by
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro j hj hn
  have hf : ¬ (0 ≤ i-j ∧ i-j ≤ t) := fun hc => hn (Finset.mem_filter.mpr ⟨hj,hc⟩)
  rw [weight, Z, ite_eq_right hf, mul_zero]

/-- The recursion produces zero exactly when the backward cone misses
all the finite initial sites. -/
theorem evolve_pos_iff (h : b.PC r) (hg : Rate b r γ)
    (hv : Gradients b r ω) (hm : Marks b r ω) (k : ℤ) (s : Finset ℤ) (a : ℤ → ℝ)
    (t : ℕ) (i : ℤ) :
    0 < evolve b r γ ω k s a t i ↔ (eligible s t i).Nonempty := by
  obtain ⟨hlo, hhi⟩ := sandwich h hg hv hm k s a t i
  constructor
  · intro hp
    by_contra he
    rw [weight_sum, Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty] at hhi
    exact hp.not_ge hhi
  · rintro ⟨j,hj⟩
    have hle := hlo j (Finset.mem_filter.mp hj).1
    rw [eligible_weight _ _ _ _ _ hj] at hle
    exact (Real.exp_pos _).trans_le hle

/-- The error uses only the number of eligible sources. The first
inequality quantifies the advantage of updating the full profile over
propagating the best single source. -/
theorem height_error (h : b.PC r) (hg : Rate b r γ)
    (hv : Gradients b r ω) (hm : Marks b r ω) (k : ℤ) (s : Finset ℤ) (a : ℤ → ℝ)
    (t : ℕ) (i : ℤ) (hs : (eligible s t i).Nonempty) :
    let error := Real.log (evolve b r γ ω k s a t i) / γ - best r ω k s a t i hs
    0 ≤ error ∧ error ≤ Real.log ((eligible s t i).card : ℝ) / γ := by
  obtain ⟨hlo,hhi⟩ := sandwich h hg hv hm k s a t i
  rw [weight_sum] at hhi
  let M := best r ω k s a t i hs
  have hlow : Real.exp (γ*M) ≤ evolve b r γ ω k s a t i := by
    obtain ⟨j,hj,he⟩ := Finset.exists_mem_eq_sup' hs
      (fun j => a j + height r ω (j,k-j) t (i-j).toNat)
    unfold M best
    rw [he, ← eligible_weight r γ ω k a hj]
    exact hlo j (Finset.mem_filter.mp hj).1
  have hu (j : ℤ) (hj : j ∈ eligible s t i) : weight r γ ω k a t i j ≤ Real.exp (γ*M) := by
    rw [eligible_weight _ _ _ _ _ hj, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left (Finset.le_sup'
      (fun z => a z + height r ω (z,k-z) t (i-z).toNat) hj) hg.pos.le
  have hhigh := hhi.trans (Finset.sum_le_card_nsmul _ _ _ hu)
  rw [nsmul_eq_mul] at hhigh
  have hp : 0 < ((eligible s t i).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  have hl := Real.log_le_log (Real.exp_pos _) hlow
  have hh := Real.log_le_log ((Real.exp_pos _).trans_le hlow) hhigh
  rw [Real.log_exp] at hl
  rw [Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_exp] at hh
  change 0 ≤ Real.log _ / γ - M ∧ Real.log _ / γ - M ≤ _
  constructor
  · apply sub_nonneg.mpr
    rw [le_div_iff₀ hg.pos, mul_comm]
    exact hl
  · rw [le_div_iff₀ hg.pos, sub_mul, div_mul_cancel₀ _ hg.pos.ne']
    linarith

/-- One full-probability event works simultaneously for all finite
initial profiles, layers and targets. The source count m may be any
upper bound on the number of eligible sites. -/
theorem height_error_ae {b : Boundary} {r : Rule} (h : b.PC r)
    (e : Environment) :
    ∃ γ : ℝ, Rate b r γ ∧ ∀ᵐ ω ∂(e.law : Measure Noise),
      ∀ (k : ℤ) (s : Finset ℤ) (a : ℤ → ℝ) (t : ℕ) (i : ℤ)
        (hs : (eligible s t i).Nonempty) (m : ℕ), (eligible s t i).card ≤ m →
        0 < evolve b r γ ω k s a t i ∧
        let error := Real.log (evolve b r γ ω k s a t i) / γ - best r ω k s a t i hs
        0 ≤ error ∧ error ≤ Real.log (m : ℝ) / γ := by
  obtain ⟨γ,hg⟩ := h.rate
  refine ⟨γ,hg,?_⟩
  filter_upwards [valid_of_PC b r e h, marks_ae b r e h] with ω hv hm k s a t i hs m hm'
  obtain ⟨h₁,h₂⟩ := height_error h hg hv hm k s a t i hs
  have hp : 0 < ((eligible s t i).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  exact ⟨(evolve_pos_iff h hg hv hm k s a t i).mpr hs, h₁, h₂.trans
    (div_le_div_of_nonneg_right (Real.log_le_log hp (by exact_mod_cast hm')) hg.pos.le)⟩

/-- All stations reached on the intermediate layer. -/
def occupied (s : Finset ℤ) (t : ℕ) : Finset ℤ :=
  s.biUnion fun j => Finset.Icc j (j + (t : ℤ))

private theorem mem_occupied {s : Finset ℤ} {t : ℕ} {i : ℤ} :
    i ∈ occupied s t ↔ (eligible s t i).Nonempty := by
  rw [occupied, Finset.mem_biUnion]
  constructor
  · rintro ⟨j, hj, hi⟩
    rw [Finset.mem_Icc] at hi
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, by omega⟩⟩
  · rintro ⟨j, hj⟩
    obtain ⟨hj', hi⟩ := Finset.mem_filter.mp hj
    exact ⟨j, hj', Finset.mem_Icc.mpr (by omega)⟩

/-- Heights on occupied sites. Only values on the accompanying finite
set are ever used when restarting the recursion. -/
def cutProfile (b : Boundary) (r : Rule) (γ : ℝ) (ω : Noise) (k : ℤ)
    (s : Finset ℤ) (a : ℤ → ℝ) (t : ℕ) (i : ℤ) : ℝ :=
  Real.log (evolve b r γ ω k s a t i) / γ

theorem restart (h : b.PC r) (hg : Rate b r γ)
    (hv : Gradients b r ω) (hm : Marks b r ω) (k : ℤ) (s : Finset ℤ) (a : ℤ → ℝ)
    (t u : ℕ) (i : ℤ) :
    evolve b r γ ω k s a (t+u) i =
      evolve b r γ ω (k+t) (occupied s t) (cutProfile b r γ ω k s a t) u i := by
  induction u generalizing i with
  | zero =>
    rw [Nat.add_zero]
    conv_rhs => rw [evolve]
    have he := (evolve_pos_iff h hg hv hm k s a t i).trans mem_occupied.symm
    split
    · next hi =>
      rw [cutProfile, mul_div_cancel₀ _ hg.pos.ne', Real.exp_log (he.mpr hi)]
    · next hi =>
      exact le_antisymm (le_of_not_gt (he.not.mpr hi)) (evolve_nonneg _ _ _ _ _ _ _ _ _)
  | succ u ih =>
    rw [← Nat.add_assoc]
    simp only [evolve, ih]
    rw [show k + (↑(t+u+1 : ℕ) : ℤ) - i = k+t + (↑(u+1 : ℕ) : ℤ) - i by omega]

/-- A split at an arbitrary intermediate layer, with the optimal count
of finite terms in the backward cone at that layer. -/
theorem cut_error (h : b.PC r) (hg : Rate b r γ)
    (hv : Gradients b r ω) (hm : Marks b r ω) (k : ℤ) (s : Finset ℤ) (a : ℤ → ℝ)
    (t u : ℕ) (i : ℤ) (hs : (eligible (occupied s t) u i).Nonempty) :
    let error := cutProfile b r γ ω k s a (t+u) i -
      best r ω (k+t) (occupied s t) (cutProfile b r γ ω k s a t) u i hs
    0 ≤ error ∧ error ≤ Real.log ((eligible (occupied s t) u i).card : ℝ) / γ := by
  unfold cutProfile
  rw [restart h hg hv hm]
  exact height_error h hg hv hm _ _ _ _ _ hs

end KSZ.Model.FiniteSources

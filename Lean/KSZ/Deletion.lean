import KSZ.Evaluate

/-!
# Deleting sites in an exponentiated cone

A site is specified by a layer and an integer station relative to the
source. At a deleted site, the product through that site pays for the
whole lost value. Elsewhere an attaining form for the full cone gives
a linear bound on the loss. The same form is admissible for every
second leg of a product through a deletion.

The comparison applies to any supersolution on the surviving sites.
We also construct the field with zero at deletions by taking the
supremum of all admissible forms at each surviving site.
-/

noncomputable section
namespace KSZ.Model

/-- Two-leg product through a given site, zero before its layer. The
zero extension of Z deals with all spatially unreachable legs. -/
def viaSite (r : Rule) (γ : ℝ) (ω : Noise) (p : Site) (q : ℕ × ℤ)
    (t : ℕ) (i : ℤ) : ℝ :=
  if q.1 ≤ t then
    Z r γ ω p q.1 q.2 * Z r γ ω (point p q.1 q.2) (t - q.1) (i - q.2)
  else 0

theorem viaSite_nonneg (r : Rule) (γ : ℝ) (ω : Noise) (p : Site) (q : ℕ × ℤ)
    (t : ℕ) (i : ℤ) : 0 ≤ viaSite r γ ω p q t i := by
  unfold viaSite
  split
  · exact mul_nonneg (Z_nonneg ..) (Z_nonneg ..)
  · exact le_rfl

theorem viaSite_self (r : Rule) (γ : ℝ) (ω : Noise) (p : Site) (t : ℕ) (i : ℤ) :
    viaSite r γ ω p (t,i) t i = Z r γ ω p t i := by
  simp [viaSite, Z_zero]

/-- No constraint is imposed at a deletion beyond nonnegativity.
On the surviving initial layer the original point mass is a lower bound. -/
structure DeletedSupersolution (b : Boundary) (r : Rule) (γ : ℝ) (ω : Noise) (p : Site)
    (D : Finset (ℕ × ℤ)) (Q : ℕ → ℤ → ℝ) : Prop where
  deleted : ∀ t i, (t,i) ∈ D → 0 ≤ Q t i
  initial : ∀ i, (0,i) ∉ D → Z r γ ω p 0 i ≤ Q 0 i
  step : ∀ t i, (t+1,i) ∉ D → ∀ c d, Minor b r γ (ω (point p (t+1) i)) c d →
    c * Q t (i-1) + d * Q t i ≤ Q (t+1) i

variable {b : Boundary} {r : Rule} {γ : ℝ} {ω : Noise} {p : Site}
  {D : Finset (ℕ × ℤ)} {Q : ℕ → ℤ → ℝ}

/-- A product through a fixed site is itself a supersolution, since
at its birth layer both predecessors have zero contribution. -/
theorem viaSite_step
    (ev : ∀ p t i, Evaluates b r γ (ω (point p (t+1) i))
      (Z r γ ω p t (i-1)) (Z r γ ω p t i) (Z r γ ω p (t+1) i))
    (q : ℕ × ℤ) {t : ℕ} {i : ℤ} {c d : ℝ}
    (hm : Minor b r γ (ω (point p (t+1) i)) c d) :
    c * viaSite r γ ω p q t (i-1) + d * viaSite r γ ω p q t i ≤
      viaSite r γ ω p q (t+1) i := by
  rcases q with ⟨s,j⟩
  by_cases hs : s ≤ t
  · have hpoint : point (point p s j) (t-s+1) (i-j) = point p (t+1) i := by
      rw [point_add, show s+(t-s+1) = t+1 by omega, show j+(i-j) = i by omega]
    have he := ev (point p s j) (t-s) (i-j)
    rw [hpoint, show i-j-1 = i-1-j by omega] at he
    simp only [viaSite, ite_eq_left hs, ite_eq_left (show s ≤ t+1 by omega),
      show t+1-s = t-s+1 by omega]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (he.1 c d hm) (Z_nonneg r γ ω p s j))
    exact le_of_eq (by ring)
  · have hz (k : ℤ) : viaSite r γ ω p (s,j) t k = 0 := by simp [viaSite, hs]
    rw [hz, hz, mul_zero, mul_zero, add_zero]
    exact viaSite_nonneg ..

private theorem loss_at_deletion (hQ : DeletedSupersolution b r γ ω p D Q)
    {t : ℕ} {i : ℤ} (hD : (t,i) ∈ D) :
    Z r γ ω p t i - Q t i ≤ ∑ q ∈ D, viaSite r γ ω p q t i := by
  refine (sub_le_self _ (hQ.deleted t i hD)).trans ?_
  rw [← viaSite_self r γ ω p t i]
  exact Finset.single_le_sum (f := fun q => viaSite r γ ω p q t i)
    (fun q _ => viaSite_nonneg ..) hD

/-- No disjointness assumption is required on the sites in D. -/
theorem deletion_bound_of_evaluates
    (ev : ∀ p t i, Evaluates b r γ (ω (point p (t+1) i))
      (Z r γ ω p t (i-1)) (Z r γ ω p t i) (Z r γ ω p (t+1) i))
    (hQ : DeletedSupersolution b r γ ω p D Q) (t : ℕ) (i : ℤ) :
    Z r γ ω p t i - Q t i ≤ ∑ q ∈ D, viaSite r γ ω p q t i := by
  induction t generalizing i with
  | zero =>
    by_cases hD : (0,i) ∈ D
    · exact loss_at_deletion hQ hD
    · exact (sub_nonpos.mpr (hQ.initial i hD)).trans
        (Finset.sum_nonneg (fun _ _ => viaSite_nonneg ..))
  | succ t ih =>
    by_cases hD : (t+1,i) ∈ D
    · exact loss_at_deletion hQ hD
    obtain ⟨c,d,hm,he⟩ := (ev p t i).2
    have hs : c * (∑ q ∈ D, viaSite r γ ω p q t (i-1)) +
        d * (∑ q ∈ D, viaSite r γ ω p q t i) ≤
        ∑ q ∈ D, viaSite r γ ω p q (t+1) i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun q _ => viaSite_step ev q hm
    linarith only [hs, he, hQ.step t i hD c d hm,
      mul_le_mul_of_nonneg_left (ih (i-1)) hm.west, mul_le_mul_of_nonneg_left (ih i) hm.south]

/-- All possible values of admissible linear forms on two inputs. -/
def formValues (b : Boundary) (r : Rule) (γ u x y : ℝ) : Set ℝ :=
  {z | ∃ c d, Minor b r γ u c d ∧ c*x + d*y = z}

/-- Actual deleted cone. At surviving sites even an arbitrary pair of
predecessors can be supplied to the supremum of admissible forms. -/
def truncatedZ (b : Boundary) (r : Rule) (γ : ℝ) (ω : Noise)
    (p : Site) (D : Finset (ℕ × ℤ)) : ℕ → ℤ → ℝ
  | 0, i => if (0,i) ∈ D then 0 else Z r γ ω p 0 i
  | t+1, i => if (t+1,i) ∈ D then 0 else
    sSup (formValues b r γ (ω (point p (t+1) i))
      (truncatedZ b r γ ω p D t (i-1)) (truncatedZ b r γ ω p D t i))

private theorem Evaluates.bounds_forms {u x y z a e : ℝ}
    (ev : Evaluates b r γ u x y z) (ha : a ≤ x) (he : e ≤ y) :
    z ∈ upperBounds (formValues b r γ u a e) := by
  rintro _ ⟨c,d,hm,rfl⟩
  exact (add_le_add (mul_le_mul_of_nonneg_left ha hm.west)
    (mul_le_mul_of_nonneg_left he hm.south)).trans (ev.1 c d hm)

theorem truncatedZ_le
    (ev : ∀ p t i, Evaluates b r γ (ω (point p (t+1) i))
      (Z r γ ω p t (i-1)) (Z r γ ω p t i) (Z r γ ω p (t+1) i))
    (p : Site) (D : Finset (ℕ × ℤ)) (t : ℕ) (i : ℤ) :
    truncatedZ b r γ ω p D t i ≤ Z r γ ω p t i := by
  induction t generalizing i with
  | zero =>
    rw [truncatedZ]
    split
    · exact Z_nonneg ..
    · exact le_rfl
  | succ t ih =>
    rw [truncatedZ]
    split
    · exact Z_nonneg ..
    · refine csSup_le ?_ ((ev p t i).bounds_forms (ih (i-1)) (ih i))
      obtain ⟨c,d,hm,_⟩ := (ev p t i).2
      exact ⟨_,c,d,hm,rfl⟩

theorem truncatedZ_supersolution
    (ev : ∀ p t i, Evaluates b r γ (ω (point p (t+1) i))
      (Z r γ ω p t (i-1)) (Z r γ ω p t i) (Z r γ ω p (t+1) i))
    (p : Site) (D : Finset (ℕ × ℤ)) :
    DeletedSupersolution b r γ ω p D (truncatedZ b r γ ω p D) := by
  constructor
  · intro t i hD
    cases t <;> simp only [truncatedZ, ite_eq_left hD, le_refl]
  · intro i hD
    rw [truncatedZ, ite_eq_right hD]
  · intro t i hD c d hm
    conv_rhs => rw [truncatedZ, ite_eq_right hD]
    have hb := (ev p t i).bounds_forms (truncatedZ_le ev p D t (i-1))
      (truncatedZ_le ev p D t i)
    exact le_csSup ⟨_,hb⟩ ⟨c,d,hm,rfl⟩

theorem DeletedSupersolution.nonneg (hQ : DeletedSupersolution b r γ ω p D Q)
    (t : ℕ) (i : ℤ) : 0 ≤ Q t i := by
  by_cases hD : (t,i) ∈ D
  · exact hQ.deleted t i hD
  cases t with
  | zero => exact (Z_nonneg ..).trans (hQ.initial i hD)
  | succ t =>
    have hz : Minor b r γ (ω (point p (t+1) i)) 0 0 := by
      refine ⟨le_rfl,le_rfl,(Real.exp_pos _).le,(Real.exp_pos _).le,?_⟩
      intro v _
      rw [zero_mul,add_zero]
      exact (Real.exp_pos _).le
    simpa using hQ.step t i hD 0 0 hz

/-- Deterministic deletion bound on the actual exponential cone under
the gradient support and mark hypotheses used in the evaluation theorem. -/
theorem deletion_bound (h : b.PC r) (hg : Rate b r γ)
    (hv : Gradients b r ω) (hm : Marks b r ω)
    (p : Site) (D : Finset (ℕ × ℤ)) (t : ℕ) (i : ℤ) :
    0 ≤ Z r γ ω p t i - truncatedZ b r γ ω p D t i ∧
    Z r γ ω p t i - truncatedZ b r γ ω p D t i ≤ ∑ q ∈ D, viaSite r γ ω p q t i := by
  have ev := evaluation h hg hv hm
  exact ⟨sub_nonneg.mpr (truncatedZ_le ev p D t i),
    deletion_bound_of_evaluates ev (truncatedZ_supersolution ev p D) t i⟩

end KSZ.Model


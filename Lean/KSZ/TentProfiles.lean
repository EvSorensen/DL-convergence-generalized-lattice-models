import KSZ.ProbeOrder

/-!
# Rational tent events as continuous profile constraints

A finite collection of tents on each side is combined by pointwise
maxima above the common floor. Adding the absolute value leaves both
continuous profiles bounded, as required for the Brownian tests.
-/

noncomputable section
namespace KSZ.Probe

private def raiseProfile (f : Profile) (c z : ℝ) (n : ℕ) : Profile :=
  ⟨fun x => max (f x) (c - ((n : ℝ)+2) * |x-z|),
    f.continuous.max (continuous_const.sub
      (continuous_const.mul (continuous_id.sub continuous_const).abs))⟩

private theorem raise_bounded {f : Profile} (hf : bounded (fun x => f x + |x|))
    (c z : ℝ) (n : ℕ) : bounded (fun x => raiseProfile f c z n x + |x|) := by
  obtain ⟨m, M, hb⟩ := hf
  refine ⟨m, max M (c + |z|), ?_⟩
  intro x
  change m ≤ max (f x) (c - ((n : ℝ)+2) * |x-z|) + |x| ∧
    max (f x) (c - ((n : ℝ)+2) * |x-z|) + |x| ≤ max M (c + |z|)
  rw [← max_add_add_right]
  refine ⟨(hb x).1.trans (le_max_left _ _), max_le_max (hb x).2 ?_⟩
  have htri : |x| ≤ |x-z| + |z| := by simpa using abs_add_le (x-z) z
  linarith [abs_nonneg (x-z), mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (abs_nonneg (x-z))]

private theorem tent_insert (i : Index) (s : Finset Index) (a : Index → ℝ) (n : ℕ)
    (v : Index → ℝ) :
    v ∈ tent (insert i s) a n ↔ v ∈ tent s a n ∧
      ∀ x : ℚ, a i - ((n : ℝ)+2) * |(x : ℝ)-pos i| ≤ v (side i x) := by
  constructor
  · intro h
    exact ⟨⟨h.1, fun j hj => h.2 j (Finset.mem_insert_of_mem hj)⟩,
      h.2 i (Finset.mem_insert_self _ _)⟩
  · rintro ⟨h, hi⟩
    refine ⟨h.1, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hi
    · exact h.2 j hj

private theorem order_sides (p : Profile × Profile) (v : Index → ℝ) :
    v ∈ order p ↔ (∀ x : ℚ, p.1 x ≤ v (.inl x)) ∧ (∀ x : ℚ, p.2 x ≤ v (.inr x)) := by
  constructor
  · exact fun h => ⟨fun x => h (.inl x), fun x => h (.inr x)⟩
  · rintro ⟨h, k⟩ (x | x)
    · exact h x
    · exact k x

/-- Every finite tent event is an order event for a pair of continuous
profiles whose deviations from the negative absolute value are bounded. -/
theorem tent_profiles (s : Finset Index) (a : Index → ℝ) (n : ℕ) :
    ∃ p : Profile × Profile, bounded (fun x => p.1 x + |x|) ∧
      bounded (fun x => p.2 x + |x|) ∧ tent s a n = order p := by
  induction s using Finset.induction_on with
  | empty =>
    let f : Profile := ⟨fun x => -(n : ℝ) - |x|, continuous_const.sub continuous_id.abs⟩
    have hb : bounded (fun x => f x + |x|) := by
      refine ⟨-(n : ℝ), -(n : ℝ), fun x => ?_⟩
      have h := sub_add_cancel (-(n : ℝ)) |x|
      exact ⟨h.ge, h.le⟩
    refine ⟨(f, f), hb, hb, ?_⟩
    ext v
    constructor
    · rintro h (x | x)
      · exact h.1 (.inl x)
      · exact h.1 (.inr x)
    · intro h
      refine ⟨?_, fun i hi => False.elim (Finset.notMem_empty i hi)⟩
      rintro (x | x)
      · exact h (.inl x)
      · exact h (.inr x)
  | @insert i s _ ih =>
    obtain ⟨p, h₁, h₂, he⟩ := ih
    cases i with
    | inl q =>
      refine ⟨(raiseProfile p.1 (a (.inl q)) q n, p.2), raise_bounded h₁ _ _ _, h₂, ?_⟩
      ext v
      rw [tent_insert, he, order_sides, order_sides]
      constructor
      · rintro ⟨⟨h, k⟩, g⟩
        exact ⟨fun x => max_le (h x) (g x), k⟩
      · rintro ⟨h, k⟩
        exact ⟨⟨fun x => (max_le_iff.mp (h x)).1, k⟩, fun x => (max_le_iff.mp (h x)).2⟩
    | inr q =>
      refine ⟨(p.1, raiseProfile p.2 (a (.inr q)) q n), h₁, raise_bounded h₂ _ _ _, ?_⟩
      ext v
      rw [tent_insert, he, order_sides, order_sides]
      constructor
      · rintro ⟨⟨h, k⟩, g⟩
        exact ⟨h, fun x => max_le (k x) (g x)⟩
      · rintro ⟨h, k⟩
        exact ⟨⟨h, fun x => (max_le_iff.mp (k x)).1⟩, fun x => (max_le_iff.mp (k x)).2⟩

end KSZ.Probe

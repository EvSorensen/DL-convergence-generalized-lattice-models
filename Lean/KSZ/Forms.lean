import KSZ.Lower

/-!
# Exponentiated lattice entries and supporting coefficients

Use zero outside the forward cone. The inequalities below apply even
to sites whose west or south predecessor is missing.
-/
open MeasureTheory
noncomputable section
namespace KSZ.Model

def point (p : Site) (t : ℕ) (i : ℤ) : Site := (p.1 + i, p.2 + t - i)

theorem point_add (p : Site) (t s : ℕ) (i j : ℤ) :
    point (point p t i) s j = point p (t+s) (i+j) := by
  ext <;> simp only [point] <;> omega

def Z (r : Rule) (γ : ℝ) (ω : Noise) (p : Site) (t : ℕ) (i : ℤ) : ℝ :=
  if 0 ≤ i ∧ i ≤ t then Real.exp (γ * height r ω p t i.toNat) else 0

theorem Z_nonneg (r : Rule) (γ : ℝ) (ω : Noise) (p : Site) (t : ℕ) (i : ℤ) :
    0 ≤ Z r γ ω p t i := by
  unfold Z
  split
  · exact (Real.exp_pos _).le
  · exact le_rfl

theorem Z_zero (r : Rule) (γ : ℝ) (ω : Noise) (p : Site) (i : ℤ) :
    Z r γ ω p 0 i = if i = 0 then 1 else 0 := by
  simp only [Z,Nat.cast_zero,height,mul_zero,Real.exp_zero]
  split_ifs <;> first | rfl | omega

/-- The constraints on a linear form, including the axes. -/
structure Minor (b : Boundary) (r : Rule) (γ u c d : ℝ) : Prop where
  west : 0 ≤ c
  south : 0 ≤ d
  left : c ≤ Real.exp (γ * r.a u)
  right : d ≤ Real.exp (γ * r.b u)
  bulk : ∀ v ∈ b.I, c + d * Real.exp (γ * v) ≤ Real.exp (γ * r.θ u v)

variable {b : Boundary} {r : Rule} {ω : Noise} {γ u c d : ℝ}

theorem Minor.from_bulk (hγ : 0 < γ)
    (ha : IsGLB (r.θ u '' b.I) (r.a u))
    (hb : IsGLB ((fun v => r.θ u v - v) '' b.I) (r.b u))
    (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hf : ∀ v ∈ b.I, c + d * Real.exp (γ * v) ≤ Real.exp (γ * r.θ u v)) :
    Minor b r γ u c d := by
  refine ⟨hc,hd,?_,?_,hf⟩
  · rcases hc.eq_or_lt with hz | hp
    · exact hz ▸ (Real.exp_pos _).le
    apply (Real.log_le_iff_le_exp hp).mp
    rw [mul_comm]
    apply (div_le_iff₀ hγ).mp
    apply ha.2
    rintro _ ⟨v,hv,rfl⟩
    rw [div_le_iff₀ hγ, mul_comm,Real.log_le_iff_le_exp hp]
    exact (le_add_of_nonneg_right (mul_nonneg hd (Real.exp_pos _).le)).trans (hf _ hv)
  · rcases hd.eq_or_lt with hz | hp
    · exact hz ▸ (Real.exp_pos _).le
    apply (Real.log_le_iff_le_exp hp).mp
    rw [mul_comm]
    apply (div_le_iff₀ hγ).mp
    apply hb.2
    rintro _ ⟨v,hv,rfl⟩
    change Real.log d / γ ≤ r.θ u v - v
    rw [div_le_iff₀ hγ, mul_comm,Real.log_le_iff_le_exp hp,
      mul_sub,Real.exp_sub,le_div_iff₀ (Real.exp_pos _)]
    exact (le_add_of_nonneg_left hc).trans (hf _ hv)

/-- A specific convexity rate, shared by the whole lattice. -/
structure Rate (b : Boundary) (r : Rule) (γ : ℝ) : Prop where
  pos : 0 < γ
  convex : ∀ u ∈ Set.Ioo (0:ℝ) 1,
    ConvexOn ℝ ((fun w => Real.exp (γ*w)) '' b.I)
      (fun x => Real.exp (γ * r.θ u (Real.log x / γ)))

theorem Boundary.PC.rate (h : b.PC r) : ∃ γ, Rate b r γ := by
  obtain ⟨γ,hγ,hc⟩ := h.convex
  exact ⟨γ,hγ,fun u hu => (hc u hu).2⟩

def Evaluates (b : Boundary) (r : Rule) (γ u x y z : ℝ) : Prop :=
  (∀ c d, Minor b r γ u c d → c*x + d*y ≤ z) ∧
  ∃ c d, Minor b r γ u c d ∧ c*x + d*y = z

structure GoodMark (b : Boundary) (r : Rule) (u : ℝ) : Prop where
  inside : u ∈ Set.Ioo (0:ℝ) 1
  a : IsGLB (r.θ u '' b.I) (r.a u)
  d : IsGLB ((fun v => r.θ u v - v) '' b.I) (r.b u)

theorem Marks.good (h : Marks b r ω) (q : Site) : GoodMark b r (ω q) :=
  ⟨(h q).1,(h q).2.1,(h q).2.2⟩

theorem GoodMark.axisA (hu : GoodMark b r u) (hg : Rate b r γ) :
    Minor b r γ u (Real.exp (γ * r.a u)) 0 := by
  refine ⟨(Real.exp_pos _).le, le_rfl, le_rfl, (Real.exp_pos _).le, ?_⟩
  intro v hv
  rw [zero_mul,add_zero,Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_left (hu.a.1 (Set.mem_image_of_mem _ hv)) hg.pos.le

theorem GoodMark.axisB (hu : GoodMark b r u) (hg : Rate b r γ) :
    Minor b r γ u 0 (Real.exp (γ * r.b u)) := by
  refine ⟨le_rfl,(Real.exp_pos _).le,(Real.exp_pos _).le,le_rfl,?_⟩
  intro v hv
  rw [zero_add,← Real.exp_add,← mul_add,Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mp
    (hu.d.1 (Set.mem_image_of_mem _ hv))) hg.pos.le

theorem GoodMark.horizontal (hu : GoodMark b r u) (hg : Rate b r γ) {x : ℝ} (hx : 0 ≤ x) :
    Evaluates b r γ u x 0 (x * Real.exp (γ * r.a u)) := by
  constructor
  · intro c d hd
    rw [mul_zero,add_zero,mul_comm x]
    exact mul_le_mul_of_nonneg_right hd.left hx
  · exact ⟨_,_,hu.axisA hg,by ring⟩

theorem GoodMark.vertical (hu : GoodMark b r u) (hg : Rate b r γ) {y : ℝ} (hy : 0 ≤ y) :
    Evaluates b r γ u 0 y (y * Real.exp (γ * r.b u)) := by
  constructor
  · intro c d hd
    rw [mul_zero,zero_add,mul_comm y]
    exact mul_le_mul_of_nonneg_right hd.right hy
  · exact ⟨_,_,hu.axisB hg,by ring⟩

theorem GoodMark.zero (hu : GoodMark b r u) (hg : Rate b r γ) :
    Evaluates b r γ u 0 0 0 := by
  simpa using hu.horizontal hg (x := 0) le_rfl

end KSZ.Model

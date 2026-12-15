import KSZ.Sharp

/-!
# Strict comparisons at remote cut sites

An upper envelope alone would leave the subtracted kernel values
uncontrolled. On square windows the two-sided sharp estimate gives a
summable sequence of probabilities with linear error in the square root
of the radius. The parabolic gain from moving the source by one is linear
in the radius, so it dominates that error on both sides at once.
-/

open Filter Topology MeasureTheory
open scoped ENNReal
noncomputable section
namespace KSZ

/-- Two-sided control on square radii for the limiting kernel. -/
def SquareTail (μ : Law) : Prop :=
  ∀ p : Times, ∃ C : ℝ, 0 < C ∧ ∀ᵐ K ∂(μ : Measure Kernel), ∀ᶠ n : ℕ in atTop,
    ∀ x y : ℝ, |x| ≤ ((n:ℝ)+1)^2 → |y| ≤ ((n:ℝ)+1)^2 →
      |p.sectionAt K x y + (x-y)^2 / ((p.t:ℝ)-p.s)| ≤ C*((n:ℝ)+1)

private def squareExcess (p : Times) (C : ℝ) (n : ℕ) : Set Kernel :=
  {K | ∃ x y : ℝ, |x| ≤ ((n:ℝ)+1)^2 ∧ |y| ≤ ((n:ℝ)+1)^2 ∧
    C*((n:ℝ)+1) < |p.sectionAt K x y + (x-y)^2 / ((p.t:ℝ)-p.s)|}

private theorem square_open (p : Times) (C : ℝ) (n : ℕ) :
    IsOpen (squareExcess p C n) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro K ⟨x,y,hx,hy,hK⟩
  have h : Continuous (fun L : Kernel => p.sectionAt L x y) :=
    continuous_eval_const (⟨(((p.s:ℝ),x), ((p.t:ℝ),y)),p.lt⟩ : Domain)
  refine ⟨{L | C*((n:ℝ)+1) < |p.sectionAt L x y + (x-y)^2 / ((p.t:ℝ)-p.s)|},
    fun _ hL => ⟨x,y,hx,hy,hL⟩, isOpen_lt continuous_const (h.add continuous_const).abs, hK⟩

private theorem square_log (n : ℕ) :
    Real.log (2 + ((n:ℝ)+1)^2) ≤ 2*((n:ℝ)+1) := by
  have hx : 2 + ((n:ℝ)+1)^2 ≤ ((n:ℝ)+2)^2 := by
    linarith [Nat.cast_nonneg (α := ℝ) n]
  refine (Real.log_le_log (by positivity) hx).trans ?_
  rw [Real.log_pow]
  push_cast
  linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < (n:ℝ)+2)]

/-- Portmanteau at each fixed radius followed by first Borel–Cantelli.
The approximation index need not be uniform over radii. -/
theorem GridSharp.squareTail {laws : ℕ → Law} {μ : Law} (h : GridSharp laws)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (ht : Tendsto (laws ∘ φ) atTop (𝓝 μ)) :
    SquareTail μ := by
  intro p
  obtain ⟨C,c,hC,hc,hs⟩ := h p
  refine ⟨3*C,by positivity,?_⟩
  have summable : Summable (fun n : ℕ => C * Real.exp (-c*n)) := by
    have he : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc)
    have hh := (summable_geometric_of_lt_one (Real.exp_pos _).le he).mul_left C
    simpa only [mul_comm (-c),Real.exp_nat_mul] using hh
  have hb (n : ℕ) : (μ : Measure Kernel) (squareExcess p (3*C) n) ≤
      ENNReal.ofReal (C * Real.exp (-c*n)) := by
    refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht
      (square_open p (3*C) n)).trans ?_
    refine (liminf_le_limsup).trans (limsup_le_of_le (h := ?_))
    have hn : 1 ≤ (n:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    filter_upwards [hφ.tendsto_atTop.eventually
      (hs ((n:ℝ)+1) (((n:ℝ)+1)^2) hn (one_le_pow₀ hn))] with m hm
    refine le_trans (measure_mono ?_) (hm.trans ?_)
    · rintro K ⟨x,y,hx,hy,hK⟩
      refine ⟨x,y,hx,hy,lt_of_le_of_lt ?_ hK⟩
      linarith [mul_le_mul_of_nonneg_left (square_log n) hC.le]
    · exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC.le)
  have hsum : (∑' n, (μ : Measure Kernel) (squareExcess p (3*C) n)) ≠ ⊤ := by
    apply ne_of_lt
    refine (tsum_le_tsum hb).trans_lt ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) summable]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_eventually_notMem hsum] with K hK
  filter_upwards [hK] with n hn x y hx hy
  exact le_of_not_gt fun bad => hn ⟨x,y,hx,hy,bad⟩

/-- An algebraic comparison for either direction of the unit shift.
Here a and a' are the squares of the two spatial displacements. -/
private theorem gain {t C v b r r' u u' a a' : ℝ} (ht : 0 < t) (hv : 1 ≤ v)
    (hc : 2*C*t ≤ v) (hr : (r'-r)*t + b < v)
    (hup : u + a/t ≤ C*v) (hlo : -(C*v) ≤ u' + a'/t)
    (hd : a' - a = b - 2*v^2) : r' + u - u' < r := by
  have h₁ := mul_le_mul_of_nonneg_right hup ht.le
  have h₂ := mul_le_mul_of_nonneg_right hlo ht.le
  rw [add_mul,div_mul_cancel₀ _ ht.ne'] at h₁ h₂
  have h₃ := mul_le_mul_of_nonneg_right hc (by linarith : 0 ≤ v)
  have hv' : v ≤ v^2 := by nlinarith
  apply (mul_lt_mul_iff_of_pos_right ht).mp
  linear_combination h₁ + h₂ + h₃ + hr + hv' + hd

/-- The two values at the neighboring fixed sites may come from any
profile, even one depending on the entire kernel. -/
private theorem square_comparison {G : ℝ → ℝ → ℝ} {t C : ℝ} (ht : 0 < t)
    (hK : ∀ᶠ n : ℕ in atTop, ∀ x y : ℝ, |x| ≤ ((n:ℝ)+1)^2 → |y| ≤ ((n:ℝ)+1)^2 →
      |G x y + (x-y)^2/t| ≤ C*((n:ℝ)+1))
    (Y : ℝ → ℝ) (x : ℝ) :
    ∃ R : ℕ, 1 ≤ R ∧
      Y (x+1) + G x R -
        G (x+1) R < Y x ∧
      Y (x-1) + G x (-(R:ℝ)) -
        G (x-1) (-(R:ℝ)) < Y x := by
  have large (a : ℝ) : ∀ᶠ n : ℕ in atTop, a < (n:ℝ)+1 := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop a)]
      with n hn
    linarith
  have all : ∀ᶠ n : ℕ in atTop, 1 ≤ (n+1)^2 ∧
      Y (x+1) + G x (((n+1)^2:ℕ):ℝ) -
        G (x+1) (((n+1)^2:ℕ):ℝ) < Y x ∧
      Y (x-1) + G x (-(((n+1)^2:ℕ):ℝ)) -
        G (x-1) (-(((n+1)^2:ℕ):ℝ)) < Y x := by
    filter_upwards [hK,large (2*C*t),large (|x|+1),
      large ((Y (x+1) - Y x)*t + (2*x+1)),
      large ((Y (x-1) - Y x)*t + (-2*x+1))]
      with n hn hc hx hr hl
    let v := (n:ℝ)+1
    have hv : 1 ≤ v := by unfold v; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hxv : |x|+1 ≤ v^2 := hx.le.trans (by change v ≤ v^2; nlinarith)
    have h₀ : |x| ≤ v^2 := by linarith
    have h₁ : |x+1| ≤ v^2 := (abs_add_le _ _).trans (by rwa [abs_one])
    have h₂ : |x-1| ≤ v^2 := (abs_sub _ _).trans (by rwa [abs_one])
    have h₃ : |v^2| ≤ v^2 := (abs_of_nonneg (sq_nonneg _)).le
    have h₄ : |-(v^2)| ≤ v^2 := by rwa [abs_neg]
    rw [show (((n+1)^2:ℕ):ℝ) = v^2 by simp [v]]
    refine ⟨one_le_pow₀ (by omega),?_,?_⟩
    · exact gain ht hv hc.le hr (abs_le.mp (hn _ _ h₀ h₃)).2
        (abs_le.mp (hn _ _ h₁ h₃)).1 (by ring)
    · exact gain ht hv hc.le hl (abs_le.mp (hn _ _ h₀ h₄)).2
        (abs_le.mp (hn _ _ h₂ h₄)).1 (by ring)
  obtain ⟨n,hn⟩ := all.exists
  exact ⟨(n+1)^2,hn⟩

/-- The same positive integer radius defeats both possible directions
of escape. The second section is read only at the three fixed sites. -/
theorem mongeTail {μ : Law} (hd : SquareTail μ) (p r : Times) (x y : ℚ) :
    ∀ᵐ K ∂(μ : Measure Kernel), ∃ R : ℕ, 1 ≤ R ∧
      r.sectionAt K ((x:ℝ)+1) y + p.sectionAt K x R -
        p.sectionAt K ((x:ℝ)+1) R < r.sectionAt K x y ∧
      r.sectionAt K ((x:ℝ)-1) y + p.sectionAt K x (-(R:ℝ)) -
        p.sectionAt K ((x:ℝ)-1) (-(R:ℝ)) < r.sectionAt K x y := by
  obtain ⟨C,_,h⟩ := hd p
  filter_upwards [h] with K hK
  exact square_comparison (sub_pos.mpr p.lt) hK (fun z => r.sectionAt K z y) x

/-- Apply the same deterministic comparison with the spatial roles
exchanged. Only a tail bound is transposed, never a distribution. -/
theorem forwardTail {μ : Law} (hd : SquareTail μ) (p : Times) :
    ∀ᵐ K ∂(μ : Measure Kernel), ∀ (Y : ℝ → ℝ) (y : ℝ), ∃ R : ℕ, 1 ≤ R ∧
      Y (y+1) + p.sectionAt K R y - p.sectionAt K R (y+1) < Y y ∧
      Y (y-1) + p.sectionAt K (-(R:ℝ)) y - p.sectionAt K (-(R:ℝ)) (y-1) < Y y := by
  obtain ⟨C,_,h⟩ := hd p
  filter_upwards [h] with K hK Y y
  refine square_comparison (G := fun a b => p.sectionAt K b a)
    (C := C) (sub_pos.mpr p.lt) ?_ Y y
  filter_upwards [hK] with n hn a b ha hb
  rw [show (a-b)^2 = (b-a)^2 by ring]
  exact hn b a hb ha

end KSZ


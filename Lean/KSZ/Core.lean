import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Pi
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
Deterministic steps of the argument. The cut estimate uses ordinary addition on
the exponentiated variables. Max-plus duality is used only in the continuum.
-/

noncomputable section
namespace KSZ

/-- A scalar output of a finite cone, evaluated on nonnegative inputs. -/
structure Cone (ι : Type*) where
  eval : (ι → ℝ) → ℝ
  zero : eval 0 = 0
  mono : ∀ {x y : ι → ℝ}, 0 ≤ x → x ≤ y → eval x ≤ eval y
  subadd : ∀ {x y : ι → ℝ}, 0 ≤ x → 0 ≤ y → eval (x+y) ≤ eval x + eval y

/-- K is the set of admissible supporting coefficients at one vertex.
The LUB formulation requires no choice of a maximizer. -/
def Cone.join {ι : Type*} (A B : Cone ι) (K : Set (ℝ × ℝ))
    (hK : K.Nonempty) (hpos : ∀ c ∈ K, 0 ≤ c.1 ∧ 0 ≤ c.2)
    (L : ℝ → ℝ → ℝ)
    (hL : ∀ x y, IsLUB ((fun c : ℝ × ℝ => c.1*x + c.2*y) '' K) (L x y)) :
    Cone ι where
  eval x := L (A.eval x) (B.eval x)
  zero := by
    rw [A.zero, B.zero]
    obtain ⟨c,hc⟩ := hK
    apply le_antisymm
    · apply (hL _ _).2
      rintro _ ⟨d, _, rfl⟩
      simp
    · simpa using (hL 0 0).1 (Set.mem_image_of_mem _ hc)
  mono := by
    intro x y hx hxy
    apply (hL _ _).2
    rintro _ ⟨c, hc, rfl⟩
    exact (add_le_add (mul_le_mul_of_nonneg_left (A.mono hx hxy) (hpos c hc).1)
      (mul_le_mul_of_nonneg_left (B.mono hx hxy) (hpos c hc).2)).trans
        ((hL _ _).1 (Set.mem_image_of_mem _ hc))
  subadd := by
    intro x y hx hy
    apply (hL _ _).2
    rintro _ ⟨c, hc, rfl⟩
    refine (add_le_add (mul_le_mul_of_nonneg_left (A.subadd hx hy) (hpos c hc).1)
      (mul_le_mul_of_nonneg_left (B.subadd hx hy) (hpos c hc).2)).trans ?_
    have h₁ := (hL (A.eval x) (B.eval x)).1 (Set.mem_image_of_mem _ hc)
    have h₂ := (hL (A.eval y) (B.eval y)).1 (Set.mem_image_of_mem _ hc)
    linarith

/-- Each singleton in the cut contributes at most the maximum m, and at
least one contributes m. This also works for a sum of non-singleton inputs. -/
theorem Cone.cut {ι κ : Type*} (A : Cone ι) (s : Finset κ) (z : κ → ι → ℝ)
    (hz : ∀ i, 0 ≤ z i) (m : ℝ)
    (hupper : ∀ i ∈ s, A.eval (z i) ≤ m)
    (hmax : ∃ i ∈ s, A.eval (z i) = m) :
    m ≤ A.eval (∑ i ∈ s, z i) ∧ A.eval (∑ i ∈ s, z i) ≤ (s.card : ℝ) * m := by
  classical
  have hs (t : Finset κ) : 0 ≤ ∑ i ∈ t, z i :=
    Finset.sum_nonneg fun i _ => hz i
  have hsum (t : Finset κ) : A.eval (∑ i ∈ t, z i) ≤ ∑ i ∈ t, A.eval (z i) := by
    induction t using Finset.induction_on with
    | empty => simp [A.zero]
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (A.subadd (hz a) (hs t)).trans (add_le_add le_rfl ih)
  constructor
  · obtain ⟨i,hi,rfl⟩ := hmax
    exact A.mono (hz i) (Finset.single_le_sum (fun j _ => hz j) hi)
  · refine (hsum s).trans ?_
    simpa using Finset.sum_le_sum hupper

/-- Two-sided supremum duality at an upper test. No symmetry in law of the
kernel K or of the profiles f and v is assumed. -/
theorem upperTest {X Y : Type*} (K : X → Y → ℝ) (f : X → ℝ) (v : Y → ℝ)
    (out : Y → ℝ) (back : X → ℝ)
    (hf : ∀ y, IsLUB (Set.range fun x => f x + K x y) (out y))
    (hv : ∀ x, IsLUB (Set.range fun y => v y + K x y) (back x)) :
    (∀ y, out y ≤ -v y) ↔ (∀ x, f x ≤ -back x) := by
  constructor
  · intro h x
    have a : back x ≤ -f x := by
      apply (hv x).2
      rintro _ ⟨y, rfl⟩
      have b : f x + K x y ≤ out y := (hf y).1 (Set.mem_range_self x)
      linarith [h y]
    linarith
  · intro h y
    apply (hf y).2
    rintro _ ⟨x, rfl⟩
    have b : v y + K x y ≤ back x := (hv x).1 (Set.mem_range_self y)
    linarith [h x]

/-- Deterministic normalization with α³ = D/2 and β S = 2 α². -/
theorem normalization {S D α β : ℝ} (hα : 0 < α) (hc : α^3 = D / 2)
    (hb : S * β = 2 * α^2) (θ t : ℝ) :
    S * β / α^2 = 2 ∧
    S^2 * β^2 / (2 * D * α) = 1 ∧
    t * D * θ^2 / (2 * α) = t * (S * β * θ / α)^2 / 4 := by
  have hd : D = 2 * α^3 := by linarith
  rw [← mul_pow, hb, hd]
  constructor
  · field_simp
  constructor <;> field_simp
  ring

/-- The exact loss in the parabolic part under a cut at fraction u. -/
theorem parabolicLoss (x y z : ℝ) {t u : ℝ} (ht : 0 < t) (hu : 0 < u) (hu' : u < 1) :
    (z-x)^2 / (u*t) + (y-z)^2 / ((1-u)*t) - (y-x)^2 / t =
      (z - ((1-u)*x + u*y))^2 / (t*u*(1-u)) := by
  have h : 0 < 1-u := by linarith
  field_simp
  ring

/-- Taking logarithms of the exponentiated cut error. -/
theorem logCut {m full γ : ℝ} {n : ℕ} (hm : 0 < m) (hγ : 0 < γ)
    (hlo : m ≤ full) (hhi : full ≤ n*m) :
    0 ≤ (Real.log full - Real.log m) / γ ∧
    (Real.log full - Real.log m) / γ ≤ Real.log n / γ := by
  have hf : 0 < full := hm.trans_le hlo
  have hn : (n : ℝ) ≠ 0 := by
    intro h
    rw [h, zero_mul] at hhi
    exact hf.not_ge hhi
  have h := Real.log_le_log hf hhi
  rw [Real.log_mul hn hm.ne'] at h
  exact ⟨div_nonneg (sub_nonneg.mpr (Real.log_le_log hm hlo)) hγ.le,
    div_le_div_of_nonneg_right (by linarith) hγ.le⟩

end KSZ

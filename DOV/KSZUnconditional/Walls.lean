import KSZ.MongeTail
import KSZ.CutMoving
import KSZ.Translate
import Mathlib.Dynamics.Ergodic.Conservative

/-!
# Spatial recurrence controls the cost of crossing a distant line

For rational exterior times a < b, the two long diagonal scores from
0 to R and from R to 0 tend to minus infinity. Along arbitrarily distant
translations of either sign the two vertical scores through (u,R)
stay bounded below. The recurrence event is chosen before the real
intermediate time u. No independence of spatial translates is used.
-/

open MeasureTheory Filter Topology KSZ.Model
noncomputable section
namespace KSZ.Unconditional

def Walls (K : Kernel) : Prop :=
  ∀ (p : Times) {u : ℝ} (ha : (p.s : ℝ) < u) (hb : u < (p.t : ℝ))
    (L d : ℝ), d = 1 ∨ d = -1 →
    ∃ R : ℝ, 0 < d * R ∧
      p.sectionAt K 0 R + p.sectionAt K R 0 <
        L + (atPair ha K R R + atPair hb K R R)

private theorem iterate_space (d : ℝ) (K : Kernel) (n : ℕ) :
    (translate (0,d))^[n] K = translate (0,n*d) K := by
  induction n with
  | zero =>
    ext p
    simp [translate, moveBy]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    ext p
    simp [translate, moveBy, add_mul, add_assoc, add_comm d]

private theorem outside_small {D C M n : ℝ} (hD : 0 < D) (hC : 0 < C)
    (hn : 1 ≤ n) (hn' : (2*C + |M| + 1)*D ≤ n) :
    C*(n+1) - n^2 / D < M := by
  have hx : (2*C + |M| + 1)*n ≤ n^2 / D := by
    apply (le_div_iff₀ hD).mpr
    nlinarith [mul_le_mul_of_nonneg_right hn' (show 0 ≤ n by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hn hC.le,
    mul_le_mul_of_nonneg_left hn (abs_nonneg M), neg_le_abs M]

private theorem returns {μ : Law} (h : TranslationInvariant μ) (d : ℝ) :
    ∀ᵐ K ∂(μ : Measure Kernel), ∀ U ∈ 𝓝 K, ∃ᶠ n : ℕ in atTop,
      translate (0,n*d) K ∈ U := by
  have hp : MeasurePreserving (translate (0,d)) (μ : Measure Kernel) (μ : Measure Kernel) :=
    ⟨translate_meas _, h _⟩
  filter_upwards [hp.conservative.ae_frequently_mem_of_mem_nhds] with K hK U hU
  simpa only [iterate_space] using hK U hU

theorem walls_of_tail {μ : Law} (h : TranslationInvariant μ) (hs : SquareTail μ) :
    ∀ᵐ K ∂(μ : Measure Kernel), Walls K := by
  have hp : ∀ᵐ K ∂(μ : Measure Kernel), ∀ p : Times, ∃ C : ℝ, 0 < C ∧
      ∀ᶠ n : ℕ in atTop, ∀ x y : ℝ, |x| ≤ ((n:ℝ)+1)^2 → |y| ≤ ((n:ℝ)+1)^2 →
        |p.sectionAt K x y + (x-y)^2 / ((p.t:ℝ)-p.s)| ≤ C*((n:ℝ)+1) := by
    apply ae_all_iff.mpr
    intro p
    obtain ⟨C,hC,ha⟩ := hs p
    exact ha.mono fun K hK => ⟨C,hC,hK⟩
  filter_upwards [hp,returns h 1,returns h (-1)] with K hK hpos hneg
  intro p u ha hb L d hd
  obtain ⟨C,hC,hbnd⟩ := hK p
  let V (k : Kernel) := atPair ha k 0 0 + atPair hb k 0 0
  have hv : Continuous V := (continuous_eval_const _).add (continuous_eval_const _)
  have hr : ∃ᶠ n : ℕ in atTop, V K - 1 < V (translate (0,n*d) K) := by
    have hu : {k | V K - 1 < V k} ∈ 𝓝 K :=
      (isOpen_lt continuous_const hv).mem_nhds (show V K - 1 < V K by linarith)
    rcases hd with rfl | rfl
    · exact hpos _ hu
    · exact hneg _ hu
  let M := (L + V K - 1)/2
  let D := (p.t:ℝ)-p.s
  obtain ⟨n,hv',hn,h₁,h₂⟩ := (hr.and_eventually (hbnd.and
    ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1:ℝ))).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((2*C+|M|+1)*D)))))).exists
  let R := (n:ℝ)*d
  have hR : |R| = (n:ℝ) := by rcases hd with rfl | rfl <;> simp [R]
  have hRs : R^2 = (n:ℝ)^2 := by rw [← sq_abs R,hR]
  have hwide : |R| ≤ ((n:ℝ)+1)^2 := by rw [hR]; nlinarith
  have hzero : |(0:ℝ)| ≤ ((n:ℝ)+1)^2 := by rw [abs_zero]; positivity
  have he := (abs_le.mp (hn 0 R hzero hwide)).2
  have hf := (abs_le.mp (hn R 0 hwide hzero)).2
  rw [zero_sub, neg_sq, hRs] at he
  rw [sub_zero, hRs] at hf
  have hv'' : V K - 1 < atPair ha K R R + atPair hb K R R := by
    simpa [V,atPair,translate,moveBy,R] using hv'
  have hsmall := outside_small (show 0 < D from sub_pos.mpr p.lt) hC h₁ h₂
  refine ⟨R, ?_, ?_⟩
  · have hdn : d*R = (n:ℝ) := by rcases hd with rfl | rfl <;> simp [R]
    rw [hdn]
    exact zero_lt_one.trans_le h₁
  · unfold M D at hsmall
    linarith only [he,hf,hv'',hsmall]

end KSZ.Unconditional

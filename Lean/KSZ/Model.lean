import KSZ.Limit
import KSZ.Interpolate
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-!
The point-source recursion and its law. The inputs are the conditional
quantile and its two edge scores, supplied as measurable functions.
The recursion uses only reachable pairs. Filling other pairs by zero
is solely for interpolation. The scale index n corresponds to N = n+1.
-/

open Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace KSZ.Model

abbrev Site := ℤ × ℤ
abbrev Noise := Site → ℝ

structure Rule where
  θ : ℝ → ℝ → ℝ
  a : ℝ → ℝ
  b : ℝ → ℝ
  hθ : Measurable (Function.uncurry θ)
  ha : Measurable a
  hb : Measurable b

/-- An i.i.d. field of uniform marks on the lattice. -/
structure Environment where
  law : ProbabilityMeasure Noise
  independent : iIndepFun (fun p : Site => fun ω : Noise => ω p) (law : Measure Noise)
  uniform : ∀ p : Site, Measure.map (fun ω : Noise => ω p) (law : Measure Noise) =
    (volume : Measure ℝ).restrict (Set.Ioo 0 1)

structure Scales where
  mx : ℝ
  my : ℝ
  v : ℝ
  α : ℝ
  β : ℝ
  hv : 0 < v ∧ v < 1
  ha : 0 < α
  hb : 0 < β

/-- n steps after p and i horizontal steps from p. Values with i > n
are never requested when evaluating the recursion on a feasible pair. -/
def height (r : Rule) (ω : Noise) (p : Site) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n+1, i =>
    let u := ω (p.1 + i, p.2 + ((n+1 : ℕ) : ℤ) - i)
    if i = 0 then height r ω p n 0 + r.b u
    else if i = n+1 then height r ω p n n + r.a u
    else
      let h := height r ω p n (i-1)
      let g := height r ω p n i
      h + r.θ u (g - h)

theorem height_meas (r : Rule) (p : Site) (n i : ℕ) :
    Measurable (fun ω => height r ω p n i) := by
  induction n generalizing i with
  | zero => simp only [height]; exact measurable_const
  | succ n ih =>
    simp only [height]
    by_cases h0 : i = 0
    · simp only [h0, ite_true]
      exact (ih 0).add (r.hb.comp (measurable_pi_apply _))
    simp only [h0, ite_false]
    by_cases h1 : i = n+1
    · simp only [ite_eq_left h1]
      exact (ih n).add (r.ha.comp (measurable_pi_apply _))
    simp only [ite_eq_right h1]
    exact (ih (i-1)).add (r.hθ.comp
      ((measurable_pi_apply _).prodMk ((ih i).sub (ih (i-1)))))

def N (n : ℕ) : ℝ := (n : ℝ) + 1
def space (c : Scales) (n : ℕ) : ℝ := c.β * (N n) ^ (2/3 : ℝ)
def vertical (c : Scales) (n : ℕ) : ℝ := c.α * (N n) ^ (1/3 : ℝ)

/-- Input layer k, input station i, output layer l, output station j. -/
def grid (r : Rule) (c : Scales) (n : ℕ) (ω : Noise) (k i l j : ℤ) : ℝ :=
  if i ≤ j ∧ k-i ≤ l-j then
    (height r ω (i,k-i) (l-k).toNat (j-i).toNat -
      (c.mx * ((j-i : ℤ) : ℝ) + c.my * ((l-j-(k-i) : ℤ) : ℝ))) / vertical c n
  else 0

theorem grid_meas (r : Rule) (c : Scales) (n : ℕ) (k i l j : ℤ) :
    Measurable (fun ω => grid r c n ω k i l j) := by
  unfold grid
  by_cases h : i ≤ j ∧ k-i ≤ l-j
  · simp only [ite_eq_left h]
    exact ((height_meas r _ _ _).sub measurable_const).div_const _
  simp only [ite_eq_right h]
  exact measurable_const

def station (c : Scales) (n : ℕ) (k : ℤ) (x : ℝ) : ℝ := c.v * k + space c n * x

/-- Interpolate first in stations at each fixed pair of layers and then
in the times, always keeping the scaled spatial arguments fixed. -/
def interp (r : Rule) (c : Scales) (n : ℕ) (ω : Noise)
    (s x t y : ℝ) : ℝ :=
  lin (fun k => lin (fun l =>
    lin (fun i => lin (fun j => grid r c n ω k i l j)
      (station c n l y)) (station c n k x)) (N n*t)) (N n*s)

theorem interp_cont (r : Rule) (c : Scales) (n : ℕ) (ω : Noise) :
    Continuous (fun d : Domain => interp r c n ω d.val.1.1 d.val.1.2 d.val.2.1 d.val.2.2) := by
  unfold interp
  refine lin_cont (fun k => ?_) (continuous_const.mul continuous_subtype_val.fst.fst)
  refine lin_cont (fun l => ?_) (continuous_const.mul continuous_subtype_val.snd.fst)
  unfold station
  refine lin_cont (fun i => ?_)
    (continuous_const.add (continuous_const.mul continuous_subtype_val.fst.snd))
  exact lin_cont (fun j => continuous_const)
    (continuous_const.add (continuous_const.mul continuous_subtype_val.snd.snd))

def field (r : Rule) (c : Scales) (n : ℕ) (ω : Noise) : Kernel :=
  ⟨fun d => interp r c n ω d.val.1.1 d.val.1.2 d.val.2.1 d.val.2.2,
    interp_cont r c n ω⟩

theorem lin_meas {Ω : Type*} [MeasurableSpace Ω] {f : ℤ → Ω → ℝ}
    (hf : ∀ i, Measurable (f i)) (x : ℝ) :
    Measurable (fun ω => lin (fun i => f i ω) x) := by
  unfold lin
  exact (hf _).add (measurable_const.mul ((hf _).sub (hf _)))

theorem field_meas (r : Rule) (c : Scales) (n : ℕ) :
    Measurable (field r c n) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro d
  change Measurable (fun ω => interp r c n ω d.val.1.1 d.val.1.2 d.val.2.1 d.val.2.2)
  unfold interp
  refine lin_meas (fun k => ?_) _
  refine lin_meas (fun l => ?_) _
  refine lin_meas (fun i => ?_) _
  exact lin_meas (fun j => grid_meas r c n k i l j) _

/-- Exact values of the interpolant on the moving lattice. -/
theorem at_grid (r : Rule) (c : Scales) (n : ℕ) (ω : Noise) (k i l j : ℤ) :
    interp r c n ω (k / N n) ((i - c.v * k) / space c n)
      (l / N n) ((j - c.v * l) / space c n) = grid r c n ω k i l j := by
  have hn : 0 < N n := by unfold N; positivity
  have hs : 0 < space c n := mul_pos c.hb (Real.rpow_pos_of_pos hn _)
  have step (a b : ℤ) : station c n a ((b - c.v * a) / space c n) = b := by
    unfold station
    rw [mul_div_cancel₀ _ hs.ne']
    ring
  unfold interp
  simp only [mul_div_cancel₀ _ hn.ne', lin_at, step]

def laws (r : Rule) (c : Scales) (e : Environment) (n : ℕ) : Law :=
  e.law.map (field r c n)

theorem laws_apply (r : Rule) (c : Scales) (e : Environment) (n : ℕ)
    {A : Set Kernel} (hA : MeasurableSet A) :
    laws r c e n A = e.law (field r c n ⁻¹' A) :=
  ProbabilityMeasure.map_apply _ (field_meas r c n).aemeasurable hA

end KSZ.Model

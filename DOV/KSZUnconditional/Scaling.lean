import KSZ.Work.REF04

/-!
# Common scales for the particle and lattice coordinates

The exponential model uses one unit per lattice layer before scaling.
With M equal to the cube root of N the particle mesh is M⁻² and the
time at which particles are observed is 2Nt. The starting point of
each rectangle is charged in the particle formula.
-/

open Filter Topology KSZ.Model KSZ.Model.Exponential KSZ.Work.REF04
noncomputable section
namespace KSZ.Unconditional.Particles

def unitHeight (n : ℕ) := (N n) ^ (1 / 3 : ℝ)
def width (n : ℕ) := ((N n) ^ (2 / 3 : ℝ))⁻¹

theorem scale_pos (n : ℕ) : 0 < N n := by unfold N; positivity
theorem unit_pos (n : ℕ) : 0 < unitHeight n := Real.rpow_pos_of_pos (scale_pos n) _
theorem width_pos (n : ℕ) : 0 < width n := inv_pos.mpr (Real.rpow_pos_of_pos (scale_pos n) _)

theorem root_width (n : ℕ) : Real.sqrt (width n) = (unitHeight n)⁻¹ := by
  rw [width,Real.sqrt_inv,Real.sqrt_eq_rpow,← Real.rpow_mul (scale_pos n).le]
  norm_num [unitHeight]

theorem width_time (n : ℕ) : width n * Real.sqrt (width n) = (N n)⁻¹ := by
  rw [root_width,width,unitHeight,← mul_inv,← Real.rpow_add (scale_pos n)]
  norm_num

theorem unit_width (n : ℕ) : unitHeight n * width n = (unitHeight n)⁻¹ := by
  have he : (N n) ^ (2 / 3 : ℝ) = unitHeight n * unitHeight n := by
    rw [unitHeight,← Real.rpow_add (scale_pos n)]
    norm_num
  rw [width,he,mul_inv,← mul_assoc,mul_inv_cancel₀ (unit_pos n).ne',one_mul]

theorem unit_N (n : ℕ) : unitHeight n / N n = width n := by
  rw [div_eq_mul_inv,← width_time,root_width,mul_comm (width n),← mul_assoc,
    mul_inv_cancel₀ (unit_pos n).ne',one_mul]

theorem unit_top : Tendsto unitHeight atTop atTop :=
  (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).comp
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop : Tendsto N atTop atTop)

theorem width_zero : Tendsto width atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp <|
    (tendsto_rpow_atTop (show (0 : ℝ) < 2 / 3 by norm_num)).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop : Tendsto N atTop atTop)

def layer (p : Site) : ℝ := ((p.1+p.2 : ℤ) : ℝ)

theorem mesh_x (n : ℕ) (p : Site) :
    (mesh n p).1 = width n * ((p.1-p.2 : ℤ) : ℝ) / 2 := by
  simp only [mesh,width]
  ring

def value (n : ℕ) (ω : Noise) (p q : Site) : ℝ :=
  interp rule (boundary.pcScales pc) n ω (mesh n p).2 (mesh n p).1 (mesh n q).2 (mesh n q).1

theorem mesh_grid (n : ℕ) (ω : Noise) {p q : Site} (hp : p ≤ q) :
    value n ω p q = (rawHeight ω p q - 2 * (layer q - layer p)) / (2 * unitHeight n) := by
  have hm := swap_mesh_eq n
  have hf : p.1 ≤ q.1 ∧ p.1 + p.2 - p.1 ≤ q.1 + q.2 - q.1 := by simpa using And.intro hp.1 hp.2
  unfold value
  rw [show (mesh n p).2 = _ from congrArg Prod.fst (hm p),
    show (mesh n p).1 = _ from congrArg Prod.snd (hm p),
    show (mesh n q).2 = _ from congrArg Prod.fst (hm q),
    show (mesh n q).1 = _ from congrArg Prod.snd (hm q)]
  dsimp only
  rw [at_grid,grid_of_feasible _ _ _ _ _ _ hf,rawHeight,unitHeight,layer,layer,
    add_sub_cancel_left,Prod.mk.eta,show q.1+q.2-(p.1+p.2) = q.1-p.1+(q.2-p.2) by ring]
  push_cast
  ring_nf

def adjustment (n : ℕ) (t : ℝ) (p : Site) := (N n * t - layer p) / unitHeight n

theorem charged_iff (n : ℕ) (ω : Noise) {p q : Site} (hp : p ≤ q) (t : ℝ) :
    bothHeight ω p q ≤ 2 * N n * t ↔
      adjustment n 0 p + value n ω p q + mark (ω p) / (2 * unitHeight n) ≤ adjustment n t q := by
  rw [mesh_grid n ω hp]
  have h := bothHeight_sub_rawHeight ω p q
  have hu := unit_pos n
  unfold adjustment
  field_simp
  constructor <;> intro ht <;> linarith

end KSZ.Unconditional.Particles

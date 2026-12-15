import KSZ.Window

/-!
# The two meshes for the short-time comparison

Both partitions cover the same symmetric interval exactly. Rounding the
required number of cells upward reduces each target width by at most a
factor of two.
-/
open MeasureTheory Set
noncomputable section
namespace KSZ.Window
variable {W : ProfileLaw} {σ : ProbabilityMeasure ℝ}

/-- Parameters of the comparison at duration δ and shift density bound C. -/
structure Paper (d : Window W σ) (δ C : ℝ) : Prop where
  left : d.P.a = -((Real.log (1/δ))^2)
  right : d.P.b = (Real.log (1/δ))^2
  width_min : (δ ^ (1/3:ℝ))^2 / 2 ≤ d.P.w
  width_max : d.P.w ≤ (δ ^ (1/3:ℝ))^2
  mesh_min : δ^10 / 2 ≤ d.Q.w
  mesh_max : d.Q.w ≤ δ^10
  eta : d.η = δ ^ (1/3:ℝ) * (Real.log (1/δ))^2
  tol : d.fine = δ^3
  box : d.radius = 1/δ
  step : d.step = 4*(Real.log (1/δ))^2*(δ ^ (1/3:ℝ))^2
  pin : d.pin = d.P.a - d.step/2
  density : d.c = C

private theorem uniform_partition {r t : ℝ} (hr : 1 ≤ r) (ht : 0 < t) (hs : t ≤ 1) :
    ∃ P : Partition, P.a = -r ∧ P.b = r ∧ t/2 ≤ P.w ∧ P.w ≤ t := by
  let n := ⌈2*r/t⌉₊
  have hrp : 0 < r := by linarith
  have hlo : 2*r/t ≤ (n:ℝ) := Nat.le_ceil _
  have hhi : (n:ℝ) < 2*r/t + 1 := Nat.ceil_lt_add_one (by positivity)
  have hn : 0 < (n:ℝ) := lt_of_lt_of_le (by positivity) hlo
  let P : Partition := ⟨-r,n,2*r/n,by exact_mod_cast hn,by positivity⟩
  refine ⟨P,rfl,?_,?_,?_⟩
  · change -r + (n:ℝ)*(2*r/n) = r
    rw [mul_div_cancel₀ _ hn.ne']
    ring
  · apply (le_div_iff₀ hn).mpr
    have hu : ((n:ℝ)-1)*t < 2*r := (lt_div_iff₀ ht).mp (by linarith)
    linarith
  · exact (div_le_iff₀ hn).mpr (by linarith [(div_le_iff₀ ht).mp hlo])

theorem paper_exists {δ C : ℝ} (hw : TwoSided W) (L U : ProfileLaw) (hC : 0 ≤ C)
    (hd : Cell.IntervalBound (σ : Measure ℝ) C) (hδ : 0 < δ)
    (hsmall : δ ≤ 1 / Real.exp 1) :
    ∃ d : Window W σ, d.L = L ∧ d.U = U ∧ d.Paper δ C := by
  have he : δ * Real.exp 1 ≤ 1 := (le_div_iff₀ (Real.exp_pos _)).mp hsmall
  have hδ1 : δ ≤ 1 := le_trans hsmall
    ((div_le_iff₀ (Real.exp_pos _)).mpr (by linarith [Real.add_one_le_exp 1]))
  have hlog : 1 ≤ Real.log (1/δ) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    exact (le_div_iff₀ hδ).mpr (by linarith)
  let r := (Real.log (1/δ))^2
  let a := δ ^ (1/3:ℝ)
  have hr : 1 ≤ r := one_le_pow₀ hlog
  have hrp : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have ha : 0 < a := Real.rpow_pos_of_pos hδ _
  have ha1 : a ≤ 1 := Real.rpow_le_one hδ.le hδ1 (by norm_num)
  obtain ⟨P,hP,hP',hl,hu⟩ := uniform_partition hr (pow_pos ha 2)
    (pow_le_one₀ ha.le ha1)
  obtain ⟨Q,hQ,hQ',hql,hqu⟩ := uniform_partition hr (pow_pos hδ 10)
    (pow_le_one₀ hδ.le hδ1)
  let d : Window W σ := {
    brownian := hw
    L := L
    U := U
    P := P
    Q := Q
    same := by rw [Partition.J,Partition.J,hP,hP',hQ,hQ']
    zero := by rw [Partition.J,hP,hP']; exact ⟨neg_nonpos.mpr hrp.le,hrp.le⟩
    η := a*r
    fine := δ^3
    c := C
    pin := P.a - 4*r*a^2/2
    radius := 1/δ
    step := 4*r*a^2
    pos := mul_pos ha hrp
    cpos := hC
    fpos := by positivity
    rpos := by positivity
    rough := hu.trans (le_mul_of_one_le_left (sq_nonneg _) (by linarith))
    density := hd }
  exact ⟨d,rfl,rfl,hP,hP',hl,hu,hql,hqu,rfl,rfl,rfl,rfl,rfl,rfl⟩

end KSZ.Window

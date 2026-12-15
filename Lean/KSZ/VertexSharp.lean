import KSZ.Sharp
import KSZ.Round

/-!
# From the sharp vertex estimate to the interpolated field

At fixed time cuts the interpolation uses nearby layers. The station
coordinates are taken in the moving frame of each of those layers.
On every fixed bounded window the vertices are eventually reachable
and the correction by the parabola changes by at most one. Interpolation
then preserves a common bound after centering at the target parabola.
-/

open Filter Topology MeasureTheory
open scoped ENNReal
noncomputable section
namespace KSZ.Model

/-- Spatial coordinate of an integer station in its own layer. -/
def vertexSpace (c : Scales) (n : ℕ) (k i : ℤ) : ℝ :=
  ((i:ℝ) - c.v*k) / space c n

/-- The test concerns the actual reachable grid vertices, with each
parabolic correction using that pair of layers' actual duration. -/
def vertexExcess (r : Rule) (c : Scales) (n : ℕ) (q : Times) (R M : ℝ) : Set Noise :=
  {ω | ∃ k l i j : ℤ, |(k:ℝ) - N n * q.s| ≤ 1 ∧ |(l:ℝ) - N n * q.t| ≤ 1 ∧
    k < l ∧ i ≤ j ∧ k-i ≤ l-j ∧ |vertexSpace c n k i| ≤ R ∧ |vertexSpace c n l j| ≤ R ∧
    M < |grid r c n ω k i l j +
      (vertexSpace c n k i - vertexSpace c n l j)^2 / ((l:ℝ) / N n - (k:ℝ) / N n)|}

def VertexSharp (r : Rule) (c : Scales) (e : Environment) : Prop :=
  ∀ q : Times, ∃ C b : ℝ, 0 < C ∧ 0 < b ∧
    ∀ a R : ℝ, 1 ≤ a → 1 ≤ R → ∀ᶠ n in atTop,
      (e.law : Measure Noise) (vertexExcess r c n q R (C * (a + Real.log (2+R)))) ≤
        ENNReal.ofReal (C * Real.exp (-b * a))

namespace VertexSharp

private theorem lin_bound {f : ℤ → ℝ} {x A M : ℝ}
    (h : ∀ k : ℤ, |(k:ℝ)-x| ≤ 1 → |f k + A| ≤ M) : |lin f x + A| ≤ M := by
  have h₁ : |(⌊x⌋:ℝ)-x| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x]
  have h₂ : |((⌊x⌋+1:ℤ):ℝ)-x| ≤ 1 := by
    push_cast
    rw [abs_le]
    constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x]
  obtain ⟨hl,hu⟩ := abs_le.mp (h _ h₁)
  obtain ⟨hl',hu'⟩ := abs_le.mp (h _ h₂)
  have hpos := sub_nonneg.mpr (Int.floor_le x)
  have hneg : 0 ≤ 1 - (x - (⌊x⌋:ℝ)) := by linarith [Int.lt_floor_add_one x]
  unfold lin
  apply abs_le.mpr
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hl hneg, mul_le_mul_of_nonneg_left hl' hpos]
  · linarith only [mul_le_mul_of_nonneg_left hu hneg, mul_le_mul_of_nonneg_left hu' hpos]

private theorem interp_bound {r : Rule} {c : Scales} {n : ℕ} {ω : Noise}
    {s x t y A M : ℝ}
    (h : ∀ k l i j : ℤ, |(k:ℝ) - N n*s| ≤ 1 → |(l:ℝ) - N n*t| ≤ 1 →
      |(i:ℝ) - station c n k x| ≤ 1 → |(j:ℝ) - station c n l y| ≤ 1 →
      |grid r c n ω k i l j + A| ≤ M) :
    |interp r c n ω s x t y + A| ≤ M := by
  unfold interp
  exact lin_bound fun k hk => lin_bound fun l hl => lin_bound fun i hi =>
    lin_bound fun j hj => h k l i j hk hl hi hj

private theorem abs_difference {x y a b : ℝ} :
    |(x-y) - (a-b)| ≤ |x-a| + |y-b| := by
  rw [show x-y-(a-b) = (x-a)-(y-b) by ring]
  exact abs_sub _ _

/-- Uniform continuity on a rectangle separated from duration zero. -/
private theorem correction {D : ℝ} (hD : 0 < D) (R : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y z w d : ℝ, |x| ≤ R → |y| ≤ R →
      |z-x| ≤ δ → |w-y| ≤ δ → |d-D| ≤ δ →
      |z| ≤ R+1 ∧ |w| ≤ R+1 ∧ |(z-w)^2/d - (x-y)^2/D| ≤ 1 := by
  let I := Set.Icc (-(2*R+2)) (2*R+2)
  let J := Set.Icc (D/2) (D+1)
  let F (p : ℝ × ℝ) := p.1^2 / p.2
  have hK : IsCompact (I ×ˢ J) := isCompact_Icc.prod isCompact_Icc
  have hc : ContinuousOn F (I ×ˢ J) := by
    apply ((continuous_fst.pow 2).continuousOn.div continuous_snd.continuousOn)
    intro p hp
    exact ((half_pos hD).trans_le hp.2.1).ne'
  obtain ⟨ε,hε,hf⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hc) 1 zero_lt_one
  let δ := min 1 (min (D/2) (ε/4))
  have hd : 0 < δ := by unfold δ; positivity
  have hd₁ : δ ≤ 1 := min_le_left _ _
  have hd₂ : δ ≤ D/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hd₃ : δ ≤ ε/4 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ,hd,?_⟩
  intro x y z w d hx hy hz hw ht
  have hz' : |z| ≤ R+1 := by
    linarith [show |z| ≤ |z-x| + |x| by simpa using abs_sub_le z x 0]
  have hw' : |w| ≤ R+1 := by
    linarith [show |w| ≤ |w-y| + |y| by simpa using abs_sub_le w y 0]
  have h₁ : (z-w,d) ∈ I ×ˢ J :=
    ⟨abs_le.mp (by linarith [abs_sub z w]), by
      obtain ⟨hlo,hhi⟩ := abs_le.mp ht
      exact ⟨by linarith, by linarith⟩⟩
  have h₂ : (x-y,D) ∈ I ×ˢ J :=
    ⟨abs_le.mp (by linarith [abs_sub x y]), by exact ⟨by linarith, by linarith⟩⟩
  have near : dist (z-w,d) (x-y,D) < ε := by
    rw [Prod.dist_eq, max_lt_iff]
    simp only [Real.dist_eq]
    exact ⟨by linarith [abs_difference (x := z) (y := w) (a := x) (b := y)], by linarith⟩
  have he := hf _ h₁ _ h₂ near
  rw [Real.dist_eq] at he
  exact ⟨hz',hw',he.le⟩

private theorem scaled_error {M x z : ℝ} (hM : 0 < M) (h : |z - M*x| ≤ 1) :
    |z/M - x| ≤ 1/M := by
  rw [show z/M-x = (z-M*x)/M by rw [sub_div, mul_div_cancel_left₀ _ hM.ne'], abs_div, abs_of_pos hM]
  exact div_le_div_of_nonneg_right h hM.le

private theorem station_error (c : Scales) (n : ℕ) {k i : ℤ} {x : ℝ}
    (h : |(i:ℝ) - station c n k x| ≤ 1) : |vertexSpace c n k i - x| ≤ 1 / space c n := by
  have hN : 0 < N n := by unfold N; positivity
  have hm : 0 < space c n := mul_pos c.hb (Real.rpow_pos_of_pos hN _)
  unfold vertexSpace
  apply scaled_error hm
  unfold station at h
  rwa [sub_sub]

/-- Deterministic implication of the vertex bounds on a slightly larger
window. The threshold on the mesh is independent of the marks. -/
theorem interpolate_window (r : Rule) (c : Scales) (q : Times) (R : ℝ) :
    ∀ᶠ n in atTop, ∀ (ω : Noise) (M : ℝ), ω ∉ vertexExcess r c n q (R+1) M →
      ∀ x y : ℝ, |x| ≤ R → |y| ≤ R →
        |q.sectionAt (field r c n ω) x y + (x-y)^2 / ((q.t:ℝ)-q.s)| ≤ M+1 := by
  obtain ⟨δ,hδ,hcorr⟩ := correction (sub_pos.mpr q.lt) R
  have hn : Tendsto N atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hs : Tendsto (space c) atTop atTop :=
    Tendsto.const_mul_atTop c.hb
      ((tendsto_rpow_atTop (show (0:ℝ) < 2/3 by norm_num)).comp hn)
  have hn' : Tendsto (fun n => 1 / N n) atTop (𝓝 0) := by
    simp only [one_div]
    exact hn.inv_tendsto_atTop
  have hs' : Tendsto (fun n => 1 / space c n) atTop (𝓝 0) := by
    simp only [one_div]
    exact hs.inv_tendsto_atTop
  filter_upwards [feasible_window c (sub_pos.mpr q.lt) R,
    hn'.eventually_lt_const (half_pos hδ), hs'.eventually_lt_const hδ]
    with n hf hnt hst ω M hb x y hx hy
  apply interp_bound
  intro k l i j hk hl hi hj
  obtain ⟨hkl,hij,hu⟩ := hf q.s q.t x y le_rfl hx hy k l i j hk hl hi hj
  have hN : 0 < N n := by unfold N; positivity
  have htime : |((l:ℝ) / N n - (k:ℝ) / N n) - ((q.t:ℝ) - q.s)| ≤ δ := by
    refine abs_difference.trans ?_
    linarith [scaled_error hN hk, scaled_error hN hl]
  obtain ⟨hx',hy',hp⟩ := hcorr x y _ _ _ hx hy
    ((station_error c n hi).trans hst.le) ((station_error c n hj).trans hst.le) htime
  have hgrid : |grid r c n ω k i l j +
      (vertexSpace c n k i - vertexSpace c n l j)^2 / ((l:ℝ) / N n - (k:ℝ) / N n)| ≤ M :=
    le_of_not_gt fun bad => hb ⟨k,l,i,j,hk,hl,hkl,hij,hu,hx',hy',bad⟩
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hp).2,(abs_le.mp hgrid).1],
    by linarith [(abs_le.mp hp).1,(abs_le.mp hgrid).2]⟩

private theorem open_window (q : Times) (R M : ℝ) :
    IsOpen {K : Kernel | ∃ x y : ℝ, |x| ≤ R ∧ |y| ≤ R ∧
      M < |q.sectionAt K x y + (x-y)^2 / ((q.t:ℝ)-q.s)|} := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro K ⟨x,y,hx,hy,hK⟩
  have hc : Continuous (fun L : Kernel => q.sectionAt L x y) :=
    continuous_eval_const (⟨(((q.s:ℝ),x),((q.t:ℝ),y)), q.lt⟩ : Domain)
  exact ⟨{L | M < |q.sectionAt L x y + (x-y)^2 / ((q.t:ℝ)-q.s)|},
    fun _ hL => ⟨x,y,hx,hy,hL⟩, isOpen_lt continuous_const (hc.add continuous_const).abs, hK⟩

private theorem enlarge {C a R : ℝ} (hC : 0 < C) (ha : 1 ≤ a) (hR : 1 ≤ R) :
    C * (a + Real.log (2+(R+1))) + 1 ≤ (2*C+1) * (a + Real.log (2+R)) := by
  have hlog : Real.log (2+(R+1)) ≤ 2 * Real.log (2+R) := by
    have h := Real.log_le_log (by linarith : 0 < 2+(R+1))
      (show 2+(R+1) ≤ (2+R)^2 by nlinarith)
    rw [Real.log_pow] at h
    norm_num at h
    exact h
  linarith [mul_le_mul_of_nonneg_left hlog hC.le,
    mul_le_mul_of_nonneg_left ha hC.le, Real.log_nonneg (by linarith : 1 ≤ 2+R)]

/-- Interpolation preserves the sharp estimate after enlarging the
prefactor from C to 2C+1, with the same exponential rate. -/
theorem interpolate {r : Rule} {c : Scales} {e : Environment} (h : VertexSharp r c e) :
    GridSharp (laws r c e) := by
  intro q
  obtain ⟨C,b,hC,hb,hs⟩ := h q
  refine ⟨2*C+1,b,by positivity,hb,?_⟩
  intro a R ha hR
  filter_upwards [interpolate_window r c q R, hs a (R+1) ha (by linarith)] with n hw hv
  rw [laws, ProbabilityMeasure.toMeasure_map, Measure.map_apply (field_meas r c n)
    (open_window q R _).measurableSet]
  refine (measure_mono ?_).trans (hv.trans ?_)
  · rintro ω ⟨x,y,hx,hy,he⟩
    by_contra hbad
    exact he.not_ge ((hw ω _ hbad x y hx hy).trans (enlarge hC ha hR))
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith)
      (Real.exp_pos _).le)

end VertexSharp
end KSZ.Model


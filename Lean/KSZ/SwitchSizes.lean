import KSZ.PaperScale
import KSZ.PaperWindow
import KSZ.SwitchLaw
import KSZ.Strip

/-!
# Size of the switching schedule and observation set

The number of stretches is bounded by the ratio of the physical
interval length to half a step. The finer partition contributes only
observation sites, without enlarging the number of decisions.
-/
open MeasureTheory Set Filter
noncomputable section
namespace KSZ.Window

theorem switch_budget {m : ℕ} (hm : 4 ≤ m) {ts : List ℝ} (hs : ts.length ≤ m^26) :
    ((m:ℝ)^140)⁻¹ + ((m:ℝ)^140)⁻¹ +
      (ts.length:ℝ)*((ts.length:ℝ)+1)*(((m:ℝ)^140)⁻¹) ≤ ((m:ℝ)^80)⁻¹ := by
  have hm4 : 4 ≤ (m:ℝ) := by exact_mod_cast hm
  have hm1 : 1 ≤ (m:ℝ) := by linarith
  have hm0 : 0 < (m:ℝ) := by linarith
  have hs' : (ts.length:ℝ) ≤ (m:ℝ)^26 := by exact_mod_cast hs
  have h1 : 1 ≤ (m:ℝ)^26 := one_le_pow₀ hm1
  have h2 : 1 ≤ (m:ℝ)^52 := one_le_pow₀ hm1
  have hb : 2 + (ts.length:ℝ)*((ts.length:ℝ)+1) ≤ (m:ℝ)^60 := by
    calc
      _ ≤ 2 + (m:ℝ)^26*(2*(m:ℝ)^26) :=
        add_le_add le_rfl (mul_le_mul hs' (by linarith) (by positivity) (by positivity))
      _ ≤ 4*(m:ℝ)^52 := by linarith
      _ ≤ (m:ℝ)*(m:ℝ)^52 := mul_le_mul_of_nonneg_right hm4 (by positivity)
      _ = (m:ℝ)^53 := by ring
      _ ≤ _ := pow_le_pow_right₀ hm1 (by decide)
  calc
    _ = (2 + (ts.length:ℝ)*((ts.length:ℝ)+1)) * ((m:ℝ)^140)⁻¹ := by ring
    _ ≤ (m:ℝ)^60 * ((m:ℝ)^140)⁻¹ := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = _ := by field_simp

private theorem site_count {m : ℕ} (hm : 4 ≤ m) {ts : List ℝ} (hs : ts.length ≤ m^26)
    (f : ℝ → ℝ) (S : Finset ℝ) (hS : S.card ≤ m^361 + 1) :
    (Switch.sites (S.image f) ts).card ≤ m^370 := by
  have hm1 : 1 ≤ m := by omega
  have hsmall : m^26 ≤ m^361 := pow_le_pow_right₀ hm1 (by decide)
  have hbig : 4*m^361 ≤ m^370 := by
    calc
      _ ≤ m*m^361 := Nat.mul_le_mul_right _ hm
      _ = m^(361+1) := (pow_succ' m 361).symm
      _ ≤ _ := pow_le_pow_right₀ hm1 (by decide)
  have hu : 1 ≤ m^361 := one_le_pow₀ hm1
  have hi : (S.image f).card ≤ S.card := Finset.card_image_le
  have hl : ts.toFinset.card ≤ ts.length := List.toFinset_card_le _
  unfold Switch.sites
  exact (Finset.card_insert_le _ _).trans (by
    have hc := Finset.card_union_le ts.toFinset (S.image f)
    omega)

variable {W : ProfileLaw} {σ : ProbabilityMeasure ℝ} {C : ℝ}

private theorem mesh_length (d : Window W σ) {δ : ℝ} (hd : d.Paper δ C) :
    (d.Q.n:ℝ) * d.Q.w ≤ 2 * Real.log (1/δ)^2 := by
  have ha : d.Q.a ∈ d.P.J := by rw [d.same]; exact left_mem_Icc.mpr d.Q.ab
  have hb : d.Q.b ∈ d.P.J := by rw [d.same]; exact right_mem_Icc.mpr d.Q.ab
  have hlo := ha.1
  have hhi := hb.2
  rw [Partition.b] at hhi
  linarith [hd.left,hd.right]

private theorem mesh_count (d : Window W σ) {t : ℝ} {m : ℕ}
    (ht : 0 < t) (hm : 0 < (m:ℝ)) (hd : d.Paper (t/(m:ℝ)^36) C)
    (hr : (4/t^10) * Real.log (1/(t/(m:ℝ)^36))^2 ≤ (m:ℝ)) :
    d.Q.n ≤ m^361 := by
  let δ := t / (m:ℝ)^36
  let r := Real.log (1/δ)^2
  have hδ : 0 < δ := by unfold δ; positivity
  have hr' : 4*r ≤ (m:ℝ)*t^10 :=
    (div_le_iff₀ (by positivity)).mp (by rw [← div_mul_eq_mul_div]; exact hr)
  have hq : (d.Q.n:ℝ) * (δ^10/2) ≤ 2*r :=
    (mul_le_mul_of_nonneg_left hd.mesh_min (Nat.cast_nonneg _)).trans (mesh_length d hd)
  have hreal : (d.Q.n:ℝ) ≤ (m:ℝ)^361 := by
    apply le_of_mul_le_mul_right _ (show 0 < δ^10/2 by positivity)
    refine hq.trans ?_
    calc
      _ ≤ (m:ℝ)*t^10/2 := by linarith
      _ = _ := by
        unfold δ
        rw [div_pow,← pow_mul]
        field_simp
  exact_mod_cast hreal

private theorem length_bound (d : Window W σ) {δ : ℝ} {m : ℕ}
    (hm : 4 ≤ m) (hd : d.Paper δ C)
    (hp : 2 * Real.log (1/δ)^2 / d.P.w ≤ (m:ℝ)^25) :
    ⌈(d.normalized d.P.b - 0)/(2*d.η)⌉₊ + 1 ≤ m^26 := by
  have heq : (d.normalized d.P.b - 0)/(2*d.η) =
      2 * (2 * Real.log (1/δ)^2 / d.step) := by
    rw [sub_zero,normalized,hd.left,hd.right,div_div,
      show d.stretchScale * (2*d.η) = d.step/2 by linarith [d.scale_mul]]
    ring
  have hratio : (d.normalized d.P.b - 0)/(2*d.η) ≤ ((2 * m^25 : ℕ) : ℝ) := by
    rw [heq]
    push_cast
    exact mul_le_mul_of_nonneg_left
      ((div_le_div_of_nonneg_left (by positivity) d.P.hw d.rough).trans hp) (by positivity)
  have hc : ⌈(d.normalized d.P.b - 0)/(2*d.η)⌉₊ ≤ 2 * m^25 := Nat.ceil_le.mpr hratio
  have ht : 3*m^25 ≤ m^26 := by
    rw [pow_succ' m 25]
    exact Nat.mul_le_mul_right _ (by omega)
  have h1 : 1 ≤ m^25 := one_le_pow₀ (by omega)
  omega

/-- A schedule for each paper window, uniformly over all test subsets
whose size is bounded by that of the fine mesh with its extra pin. -/
theorem switch_sizes (t C : ℝ) (ht : 0 < t) :
    ∀ᶠ m : ℕ in atTop, ∀ {W : ProfileLaw} {σ : ProbabilityMeasure ℝ} (d : Window W σ),
      d.Paper (t/(m:ℝ)^36) C →
      ∃ ts : List ℝ, Switch.Schedule d.η (d.normalized d.P.b) 0 ts ∧ ts.length ≤ m^26 ∧
        ∀ S : Finset ℝ, S.card ≤ d.Q.n+1 →
          (Switch.sites (S.image d.normalized) ts).card ≤ m^370 := by
  have hc : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [paper_sizes t ht, eventually_ge_atTop (4:ℕ),hc.eventually_gt_atTop 0,
    hc.eventually (paper_log_power t ht 2 (show (0:ℝ) < 4/t^10 by positivity)
      (show (0:ℝ) < 1 by norm_num))] with m hs hm hp hr
  intro W σ d hd
  rw [Real.rpow_one] at hr
  have hq := mesh_count d ht hp hd hr
  have hb : 0 ≤ d.normalized d.P.b := (d.normalized_mem (right_mem_Icc.mpr d.P.ab)).1
  obtain ⟨ts,hsch,hl⟩ := Switch.schedule_exists d.pos hb
  have hlen := hl.trans (length_bound d hm hd (hs.1 d.P.w hd.width_min))
  refine ⟨ts,hsch,hlen,?_⟩
  intro S hS
  exact site_count hm hlen d.normalized S (hS.trans (Nat.add_le_add_right hq _))

end KSZ.Window

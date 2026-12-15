import KSZ.BoundCut
import KSZ.VertexSharp

/-!
# Moving stations on a convergent realization

The station selected at the cut may depend on the entire sample.
Convergence of its moving-frame coordinate suffices for the two
kernel evaluations.
-/
open Filter Topology Set
noncomputable section
namespace KSZ.Model

def atPair {s t : ℝ} (h : s < t) (K : Kernel) (x y : ℝ) :=
  K ⟨((s,x),(t,y)),h⟩

def coord (c : Scales) (n : ℕ) (t : ℝ) (j : ℤ) :=
  vertexSpace c n (rk n t) j

theorem coord_mono (c : Scales) (n : ℕ) (t : ℝ) : Monotone (coord c n t) := by
  have hp : 0 < space c n := mul_pos c.hb (Real.rpow_pos_of_pos (by unfold N; positivity) _)
  exact fun _ _ h => div_le_div_of_nonneg_right (sub_le_sub (Int.cast_le.mpr h) le_rfl) hp.le

variable {r : Rule} {c : Scales} {ψ : ℕ → ℕ} {ω : ℕ → Noise} {K : Kernel}
  {s t x y : ℝ}

theorem coord_lim (c : Scales) (hn : Tendsto ψ atTop atTop) (t x : ℝ) :
    Tendsto (fun n => coord c (ψ n) t (ri c (ψ n) t x)) atTop (𝓝 x) :=
  (continuous_snd.tendsto _).comp ((loc_lim c t x).comp hn)

theorem moving_grid_lim (hn : Tendsto ψ atTop atTop)
    (hK : Tendsto (fun n => field r c (ψ n) (ω n)) atTop (𝓝 K))
    (ht : s < t) {i j : ℕ → ℤ}
    (hi : Tendsto (fun n => coord c (ψ n) s (i n)) atTop (𝓝 x))
    (hj : Tendsto (fun n => coord c (ψ n) t (j n)) atTop (𝓝 y)) :
    Tendsto (fun n => grid r c (ψ n) (ω n) (rk (ψ n) s) (i n) (rk (ψ n) t) (j n))
      atTop (𝓝 (atPair ht K x y)) := by
  let A := fun n => ((rk (ψ n) s : ℝ) / N (ψ n),coord c (ψ n) s (i n))
  let B := fun n => ((rk (ψ n) t : ℝ) / N (ψ n),coord c (ψ n) t (j n))
  have ha : Tendsto A atTop (𝓝 (s,x)) :=
    ((continuous_fst.tendsto _).comp ((loc_lim c s x).comp hn)).prodMk_nhds hi
  have hb : Tendsto B atTop (𝓝 (t,y)) :=
    ((continuous_fst.tendsto _).comp ((loc_lim c t y).comp hn)).prodMk_nhds hj
  let p : ℕ → Domain := fun n =>
    if h : (A n).1 < (B n).1 then ⟨(A n,B n),h⟩ else ⟨((s,x),(t,y)),ht⟩
  have hl := ((continuous_fst.tendsto _).comp ha).eventually_lt ((continuous_fst.tendsto _).comp hb) ht
  have hp : Tendsto p atTop (𝓝 (⟨((s,x),(t,y)),ht⟩ : Domain)) := by
    apply tendsto_subtype_rng.mpr
    refine (ha.prodMk_nhds hb).congr' ?_
    filter_upwards [hl] with n h
    change (A n).1 < (B n).1 at h
    simp [p,h]
  refine (hK.eval hp).congr' ?_
  filter_upwards [hl] with n h
  change (A n).1 < (B n).1 at h
  simp only [p,dite_eq_left h]
  exact at_grid r c (ψ n) (ω n) _ _ _ _

theorem fixed_grid_lim (hn : Tendsto ψ atTop atTop)
    (hK : Tendsto (fun n => field r c (ψ n) (ω n)) atTop (𝓝 K))
    (ht : s < t) (x y : ℝ) :
    Tendsto (fun n => grid r c (ψ n) (ω n) (rk (ψ n) s) (ri c (ψ n) s x)
      (rk (ψ n) t) (ri c (ψ n) t y)) atTop (𝓝 (atPair ht K x y)) :=
  moving_grid_lim hn hK ht (coord_lim c hn s x) (coord_lim c hn t y)

end KSZ.Model

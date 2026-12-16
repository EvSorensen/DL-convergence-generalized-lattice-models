import KSZ.Work.LAT14
import KSZ.Work.LAT15
import KSZ.Conclusion

/-!
# Interpolation of the lattice modulus (§5)

On each compact set of ordered endpoints, enlarge the coordinate bounds
and reduce the minimum duration before applying the grid estimate. At
fixed depth, the time and space meshes tend to zero uniformly. Convexity
then transfers boundedness and oscillation on the same event.
-/

open Filter MeasureTheory Topology
open scoped ENNReal
noncomputable section

namespace KSZ.Work.LAT91
open KSZ.Model KSZ.Work.LAT14

/-- Interpolation stays in a closed ball containing the two neighboring values. -/
private theorem lin_dist {f : ℤ → ℝ} {x z A : ℝ}
    (h : ∀ k : ℤ, |(k : ℝ) - x| ≤ 1 → dist (f k) z ≤ A) :
    dist (lin f x) z ≤ A := by
  let t := x - (⌊x⌋ : ℝ)
  have ht : 0 ≤ t := sub_nonneg.mpr (Int.floor_le x)
  have hu : t ≤ 1 := by unfold t; linarith [Int.lt_floor_add_one x]
  have h₀ : |(⌊x⌋ : ℝ) - x| ≤ 1 := by rw [abs_sub_comm, abs_of_nonneg ht]; exact hu
  have h₁ : |((⌊x⌋ + 1 : ℤ) : ℝ) - x| ≤ 1 := by
    push_cast
    rw [abs_le]
    unfold t at ht hu
    constructor <;> linarith
  rw [show lin f x = (1 - t) • f ⌊x⌋ + t • f (⌊x⌋ + 1) by
    simp only [lin, t, smul_eq_mul]; ring]
  exact (convex_closedBall z A) (Metric.mem_closedBall.mpr (h _ h₀))
    (Metric.mem_closedBall.mpr (h _ h₁)) (sub_nonneg.mpr hu) ht (sub_add_cancel _ _)

private def pair (c : Scales) (n : ℕ) (x y : V) :=
  (((x.1 : ℝ) / N n, pos c n x), ((y.1 : ℝ) / N n, pos c n y))

private theorem scaled_dist {M x z : ℝ} (hM : 0 < M) (h : |z - M*x| ≤ 1) :
    dist (z/M) x ≤ 1/M := by
  rw [Real.dist_eq, show z/M-x = (z-M*x)/M by rw [sub_div, mul_div_cancel_left₀ _ hM.ne'],
    abs_div, abs_of_pos hM]
  exact div_le_div_of_nonneg_right h hM.le

/-- Each rounded layer has its own moving spatial origin. Uniform control of
the two mesh widths suffices for all four successive interpolations. -/
private theorem field_dist {r : Rule} {c : Scales} {n : ℕ} {ω : Noise} {d : Domain}
    {δ z A : ℝ} (hn : 1 / N n ≤ δ) (hs : 1 / space c n ≤ δ)
    (h : ∀ x y, dist (pair c n x y) d.val ≤ δ → dist (value r c n ω x y) z ≤ A) :
    dist (field r c n ω d) z ≤ A := by
  have hN : 0 < N n := by unfold N; positivity
  have hS : 0 < space c n := mul_pos c.hb (Real.rpow_pos_of_pos hN _)
  have hpos {k i : ℤ} {u : ℝ} (hi : |(i : ℝ) - station c n k u| ≤ 1) :
      dist (pos c n (k,i)) u ≤ δ := by
    unfold pos vertexSpace
    refine (scaled_dist hS ?_).trans hs
    rwa [sub_sub]
  change dist (interp r c n ω d.val.1.1 d.val.1.2 d.val.2.1 d.val.2.2) z ≤ A
  unfold interp
  refine lin_dist fun k hk => lin_dist fun l hl => lin_dist fun i hi =>
    lin_dist fun j hj => h (k,i) (l,j) ?_
  simp only [pair, Prod.dist_eq, max_le_iff]
  exact ⟨⟨(scaled_dist hN hk).trans hn, hpos hi⟩, (scaled_dist hN hl).trans hn, hpos hj⟩

private theorem mesh_small (c : Scales) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, 1 / N n ≤ δ ∧ 1 / space c n ≤ δ := by
  have hn : Tendsto N atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hs : Tendsto (space c) atTop atTop := Tendsto.const_mul_atTop c.hb
    ((tendsto_rpow_atTop (show (0:ℝ) < 2/3 by norm_num)).comp hn)
  simp only [one_div]
  filter_upwards [hn.inv_tendsto_atTop.eventually_lt_const hδ,
    hs.inv_tendsto_atTop.eventually_lt_const hδ] with n ht hu
  exact ⟨ht.le,hu.le⟩

private theorem compact_bounds {D : Set Domain} (hD : IsCompact D) :
    ∃ R b : ℝ, 0 ≤ R ∧ 0 < b ∧ ∀ d ∈ D, ‖d.val‖ ≤ R ∧
      4*b ≤ d.val.2.1 - d.val.1.1 := by
  rcases D.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, 1, le_rfl, zero_lt_one, by simp⟩
  have hc : Continuous (fun d : Domain => d.val.2.1 - d.val.1.1) :=
    continuous_subtype_val.snd.fst.sub continuous_subtype_val.fst.fst
  obtain ⟨p, _, hp⟩ := hD.exists_isMinOn hne hc.continuousOn
  obtain ⟨q, _, hq⟩ := hD.exists_isMaxOn hne continuous_subtype_val.norm.continuousOn
  refine ⟨‖q.val‖, (p.val.2.1 - p.val.1.1) / 4, norm_nonneg _, div_pos
    (sub_pos.mpr p.property) (by norm_num), fun d hd => ⟨hq hd, ?_⟩⟩
  rw [mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0)]
  exact hp hd

/-- The extra unit of radius and the reduced minimum duration cover every
vertex that contributes to an interpolation over the compact set. -/
private theorem window {c : Scales} {n : ℕ} {R b δ : ℝ} {d : Domain} {x y : V}
    (hδ : δ ≤ 1) (hb : δ ≤ b) (hd : ‖d.val‖ ≤ R ∧ 4*b ≤ d.val.2.1 - d.val.1.1)
    (h : dist (pair c n x y) d.val ≤ δ) :
    LAT14.Window c n (R+1) (R+1) x ∧ LAT14.Window c n (R+1) (R+1) y ∧
      b ≤ gap n x y := by
  have hw : ‖pair c n x y‖ ≤ R+1 := by
    rw [← dist_zero_right, add_comm R]
    exact (dist_triangle _ d.val _).trans (add_le_add (h.trans hδ)
      (by rw [dist_zero_right]; exact hd.1))
  simp only [pair, Prod.norm_def, max_le_iff, Real.norm_eq_abs] at hw
  refine ⟨hw.1, hw.2, ?_⟩
  have hδ₀ := dist_nonneg.trans h
  simp only [pair, Prod.dist_eq, max_le_iff, Real.dist_eq] at h
  unfold gap
  linarith only [hδ₀, hb, hd.2, (abs_le.mp h.1.1).2, (abs_le.mp h.2.1).1]

/-- Apply the convex bound once to each endpoint pair. Comparing all pairs
of contributing vertices avoids any factor in the oscillation estimate. -/
private theorem transfer {r : Rule} {c : Scales} {n : ℕ} {ω : Noise} {D : Set Domain}
    {R b δ M u v A B : ℝ} (hD : ∀ d ∈ D, ‖d.val‖ ≤ R ∧ 4*b ≤ d.val.2.1 - d.val.1.1)
    (hδ : δ ≤ 1) (hb : δ ≤ b) (hu : δ + δ + u ≤ v) (hA : A ≤ B)
    (hn : 1 / N n ≤ δ) (hs : 1 / space c n ≤ δ)
    (h : LAT15.Regular r c n (R+1) (R+1) b M v A ω) :
    field r c n ω ∈ boundedOn D M ∩ oscillationOn D u B := by
  constructor
  · intro d hd
    rw [← Real.norm_eq_abs, ← dist_zero_right]
    apply field_dist hn hs
    intro x y hxy
    obtain ⟨hx,hy,hg⟩ := window hδ hb (hD d hd) hxy
    rw [dist_zero_right, Real.norm_eq_abs]
    exact (h x y hx hy hg).1
  intro d hd d' hd' hdd'
  refine le_trans ?_ hA
  apply field_dist hn hs
  intro x y hxy
  obtain ⟨hx,hy,hg⟩ := window hδ hb (hD d hd) hxy
  rw [dist_comm]
  apply field_dist hn hs
  intro x' y' hxy'
  obtain ⟨hx',hy',hg'⟩ := window hδ hb (hD d' hd') hxy'
  have hnear : dist (pair c n x y) (pair c n x' y') ≤ v :=
    (dist_triangle4_right _ _ d.val d'.val).trans
      ((add_le_add (add_le_add hxy hxy') hdd').trans hu)
  simp only [pair, Prod.dist_eq, max_le_iff, Real.dist_eq] at hnear
  rw [dist_comm, Real.dist_eq]
  exact (h x y hx hy hg).2 x' y' hx' hy' hg' hnear.1 hnear.2

private theorem controls_closed (D : Set Domain) (M u A : ℝ) :
    IsClosed (boundedOn D M ∩ oscillationOn D u A) := by
  have h (x : Domain) : Continuous (fun K : Kernel => K x) := continuous_eval_const x
  apply IsClosed.inter
  · simp only [boundedOn, Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_le (h x).abs continuous_const
  · simp only [oscillationOn, Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_iInter fun y => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_le ((h x).dist (h y)) continuous_const

/-- Use grid depth `j` at interpolation depth `j+1`. The two mesh errors fit
in the difference between radii once the lattice size is sufficiently large
at this fixed depth. Only the prefactor changes, so the remainder is zero. -/
theorem interpolate {r : Rule} {c : Scales} {e : Environment}
    (hm : LAT15.Modulus r c e) : Midpoints (laws r c e) := by
  intro D hD η hη
  obtain ⟨R,b,hR,hb,hw⟩ := compact_bounds hD
  have hR' : 1 ≤ R+1 := by linarith
  obtain ⟨M,C,_,hC,hgood⟩ := hm (R+1) (R+1) b hR' hR' hb η hη
  let q := (1/2 : ℝ) ^ (1/3 : ℝ)
  have hq : 0 < q := by unfold q; positivity
  have hq' : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  refine ⟨M, C/q, q, fun _ _ => 0, hq.le, hq', fun _ => tendsto_const_nhds, ?_⟩
  obtain ⟨J,hJ⟩ := eventually_atTop.mp hgood
  refine eventually_atTop.mpr ⟨J+1, ?_⟩
  rintro (_|j) hj
  · omega
  let u := (1/4 : ℝ)^(j+1)
  let δ := min (min 1 b) u
  have hδ : 0 < δ := by unfold δ u; positivity
  obtain ⟨⟨hδ₁,hδb⟩,hδu⟩ : (δ ≤ 1 ∧ δ ≤ b) ∧ δ ≤ u := by
    exact ⟨le_min_iff.mp (min_le_left _ _), min_le_right _ _⟩
  have hu : δ + δ + u ≤ (1/4 : ℝ)^j := by
    have hu' : u = (1/4 : ℝ)^j * (1/4) := pow_succ _ _
    linarith
  have hA : C * ((1 + (j : ℝ)) * q^j) ≤
      C/q * ((1 + ((j+1 : ℕ) : ℝ)) * q^(j+1)) + 0 := by
    rw [add_zero, Nat.cast_add, Nat.cast_one, pow_succ]
    calc
      _ ≤ C * ((1 + ((j : ℝ) + 1)) * q^j) := by gcongr; linarith
      _ = _ := by field_simp
  filter_upwards [hJ j (by omega), mesh_small c hδ] with n hn hmesh
  rw [laws, ProbabilityMeasure.toMeasure_map, Measure.map_apply (field_meas r c n)
    (controls_closed D _ _ _).isOpen_compl.measurableSet]
  refine (measure_mono ?_).trans hn
  exact fun ω hω hreg => hω (transfer hw hδ₁ hδb hu hA hmesh.1 hmesh.2 hreg)

/-- Tightness input for the actual point field and canonical scales. -/
theorem midpoints (src : IN01.Source) {b : Boundary} {r : Rule} (pc : b.PC r)
    (e : Environment) : Midpoints (laws r (b.pcScales pc) e) :=
  interpolate (LAT15.modulus src pc e)

end KSZ.Work.LAT91

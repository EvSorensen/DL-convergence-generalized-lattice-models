import KSZ.Work.REF01
import KSZ.Work.REF04
import KSZ.SymmetricLimit

/-!
# From DV graphs to the interpolated exponential kernel

For the reference model in the proof of `lem:reference` (§6.1 of `ksz.tex`),
DV Corollary 16.1 in the form `IN03.Source` suffices by itself. We can
work directly on the strictly time-ordered domain.

* A graph point with endpoints approaching a forward pair has a nearby
  point on the limit graph. The first four coordinates determine its
  endpoints. The fifth then determines its height, since the weight at
  the forward pair is positive.
* Apply this to all sixteen interpolation vertices along moving pairs.
  Convex interpolation yields compact-open convergence of the fields.
* For a closed kernel event C, take closed sets of graphs arising from
  realizations in C at successively later scales. Their intersection
  tests membership in C on the limiting graphs. The DV upper bound
  therefore gives the Portmanteau inequality for C.

In particular the argument uses no joint Skorokhod representation,
lattice midpoint estimate, or identification theorem for candidate laws.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace KSZ.Work.REF05
open KSZ.Work.IN03 KSZ.Work.REF04 KSZ.Model KSZ.Model.Exponential

/-! ### Reading finite heights from a convergent sequence of graphs -/

private def squashReal (x : ℝ) := x / (1 + |x|)

private theorem unsquash (x : ℝ) : squashReal x / (1 - |squashReal x|) = x := by
  have h : 0 < 1 + |x| := by positivity
  simp only [squashReal, abs_div, abs_of_pos h]
  have h' : (1 - |x| / (1 + |x|)) = 1 / (1 + |x|) := by
    field_simp
    ring
  rw [h']
  field_simp

private theorem abs_squashReal_lt (x : ℝ) : |squashReal x| < 1 := by
  have h : 0 < 1 + |x| := by positivity
  rw [squashReal, abs_div, abs_of_pos h, div_lt_one h]
  linarith

/-- Recover moving values from the DV embedding. At the limiting pair
the time gap is strictly positive. No claim is made at equal times. -/
theorem graph_value_tendsto {K : Kernel} {G : ℕ → Graph} {p q : ℕ → Point}
    {x y : Point} {z : ℕ → ℝ} (hG : Tendsto G atTop (𝓝 (graph (extend K))))
    (hp : Tendsto p atTop (𝓝 x)) (hq : Tendsto q atTop (𝓝 y)) (hlt : x.2 < y.2)
    (hm : ∀ᶠ n in atTop, ∃ h : p n ≠ q n,
      ((⟨(p n, q n), h⟩ : Pair), (z n : EReal)) ∈ (G n).carrier) :
    Tendsto z atTop (𝓝 (K ⟨((x.2, x.1), (y.2, y.1)), hlt⟩)) := by
  classical
  let u : Pair := ⟨(x, y), fun e => hlt.ne (congrArg Prod.snd e)⟩
  let U (n : ℕ) : Pair := if h : p n ≠ q n then ⟨(p n, q n), h⟩ else u
  let w (n : ℕ) : Pair × EReal := (U n, (z n : EReal))
  have hUval : Tendsto (fun n => (U n).val) atTop (𝓝 (x, y)) := by
    apply (hp.prodMk_nhds hq).congr'
    filter_upwards [hm] with n hn
    obtain ⟨h, -⟩ := hn
    simp [U, h]
  have hw : ∀ᶠ n in atTop, w n ∈ (G n).carrier := by
    filter_upwards [hm] with n hn
    obtain ⟨h, h'⟩ := hn
    simpa [w, U, h] using h'
  -- Choose nearby points on the limiting graph, within a vanishing tolerance.
  let H := graph (extend K)
  let r (n : ℕ) := edist (G n) H + ENNReal.ofReal (1 / ((n : ℝ) + 1))
  have hd : Tendsto (fun n => edist (G n) H) atTop (𝓝 0) := by
    simpa [H] using hG.edist (tendsto_const_nhds (x := H))
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa [r] using hd.add (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  let S (n : ℕ) (v : Pair × EReal) := v ∈ H.carrier ∧ edist (embed (w n)) (embed v) < r n
  have he : ∀ᶠ n in atTop, ∃ v, S n v := by
    filter_upwards [hw, hd.eventually_lt_const ENNReal.zero_lt_top] with n hn hfinite
    exact near_graph hn (ENNReal.lt_add_right hfinite.ne (ENNReal.ofReal_pos.mpr (by positivity)).ne')
  let v (n : ℕ) := if h : ∃ v, S n v then h.choose else w n
  have hv : ∀ᶠ n in atTop, S n (v n) :=
    he.mono fun n h => by simpa only [v, dite_eq_left h] using h.choose_spec
  have hnear : Tendsto (fun n => edist (embed (w n)) (embed (v n))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr
      (Eventually.of_forall fun _ => bot_le) (hv.mono fun n h => h.2.le)
  have hc (i : Fin 5) : Tendsto (fun n => dist (embed (w n) i) (embed (v n) i)) atTop (𝓝 0) := by
    simp only [dist_edist]
    apply (ENNReal.tendsto_toReal_zero_iff (fun _ => edist_ne_top _ _)).mpr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnear
      (fun _ => bot_le) (fun n => PiLp.edist_apply_le _ _ _)
  -- The neighbouring pairs eventually lie in the open forward region.
  have hx1 : Tendsto (fun n => (v n).1.val.1.1) atTop (𝓝 x.1) :=
    hUval.fst_nhds.fst_nhds.congr_dist (hc 0)
  have hx2 : Tendsto (fun n => (v n).1.val.1.2) atTop (𝓝 x.2) :=
    hUval.fst_nhds.snd_nhds.congr_dist (hc 1)
  have hy1 : Tendsto (fun n => (v n).1.val.2.1) atTop (𝓝 y.1) :=
    hUval.snd_nhds.fst_nhds.congr_dist (hc 2)
  have hy2 : Tendsto (fun n => (v n).1.val.2.2) atTop (𝓝 y.2) :=
    hUval.snd_nhds.snd_nhds.congr_dist (hc 3)
  let d : Domain := ⟨((x.2, x.1), (y.2, y.1)), hlt⟩
  let D (n : ℕ) : Domain :=
    if h : (v n).1.val.1.2 < (v n).1.val.2.2 then
      ⟨(((v n).1.val.1.2, (v n).1.val.1.1), ((v n).1.val.2.2, (v n).1.val.2.1)), h⟩ else d
  have hpos := hx2.eventually_lt hy2 hlt
  have hD : Tendsto D atTop (𝓝 d) := by
    apply tendsto_subtype_rng.mpr
    apply ((hx2.prodMk_nhds hx1).prodMk_nhds (hy2.prodMk_nhds hy1)).congr'
    filter_upwards [hpos] with n hn
    simp [D, hn]
  have hval : ∀ᶠ n in atTop, (v n).2 = (K (D n) : EReal) := by
    filter_upwards [hpos, hv] with n hn hm'
    simpa [D, hn] using (graph_extend_iff K (v n).1 hn (v n).2).mp hm'.1
  have hs : Continuous squashReal := by
    unfold squashReal
    exact continuous_id.div₀ (continuous_const.add continuous_id.abs) (fun x => by positivity)
  have hsval : Tendsto (fun n => squash (v n).2) atTop (𝓝 (squashReal (K d))) := by
    apply ((hs.comp K.continuous).continuousAt.tendsto.comp hD).congr'
    filter_upwards [hval] with n hn
    simp [Function.comp_def, hn, squash, squashReal]
  have hweight : Continuous weight := by unfold weight; fun_prop
  have hUw : Tendsto (fun n => weight (U n)) atTop (𝓝 (weight u)) :=
    (hweight.tendsto u).comp (tendsto_subtype_rng.mpr hUval)
  have hVw : Tendsto (fun n => weight (v n).1) atTop (𝓝 (weight u)) :=
    (hweight.tendsto u).comp (tendsto_subtype_rng.mpr
      ((hx1.prodMk_nhds hx2).prodMk_nhds (hy1.prodMk_nhds hy2)))
  -- Divide out the weight before inverting the compression of the height.
  have hweightpos : 0 < weight u := by
    apply mul_pos _ (Real.exp_pos _)
    apply Real.sqrt_pos.mpr
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr hlt.ne))
  have hlast : Tendsto (fun n => weight (U n) * squashReal (z n)) atTop
      (𝓝 (weight u * squashReal (K d))) := by
    have hh := (tendsto_iff_of_dist (a := weight u * squashReal (K d)) (hc 4)).mpr
      (hVw.mul hsval)
    simpa [w, embed, squash, squashReal] using hh
  have hscaled : Tendsto (fun n => squashReal (z n)) atTop (𝓝 (squashReal (K d))) := by
    have hh := hlast.div hUw hweightpos.ne'
    rw [mul_div_cancel_left₀ _ hweightpos.ne'] at hh
    apply hh.congr'
    filter_upwards [hUw.eventually_ne hweightpos.ne'] with n hn
    exact mul_div_cancel_left₀ _ hn
  have hden := (tendsto_const_nhds (x := (1 : ℝ))).sub hscaled.abs
  simpa only [Pi.div_def, unsquash] using hscaled.div hden (sub_ne_zero.mpr (abs_squashReal_lt _).ne')

/-! ### Interpolation on the strictly time-ordered domain -/

/-- Exact score matching at every feasible pair at scale N = n + 1.
REF-04 proves this simultaneously at all scales almost surely. -/
def Matches (n : ℕ) (ω : Noise) : Prop :=
  ∀ (p q : Site), p ≤ q →
    rescaled (n + 1) (weights ω) (mesh n p) (mesh n q) =
      (grid rule (boundary.pcScales pc) n ω (p.1 + p.2) p.1 (q.1 + q.2) q.1 : EReal)

private def index (t : ℝ) (b : Bool) : ℤ := ⌊t⌋ + if b then 1 else 0

private theorem lin_dist {f : ℤ → ℝ} {t v ε : ℝ}
    (h : ∀ b, |f (index t b) - v| ≤ ε) : |lin f t - v| ≤ ε := by
  have ⟨h₁, h₂⟩ := abs_le.mp (by simpa [index] using h false : |f ⌊t⌋ - v| ≤ ε)
  have ⟨h₃, h₄⟩ := abs_le.mp (by simpa [index] using h true : |f (⌊t⌋ + 1) - v| ≤ ε)
  have hp := sub_nonneg.mpr (Int.floor_le t)
  have hn : 0 ≤ 1 - (t - (⌊t⌋ : ℝ)) := by linarith [Int.lt_floor_add_one t]
  unfold lin
  apply abs_le.mpr
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h₁ hn, mul_le_mul_of_nonneg_left h₃ hp]
  · linarith only [mul_le_mul_of_nonneg_left h₂ hn, mul_le_mul_of_nonneg_left h₄ hp]

/-- Both endpoints may move with the scale. All four binary choices in
the interpolation formula are eventually feasible on their compact range. -/
theorem field_eval_tendsto {K : Kernel} {φ : ℕ → ℕ} {ω : ℕ → Noise}
    (hφ : Tendsto φ atTop atTop)
    (hm : ∀ n, Matches (φ n) (ω n))
    (hG : Tendsto (fun n => graph (rescaled (φ n + 1) (weights (ω n)))) atTop
      (𝓝 (graph (extend K))))
    {d : ℕ → Domain} {x : Domain} (hd : Tendsto d atTop (𝓝 x)) :
    Tendsto (fun n => field rule (boundary.pcScales pc) (φ n) (ω n) (d n)) atTop (𝓝 (K x)) := by
  let c := boundary.pcScales pc
  let layer (n : ℕ) (t : ℝ) (b : Bool) := index (N (φ n) * t) b
  let stationAt (n : ℕ) (k : ℤ) (x : ℝ) (b : Bool) := index (station c (φ n) k x) b
  let verts (n : ℕ) (b₁ b₂ b₃ b₄ : Bool) := grid rule c (φ n) (ω n)
    (layer n (d n).val.1.1 b₁) (stationAt n (layer n (d n).val.1.1 b₁) (d n).val.1.2 b₃)
    (layer n (d n).val.2.1 b₂) (stationAt n (layer n (d n).val.2.1 b₂) (d n).val.2.2 b₄)
  have hverts (b₁ b₂ b₃ b₄ : Bool) : Tendsto (fun n => verts n b₁ b₂ b₃ b₄) atTop (𝓝 (K x)) := by
    let a (n : ℕ) := interpSite (φ n) (d n).val.1.1 (d n).val.1.2 b₁ b₃
    let b (n : ℕ) := interpSite (φ n) (d n).val.2.1 (d n).val.2.2 b₂ b₄
    let swapPair (u : Domain) := (u.val.1.swap, u.val.2.swap)
    have hlim : Tendsto (fun n => (mesh (φ n) (a n), mesh (φ n) (b n))) atTop (𝓝 (swapPair x)) := by
      have ht := tendstoUniformlyOn_mesh_interpSite univ b₁ b₃ b₂ b₄
      have hs : Tendsto (fun n => swapPair (d n)) atTop (𝓝 (swapPair x)) :=
        ((show Continuous swapPair by unfold swapPair; fun_prop).tendsto x).comp hd
      apply hs.congr_dist
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [hφ.eventually ((Metric.tendstoUniformlyOn_iff.mp ht) ε hε)] with n hn
      simpa [Real.dist_eq, abs_of_nonneg, dist_nonneg, a, b, swapPair, Prod.swap] using
        hn (d n) (mem_univ _)
    apply graph_value_tendsto (x := (x.val.1.2, x.val.1.1)) (y := (x.val.2.2, x.val.2.1))
      (p := fun n => mesh (φ n) (a n)) (q := fun n => mesh (φ n) (b n)) hG
      ((continuous_fst.tendsto _).comp hlim) ((continuous_snd.tendsto _).comp hlim) x.property
    filter_upwards [hφ.eventually (feasible_on_compact hd.isCompact_insert_range)] with n hn
    have h₁ := interpSite_close (φ n) (d n).val.1.1 (d n).val.1.2 b₁ b₃
    have h₂ := interpSite_close (φ n) (d n).val.2.1 (d n).val.2.2 b₂ b₄
    have hf := hn (d n) (mem_insert_of_mem _ ⟨n, rfl⟩) _ _ _ _ h₁.1 h₂.1 h₁.2 h₂.2
    have hab : a n ≤ b n := hf.2.1
    have hne : mesh (φ n) (a n) ≠ mesh (φ n) (b n) := hf.2.2.2.2
    refine ⟨hne, ?_⟩
    have he := hm n (a n) (b n) hab
    have hg := mem_graph (rescaled (φ n + 1) (weights (ω n)))
      (⟨(mesh (φ n) (a n), mesh (φ n) (b n)), hne⟩ : Pair)
    change (_, rescaled _ _ (mesh (φ n) (a n)) (mesh (φ n) (b n))) ∈ _ at hg
    rw [he] at hg
    simpa [a, b, interpSite, siteOf, verts, layer, stationAt, index, rk, c] using hg
  rw [Metric.tendsto_nhds]
  intro ε hε
  have allv : ∀ᶠ n in atTop, ∀ b₁ b₂ b₃ b₄, dist (verts n b₁ b₂ b₃ b₄) (K x) < ε / 2 :=
    eventually_all.mpr fun b₁ => eventually_all.mpr fun b₂ => eventually_all.mpr fun b₃ =>
      eventually_all.mpr fun b₄ => Metric.tendsto_nhds.mp (hverts b₁ b₂ b₃ b₄) _ (half_pos hε)
  filter_upwards [allv] with n hn
  rw [Real.dist_eq]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  change |interp _ _ _ _ _ _ _ _ - _| ≤ _
  unfold interp
  exact lin_dist fun b₁ => lin_dist fun b₂ => lin_dist fun b₃ => lin_dist fun b₄ =>
    (hn b₁ b₂ b₃ b₄).le

/-- A failure of compact-open convergence would give a subsequence
of offending points in a fixed compact set. -/
theorem tendsto_of_moving_eval {F : ℕ → Kernel} {K : Kernel}
    (h : ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop → ∀ (d : ℕ → Domain) (x : Domain),
      Tendsto d atTop (𝓝 x) → Tendsto (fun n => F (φ n) (d n)) atTop (𝓝 (K x))) :
    Tendsto F atTop (𝓝 K) := by
  refine ContinuousMap.tendsto_nhds_compactOpen.mpr fun S hS U hU hK => ?_
  by_contra hb
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hb)
  have hw (n : ℕ) : ∃ x ∈ S, F (φ n) x ∉ U := by
    by_contra! hgood
    exact hbad n (fun x hx => hgood x hx)
  choose d hd hfail using hw
  obtain ⟨x, hx, ψ, hψ, hdψ⟩ := hS.tendsto_subseq hd
  have ht := h (φ ∘ ψ) (hφ.tendsto_atTop.comp hψ.tendsto_atTop) (d ∘ ψ) x hdψ
  obtain ⟨n, hn⟩ := (ht.eventually (hU.mem_nhds (hK hx))).exists
  exact hfail (ψ n) hn

/-- Along any family of matched realizations, convergence of their DV graphs
to the graph of a continuous kernel implies convergence on every compact
subset of the open time-ordered domain. -/
theorem field_tendsto {K : Kernel} {φ : ℕ → ℕ} {ω : ℕ → Noise}
    (hφ : Tendsto φ atTop atTop)
    (hm : ∀ n, Matches (φ n) (ω n))
    (hG : Tendsto (fun n => graph (rescaled (φ n + 1) (weights (ω n)))) atTop
      (𝓝 (graph (extend K)))) :
    Tendsto (fun n => field rule (boundary.pcScales pc) (φ n) (ω n)) atTop (𝓝 K) := by
  apply tendsto_of_moving_eval
  intro ψ hψ d x hd
  exact field_eval_tendsto (φ := φ ∘ ψ) (ω := ω ∘ ψ)
    (hφ.comp hψ) (fun n => hm (ψ n)) (hG.comp hψ) hd

/-! ### Closed kernel events

For a closed set C of continuous kernels, take the graphs of matched
realizations with field in C, using all scales n ≥ m. Taking the closure
lets us apply the DV upper bound without having to make a measurable
choice of an interpolant from a graph. -/

private def tailGraphs (C : Set Kernel) (m : ℕ) : Set Graph :=
  closure {G | ∃ n ≥ m, ∃ ω : Noise, Matches n ω ∧
    field rule (boundary.pcScales pc) n ω ∈ C ∧
    G = graph (rescaled (n + 1) (weights ω))}

private theorem tailGraphs_antitone (C : Set Kernel) : Antitone (tailGraphs C) := by
  intro i j hij
  apply closure_mono
  rintro G ⟨n, hn, ω, hω, hc, hg⟩
  exact ⟨n, hij.trans hn, ω, hω, hc, hg⟩

/-- Only graphs over a continuous limiting kernel enter this inclusion. -/
private theorem mem_of_all_tails {C : Set Kernel} (hC : IsClosed C) {K : Kernel}
    (h : ∀ m, graph (extend K) ∈ tailGraphs C m) : K ∈ C := by
  have approx (m : ℕ) : ∃ n ≥ m, ∃ ω : Noise, Matches n ω ∧
      field rule (boundary.pcScales pc) n ω ∈ C ∧
      edist (graph (extend K)) (graph (rescaled (n + 1) (weights ω))) < (m : ℝ≥0∞)⁻¹ := by
    obtain ⟨G, ⟨n, hn, ω, hω, hc, rfl⟩, hd⟩ :=
      EMetric.mem_closure_iff.mp (h m) ((m : ℝ≥0∞)⁻¹) (by simp)
    exact ⟨n, hn, ω, hω, hc, hd⟩
  choose φ hφ ω hm hc hd using approx
  refine hC.mem_of_tendsto (field_tendsto (tendsto_atTop_mono hφ tendsto_id) hm ?_)
    (Eventually.of_forall hc)
  apply EMetric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [ENNReal.tendsto_inv_nat_nhds_zero.eventually (gt_mem_nhds hε)] with n hn
  rw [edist_comm]
  exact (hd n).trans hn

/-- A closed kernel event at scale n is covered, up to a null set,
by the graph event for every tail beginning at or before n. -/
private theorem sample_le {DL : Law} (dv : IN03.Source DL) {C : Set Kernel}
    (hC : IsClosed C) {n m : ℕ} (hmn : m ≤ n) :
    (laws rule (boundary.pcScales pc) Environment.iidUniform n : Measure Kernel) C ≤
      IN03.law {X | graph (rescaled (n + 1) X) ∈ tailGraphs C m} := by
  have hs := dv.sample (n + 1) (Nat.succ_pos n) (tailGraphs C m) isClosed_closure
  rw [← weights_measurePreserving.measure_preimage hs]
  have hid : (laws rule (boundary.pcScales pc) Environment.iidUniform n : Measure Kernel) C =
      (Environment.iidUniform.law : Measure Noise)
        (field rule (boundary.pcScales pc) n ⁻¹' C) := by
    unfold laws
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (field_meas _ _ _) hC.measurableSet]
  rw [hid]
  apply measure_mono_ae
  filter_upwards [ae_rescaled_eq_grid] with ω hω
  intro hc
  exact subset_closure ⟨n, hmn, ω, hω n, hc, rfl⟩

/-- DV Corollary 16.1 in the KSZ compact-open topology. The input is only
the closed-set graph limit. No lattice tightness premise is needed. -/
theorem convergence {DL : Law} (dv : IN03.Source DL) :
    Tendsto (laws rule (boundary.pcScales pc) Environment.iidUniform) atTop (𝓝 DL) := by
  apply tendsto_of_forall_isClosed_limsup_le'
  intro C hC
  let A (m : ℕ) := {K : Kernel | graph (extend K) ∈ tailGraphs C m}
  have hA : Antitone A := fun _ _ hij _ h => tailGraphs_antitone C hij h
  have ht := tendsto_measure_iInter_atTop (μ := (DL : Measure Kernel)) (s := A)
    (fun m => dv.limit _ isClosed_closure) hA ⟨0, measure_ne_top _ _⟩
  -- At the limit we can intersect the tails by continuity from above.
  have hsub : (⋂ m, A m) ⊆ C :=
    fun K h => mem_of_all_tails (K := K) hC (fun m => mem_iInter.mp h m)
  refine le_trans (ge_of_tendsto ht ?_) (measure_mono hsub)
  refine Eventually.of_forall fun m => ?_
  -- DV indexes by the physical scale N, while KSZ uses n = N - 1.
  let p (n : ℕ) := IN03.law {X | graph (rescaled n X) ∈ tailGraphs C m}
  refine le_trans ?_ (dv.upper (tailGraphs C m) isClosed_closure)
  refine le_trans ?_ ((tendsto_add_atTop_nat 1).limsup_comp_le_limsup (u := p))
  refine limsup_le_limsup ?_
  filter_upwards [eventually_ge_atTop m] with n hn
  exact sample_le dv hC hn

/-- The witness required by the existing stationary adjoint argument. -/
theorem symmetricModelLimit {DL : Law} (dv : IN03.Source DL) : SymmetricModelLimit DL :=
  ⟨boundary, rule, Environment.iidUniform, pc, symmetric, convergence dv⟩

/-- Specialize to the single reference law chosen in REF-01. -/
theorem reference {A : IN02.SheetLaw} (dov : IN02.Source A)
    (dv : IN03.Source (REF01.DL dov)) : SymmetricModelLimit (REF01.DL dov) :=
  symmetricModelLimit dv

end KSZ.Work.REF05

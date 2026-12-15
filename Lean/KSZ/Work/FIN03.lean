import KSZ.Work.FIN01
import KSZ.Work.FIN02

/-!
# Finite-source interpolation (§§1.2 and 3.1)

Compare a vertex with the exact finite maximum at that vertex first. On
compact sets of kernels a single modulus controls the variation of these
maxima across every interpolation stencil. We only interpolate values of
the finite-source output, without interchanging interpolation and maximum.
-/

open MeasureTheory Filter Topology Set KSZ.Model KSZ.Model.FiniteSources
open KSZ.Work.FIN01 KSZ.Work.FIN01.Input
noncomputable section
namespace KSZ.Work.FIN03

section Vertex

variable {I : Type} [Fintype I] [Nonempty I] {b : Boundary} {r : Rule} {γ : ℝ} {ω : Noise}

/-- Maximum over the original labels. We use it only at targets reachable
from every start, so no infeasible interpolation value contributes. -/
def vertexMax (d : Input I) (r : Rule) (c : Scales) (n : ℕ) (ω : Noise) (l z : ℤ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i =>
    (d.scaled c n).2.2 i + grid r c n ω d.layer (d.site i) l z

private theorem vertexMax_eq (d : Input I) (r : Rule) (c : Scales) (n : ℕ) (ω : Noise)
    {l z : ℤ} (hr : d.Reaches l z) (hs : (eligible d.sites (l-d.layer).toNat z).Nonempty) :
    vertexMax d r c n ω l z =
      (best r ω d.layer d.sites d.initial (l-d.layer).toNat z hs - plane c l z) / vertical c n := by
  let f := fun j : ℤ => height r ω (j,d.layer-j) (l-d.layer).toNat (z-j).toNat
  let g := fun i => d.raw i + f (d.site i)
  have hv : 0 < vertical c n := mul_pos c.ha (Real.rpow_pos_of_pos (by unfold N; positivity) _)
  have hbest : best r ω d.layer d.sites d.initial (l-d.layer).toNat z hs =
      Finset.univ.sup' Finset.univ_nonempty g := by
    simp only [best, d.eligible_eq hr]
    exact d.max_labels f
  rw [vertexMax,hbest]
  refine le_antisymm (Finset.sup'_le _ _ fun i hi => ?_) ?_
  · rw [← d.score r c n ω hr i]
    exact div_le_div_of_nonneg_right (sub_le_sub (Finset.le_sup' g hi) le_rfl) hv.le
  · obtain ⟨i,hi,hi'⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty : (Finset.univ : Finset I).Nonempty) g
    rw [hi']
    exact (d.score r c n ω hr i).le.trans (Finset.le_sup'
      (fun k => (d.scaled c n).2.2 k + grid r c n ω d.layer (d.site k) l z) hi)

/-- Scale a supplied height estimate at a reachable target, with the
same deterministic plane at the endpoint of every competing score. -/
theorem vertex_error_of_bound (d : Input I) (pc : b.PC r) (hg : Rate b r γ)
    (hm : Marks b r ω) (c : Scales) (n : ℕ) {l z : ℤ} (hr : d.Reaches l z)
    (hs : (eligible d.sites (l-d.layer).toNat z).Nonempty)
    (he : let err := Real.log (evolve b r γ ω d.layer d.sites d.initial (l-d.layer).toNat z) / γ -
        best r ω d.layer d.sites d.initial (l-d.layer).toNat z hs
      0 ≤ err ∧ err ≤ Real.log (Fintype.card I : ℝ) / γ) :
    let err := d.vertex b r γ c n ω l z - vertexMax d r c n ω l z
    0 ≤ err ∧ err ≤ (Real.log (Fintype.card I : ℝ) / γ) / vertical c n := by
  have hv : 0 < vertical c n := mul_pos c.ha (Real.rpow_pos_of_pos (by unfold N; positivity) _)
  dsimp only
  rw [d.vertex_eq pc hg hm c n hr, vertexMax_eq d r c n ω hr hs, ← sub_div, sub_sub_sub_cancel_right]
  exact ⟨div_nonneg he.1 hv.le, div_le_div_of_nonneg_right he.2 hv.le⟩

/-- Pointwise version for any rate, allowing collisions among the labels. -/
theorem vertex_error (d : Input I) (pc : b.PC r) (hg : Rate b r γ)
    (hv : Gradients b r ω) (hm : Marks b r ω) (c : Scales) (n : ℕ) {l z : ℤ}
    (hr : d.Reaches l z) :
    let err := d.vertex b r γ c n ω l z - vertexMax d r c n ω l z
    0 ≤ err ∧ err ≤ (Real.log (Fintype.card I : ℝ) / γ) / vertical c n := by
  have hs : (eligible d.sites (l-d.layer).toNat z).Nonempty := by
    rw [d.eligible_eq hr]
    exact d.sites_nonempty
  obtain ⟨hlo,hhi⟩ := height_error pc hg hv hm d.layer d.sites d.initial _ z hs
  have hp : 0 < ((eligible d.sites (l-d.layer).toNat z).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hs
  apply vertex_error_of_bound d pc hg hm c n hr hs
  exact ⟨hlo,hhi.trans (div_le_div_of_nonneg_right
    (Real.log_le_log hp (by exact_mod_cast d.eligible_card (l-d.layer).toNat z)) hg.pos.le)⟩

end Vertex
variable {b : Boundary} {r : Rule} {γ : ℝ} {ω : Noise} {c : Scales} {s : ℝ}
variable {I : Type} [Fintype I] [Nonempty I]

/-! ### A uniform modulus on each compact terminal window -/

private theorem modulus_aux {X Y : Type} [UniformSpace X] [T0Space X]
    [IsCountablyGenerated (uniformity X)] [MetricSpace Y]
    {A : Set X} {D : Set Y} (hA : IsCompact A) (hD : IsCompact D)
    {f : X × Y → ℝ} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ A, ∀ p ∈ D, ∀ q : Y, dist p q < δ →
      |f (a,q) - f (a,p)| < ε := by
  let _ := UniformSpace.metricSpace X
  have hu := (hA.prod hD).uniformContinuousAt_of_continuousAt f
    (fun _ _ => hf.continuousAt) (Metric.dist_mem_uniformity hε)
  obtain ⟨δ,hδ,h⟩ := Metric.mem_uniformity_dist.mp hu
  refine ⟨δ,hδ,?_⟩
  intro a ha p hp q hq
  have hd : dist (a,p) (a,q) < δ := by
    rw [Prod.dist_eq, dist_self]
    exact max_lt hδ hq
  rw [abs_sub_comm, ← Real.dist_eq]
  exact h hd ⟨ha,hp⟩

/-- The second target may be outside the compact window, as happens for
interpolation at points on its boundary. -/
theorem modulus {S : Set Kernel} (hS : IsCompact S)
    {A : Set (FIN02.Data I)} (hA : IsCompact A)
    {D : Set (Future s)} (hD : IsCompact D) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ K ∈ S, ∀ a ∈ A, ∀ p ∈ D, ∀ q : Future s, dist p q < δ →
      |FIN02.value K a q - FIN02.value K a p| < ε := by
  obtain ⟨δ,hδ,h⟩ := modulus_aux (hS.prod hA) hD (FIN02.value_cont s) hε
  exact ⟨δ,hδ,fun K hK a ha => h (K,a) ⟨hK,ha⟩⟩

private theorem lin_error {f : ℤ → ℝ} {x y ε : ℝ}
    (h : ∀ i : ℤ, |(i:ℝ) - x| ≤ 1 → |f i - y| ≤ ε) : |lin f x - y| ≤ ε := by
  have hl := Int.floor_le x
  have hu := Int.lt_floor_add_one x
  obtain ⟨a,b⟩ := abs_le.mp (h ⌊x⌋ (by rw [abs_le]; constructor <;> linarith))
  obtain ⟨d,e⟩ := abs_le.mp (h (⌊x⌋+1) (by push_cast; rw [abs_le]; constructor <;> linarith))
  have hp := sub_nonneg.mpr hl
  have hn : 0 ≤ 1 - (x - (⌊x⌋:ℝ)) := by linarith
  unfold lin
  apply abs_le.mpr
  constructor
  · linarith only [mul_le_mul_of_nonneg_left a hn, mul_le_mul_of_nonneg_left d hp]
  · linarith only [mul_le_mul_of_nonneg_left b hn, mul_le_mul_of_nonneg_left e hp]

private theorem n_top : Tendsto N atTop atTop :=
  tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop

theorem log_error_zero (c : Scales) (γ : ℝ) (m : ℕ) :
    Tendsto (fun n => (Real.log (m:ℝ) / γ) / vertical c n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop c.ha
    ((tendsto_rpow_atTop (show (0:ℝ) < 1/3 by norm_num)).comp n_top))

private theorem near_vertex {v x a : ℝ} (hv : 0 < v) (ha : |a - v*x| ≤ 1) :
    |a / v - x| ≤ 1 / v := by
  rw [div_sub' hv.ne', abs_div, abs_of_pos hv]
  exact div_le_div_of_nonneg_right ha hv.le

/-- All neighboring targets remain in the future, the cap in FIN02 is
inactive there, and the moving spatial grid is close in physical coordinates. -/
private theorem stencil (c : Scales) {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 s))
    {D : Set (Future s)} (hD : IsCompact D) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ p ∈ D, ∀ l z : ℤ, |(l:ℝ) - N n*p.val.1| ≤ 1 →
      |(z:ℝ) - station c n l p.val.2| ≤ 1 →
      ∃ ht : s < l / N n, u n ≤ (s + l / N n)/2 ∧
        dist p (⟨(l / N n, ((z:ℝ) - c.v*l) / space c n),ht⟩ : Future s) < δ := by
  rcases D.eq_empty_or_nonempty with hd|hd
  · simp [hd]
  obtain ⟨q,_,hq⟩ := hD.exists_isMinOn hd
    (show Continuous (fun p : Future s => p.val.1) by fun_prop).continuousOn
  let η := (q.val.1-s)/4
  have hη : 0 < η := by unfold η; linarith [q.property]
  have hs : Tendsto (space c) atTop atTop := Tendsto.const_mul_atTop c.hb
    ((tendsto_rpow_atTop (show (0:ℝ) < 2/3 by norm_num)).comp n_top)
  have ht : Tendsto (fun n => 1 / N n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop n_top
  have hx : Tendsto (fun n => 1 / space c n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hs
  filter_upwards [ht.eventually_lt_const (lt_min hδ hη), hx.eventually_lt_const hδ,
    hu.eventually_lt_const (show s < s+η by linarith)] with n hn hs' hu' p hp l z hl hz
  have hn' : 0 < N n := by unfold N; positivity
  have hsp : 0 < space c n := mul_pos c.hb (Real.rpow_pos_of_pos hn' _)
  have h₁ := (near_vertex hn' hl).trans_lt hn
  have h₂ : |((z:ℝ) - c.v*l) / space c n - p.val.2| < δ := by
    apply lt_of_le_of_lt (near_vertex hsp _) hs'
    rwa [sub_sub]
  have hq' : q.val.1 ≤ p.val.1 := hq hp
  have he := (abs_lt.mp (lt_of_lt_of_le h₁ (min_le_right _ _))).1
  have ht' : s < (l:ℝ) / N n := by unfold η at *; linarith
  refine ⟨ht', by unfold η at *; linarith, ?_⟩
  rw [dist_comm, Subtype.dist_eq, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
  exact ⟨h₁.trans_le (min_le_left _ _),h₂⟩

/-! ### Simultaneous comparison -/

/-- The vertex estimates hold for every finite input on the same sample. -/
def VertexControl (b : Boundary) (r : Rule) (γ : ℝ) (ω : Noise) : Prop :=
  ∀ {I : Type} [Fintype I] [Nonempty I] (d : Input I) (c : Scales) (n : ℕ)
      {l z : ℤ}, d.Reaches l z →
    let err := d.vertex b r γ c n ω l z - vertexMax d r c n ω l z
    0 ≤ err ∧ err ≤ (Real.log (Fintype.card I : ℝ) / γ) / vertical c n

/-- Apply the simultaneous height estimate, even when labels merge. -/
theorem exists_control (pc : b.PC r) (e : Environment) :
    ∃ γ, Rate b r γ ∧ ∀ᵐ ω ∂(e.law : Measure Noise), VertexControl b r γ ω := by
  obtain ⟨γ,hg,he⟩ := height_error_ae pc e
  refine ⟨γ,hg,?_⟩
  filter_upwards [he, marks_ae b r e pc] with ω hω hm
  intro I _ _ d c n l z hr
  have hs : (eligible d.sites (l-d.layer).toNat z).Nonempty := by
    rw [d.eligible_eq hr]
    exact d.sites_nonempty
  exact vertex_error_of_bound d pc hg hm c n hr hs
    (hω d.layer d.sites d.initial _ z hs _ (d.eligible_card _ _)).2

/-- Any fixed admissible rate, including one already chosen for the model. -/
theorem control_ae (pc : b.PC r) (hg : Rate b r γ) (e : Environment) :
    ∀ᵐ ω ∂(e.law : Measure Noise), VertexControl b r γ ω := by
  filter_upwards [valid_of_PC b r e pc, marks_ae b r e pc] with ω hv hm
  intro I _ _ d c n l z hr
  exact vertex_error d pc hg hv hm c n hr

private theorem value_vertex (d : Input I) (c : Scales) (r : Rule) (n : ℕ) (ω : Noise)
    {l z : ℤ} (ht : s < l / N n) (h : (d.scaled c n).1 ≤ (s + l / N n)/2) :
    FIN02.value (field r c n ω) (d.scaled c n)
      (⟨(l / N n, ((z:ℝ) - c.v*l) / space c n),ht⟩ : Future s) =
      vertexMax d r c n ω l z := by
  rw [FIN02.exact_value _ _ _ h]
  unfold FIN02.actual vertexMax
  refine Finset.sup'_congr _ rfl fun i _ => ?_
  exact congrArg ((d.scaled c n).2.2 i + ·) (at_grid r c n ω d.layer (d.site i) l z)

/-- Uniformly over a compact set of kernels, all vertices in the stencil
are evaluated at true source and target coordinates. -/
private theorem neighbor_error (r : Rule) {S : Set Kernel} (hS : IsCompact S)
    {d : ℕ → Input I} {x a : I → ℝ}
    (hd : Tendsto (fun n => (d n).scaled c n) atTop (𝓝 (s,x,a)))
    {D : Set (Future s)} (hD : IsCompact D) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ ω, field r c n ω ∈ S → ∀ p ∈ D, ∀ l z : ℤ,
      |(l:ℝ) - N n*p.val.1| ≤ 1 → |(z:ℝ) - station c n l p.val.2| ≤ 1 →
      |vertexMax (d n) r c n ω l z -
        FIN02.value (field r c n ω) ((d n).scaled c n) p| < ε := by
  obtain ⟨δ,hδ,hm⟩ := modulus hS hd.isCompact_insert_range hD hε
  have hu : Tendsto (fun n => ((d n).scaled c n).1) atTop (𝓝 s) :=
    (continuous_fst.tendsto _).comp hd
  filter_upwards [stencil c hu hD hδ] with n hn ω hω p hp l z hl hz
  obtain ⟨ht,ha,hq⟩ := hn p hp l z hl hz
  rw [← value_vertex (d n) c r n ω ht ha]
  exact hm _ hω _ (mem_insert_of_mem _ ⟨n,rfl⟩) p hp _ hq

private theorem output_error (d : Input I) (c : Scales) (n : ℕ)
    (hw : VertexControl b r γ ω) (p : Future s) {ε : ℝ} (he : 0 < ε)
    (hlog : Real.log (Fintype.card I : ℝ) / γ / vertical c n < ε/3)
    (hr : ∀ l z : ℤ, |(l:ℝ) - N n*p.val.1| ≤ 1 →
      |(z:ℝ) - station c n l p.val.2| ≤ 1 → d.Reaches l z)
    (hm : ∀ l z : ℤ, |(l:ℝ) - N n*p.val.1| ≤ 1 →
      |(z:ℝ) - station c n l p.val.2| ≤ 1 →
      |vertexMax d r c n ω l z - FIN02.value (field r c n ω) (d.scaled c n) p| < ε/3) :
    |d.output b r γ c n s ω p - FIN02.value (field r c n ω) (d.scaled c n) p| < ε := by
  refine lt_of_le_of_lt ?_ (show ε/3 + ε/3 < ε by linarith)
  simp only [output, ContinuousMap.coe_mk]
  refine lin_error fun l hu => lin_error fun z hz => ?_
  have hv := hw d c n (hr l z hu hz)
  refine (abs_sub_le _ (vertexMax d r c n ω l z) _).trans (add_le_add ?_ ?_)
  · rw [abs_of_nonneg hv.1]
    exact hv.2.trans hlog.le
  · exact (hm l z hu hz).le

variable {J : Type} [Finite J] {ι : J → Type} [∀ j, Fintype (ι j)] [∀ j, Nonempty (ι j)]
  {d : ℕ → ∀ j, Input (ι j)} {t : J → ℝ} {x a : ∀ j, ι j → ℝ}

/-- Uniform deterministic estimate for the whole family. The sample can vary
with n. The comparison uses the very same interpolated kernel in every term. -/
theorem uniform_error (b : Boundary) (r : Rule) (γ : ℝ)
    (hd : Converges c d t x a) {S : Set Kernel} (hS : IsCompact S)
    (D : ∀ j, Set (Future (t j))) (hD : ∀ j, IsCompact (D j)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ ω, VertexControl b r γ ω → field r c n ω ∈ S →
      ∀ j, ∀ p ∈ D j,
        |(d n j).output b r γ c n (t j) ω p -
          FIN02.value (field r c n ω) ((d n j).scaled c n) p| < ε := by
  have he : 0 < ε/3 := by positivity
  have hnear := eventually_all.mpr fun j =>
    neighbor_error r hS (d := fun n => d n j) (tendsto_pi_nhds.mp hd j) (hD j) he
  have hlog := eventually_all.mpr fun j =>
    (log_error_zero c γ (Fintype.card (ι j))).eventually_lt_const he
  filter_upwards [hd.reaches D hD, hnear, hlog] with n hr hn hl ω hω hK j p hp
  exact output_error (d n j) c n hω p hε (hl j) (hr j p hp) (hn j ω hK p hp)

/-- The estimate holds off one null set, for all large scales and all
profiles. In particular its threshold does not depend on the noise. -/
theorem comparison_ae (pc : b.PC r) (hg : Rate b r γ) (e : Environment)
    (hd : Converges c d t x a) {S : Set Kernel} (hS : IsCompact S)
    (D : ∀ j, Set (Future (t j))) (hD : ∀ j, IsCompact (D j)) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ᵐ ω ∂(e.law : Measure Noise), ∀ n ≥ n₀, field r c n ω ∈ S →
      ∀ j, ∀ p ∈ D j, ∃ ht : ((d n j).scaled c n).1 < p.val.1,
        |(d n j).output b r γ c n (t j) ω p -
          FIN02.actual (field r c n ω) ((d n j).scaled c n) p ht| < ε := by
  have hb := eventually_all.mpr fun j => FIN02.below
    (u := fun n => ((d n j).scaled c n).1) ((continuous_fst.tendsto _).comp (tendsto_pi_nhds.mp hd j)) (hD j)
  obtain ⟨n₀,hn⟩ := eventually_atTop.mp ((uniform_error b r γ hd hS D hD hε).and hb)
  refine ⟨n₀,?_⟩
  filter_upwards [control_ae pc hg e] with ω hω n hN hK j p hp
  have hu := (hn n hN).1 ω hω hK j p hp
  rw [FIN02.exact_value _ _ p ((hn n hN).2 j p hp)] at hu
  exact ⟨_,hu⟩

end KSZ.Work.FIN03

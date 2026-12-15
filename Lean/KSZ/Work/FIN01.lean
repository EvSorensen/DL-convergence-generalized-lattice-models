import KSZ.FiniteSources
import KSZ.Round

/-!
# Finite inputs in a common environment (Theorem 1.1, §3.1)

In exponential coordinates a missing parent has value zero. The measurable
update below agrees with the supremum over supporting forms at every good
mark, including when the ratio is outside the supported interval. All
families of initial data use a single realization of the lattice noise.
-/
open MeasureTheory Filter Topology Set
noncomputable section
namespace KSZ.Work.FIN01
open Model Model.FiniteSources

variable {b : Boundary} {r : Rule} {γ u : ℝ}

/-- Outside the supported interval every competing form is dominated
by an axis form. This does not require finite endpoints. -/
private theorem outside (h : b.PC r) (hg : Rate b r γ) (hu : GoodMark b r u)
    {v : ℝ} (hv : v ∉ b.I) {c d : ℝ} (hm : Minor b r γ u c d) :
    c + d * Real.exp (γ*v) ≤ Real.exp (γ*r.a u) ∨
    c + d * Real.exp (γ*v) ≤ Real.exp (γ*r.b u) * Real.exp (γ*v) := by
  have mono {w z : ℝ} (hw : w ≤ z) : Real.exp (γ*w) ≤ Real.exp (γ*z) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hw hg.pos.le)
  have he := Real.exp_pos (γ*v)
  by_cases lo : ∀ w ∈ b.I, v ≤ w
  · left
    refine (Minor.from_bulk hg.pos hu.a hu.d
      (add_nonneg hm.west (mul_nonneg hm.south he.le)) (le_refl 0) ?_).left
    intro w hw
    rw [zero_mul,add_zero]
    exact (add_le_add_right (mul_le_mul_of_nonneg_left (mono (lo w hw)) hm.south) c).trans
      (hm.bulk w hw)
  · push Not at lo
    obtain ⟨z,hz,hzv⟩ := lo
    have hi (w : ℝ) (hw : w ∈ b.I) : w ≤ v :=
      le_of_not_gt fun hvw => hv (h.interval.out hz hw ⟨hzv.le,hvw.le⟩)
    right
    have hd : 0 ≤ c / Real.exp (γ*v) + d :=
      add_nonneg (div_nonneg hm.west he.le) hm.south
    have ha : Minor b r γ u 0 (c / Real.exp (γ*v) + d) := by
      refine Minor.from_bulk hg.pos hu.a hu.d le_rfl hd ?_
      intro w hw
      rw [zero_add,add_mul]
      refine le_trans (add_le_add_left ?_ _) (hm.bulk w hw)
      exact (mul_le_mul_of_nonneg_left (mono (hi w hw)) (div_nonneg hm.west he.le)).trans_eq
        (div_mul_cancel₀ _ he.ne')
    have hh := mul_le_mul_of_nonneg_right ha.right he.le
    rwa [add_mul,div_mul_cancel₀ _ he.ne'] at hh

open Classical in
def step (b : Boundary) (r : Rule) (γ u x y : ℝ) : ℝ :=
  let a := Real.log x / γ
  let d := Real.log y / γ
  if 0 < x ∧ 0 < y ∧ d-a ∈ b.I then Real.exp (γ * (a + r.θ u (d-a)))
  else max (x * Real.exp (γ*r.a u)) (y * Real.exp (γ*r.b u))

theorem step_meas {Ω : Type*} [MeasurableSpace Ω] (h : b.PC r) (γ : ℝ)
    {U X Y : Ω → ℝ} (hu : Measurable U) (hx : Measurable X) (hy : Measurable Y) :
    Measurable (fun ω => step b r γ (U ω) (X ω) (Y ω)) := by
  classical
  have ha := hx.log.div_const γ
  have hd := (hy.log.div_const γ).sub ha
  refine Measurable.ite ((measurableSet_lt (measurable_const (a := (0:ℝ))) hx).inter
    ((measurableSet_lt (measurable_const (a := (0:ℝ))) hy).inter (hd h.interval.measurableSet))) ?_ ?_
  · exact (measurable_const.mul (ha.add (r.hθ.comp (hu.prodMk hd)))).exp
  · exact (hx.mul (measurable_const.mul (r.ha.comp hu)).exp).max
      (hy.mul (measurable_const.mul (r.hb.comp hu)).exp)

theorem step_eq (h : b.PC r) (hg : Rate b r γ) (hu : GoodMark b r u)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    step b r γ u x y = update b r γ u x y := by
  rcases hx.eq_or_lt with hh|hx
  · subst x
    simp [step,update_south hu hg hy,max_eq_right (mul_nonneg hy (Real.exp_pos _).le)]
  rcases hy.eq_or_lt with hh|hy
  · subst y
    simp [step,update_west hu hg hx.le,max_eq_left (mul_nonneg hx.le (Real.exp_pos _).le)]
  let a := Real.log x / γ
  let z := Real.log y / γ
  have ha : Real.exp (γ*a) = x := by
    rw [show γ*a = Real.log x from mul_div_cancel₀ _ hg.pos.ne',Real.exp_log hx]
  have hz : Real.exp (γ*z) = y := by
    rw [show γ*z = Real.log y from mul_div_cancel₀ _ hg.pos.ne',Real.exp_log hy]
  by_cases hv : z-a ∈ b.I
  · have he := update_bulk hu h hg (x := a) (y := z) hv
    rw [ha,hz] at he
    simp only [step,hx,hy,true_and,show Real.log y / γ - Real.log x / γ ∈ b.I from hv,ite_true]
    exact he.symm
  have he : Real.exp (γ*(z-a)) * x = y := by rw [mul_sub,Real.exp_sub,ha,hz,div_mul_cancel₀ _ hx.ne']
  simp only [step,hx,hy,true_and,show Real.log y / γ - Real.log x / γ ∉ b.I from hv,ite_false]
  symm
  apply update_eq
  constructor
  · intro c d hm
    rcases outside h hg hu hv hm with hw|hs
    · have hh := mul_le_mul_of_nonneg_right hw hx.le
      rw [add_mul,mul_assoc d,he] at hh
      exact le_max_of_le_left (by linarith)
    · have hh := mul_le_mul_of_nonneg_right hs hx.le
      rw [add_mul,mul_assoc d,he,mul_assoc,he] at hh
      exact le_max_of_le_right (by linarith)
  · rcases le_total (x * Real.exp (γ*r.a u)) (y * Real.exp (γ*r.b u)) with h'|h'
    · exact ⟨_,_,hu.axisB hg,by rw [max_eq_right h']; ring⟩
    · exact ⟨_,_,hu.axisA hg,by rw [max_eq_left h']; ring⟩

/-- Unscaled initial data. Labels need not give distinct stations. -/
structure Input (I : Type) where
  layer : ℤ
  site : I → ℤ
  raw : I → ℝ

def plane (c : Scales) (k i : ℤ) : ℝ :=
  c.mx * i + c.my * ((k-i : ℤ) : ℝ)

namespace Input
variable {I : Type} (d : Input I)

/-- Limit data have precisely the product type used for finite maxima.
The scale index n corresponds to N = n+1. -/
def scaled (c : Scales) (n : ℕ) : ℝ × (I → ℝ) × (I → ℝ) :=
  (d.layer / N n, fun i => ((d.site i : ℝ) - c.v * d.layer) / space c n,
    fun i => (d.raw i - plane c d.layer (d.site i)) / vertical c n)

variable [Fintype I]

def sites : Finset ℤ := Finset.univ.image d.site

def labels (j : ℤ) : Finset I := Finset.univ.filter fun i => d.site i = j

/-- The value on an empty fiber is never read by the evolution. -/
def initial (j : ℤ) : ℝ :=
  if h : (d.labels j).Nonempty then (d.labels j).sup' h d.raw else 0

theorem mem_sites (i : I) : d.site i ∈ d.sites :=
  Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

theorem sites_nonempty [Nonempty I] : d.sites.Nonempty :=
  ⟨_,d.mem_sites (Classical.arbitrary I)⟩

theorem initial_ge (i : I) : d.raw i ≤ d.initial (d.site i) := by
  have hi : i ∈ d.labels (d.site i) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  rw [initial,dite_eq_left (show (d.labels (d.site i)).Nonempty from ⟨i,hi⟩)]
  exact Finset.le_sup' d.raw hi

theorem initial_attained {j : ℤ} (hj : j ∈ d.sites) :
    ∃ i, d.site i = j ∧ d.initial j = d.raw i := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
  have hs : (d.labels (d.site i)).Nonempty :=
    ⟨i,Finset.mem_filter.mpr ⟨hi,rfl⟩⟩
  obtain ⟨z,hz,he⟩ := Finset.exists_mem_eq_sup' hs d.raw
  exact ⟨z,(Finset.mem_filter.mp hz).2,by rw [initial,dite_eq_left hs,he]⟩

theorem eligible_card (t : ℕ) (j : ℤ) :
    (eligible d.sites t j).card ≤ Fintype.card I :=
  (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans_eq (Finset.card_univ))

/-- A pointwise measurable version of the exponential recursion. Only
the initial support is read. An absent label contributes weight zero. -/
def mass (b : Boundary) (r : Rule) (γ : ℝ) (ω : Noise) : ℕ → ℤ → ℝ
  | 0, j => if j ∈ d.sites then Real.exp (γ * d.initial j) else 0
  | t+1, j =>
    step b r γ (ω (j,d.layer + (↑(t+1 : ℕ) : ℤ) - j))
      (mass b r γ ω t (j-1)) (mass b r γ ω t j)

theorem mass_meas (h : b.PC r) (γ : ℝ) (t : ℕ) (j : ℤ) :
    Measurable (fun ω => d.mass b r γ ω t j) := by
  induction t generalizing j with
  | zero => simp only [mass]; exact measurable_const
  | succ t ih =>
    simp only [mass]
    exact step_meas h γ (measurable_pi_apply _) (ih _) (ih _)

theorem mass_eq (h : b.PC r) (hg : Rate b r γ) {ω : Noise} (hm : Marks b r ω)
    (t : ℕ) (j : ℤ) :
    d.mass b r γ ω t j = evolve b r γ ω d.layer d.sites d.initial t j := by
  induction t generalizing j with
  | zero => simp only [mass,evolve]
  | succ t ih =>
    rw [mass,ih,ih,evolve]
    exact step_eq h hg (hm.good _) (evolve_nonneg _ _ _ _ _ _ _ _ _)
      (evolve_nonneg _ _ _ _ _ _ _ _ _)

/-- The real zero placeholder is used only for interpolation outside
the reachable region. It is never fed back into the height recursion. -/
def vertex (b : Boundary) (r : Rule) (γ : ℝ) (c : Scales) (n : ℕ) (ω : Noise)
    (l j : ℤ) : ℝ :=
  if d.layer ≤ l ∧ (eligible d.sites (l-d.layer).toNat j).Nonempty then
    (Real.log (d.mass b r γ ω (l-d.layer).toNat j) / γ - plane c l j) / vertical c n
  else 0

theorem vertex_meas (h : b.PC r) (γ : ℝ) (c : Scales) (n : ℕ) (l j : ℤ) :
    Measurable (fun ω => d.vertex b r γ c n ω l j) := by
  unfold vertex
  split
  · exact (((d.mass_meas h γ _ _).log.div_const γ).sub measurable_const).div_const _
  · exact measurable_const

/-- The time-space window on which the limiting output is defined. -/
abbrev Future (s : ℝ) := {p : ℝ × ℝ // s < p.1}

instance (s : ℝ) : LocallyCompactSpace (Future s) :=
  IsOpen.locallyCompactSpace (isOpen_lt continuous_const continuous_fst)

abbrev Output (s : ℝ) := C(Future s, ℝ)

scoped instance (s : ℝ) : MeasurableSpace (Output s) := borel (Output s)
scoped instance (s : ℝ) : BorelSpace (Output s) := ⟨rfl⟩

/-- Restrict to any fixed open half-plane. Eventually each compact part
of the half-plane after the limiting start uses only feasible vertices. -/
def output (b : Boundary) (r : Rule) (γ : ℝ) (c : Scales) (n : ℕ) (s : ℝ)
    (ω : Noise) : Output s :=
  ⟨fun p => lin (fun l => lin (d.vertex b r γ c n ω l) (station c n l p.val.2))
     (N n * p.val.1), by
    refine lin_cont (fun l => ?_) (continuous_const.mul continuous_subtype_val.fst)
    exact lin_cont (fun _ => continuous_const)
      (continuous_const.add (continuous_const.mul continuous_subtype_val.snd))⟩

theorem output_meas (h : b.PC r) (γ : ℝ) (c : Scales) (n : ℕ) (s : ℝ) :
    Measurable (d.output b r γ c n s) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro p
  exact lin_meas (fun l => lin_meas (fun j => d.vertex_meas h γ c n l j)
    (station c n l p.val.2)) (N n * p.val.1)

/-- Restriction to a compact terminal window, with its Borel law. -/
theorem window_meas (h : b.PC r) (γ : ℝ) (c : Scales) (n : ℕ)
    {s : ℝ} (D : Set (Future s)) (hD : IsCompact D) :
    @Measurable Noise C(↥D, ℝ) _ (borel _)
      (fun ω => (d.output b r γ c n s ω).comp (⟨Subtype.val, continuous_subtype_val⟩ : C(↥D, Future s))) := by
  let _ : CompactSpace ↥D := isCompact_iff_compactSpace.mp hD
  let _ : MeasurableSpace C(↥D, ℝ) := borel _
  let _ : BorelSpace C(↥D, ℝ) := ⟨rfl⟩
  apply ContinuousMap.measurable_iff_eval.mpr
  intro p
  exact (ContinuousMap.measurable_eval p.val).comp (d.output_meas h γ c n s)

theorem output_at (b : Boundary) (r : Rule) (γ : ℝ) (c : Scales) (n : ℕ) (s : ℝ)
    (ω : Noise) (l j : ℤ) (hl : s < l / N n) :
    d.output b r γ c n s ω ⟨(l / N n, ((j:ℝ)-c.v*l)/space c n),hl⟩ =
      d.vertex b r γ c n ω l j := by
  have hn : 0 < N n := by unfold N; positivity
  have hs : 0 < space c n := mul_pos c.hb (Real.rpow_pos_of_pos hn _)
  simp only [output,ContinuousMap.coe_mk,mul_div_cancel₀ _ hn.ne',lin_at]
  rw [station,mul_div_cancel₀ _ hs.ne',add_sub_cancel,lin_at]

/-- All labels can reach a target vertex. -/
def Reaches (l j : ℤ) : Prop :=
  d.layer < l ∧ ∀ i, d.site i ≤ j ∧ d.layer - d.site i ≤ l - j

theorem eligible_eq {l j : ℤ} (h : d.Reaches l j) :
    eligible d.sites (l-d.layer).toNat j = d.sites := by
  apply Finset.filter_true_of_mem
  intro i hi
  obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨h₁,h₂⟩ := h.2 z
  omega

theorem vertex_eq [Nonempty I] (h : b.PC r) (hg : Rate b r γ) {ω : Noise}
    (hm : Marks b r ω) (c : Scales) (n : ℕ) {l j : ℤ} (hr : d.Reaches l j) :
    d.vertex b r γ c n ω l j =
      (Real.log (evolve b r γ ω d.layer d.sites d.initial (l-d.layer).toNat j) / γ -
        plane c l j) / vertical c n := by
  have he : (eligible d.sites (l-d.layer).toNat j).Nonempty := by
    rw [d.eligible_eq hr]
    exact d.sites_nonempty
  rw [vertex,ite_eq_left ⟨hr.1.le,he⟩,d.mass_eq h hg hm]

/-- Rewrite the discrete optimum over occupied stations as an optimum
over the original labels, including ties on the discrete lattice. -/
theorem max_labels [Nonempty I] (f : ℤ → ℝ) :
    d.sites.sup' d.sites_nonempty (fun j => d.initial j + f j) =
      Finset.univ.sup' Finset.univ_nonempty (fun i => d.raw i + f (d.site i)) := by
  refine le_antisymm (Finset.sup'_le _ _ fun j hj => ?_) (Finset.sup'_le _ _ fun i _ => ?_)
  · obtain ⟨i,rfl,hi⟩ := d.initial_attained hj
    rw [hi]
    exact Finset.le_sup' (fun k => d.raw k + f (d.site k)) (Finset.mem_univ i)
  · exact (add_le_add_left (d.initial_ge i) _).trans
      (Finset.le_sup' (fun j => d.initial j + f j) (d.mem_sites i))

omit [Fintype I] in
/-- Subtracting the output plane centers the start and the point
increment separately. The grid entry here is feasible. -/
theorem score (r : Rule) (c : Scales) (n : ℕ) (ω : Noise) {l j : ℤ}
    (hr : d.Reaches l j) (i : I) :
    (d.raw i + height r ω (d.site i,d.layer-d.site i) (l-d.layer).toNat (j-d.site i).toNat -
        plane c l j) / vertical c n =
      (d.scaled c n).2.2 i + grid r c n ω d.layer (d.site i) l j := by
  rw [grid,ite_eq_left (hr.2 i)]
  simp only [scaled,plane,Int.cast_sub]
  ring

end Input

open Input
variable {J : Type} {ι : J → Type} [∀ j, Fintype (ι j)]

/-- The same noise also generates the point kernel. -/
def joint (b : Boundary) (r : Rule) (γ : ℝ) (c : Scales) (n : ℕ) (s : J → ℝ)
    (d : ∀ j, Input (ι j)) (ω : Noise) : Kernel × (∀ j, Output (s j)) :=
  (field r c n ω,fun j => (d j).output b r γ c n (s j) ω)

theorem joint_meas (h : b.PC r) (γ : ℝ) (c : Scales) (n : ℕ) (s : J → ℝ)
    (d : ∀ j, Input (ι j)) : Measurable (joint b r γ c n s d) :=
  (field_meas r c n).prodMk (Measurable.of_eval fun j => (d j).output_meas h γ c n (s j))

/-- Convergence of deterministic data in the finite product topology.
No separation of limiting or prelimit sites is imposed. -/
def Converges (c : Scales) (d : ℕ → ∀ j, Input (ι j))
    (s : J → ℝ) (x a : ∀ j, ι j → ℝ) : Prop :=
  Tendsto (fun n j => (d n j).scaled c n) atTop (𝓝 (fun j => (s j,x j,a j)))

private theorem one_label {I : Type} {c : Scales} {d : ℕ → Input I}
    {s : ℝ} {x a : I → ℝ} (h : Tendsto (fun n => (d n).scaled c n) atTop (𝓝 (s,x,a)))
    {D : Set (Future s)} (hD : IsCompact D) (i : I) :
    ∀ᶠ n in atTop, ∀ p ∈ D, ∀ l j : ℤ, |(l : ℝ) - N n * p.val.1| ≤ 1 →
      |(j : ℝ) - station c n l p.val.2| ≤ 1 →
      (d n).layer < l ∧ (d n).site i ≤ j ∧ (d n).layer - (d n).site i ≤ l - j := by
  rcases D.eq_empty_or_nonempty with hd|hd
  · simp [hd]
  obtain ⟨q,_,hq⟩ := hD.exists_isMinOn hd
    (show Continuous (fun p : Future s => p.val.1) by fun_prop).continuousOn
  obtain ⟨M,hM⟩ := hD.bddAbove_image
    (show Continuous (fun p : Future s => |p.val.2|) by fun_prop).continuousOn
  have hs : Tendsto (fun n => ((d n).scaled c n).1) atTop (𝓝 s) :=
    (continuous_fst.tendsto _).comp h
  have hx : Tendsto (fun n => |((d n).scaled c n).2.1 i|) atTop (𝓝 |x i|) :=
    (((continuous_apply i).comp continuous_snd.fst).abs.tendsto _).comp h
  let δ := (q.val.1-s)/2
  have hδ : 0 < δ := half_pos (sub_pos.mpr q.property)
  let R := max (|x i|+1) M
  have hR : |x i| < R := lt_of_lt_of_le (by linarith : |x i| < |x i|+1) (le_max_left _ _)
  filter_upwards [feasible_window c hδ R, hs.eventually_lt_const
    (show s < s+δ by linarith), hx.eventually_lt_const hR] with n hf ht hu p hp l j hl hj
  have hq' : q.val.1 ≤ p.val.1 := hq hp
  refine hf ((d n).scaled c n).1 p.val.1 (((d n).scaled c n).2.1 i) p.val.2 ?_ hu.le
    ((hM ⟨p,hp,rfl⟩).trans (le_max_right _ _)) (d n).layer l ((d n).site i) j ?_ hl ?_ hj
  · unfold δ at *
    linarith
  · have hn : 0 < N n := by unfold N; positivity
    simp [scaled,mul_div_cancel₀ _ hn.ne']
  · have hn : 0 < N n := by unfold N; positivity
    have hp' : 0 < space c n := mul_pos c.hb (Real.rpow_pos_of_pos hn _)
    simp [scaled,station,mul_div_cancel₀ _ hp'.ne']

/-- Every vertex used by interpolation is eventually reachable from
every label, uniformly over the finite family and its compact windows. -/
theorem Converges.reaches [Finite J] [∀ j, Nonempty (ι j)] {c : Scales}
    {d : ℕ → ∀ j, Input (ι j)} {s : J → ℝ} {x a : ∀ j, ι j → ℝ}
    (h : Converges c d s x a) (D : ∀ j, Set (Future (s j))) (hD : ∀ j, IsCompact (D j)) :
    ∀ᶠ n in atTop, ∀ j, ∀ p ∈ D j, ∀ l z : ℤ, |(l:ℝ) - N n * p.val.1| ≤ 1 →
      |(z:ℝ) - station c n l p.val.2| ≤ 1 → (d n j).Reaches l z := by
  refine eventually_all.mpr fun j => ?_
  have hj := tendsto_pi_nhds.mp h j
  have hh := eventually_all.mpr fun i => one_label (d := fun n => d n j) hj (hD j) i
  filter_upwards [hh] with n hn p hp l z hl hz
  exact ⟨(hn (Classical.arbitrary _) p hp l z hl hz).1,fun i => (hn i p hp l z hl hz).2⟩

/-- On one probability-one event, all sufficiently fine interpolation
stencils use true, finite heights. The index threshold is deterministic. -/
theorem Converges.vertices_ae [Finite J] [∀ j, Nonempty (ι j)] {c : Scales}
    {d : ℕ → ∀ j, Input (ι j)} {s : J → ℝ} {x a : ∀ j, ι j → ℝ}
    (h : Converges c d s x a) (D : ∀ j, Set (Future (s j))) (hD : ∀ j, IsCompact (D j))
    (e : Environment) (pc : b.PC r) (hg : Rate b r γ) :
    ∃ N₀ : ℕ, ∀ᵐ ω ∂(e.law : Measure Noise), ∀ n ≥ N₀, ∀ j, ∀ p ∈ D j,
      ∀ l z : ℤ, |(l:ℝ) - N n * p.val.1| ≤ 1 → |(z:ℝ) - station c n l p.val.2| ≤ 1 →
        let w := d n j
        let m := evolve b r γ ω w.layer w.sites w.initial (l-w.layer).toNat z
        w.Reaches l z ∧ 0 < m ∧
        w.vertex b r γ c n ω l z = (Real.log m / γ - plane c l z) / vertical c n := by
  obtain ⟨N₀,hN⟩ := eventually_atTop.1 (h.reaches D hD)
  refine ⟨N₀,?_⟩
  filter_upwards [marks_ae b r e pc,valid_of_PC b r e pc] with ω hm hv n hn j p hp l z hl hz
  have hr := hN n hn j p hp l z hl hz
  refine ⟨hr,?_,(d n j).vertex_eq pc hg hm c n hr⟩
  apply (evolve_pos_iff pc hg hv hm _ _ _ _ _).mpr
  rw [(d n j).eligible_eq hr]
  exact (d n j).sites_nonempty

end KSZ.Work.FIN01

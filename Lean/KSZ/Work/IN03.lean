import KSZ.ExponentialRule
import KSZ.Limit
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The rotated exponential input

Dauvergne–Virág, arXiv:2104.08210v4, §§5–7 and Corollary 16.1.
Both endpoints use (space,time) order in this module. We construct the
induced negative-sign metric on the whole plane by taking chain maxima
and verify the universal property of Definition 5.3 with signs reversed.
The only source input is `Source DL` at the end of the file.
-/

open MeasureTheory Set Filter Topology
noncomputable section
namespace KSZ.Work.IN03

abbrev Point := ℝ × ℝ
abbrev EvenSite := {u : ℤ × ℤ // Even (u.1 + u.2)}
abbrev Weights := EvenSite → ℝ

def site (w : EvenSite) : Point := (w.val.1, w.val.2)

theorem site_injective : Function.Injective site := by
  intro u v h
  apply Subtype.ext
  simpa [site, Prod.ext_iff] using h

open Classical in
def arrival (X : Weights) (q : Point) : ℝ :=
  if h : ∃ w, site w = q then X h.choose else 0

theorem arrival_site (X : Weights) (w : EvenSite) : arrival X (site w) = X w := by
  have h : ∃ v, site v = site w := ⟨w,rfl⟩
  rw [arrival, dite_eq_left h, site_injective h.choose_spec]

def Causal (p q : Point) : Prop := |p.1 - q.1| ≤ q.2 - p.2

variable {p q r : Point} {X : Weights} {a b : ℝ}

theorem Causal.refl (p : Point) : Causal p p := by simp [Causal]

theorem Causal.time (h : Causal p q) : p.2 ≤ q.2 :=
  sub_nonneg.mp (le_trans (abs_nonneg _) h)

theorem Causal.lt (h : Causal p q) (hne : p ≠ q) : p.2 < q.2 := by
  apply lt_of_le_of_ne h.time
  intro he
  apply hne
  exact Prod.ext (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm
    (h.trans_eq (sub_eq_zero.mpr he.symm)) (abs_nonneg _)))) he

theorem Causal.trans (h : Causal p q) (h' : Causal q r) : Causal p r := by
  unfold Causal at *
  linarith [abs_sub_le p.1 q.1 r.1]

/-- A step charges only its arrival. Intermediate points need not be lattice points. -/
inductive Chain (X : Weights) (p : Point) : Point → ℝ → Prop
  | nil : Chain X p p 0
  | snoc {q r : Point} {a : ℝ} : Chain X p q a → Causal q r → q ≠ r → Chain X p r (a + arrival X r)

theorem Chain.causal (h : Chain X p q a) : Causal p q := by
  induction h with
  | nil => exact .refl _
  | snoc _ e _ ih => exact ih.trans e

theorem Chain.append (h : Chain X p q a) (k : Chain X q r b) :
    Chain X p r (a + b) := by
  induction k with
  | nil => simpa using h
  | snoc _ e ne ih => rw [← add_assoc]; exact ih.snoc e ne

/-- The causal diamond contains only finitely many sites. -/
theorem finite_sites (p q : Point) :
    {w : EvenSite | Causal p (site w) ∧ Causal (site w) q}.Finite := by
  let d := q.2 - p.2
  have box := (Set.finite_Icc (⌈p.1-d⌉ : ℤ) ⌊p.1+d⌋).prod
    (Set.finite_Icc (⌈p.2⌉ : ℤ) ⌊q.2⌋)
  refine (box.preimage (Subtype.val_injective (p := fun u : ℤ × ℤ =>
      Even (u.1 + u.2))).injOn).subset ?_
  rintro w ⟨h,k⟩
  have hs := abs_le.mp h
  have ht := k.time
  exact ⟨⟨Int.ceil_le.mpr (by change p.1 - d ≤ (site w).1; dsimp [d]; linarith),
    Int.le_floor.mpr (by change (site w).1 ≤ p.1 + d; dsimp [d]; linarith)⟩,
    Int.ceil_le.mpr h.time, Int.le_floor.mpr ht⟩

theorem Chain.sites (h : Chain X p q a) :
    ∃ s : Finset EvenSite, (∀ w ∈ s, Causal p (site w) ∧ Causal (site w) q) ∧
      ∑ w ∈ s, X w = a := by
  classical
  induction h with
  | nil => exact ⟨∅,by simp⟩
  | @snoc q r a h e ne ih =>
    obtain ⟨s,hs,ha⟩ := ih
    have hk : ∀ w ∈ s, Causal p (site w) ∧ Causal (site w) r :=
      fun w hw => ⟨(hs w hw).1, (hs w hw).2.trans e⟩
    by_cases hr : ∃ w, site w = r
    · obtain ⟨w,rfl⟩ := hr
      have hw : w ∉ s := fun hw => (e.lt ne).not_ge (hs w hw).2.time
      refine ⟨insert w s, ?_, ?_⟩
      · intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact ⟨h.causal.trans e, .refl _⟩
        · exact hk v hv
      · rw [Finset.sum_insert hw, ha, arrival_site, add_comm]
    · exact ⟨s,hk, by rw [arrival,dite_eq_right hr,add_zero,ha]⟩

theorem finite_scores (X : Weights) (p q : Point) : {a | Chain X p q a}.Finite := by
  classical
  let s := (finite_sites p q).toFinset
  refine ((s.powerset.finite_toSet).image (fun t => ∑ w ∈ t, X w)).subset ?_
  intro a h
  obtain ⟨t,ht,he⟩ := Chain.sites h
  exact ⟨t,Finset.mem_powerset.mpr (fun w hw => (Set.Finite.mem_toFinset _).mpr (ht w hw)),he⟩

def distance (X : Weights) (p q : Point) : EReal := ⨆ a, ⨆ _ : Chain X p q a, (a : EReal)

theorem Chain.le (h : Chain X p q a) : (a : EReal) ≤ distance X p q :=
  le_iSup₂_of_le a h le_rfl

theorem distance_eq_bot (h : ¬ Causal p q) : distance X p q = ⊥ := by
  exact le_bot_iff.mp (iSup₂_le fun _ c => (h (Chain.causal c)).elim)

theorem attained (X : Weights) (h : Causal p q) :
    ∃ a, Chain X p q a ∧ distance X p q = (a : EReal) := by
  classical
  let s := (finite_scores X p q).toFinset
  have hs (a : ℝ) : a ∈ s ↔ Chain X p q a := Set.Finite.mem_toFinset _
  have hn : s.Nonempty := by
    by_cases e : p = q
    · subst q
      exact ⟨0,(hs _).mpr .nil⟩
    exact ⟨_, (hs _).mpr (.snoc .nil h e)⟩
  have c := (hs _).mp (s.max'_mem hn)
  exact ⟨_, c, le_antisymm
    (iSup₂_le fun a ha => EReal.coe_le_coe (Finset.le_max' s a ((hs a).mpr ha))) c.le⟩

theorem distance_self (X : Weights) (p : Point) : distance X p p = 0 := by
  obtain ⟨a, ha, h⟩ := attained X (.refl p)
  rw [h]
  cases ha with
  | nil => exact EReal.coe_zero
  | snoc c e ne => exact ((e.lt ne).not_ge c.causal.time).elim

theorem reverse_triangle (X : Weights) (p q r : Point) :
    distance X p q + distance X q r ≤ distance X p r := by
  by_cases h : Causal p q
  · by_cases k : Causal q r
    · obtain ⟨a,ca,ha⟩ := attained X h
      obtain ⟨b,cb,hb⟩ := attained X k
      rw [ha,hb,← EReal.coe_add]
      exact (ca.append cb).le
    · rw [distance_eq_bot k,EReal.add_bot]
      exact bot_le
  · rw [distance_eq_bot h,EReal.bot_add]
    exact bot_le

/-- Negative-sign directed metrics majorizing the one-step data of §16. -/
structure Majorant (X : Weights) (d : Point → Point → EReal) : Prop where
  bounded : ∀ p q, d p q ≠ ⊤
  zero : ∀ p, d p p = 0
  triangle : ∀ p q r, d p q + d q r ≤ d p r
  step : ∀ p q, Causal p q → p ≠ q → (arrival X q : EReal) ≤ d p q

theorem induced (X : Weights) : IsLeast {d | Majorant X d} (distance X) := by
  constructor
  · refine ⟨?_, distance_self X, reverse_triangle X, ?_⟩
    · intro p q
      by_cases h : Causal p q
      · obtain ⟨a,_,ha⟩ := attained X h
        rw [ha]
        exact (EReal.coe_lt_top _).ne
      · rw [distance_eq_bot h]
        exact bot_ne_top
    · intro p q h ne
      simpa using (Chain.snoc (Chain.nil (X := X) (p := p)) h ne).le
  · intro d hd p q
    change Majorant X d at hd
    apply iSup₂_le
    intro a h
    induction h with
    | nil => rw [hd.zero, EReal.coe_zero]
    | snoc _ e ne ih =>
      rw [EReal.coe_add]
      exact (add_le_add ih (hd.step _ _ e ne)).trans (hd.triangle _ _ _)

/-- Product measure of the iid mean-one exponentials of §16. -/
def law : Measure Weights :=
  Measure.infinitePi (fun _ : EvenSite => Model.Exponential.expMeasure 1)

instance : IsProbabilityMeasure law := by
  let := Model.Exponential.exp_probability (r := 1) zero_lt_one
  unfold law
  infer_instance

theorem marginal (w : EvenSite) :
    law.map (fun X => X w) = Model.Exponential.expMeasure 1 := by
  let := Model.Exponential.exp_probability (r := 1) zero_lt_one
  exact Measure.infinitePi_map_eval (fun _ : EvenSite => Model.Exponential.expMeasure 1) w

def scale (n : ℕ) (p : Point) : Point :=
  (2 * (n : ℝ) ^ (2 / 3 : ℝ) * p.1, n * p.2)

def center (n : ℕ) (p : Point) : ℝ := (n : ℝ) ^ (2 / 3 : ℝ) * p.2

/-- Corollary 16.1. Only the tail n > 0 matters. -/
def rescaled (n : ℕ) (X : Weights) (p q : Point) : EReal :=
  distance X (scale n p) (scale n q) / ((2 * (n : ℝ) ^ (1 / 3 : ℝ) : ℝ) : EReal) -
    ((center n q - center n p : ℝ) : EReal)

theorem rescaled_eq {n : ℕ} (ha : distance X (scale n p) (scale n q) = (a : EReal)) :
    rescaled n X p q =
      ((a / (2 * (n : ℝ) ^ (1 / 3 : ℝ)) - (n : ℝ) ^ (2 / 3 : ℝ) * (q.2 - p.2) : ℝ) :
        EReal) := by
  rw [rescaled, ha, mul_sub, ← EReal.coe_div, ← EReal.coe_sub]
  rfl

/-- The punctured four-dimensional domain of §7. Equal times are permitted. -/
abbrev Pair := {r : Point × Point // r.1 ≠ r.2}

structure Graph where
  carrier : Set (Pair × EReal)
  closed : IsClosed carrier
  full : ∀ u, ∃ z, (u,z) ∈ carrier

def graph (f : Point → Point → EReal) : Graph where
  carrier := closure {w | w.2 = f w.1.val.1 w.1.val.2}
  closed := isClosed_closure
  full u := ⟨_, subset_closure (show f u.val.1 u.val.2 = _ from rfl)⟩

theorem mem_graph (f : Point → Point → EReal) (u : Pair) :
    (u, f u.val.1 u.val.2) ∈ (graph f).carrier := subset_closure rfl

/-- The embedding in (7.2), including the two different infinite endpoints. -/
def squash (z : EReal) : ℝ :=
  if z = ⊤ then 1 else if z = ⊥ then -1 else z.toReal / (1 + |z.toReal|)

def weight (u : Pair) : ℝ :=
  let p := u.val.1
  let q := u.val.2
  Real.sqrt ((p.1-q.1)^2 + (p.2-q.2)^2) *
    Real.exp (-Real.sqrt (p.1^2 + p.2^2 + q.1^2 + q.2^2))

def embed (w : Pair × EReal) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![w.1.val.1.1, w.1.val.1.2, w.1.val.2.1, w.1.val.2.2,
    weight w.1 * squash w.2]

/-- Equation (7.3). Extended Hausdorff distance avoids truncating infinity.
The pseudometric API suffices for closed events. -/
instance : PseudoEMetricSpace Graph := PseudoEMetricSpace.ofEDist
  (fun G H => Metric.hausdorffEDist (embed '' G.carrier) (embed '' H.carrier))
  (fun _ => Metric.hausdorffEDist_self) (fun _ _ => Metric.hausdorffEDist_comm)
  (fun _ _ _ => Metric.hausdorffEDist_triangle)

open scoped ENNReal in
theorem near_graph {G H : Graph} {ε : ℝ≥0∞} {w : Pair × EReal}
    (hw : w ∈ G.carrier) (h : edist G H < ε) :
    ∃ v ∈ H.carrier, edist (embed w) (embed v) < ε := by
  change Metric.hausdorffEDist (embed '' G.carrier) (embed '' H.carrier) < ε at h
  obtain ⟨_,⟨v,hv,rfl⟩,he⟩ :=
    Metric.exists_edist_lt_of_hausdorffEDist_lt (mem_image_of_mem embed hw) h
  exact ⟨v,hv,he⟩

/-- Definition 6.6. Transport the same time-first continuous kernel as in
the DOV target. The non-forward region outside the diagonal has value −∞. -/
def extend (K : Kernel) (p q : Point) : EReal :=
  if h : p.2 < q.2 then (K ⟨((p.2,p.1),(q.2,q.1)),h⟩ : EReal)
  else if p = q then 0 else ⊥

theorem extend_forward (K : Kernel) (h : p.2 < q.2) :
    extend K p q = (K ⟨((p.2,p.1),(q.2,q.1)),h⟩ : EReal) :=
  dite_eq_left h

theorem extend_self (K : Kernel) (p : Point) : extend K p p = 0 := by simp [extend]

theorem extend_backward (K : Kernel) (h : q.2 ≤ p.2) (hne : p ≠ q) :
    extend K p q = ⊥ := by simp [extend, h.not_gt, hne]

/-- On strictly ordered pairs the limiting closed graph has one value. -/
theorem graph_extend_iff (K : Kernel) (u : Pair) (h : u.val.1.2 < u.val.2.2)
    (z : EReal) :
    (u,z) ∈ (graph (extend K)).carrier ↔
      z = (K ⟨((u.val.1.2,u.val.1.1),(u.val.2.2,u.val.2.1)),h⟩ : EReal) := by
  rw [← extend_forward K h]
  refine ⟨?_, fun e => e.symm ▸ mem_graph _ _⟩
  let U := {v : Pair | v.val.1.2 < v.val.2.2}
  have ho : IsOpen U := isOpen_lt (by fun_prop) (by fun_prop)
  let f : Pair → EReal := fun v => extend K v.val.1 v.val.2
  have hc : ContinuousOn f U := by
    rw [continuousOn_iff_continuous_domRestrict]
    let g : U → Domain := fun v =>
      ⟨((v.val.val.1.2,v.val.val.1.1),(v.val.val.2.2,v.val.val.2.1)),v.property⟩
    have hg : Continuous g := by unfold g; fun_prop
    have he : U.domRestrict f = fun v => (K (g v) : EReal) := by
      funext v
      exact extend_forward K v.property
    rw [he]
    exact continuous_coe_real_ereal.comp (K.continuous.comp hg)
  intro hz
  obtain ⟨x,hx,ht⟩ := mem_closure_iff_seq_limit.mp hz
  have h₁ : Tendsto (fun n => (x n).1) atTop (𝓝 u) :=
    (continuous_fst.tendsto (u,z)).comp ht
  have h₂ : Tendsto (fun n => (x n).2) atTop (𝓝 z) :=
    (continuous_snd.tendsto (u,z)).comp ht
  have ht' : Tendsto (fun n => (x n).2) atTop (𝓝 (f u)) :=
    ((hc.continuousAt (ho.mem_nhds h)).tendsto.comp h₁).congr'
      (Eventually.of_forall fun n => Eq.symm (hx n))
  exact tendsto_nhds_unique h₂ ht'

/-- DV v4, Corollary 16.1, in closed-set Portmanteau form. Both
graph maps are random elements for their own marginals. No joint law
or common realization is specified. DL is the single reference law
constructed from DOV, under the coordinate swap in `extend`. -/
structure Source (DL : Law) : Prop where
  sample : ∀ n : ℕ, 0 < n → ∀ F : Set Graph, IsClosed F →
    NullMeasurableSet {X | graph (rescaled n X) ∈ F} law
  limit : ∀ F : Set Graph, IsClosed F →
    NullMeasurableSet {K | graph (extend K) ∈ F} (DL : Measure Kernel)
  upper : ∀ F : Set Graph, IsClosed F →
    limsup (fun n : ℕ => law {X | graph (rescaled n X) ∈ F}) atTop ≤
      (DL : Measure Kernel) {K | graph (extend K) ∈ F}

end KSZ.Work.IN03

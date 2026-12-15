import KSZ.Limit
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Probability.IdentDistrib

/-!
# Common landscape input for rational operators

Dauvergne–Zhang, arXiv:2412.13032v3, (2), §2.1, Theorem 1.3
and (6)–(7). The parameter `Source DL` concerns operators on the
entire class NW. It makes no reference to the candidate kernel law.
The reference law DL is in the project's time-first convention.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace KSZ.Work.IN04

def hypo (f : ℝ → EReal) : Set (ℝ × EReal) := {p | p.2 ≤ f p.1}

/-- The two-sided limsup in (2), written without division at zero. -/
def Growth (f : ℝ → EReal) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ x : ℝ, R < |x| → f x ≤ ((ε * x^2 : ℝ) : EReal)

@[ext]
structure State where
  val : ℝ → EReal
  usc : IsClosed (hypo val)
  finite : ∀ x, val x ≠ ⊤
  nonempty : ∃ x, val x ≠ ⊥
  growth : Growth val

/-- The compression used for hypographs in §2.1. -/
def compress (p : ℝ × EReal) : EuclideanSpace ℝ (Fin 2) :=
  let z := if p.2 = ⊤ then (1 : ℝ) else if p.2 = ⊥ then -1
    else p.2.toReal / (1 + |p.2.toReal|)
  WithLp.toLp 2 ![p.1, Real.exp (-|p.1|) * z]

/-- The local Hausdorff topology, used here only for its Borel sets. -/
instance : PseudoEMetricSpace State := PseudoEMetricSpace.ofEDist
  (fun f g => Metric.hausdorffEDist (compress '' hypo f.val) (compress '' hypo g.val))
  (fun _ => Metric.hausdorffEDist_self) (fun _ _ => Metric.hausdorffEDist_comm)
  (fun _ _ _ => Metric.hausdorffEDist_triangle)

instance : MeasurableSpace State := borel State
instance : BorelSpace State := ⟨rfl⟩

/-- Heights are recorded only at the sites. This avoids uncountably
many redundant encodings obtained by extending a table to all of ℚ. -/
structure NW where
  sites : Finset ℚ
  ne : sites.Nonempty
  height : ↥sites → ℚ

namespace NW

instance : Countable NW := by
  let code : NW → Σ s : Finset ℚ, ↥s → ℚ := fun f => ⟨f.sites,f.height⟩
  apply Function.Injective.countable (f := code)
  rintro ⟨s,hs,a⟩ ⟨t,ht,b⟩ e
  dsimp [code] at e
  cases e
  rfl

open Classical in
def eval (f : NW) (x : ℝ) : EReal :=
  if h : ∃ i : f.sites, (i.val : ℝ) = x then ((f.height h.choose : ℝ) : EReal) else ⊥

theorem eval_site (f : NW) (i : f.sites) :
    f.eval i.val = ((f.height i : ℝ) : EReal) := by
  have h : ∃ j : f.sites, (j.val : ℝ) = i.val := ⟨i,rfl⟩
  have he : h.choose = i := Subtype.ext (Rat.cast_injective h.choose_spec)
  rw [eval, dite_eq_left h, he]

theorem eval_off (f : NW) {x : ℝ} (h : ¬ ∃ i : f.sites, (i.val : ℝ) = x) :
    f.eval x = ⊥ := by rw [eval,dite_eq_right h]

theorem eval_hypo (f : NW) : hypo f.eval =
    {p : ℝ × EReal | p.2 = ⊥} ∪ ⋃ i : f.sites,
      {p : ℝ × EReal | p.1 = (i.val : ℝ) ∧ p.2 ≤ ((f.height i : ℝ) : EReal)} := by
  ext ⟨x,z⟩
  change z ≤ f.eval x ↔ z = ⊥ ∨ _
  rw [mem_iUnion]
  constructor
  · intro hz
    by_cases h : ∃ i : f.sites, (i.val : ℝ) = x
    · obtain ⟨i,rfl⟩ := h
      rw [eval_site] at hz
      exact Or.inr ⟨i,rfl,hz⟩
    · rw [eval_off f h] at hz
      exact Or.inl (le_bot_iff.mp hz)
  · rintro (rfl | ⟨i,h,hz⟩)
    · exact bot_le
    · change x = (i.val : ℝ) at h
      rw [h,eval_site]
      exact hz

theorem eval_closed (f : NW) : IsClosed (hypo f.eval) := by
  rw [eval_hypo]
  refine (isClosed_eq continuous_snd continuous_const).union
    (isClosed_iUnion_of_finite fun i => ?_)
  exact (isClosed_eq continuous_fst continuous_const).inter
    (isClosed_le continuous_snd continuous_const)

theorem eval_growth (f : NW) : Growth f.eval := by
  intro ε _
  obtain ⟨R,hR⟩ := (finite_range fun i : f.sites => |(i.val : ℝ)|).bddAbove
  refine ⟨R, fun x hx => ?_⟩
  have hoff : ¬ ∃ i : f.sites, (i.val : ℝ) = x := by
    rintro ⟨i,rfl⟩
    exact hx.not_ge (hR ⟨i,rfl⟩)
  rw [eval_off f hoff]
  exact bot_le

def state (f : NW) : State where
  val := f.eval
  usc := f.eval_closed
  finite x := by
    by_cases h : ∃ i : f.sites, (i.val : ℝ) = x
    · obtain ⟨i,rfl⟩ := h
      rw [eval_site]
      exact EReal.coe_ne_top _
    · rw [eval_off f h]
      exact bot_ne_top
  nonempty := by
    obtain ⟨i,hi⟩ := f.ne
    exact ⟨(i : ℝ), by rw [eval_site f ⟨i,hi⟩]; exact EReal.coe_ne_bot _⟩
  growth := f.eval_growth

def raise (f : NW) (c : ℚ) : NW :=
  ⟨f.sites, f.ne, fun i => f.height i + c⟩

theorem eval_raise (f : NW) (c : ℚ) (x : ℝ) :
    (f.raise c).eval x = f.eval x + ((c : ℝ) : EReal) := by
  by_cases h : ∃ i : f.sites, (i.val : ℝ) = x
  · obtain ⟨i,rfl⟩ := h
    rw [eval_site (f.raise c) i,eval_site f i]
    change (((f.height i + c : ℚ) : ℝ) : EReal) = _
    rw [Rat.cast_add,EReal.coe_add]
  · rw [eval_off (f.raise c) h,eval_off f h,EReal.bot_add]

theorem mem_iff (f : NW) (i : ℚ) : i ∈ f.sites ↔ f.eval i ≠ ⊥ := by
  constructor
  · intro hi
    exact (eval_site f ⟨i,hi⟩).trans_ne (EReal.coe_ne_bot _)
  · intro h
    by_contra hi
    apply h
    apply eval_off
    rintro ⟨j,hj⟩
    exact hi ((Rat.cast_injective hj : j.val = i) ▸ j.property)

theorem eval_injective : Function.Injective eval := by
  intro f g he
  have hsites : f.sites = g.sites := by
    ext i
    rw [mem_iff,mem_iff,he]
  cases f with
  | mk s hs a =>
    cases g with
    | mk t ht b =>
      change s = t at hsites
      subst t
      suffices a = b by subst b; rfl
      funext i
      have h := congrFun he (i.val : ℝ)
      rw [eval_site ⟨s,hs,a⟩ i, eval_site ⟨s,ht,b⟩ i] at h
      exact Rat.cast_injective (EReal.coe_injective h)

/-- The tables encode exactly the subclass NW in the paper. -/
theorem representable_iff (g : State) :
    (∃ f : NW, f.eval = g.val) ↔ {x | g.val x ≠ ⊥}.Finite ∧
      ∀ x, g.val x ≠ ⊥ → ∃ i a : ℚ, x = i ∧ g.val x = ((a : ℝ) : EReal) := by
  classical
  constructor
  · rintro ⟨f,hf⟩
    rw [← hf]
    have hs (x : ℝ) (hx : f.eval x ≠ ⊥) : ∃ i : f.sites, (i.val : ℝ) = x :=
      Classical.byContradiction fun h => hx (eval_off f h)
    refine ⟨(finite_range fun i : f.sites => (i.val : ℝ)).subset (fun x => hs x), ?_⟩
    intro x hx
    obtain ⟨i,rfl⟩ := hs x hx
    exact ⟨i.val,f.height i,rfl,eval_site f i⟩
  · rintro ⟨hf,hr⟩
    have hq : {i : ℚ | g.val i ≠ ⊥}.Finite :=
      hf.preimage (Rat.cast_injective (α := ℝ)).injOn
    let s := hq.toFinset
    have hm (i : ℚ) : i ∈ s ↔ g.val i ≠ ⊥ := hq.mem_toFinset
    have hn : s.Nonempty := by
      obtain ⟨x,hx⟩ := g.nonempty
      obtain ⟨i,_,rfl,_⟩ := hr x hx
      exact ⟨i,(hm i).mpr hx⟩
    have hh : ∀ i : s, ∃ a : ℚ, g.val i.val = ((a : ℝ) : EReal) := by
      intro i
      obtain ⟨_,a,_,ha⟩ := hr i.val ((hm _).mp i.property)
      exact ⟨a,ha⟩
    choose a ha using hh
    let f : NW := ⟨s,hn,a⟩
    refine ⟨f,?_⟩
    funext x
    by_cases hx : g.val x = ⊥
    · rw [hx]
      apply eval_off
      rintro ⟨i,rfl⟩
      exact (hm i.val).mp i.property hx
    · obtain ⟨i,_,rfl,_⟩ := hr x hx
      let j : s := ⟨i,(hm i).mpr hx⟩
      exact (eval_site f j).trans (ha j).symm

end NW

/-- Both endpoints are rational. Zero-duration intervals are included. -/
structure Span where
  s : ℚ
  t : ℚ
  le : s ≤ t

instance : Countable Span := by
  apply Function.Injective.countable (f := fun q : Span => (q.s,q.t))
  rintro ⟨s,t,h⟩ ⟨u,v,k⟩ e
  cases e
  rfl

/-- Formula (7), with (6) as the special case of a start at time zero. -/
def variational (L : Kernel) (q : Times) (f : NW) (x : ℝ) : EReal :=
  ⨆ y : ℝ, f.eval y + (q.sectionAt L y x : EReal)

theorem variational_le_iff (L : Kernel) (q : Times) (f : NW) (x : ℝ) (z : EReal) :
    variational L q f x ≤ z ↔ ∀ i : f.sites,
      (((f.height i : ℝ) + q.sectionAt L i.val x : ℝ) : EReal) ≤ z := by
  rw [variational,iSup_le_iff]
  constructor
  · intro h i
    have hi := h i.val
    rwa [NW.eval_site,← EReal.coe_add] at hi
  · intro h y
    by_cases hy : ∃ i : f.sites, (i.val : ℝ) = y
    · obtain ⟨i,rfl⟩ := hy
      rw [NW.eval_site,← EReal.coe_add]
      exact h i
    · rw [NW.eval_off _ hy,EReal.bot_add]
      exact bot_le

/-- Duration t−s seen from zero, for use in (6). -/
def duration (q : Span) (h : q.s < q.t) : Times :=
  ⟨0, q.t - q.s, Rat.cast_lt.mpr (sub_pos.mpr h)⟩

def positiveSpan (q : Times) : Span := ⟨q.s,q.t,(Rat.cast_lt.mp q.lt).le⟩

abbrev Operators (Ω : Type) := Span → Ω → NW → State

variable {Ω : Type} [MeasurableSpace Ω]

/-- One state law at a time. At positive duration V is a measurable
version of (6) under DL with time origin zero. Only its values on a
full-measure set are prescribed. -/
def Marginal (DL : Law) (μ : Measure Ω) (A : Operators Ω) (q : Span) (f : NW) : Prop :=
  (q.s = q.t → ∀ᵐ ω ∂μ, A q ω f = f.state) ∧
  ∀ h : q.s < q.t, ∃ V : Kernel → State,
    IdentDistrib (fun ω => A q ω f) V μ (DL : Measure Kernel) ∧
    ∀ᵐ L ∂(DL : Measure Kernel), ∀ x : ℝ, (V L).val x = variational L (duration q h) f x

/-- We test all finite families separated in time, including adjacent
intervals as in the proof of Theorem 1.3 (32). This covers the disjoint
closed intervals in the statement and matches the convention used by
the kernel independence hypothesis. Independence is between operators. -/
def Independent (μ : Measure Ω) (A : Operators Ω) : Prop :=
  ∀ n : ℕ, ∀ q : Fin n → Span,
    (∀ i j, i ≠ j → (q i).t ≤ (q j).s ∨ (q j).t ≤ (q i).s) →
      iIndepFun (fun i => A (q i)) μ

/-- The premise and conclusion are evaluated at the same outcome,
and the first interval may have length zero. -/
def Ordered (A : Operators Ω) (ω : Ω) : Prop :=
  ∀ (s r t : ℚ) (h : s ≤ r) (k : r < t) (f g : NW),
    (∀ x, g.eval x ≤ (A ⟨s,r,h⟩ ω f).val x) →
    ∀ x, (A ⟨r,t,k.le⟩ ω g).val x ≤ (A ⟨s,t,h.trans k.le⟩ ω f).val x

def Shifts (A : Operators Ω) (ω : Ω) : Prop :=
  ∀ (q : Times) (f : NW) (c : ℚ) (x : ℝ),
    (A (positiveSpan q) ω (f.raise c)).val x =
      (A (positiveSpan q) ω f).val x + ((c : ℝ) : EReal)

structure Hypotheses (DL : Law) (μ : Measure Ω) (A : Operators Ω) : Prop where
  random : ∀ q, Measurable (A q)
  marginal : ∀ q f, Marginal DL μ A q f
  independent : Independent μ A
  order : ∀ᵐ ω ∂μ, Ordered A ω
  shifts : ∀ᵐ ω ∂μ, Shifts A ω

/-- Formula (7) has one common realization, including across all
positive rational intervals and all seeds. -/
def Realization (DL : Law) (μ : Measure Ω) (A : Operators Ω) : Prop :=
  ∃ L : Ω → Kernel, Measurable L ∧ μ.map L = (DL : Measure Kernel) ∧
    ∀ᵐ ω ∂μ, ∀ (q : Times) (f : NW) (x : ℝ),
      (A (positiveSpan q) ω f).val x = variational (L ω) q f x

/-- DZ v3, Theorem 1.3 with the marginal identified by (6).
The input is only used with the specified DOV reference law. -/
def Source (DL : Law) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Operators Ω), Hypotheses DL μ A → Realization DL μ A

end KSZ.Work.IN04

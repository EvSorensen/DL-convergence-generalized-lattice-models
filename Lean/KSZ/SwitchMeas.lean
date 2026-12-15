import KSZ.Stretch

/-!
# Measurability of the switching procedure

For fixed barriers and a fixed finite set of tests, the two random
profiles only need measurable evaluation at each deterministic site.
A random mode chooses between deterministic sites. The random tag in
a renewal is handled by a countable partition.
-/
open MeasureTheory Set
noncomputable section
open scoped Classical
namespace KSZ.Switch
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

namespace Data

structure Family (d : Ω → Data) : Prop where
  radius : ∃ r, ∀ ω, (d ω).r = r
  lower : ∃ L, ∀ ω, (d ω).L = L
  upper : ∃ U, ∀ ω, (d ω).U = U
  sites : ∃ S, ∀ ω, (d ω).tests = S
  f : ∀ y, Measurable fun ω => (d ω).f y
  Y : ∀ y, Measurable fun ω => (d ω).Y y

namespace Family
variable {d : Ω → Data}

theorem comp (h : Family d) {g : Ω' → Ω} (hg : Measurable g) : Family (d ∘ g) := by
  obtain ⟨r,hr⟩ := h.radius
  obtain ⟨L,hL⟩ := h.lower
  obtain ⟨U,hU⟩ := h.upper
  obtain ⟨S,hS⟩ := h.sites
  exact ⟨⟨r,fun ω => hr (g ω)⟩,⟨L,fun ω => hL (g ω)⟩,
    ⟨U,fun ω => hU (g ω)⟩,⟨S,fun ω => hS (g ω)⟩,
    fun y => (h.f y).comp hg,fun y => (h.Y y).comp hg⟩

private theorem mode_input {m : Ω → Mode} (hm : Measurable m) :
    MeasurableSet {ω | m ω = .input} :=
  hm (show MeasurableSet ({Mode.input} : Set Mode) from trivial)

private theorem ite_set {c p q : Ω → Prop} [DecidablePred c]
    (hc : MeasurableSet {ω | c ω}) (hp : MeasurableSet {ω | p ω})
    (hq : MeasurableSet {ω | q ω}) : MeasurableSet {ω | if c ω then p ω else q ω} := by
  have he : {ω | if c ω then p ω else q ω} =
      ({ω | c ω} ∩ {ω | p ω}) ∪ ({ω | c ω}ᶜ ∩ {ω | q ω}) := by
    ext ω
    by_cases h : c ω <;> simp [h]
  rw [he]
  exact (hc.inter hp).union (hc.compl.inter hq)

private theorem at_mode (h : Family d) {m : Ω → Mode} (hm : Measurable m) (a b : ℝ) :
    Measurable (fun ω => (d ω).f (if m ω = .input then a else b)) := by
  simp only [apply_ite]
  exact Measurable.ite (mode_input hm) (h.f a) (h.f b)

theorem recenter (h : Family d) (a : ℝ) {x : Ω → Carry} (hx : Measurable x) :
    Family fun ω => (d ω).recenter a (x ω) := by
  obtain ⟨r,hr⟩ := h.radius
  have hc : Measurable (fun ω => (x ω).2 - (d ω).f
      (if (x ω).1 = .input then a else a - 2*(d ω).r)) := by
    simp_rw [hr]
    exact hx.snd.sub (h.at_mode hx.fst _ _)
  exact ⟨h.radius,h.lower,h.upper,h.sites,fun y => (h.f y).add hc,fun y => (h.Y y).add hc⟩

theorem margin (h : Family d) {m : Ω → Mode} (hm : Measurable m) (a : ℝ) :
    Measurable (fun ω => (d ω).margin (m ω) a) := by
  obtain ⟨r,hr⟩ := h.radius
  obtain ⟨L,hL⟩ := h.lower
  have he : (fun ω => (d ω).margin (m ω) a) =
      (fun ω => if m ω = .input then L a + 10*r - (d ω).f a else (d ω).Y a - L a) := by
    funext ω
    cases m ω <;> simp [Data.margin,hr,hL]
  rw [he]
  exact Measurable.ite (mode_input hm) (measurable_const.sub (h.f a))
    ((h.Y a).sub measurable_const)

theorem decision (h : Family d) {m : Ω → Mode} (hm : Measurable m) (a : ℝ) :
    MeasurableSet {ω | 4*(d ω).r < (d ω).margin (m ω) a} := by
  obtain ⟨r,hr⟩ := h.radius
  simp_rw [hr]
  exact measurableSet_lt measurable_const (h.margin hm a)

theorem test (h : Family d) {m : Ω → Mode} (hm : Measurable m) (a : ℝ) :
    MeasurableSet {ω | (d ω).test (m ω) a} := by
  obtain ⟨L,hL⟩ := h.lower
  obtain ⟨U,hU⟩ := h.upper
  have he : {ω | (d ω).test (m ω) a} =
      {ω | if m ω = .input then L a ≤ (d ω).f a else (d ω).Y a ≤ U a} := by
    ext ω
    cases hmode : m ω <;> simp [Data.test,hmode,hL,hU]
  rw [he]
  exact ite_set (mode_input hm) (measurableSet_le measurable_const (h.f a))
    (measurableSet_le (h.Y a) measurable_const)

theorem block (h : Family d) {m : Ω → Mode} (hm : Measurable m) (a b : ℝ) :
    MeasurableSet {ω | ∀ y ∈ (d ω).tests, y ∈ Icc a b → (d ω).test (m ω) y} := by
  obtain ⟨S,hS⟩ := h.sites
  simp_rw [hS]
  have he : {ω | ∀ y ∈ S, y ∈ Icc a b → (d ω).test (m ω) y} =
      ⋂ y : ↥S, {ω | y.val ∈ Icc a b → (d ω).test (m ω) y.val} := by
    ext ω
    simp
  rw [he]
  apply MeasurableSet.iInter
  intro y
  by_cases hy : y.val ∈ Icc a b
  · simp only [hy,true_implies]
    exact h.test hm _
  · simp [hy]

theorem advance (h : Family d) (a b : ℝ) {s : Ω → State}
    (hm : Measurable fun ω => (s ω).mode) (hp : MeasurableSet {ω | (s ω).passed}) :
    Measurable (fun ω => ((d ω).advance a b (s ω)).mode) ∧
      MeasurableSet {ω | ((d ω).advance a b (s ω)).passed} := by
  have hd := h.decision hm a
  have hv : Measurable Mode.other := fun _ _ => trivial
  simp only [Data.advance,apply_ite]
  exact ⟨Measurable.ite hd hm (hv.comp hm),ite_set hd (hp.inter (h.block hm a b)) hp⟩

theorem run (h : Family d) (a : ℝ) (ts : List ℝ) {s : Ω → State}
    (hm : Measurable fun ω => (s ω).mode) (hp : MeasurableSet {ω | (s ω).passed}) :
    MeasurableSet {ω | ((d ω).run a ts (s ω)).passed} := by
  induction ts generalizing a s with
  | nil => simpa only [Data.run] using hp
  | cons b ts ih =>
    simp only [Data.run]
    have ha := h.advance a b hm hp
    exact ih b (s := fun ω => (d ω).advance a b (s ω)) ha.1 ha.2

private theorem stop_carry (h : Family d) (a b : ℝ) (ts : List ℝ)
    {m : Ω → Mode} (hm : Measurable m) :
    Measurable (fun ω => if ts.isEmpty then (Mode.input, (0:ℝ))
      else ((m ω).other,(d ω).f (if m ω = .input then a else b))) := by
  have hv : Measurable Mode.other := fun _ _ => trivial
  by_cases he : ts.isEmpty
  · simp only [ite_eq_left he]
    exact measurable_const
  · simp only [ite_eq_right he]
    exact (hv.comp hm).prodMk (h.at_mode hm a b)

theorem stretch (h : Family d) (a : ℝ) (ts : List ℝ) {s : Ω → State}
    (hm : Measurable fun ω => (s ω).mode) (hp : MeasurableSet {ω | (s ω).passed}) :
    Measurable (fun ω => ((d ω).stretch a ts (s ω)).tag) ∧
      MeasurableSet {ω | ((d ω).stretch a ts (s ω)).live} ∧
      Measurable (fun ω => ((d ω).stretch a ts (s ω)).carry) := by
  induction ts generalizing a s with
  | nil =>
    simp only [Data.stretch]
    exact ⟨measurable_const,hp,measurable_const⟩
  | cons b ts ih =>
    have ha := h.advance a b hm hp
    obtain ⟨ht,hl,hc⟩ := ih b (s := fun ω => (d ω).advance a b (s ω)) ha.1 ha.2
    have hd := h.decision hm a
    simp only [Data.stretch,apply_ite EndPoint.tag,apply_ite EndPoint.live,
      apply_ite EndPoint.carry]
    exact ⟨Measurable.ite hd ht measurable_const,ite_set hd hl hp,
      Measurable.ite hd hc (h.stop_carry a b ts hm)⟩

theorem resume (h : Family d) (ts : List ℝ) (n : ℕ) {x : Ω → Carry} (hx : Measurable x) :
    MeasurableSet {ω | (d ω).resume ts n (x ω)} :=
  (h.recenter (startAt ts n) hx).run _ (ts.drop (ts.length - n))
    (s := fun ω => ⟨(x ω).1,True⟩) hx.fst (by simp)

private theorem first (h : Family d) (ts : List ℝ) (n : ℕ) {x : Ω → Carry}
    (hx : Measurable x) :
    Measurable (fun ω => ((d ω).first ts n (x ω)).tag) ∧
      MeasurableSet {ω | ((d ω).first ts n (x ω)).live} ∧
      Measurable (fun ω => ((d ω).first ts n (x ω)).carry) :=
  (h.recenter (startAt ts n) hx).stretch _ (ts.drop (ts.length - n))
    (s := fun ω => ⟨(x ω).1,True⟩) hx.fst (by simp)

theorem first_tag (h : Family d) (ts : List ℝ) (n : ℕ) {x : Ω → Carry} (hx : Measurable x) :
    Measurable (fun ω => ((d ω).first ts n (x ω)).tag) :=
  (h.first ts n hx).1

theorem first_live (h : Family d) (ts : List ℝ) (n : ℕ) {x : Ω → Carry} (hx : Measurable x) :
    MeasurableSet {ω | ((d ω).first ts n (x ω)).live} :=
  (h.first ts n hx).2.1

theorem first_carry (h : Family d) (ts : List ℝ) (n : ℕ) {x : Ω → Carry} (hx : Measurable x) :
    Measurable (fun ω => ((d ω).first ts n (x ω)).carry) :=
  (h.first ts n hx).2.2

/-- Resumption remains measurable when the remaining length is a
random integer. No bound on the tag is needed here. -/
theorem resume_random (h : Family d) (ts : List ℝ) {n : Ω → ℕ}
    (hn : Measurable n) {x : Ω → Carry} (hx : Measurable x) :
    MeasurableSet {ω | (d ω).resume ts (n ω) (x ω)} := by
  have he : {ω | (d ω).resume ts (n ω) (x ω)} =
      ⋃ k : ℕ, {ω | n ω = k} ∩ {ω | (d ω).resume ts k (x ω)} := by
    ext ω
    simp
  rw [he]
  exact MeasurableSet.iUnion fun k =>
    (measurableSet_eq_fun hn measurable_const).inter (h.resume ts k hx)

end Family
end Data

namespace Process

theorem renewed_meas (p : Process Ω) (ts : List ℝ) (h : Data.Family p.read)
    (n : ℕ) (x : Carry) : MeasurableSet (p.renewed ts n x) := by
  have h₁ : Data.Family (p.read ∘ (Prod.fst : Ω × Ω → Ω)) := h.comp measurable_fst
  have h₂ : Data.Family (p.read ∘ (Prod.snd : Ω × Ω → Ω)) := h.comp measurable_snd
  have hx : Measurable (fun _ : Ω × Ω => x) := measurable_const
  have ht := h₁.first_tag ts n hx
  have hc := h₁.first_carry ts n hx
  have hl := h₁.first_live ts n hx
  exact hl.inter (h₂.resume_random ts (ht.sub measurable_const) hc)

/-- For a fixed family only the probabilistic renewal identity remains
to be proved. All measurable sets in the renewal formula are automatic. -/
theorem fresh_of_renew (p : Process Ω) (ts : List ℝ) (h : Data.Family p.read)
    (hr : ∀ n ≤ ts.length, 0 < n → ∀ x,
      p.value ts n x = (p.P.prod p.P).real (p.renewed ts n x)) :
    p.Fresh ts where
  resume_meas n _ :=
    (h.comp (measurable_snd : Measurable (Prod.snd : Carry × Ω → Ω))).resume
      ts n measurable_fst
  next_meas n _ x := h.first_carry ts n (x := fun _ => x) measurable_const
  chosen_meas n _ x j := by
    have hx : Measurable (fun _ : Ω => x) := measurable_const
    exact (measurableSet_eq_fun (h.first_tag ts n hx) (measurable_const (a := j))).inter
      (h.first_live ts n hx)
  renew_meas n _ x := p.renewed_meas ts h n x
  renew := hr

end Process
end KSZ.Switch

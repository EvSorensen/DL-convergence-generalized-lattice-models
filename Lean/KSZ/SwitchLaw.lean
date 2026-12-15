import KSZ.Stretch
import KSZ.WindowGood

/-!
# Separated finite-window probabilities from localized switching laws

Space is divided by step/(4η), heights are unchanged, and the lower
barrier already includes the vertical shift. The two procedures use the
same schedule and the same exterior height. Their exceptional samples
are charged separately, without conditioning any transition on a good
event.
-/

open MeasureTheory Set
noncomputable section
namespace KSZ.Window
open Switch

variable {W : ProfileLaw} {σ : ProbabilityMeasure ℝ} {μ ν : Law} {δ : ℝ}
variable (d : Window W σ)

def stretchScale : ℝ := d.step / (4*d.η)
def physical (x : ℝ) := d.P.a + d.stretchScale*x
def normalized (x : ℝ) := (x-d.P.a)/d.stretchScale

theorem scale_pos : 0 < d.stretchScale :=
  div_pos (d.P.hw.trans_le d.rough) (mul_pos (by norm_num) d.pos)

theorem scale_mul : d.stretchScale * (4*d.η) = d.step :=
  div_mul_cancel₀ _ (mul_pos (by norm_num) d.pos).ne'

@[simp] theorem physical_zero : d.physical 0 = d.P.a := by simp [physical]

@[simp] theorem physical_normalized (x : ℝ) : d.physical (d.normalized x) = x := by
  rw [physical,normalized,mul_div_cancel₀ _ d.scale_pos.ne']
  ring

theorem physical_anchor (hp : d.pin = d.P.a - d.step/2) :
    d.physical (0-2*d.η) = d.pin := by
  rw [physical,hp]
  linarith [d.scale_mul]

theorem physical_dist {x y : ℝ} (h : |x-y| ≤ 4*d.η) :
    |d.physical x - d.physical y| ≤ d.step := by
  rw [physical,physical,add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos d.scale_pos]
  exact (mul_le_mul_of_nonneg_left h d.scale_pos.le).trans_eq d.scale_mul

theorem normalized_mem {x : ℝ} (hx : x ∈ d.P.J) :
    d.normalized x ∈ Icc 0 (d.normalized d.P.b) :=
  ⟨div_nonneg (sub_nonneg.mpr hx.1) d.scale_pos.le,
    div_le_div_of_nonneg_right (by linarith [hx.2]) d.scale_pos.le⟩

theorem physical_mem {x : ℝ} (hx : x ∈ Icc 0 (d.normalized d.P.b)) :
    d.physical x ∈ d.P.J := by
  have hm : Monotone d.physical :=
    fun _ _ h => by unfold physical; linarith [mul_le_mul_of_nonneg_left h d.scale_pos.le]
  exact ⟨d.physical_zero.symm.le.trans (hm hx.1),
    (hm hx.2).trans (d.physical_normalized _).le⟩

private theorem schedule_mem {r a b : ℝ} {ts : List ℝ} (hr : 0 < r)
    (h : Schedule r b a ts) : ∀ x ∈ ts, x ∈ Icc a b := by
  induction h with
  | last lo _ =>
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact ⟨lo,le_rfl⟩
  | next tail ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl|ht
    · exact ⟨by linarith,tail.ordered hr⟩
    · exact ⟨by linarith [(ih x ht).1],(ih x ht).2⟩

/-- A coupling with the unshifted localized output at arbitrary sites.
Only finite-dimensional measurements of this last coordinate are needed. -/
abbrev LocalizedSample := LocalSample × (ℝ → ℝ)

structure Copies (W : ProfileLaw) (μ : Law) where
  law : ProbabilityMeasure LocalizedSample
  base : MeasurePreserving Prod.fst (law : Measure LocalizedSample) (inputLaw W μ)

def procedure (c : Copies W μ) (S : Finset ℝ) (L U : Profile) (s z : ℝ) :
    Process LocalizedSample where
  law := c.law
  read w := {
    r := d.η
    L := fun x => L (d.physical x) + s
    U := fun x => U (d.physical x)
    f := fun x => w.1.1 (d.physical x) + (z - w.1.1 d.pin)
    Y := fun x => w.2 (d.physical x) + (z - w.1.1 d.pin)
    tests := S.image d.normalized
  }

/-- Only the random parts of the good event. Separation and regularity
of the lower barrier will follow from the deterministic hypotheses. -/
structure OnSites (t : Trial W μ δ) (S : Finset ℝ) (ts : List ℝ)
    (w : LocalizedSample) : Prop where
  pin : |w.1.1 d.P.a - w.1.1 d.pin| ≤ d.η/10
  agree : ∀ x ∈ S, w.2 x = t.Y w.1 x
  change : ∀ x, x = 0 ∨ x ∈ ts ∨ x ∈ S.image d.normalized →
    |w.2 (d.physical x) - w.1.1 (d.physical x)| ≤ d.η/10
  osc : ∀ x, x = 0 ∨ x ∈ ts ∨ x ∈ S.image d.normalized →
    ∀ y, y = 0 ∨ y ∈ ts ∨ y ∈ S.image d.normalized →
    |d.physical x - d.physical y| ≤ d.step →
    |w.1.1 (d.physical x) - w.1.1 (d.physical y)| ≤ d.η/10 ∧
    |w.2 (d.physical x) - w.2 (d.physical y)| ≤ d.η/10

variable {d} {t : Trial W μ δ} {u : Trial W ν δ} {S : Finset ℝ} {L U : Profile}
  {s z e : ℝ} {ts : List ℝ}

theorem OnSites.equivalence {w : LocalizedSample} (h : d.OnSites t S ts w) (c : Copies W μ)
    (hs : Schedule d.η (d.normalized d.P.b) 0 ts)
    (hsub : (S : Set ℝ) ⊆ d.P.J) (hsep : d.separated L U s) (z : ℝ) :
    ((d.procedure c S L U s z).read w).success 0 z ts ↔
      z ∈ Passes.external S L U w.1.1 (t.Y w.1) s d.pin := by
  let D := (d.procedure c S L U s z).read w
  have ht : ∀ x ∈ D.tests, x ∈ Icc 0 (d.normalized d.P.b) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact d.normalized_mem (hsub hy)
  have hm : ∀ x ∈ D.sites 0 ts, d.physical x ∈ d.P.J := by
    intro x hx
    apply d.physical_mem
    rcases hx with rfl|hx|hx
    · exact ⟨le_rfl,hs.ordered d.pos⟩
    · exact schedule_mem d.pos hs x hx
    · exact ht x hx
  have hd : D.Good (D.sites 0 ts) := by
    refine ⟨d.pos,fun _ hx => Or.inr (Or.inr hx),
      fun x hx => hsep.2 _ (d.physical_mem (ht x hx)),?_,?_⟩
    · intro x hx
      simpa only [D,procedure,add_sub_add_right_eq_sub] using h.change x hx
    · intro y hy x hx hxy
      have hh := d.physical_dist hxy
      simpa only [D,procedure,add_sub_add_right_eq_sub] using
        And.intro (hsep.1 _ (hm x hx) _ (hm y hy) hh) (h.osc x hx y hy hh)
  have hz : |D.f 0 - z| ≤ D.r/10 := by
    simp only [D,procedure,physical_zero]
    rw [show w.1.1 d.P.a + (z - w.1.1 d.pin) - z = w.1.1 d.P.a - w.1.1 d.pin by ring]
    exact h.pin
  let A := fun x => t.Y w.1 (d.physical x) + (z - w.1.1 d.pin)
  have he : ∀ x ∈ D.tests, D.Y x = A x := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    simp only [D,procedure,A,physical_normalized,h.agree y hy]
  rw [Data.success_iff hs hd hz ht A he]
  constructor
  · intro hp x hx
    simpa only [D,procedure,A,physical_normalized] using
      hp (d.normalized x) (Finset.mem_image_of_mem d.normalized hx)
  · intro hp x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    simpa only [D,procedure,A,physical_normalized] using hp y hy

/-- The price for the coupling and the exceptional Brownian oscillations. -/
def exceptional (d : Window W σ) (t : Trial W μ δ) (c : Copies W μ)
    (S : Finset ℝ) (ts : List ℝ) :=
  (c.law : Measure LocalizedSample).real {w | ¬d.OnSites t S ts w}

def switched (d : Window W σ) (c : Copies W μ) (S : Finset ℝ) (L U : Profile) (s z : ℝ)
    (ts : List ℝ) :=
  (c.law : Measure LocalizedSample).real {w | ((d.procedure c S L U s z).read w).success 0 z ts}

private theorem except_bound {α : Type*} [MeasurableSpace α]
    (M : Measure α) [IsFiniteMeasure M] {A B E : Set α}
    (h : ∀ x ∉ E, x ∈ A ↔ x ∈ B) : |M.real A - M.real B| ≤ M.real E := by
  have ha : A ⊆ B ∪ E := fun x hx => or_iff_not_imp_right.mpr fun he => (h x he).mp hx
  have hb : B ⊆ A ∪ E := fun x hx => or_iff_not_imp_right.mpr fun he => (h x he).mpr hx
  have h₁ := (measureReal_mono (μ := M) ha).trans (measureReal_union_le _ _)
  have h₂ := (measureReal_mono (μ := M) hb).trans (measureReal_union_le _ _)
  rw [abs_le]
  constructor <;> linarith

theorem switched_bound (c : Copies W μ) (t : Trial W μ δ) (z : ℝ)
    (hs : Schedule d.η (d.normalized d.P.b) 0 ts)
    (hsub : (S : Set ℝ) ⊆ d.P.J) (hsep : d.separated L U s) :
    |d.switched c S L U s z ts - d.prob t S L U s z| ≤ d.exceptional t c S ts := by
  let A := {ω : LocalSample | z ∈ Passes.external S L U ω.1 (t.Y ω) s d.pin}
  have hm : MeasurableSet A := (d.accepted_measurable t S L U s).preimage
    (measurable_id.prodMk measurable_const)
  have eq : d.prob t S L U s z = (c.law : Measure LocalizedSample).real (Prod.fst ⁻¹' A) :=
    congrArg ENNReal.toReal (c.base.measure_preimage hm.nullMeasurableSet).symm
  rw [eq]
  apply except_bound
  intro w hw
  exact (not_not.mp hw : d.OnSites t S ts w).equivalence c hs hsub hsep z

/-- Initial retained datum from an independent Brownian profile. -/
def retained (d : Window W σ) (L : Profile) (s z : ℝ) (B : Profile) : Carry :=
  if 5*d.η ≤ z - (L d.P.a + s) then (.output, z)
  else (.input, B d.P.a + (z - B d.pin))

theorem retained_meas (d : Window W σ) (L : Profile) (s z : ℝ) :
    Measurable (d.retained L s z) := by
  unfold retained
  by_cases hs : 5*d.η ≤ z - (L d.P.a + s)
  · simp only [hs,ite_true]
    exact measurable_const
  · simp only [hs,ite_false]
    exact measurable_const.prodMk ((ContinuousMap.measurable_eval _).add
      (measurable_const.sub (ContinuousMap.measurable_eval _)))

/-- At an input start the single increment to the first decision can
be sampled independently of the rest. Output starts require no resampling. -/
def StartFresh (d : Window W σ) (c : Copies W μ) (S : Finset ℝ) (L U : Profile)
    (s z : ℝ) (ts : List ℝ) : Prop :=
  z - (L d.P.a + s) < 5*d.η →
  d.switched c S L U s z ts =
    ∫ B : Profile, (d.procedure c S L U s z).value ts ts.length
      (.input, B d.P.a + (z - B d.pin)) ∂(W : Measure Profile)

theorem StartFresh.average {c : Copies W μ} (h : d.StartFresh c S L U s z ts)
    (hp : d.pin = d.P.a - d.step/2) :
    d.switched c S L U s z ts =
      ∫ B, (d.procedure c S L U s z).value ts ts.length (d.retained L s z B) ∂(W : Measure Profile) := by
  by_cases hs : 5*d.η ≤ z - (L d.P.a + s)
  · simp only [retained,hs,ite_true,integral_const,probReal_univ,one_smul]
    unfold switched Process.value
    congr 1
    ext w
    let D := (d.procedure c S L U s z).read w
    have hinit : D.initial 0 z = ⟨.output, True⟩ := by
      simp only [Data.initial,D,procedure,physical_zero,hs,ite_true]
    have hf : D.f (0-2*D.r) = z := by
      simp only [D,procedure,d.physical_anchor hp]
      ring
    have hr : D.recenter 0 (.output,z) = D := by
      simp only [zero_sub] at hf
      simp [Data.recenter,hf]
    change D.success 0 z ts ↔ D.resume ts ts.length (.output,z)
    simp only [Data.success,hinit,Data.resume,startAt,Nat.sub_self,List.drop_zero]
    rw [show ((0 :: ts)[0]?).getD 0 = (0 : ℝ) by simp,hr]
  · simp only [retained,hs,ite_false]
    exact h (lt_of_not_ge hs)

/-- Single input for the separated comparison. The prices are the actual
exceptional masses and a uniform per-candidate transition error. -/
def SwitchControl (d : Window W σ) (t : Trial W μ δ) (u : Trial W ν δ)
    (S : Finset ℝ) (L U : Profile) (s z e : ℝ) : Prop :=
  d.pin = d.P.a - d.step/2 ∧
  ∃ (ts : List ℝ) (c : Copies W μ) (c' : Copies W ν) (ε : ℝ),
    Schedule d.η (d.normalized d.P.b) 0 ts ∧
    d.StartFresh c S L U s z ts ∧ d.StartFresh c' S L U s z ts ∧
    (d.procedure c S L U s z).Fresh ts ∧ (d.procedure c' S L U s z).Fresh ts ∧
    (d.procedure c S L U s z).Match (d.procedure c' S L U s z) ts ε ∧
    0 ≤ ε ∧ d.exceptional t c S ts + d.exceptional u c' S ts +
      (ts.length : ℝ)*((ts.length : ℝ)+1)*ε ≤ e

/-- Separated finite tests at the actual physical pin. -/
theorem SwitchControl.bound (h : d.SwitchControl t u S L U s z e)
    (hsub : (S : Set ℝ) ⊆ d.P.J) (hsep : d.separated L U s) :
    |d.prob t S L U s z - d.prob u S L U s z| ≤ e := by
  obtain ⟨hp,ts,c,c',ε,hs,h₁,h₂,hp₁,hp₂,ht,hε,budget⟩ := h
  have hm : |d.switched c S L U s z ts - d.switched c' S L U s z ts| ≤
      (ts.length:ℝ)*((ts.length:ℝ)+1)*ε := by
    rw [h₁.average hp, h₂.average hp]
    have hi (p : Process LocalizedSample) (hf : p.Fresh ts) :
        Integrable (fun B => p.value ts ts.length (d.retained L s z B)) (W : Measure Profile) := by
      have hu := hf.unit (le_refl ts.length)
      exact UnitTest.int ⟨hu.meas.comp (d.retained_meas L s z), fun _ => hu.range _⟩ _
    exact Process.average_bound (hi _ hp₁) (hi _ hp₂)
      fun _ => ht.bound hp₁ hp₂ hε le_rfl _
  have ha := switched_bound c t z hs hsub hsep
  have hb := switched_bound c' u z hs hsub hsep
  rw [abs_sub_comm] at ha
  refine (abs_sub_le _ (d.switched c S L U s z ts) _).trans ?_
  refine (add_le_add ha ((abs_sub_le _ (d.switched c' S L U s z ts) _).trans
    (add_le_add hm hb))).trans ?_
  linarith only [budget]

end KSZ.Window


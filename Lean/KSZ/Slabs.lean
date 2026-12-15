import KSZ.Characterization
import KSZ.Model
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.Probability.Independence.InfinitePi

/-!
Independence of time slabs in weak limits. Each observation is the whole
array indexed by two rational stations. Joint evaluation at moving space-time
coordinates is continuous, so the limiting factorization follows by taking
products of probability measures.
-/

open Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace KSZ
namespace Slabs

abbrev Pair := ℚ × ℚ
abbrev Observations := Pair → ℝ
abbrev Locations (n : ℕ) := Fin n → Pair → Domain

local instance (n : ℕ) : MeasurableSpace (Locations n) := borel (Locations n)
local instance (n : ℕ) : BorelSpace (Locations n) := ⟨rfl⟩

def readAt {n : ℕ} (d : Locations n) (i : Fin n) (K : Kernel) : Observations :=
  fun z => K (d i z)

theorem read_cont {n : ℕ} (d : Locations n) (i : Fin n) : Continuous (readAt d i) :=
  continuous_pi fun z => continuous_eval_const (d i z)

theorem all_cont {n : ℕ} :
    Continuous (fun p : Locations n × Kernel => fun i => readAt p.1 i p.2) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro z
  have h₁ : Continuous (fun p : Locations n × Kernel => p.1 i) := by fun_prop
  have h₂ : Continuous (fun p : Locations n × Kernel => p.1 i z) := by fun_prop
  exact continuous_snd.eval h₂

/-- Weak convergence of marked laws, with the mark a deterministic array
of evaluation points. -/
theorem moving {n : ℕ} {d : ℕ → Locations n} {a : Locations n}
    {ν : ℕ → Law} {μ : Law} (hd : Tendsto d atTop (𝓝 a))
    (hw : Tendsto ν atTop (𝓝 μ)) :
    Tendsto (fun k => (ν k).map (fun K i => readAt (d k) i K)) atTop
      (𝓝 (μ.map (fun K i => readAt a i K))) := by
  let F := fun p : Locations n × Kernel => fun i => readAt p.1 i p.2
  have hf : Continuous F := all_cont
  have eq (x : Locations n) (P : Law) :
      ((diracProba x).prod P).map F = P.map (fun K i => readAt x i K) := by
    apply Subtype.ext
    change (((Measure.dirac x).prod (P : Measure Kernel)).map F) = _
    have hmk : Measurable (Prod.mk x : Kernel → Locations n × Kernel) :=
      measurable_const.prodMk measurable_id
    rw [Measure.dirac_prod, Measure.map_map hf.measurable hmk]
    rfl
  have hprod : Tendsto (fun k => (diracProba (d k)).prod (ν k)) atTop
      (𝓝 ((diracProba a).prod μ)) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
      ((continuous_diracProba.continuousAt.tendsto.comp hd).prodMk_nhds hw)
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hprod hf
  simpa only [eq] using h

/-- A finite family of countable jointly sampled arrays. -/
theorem independent_limit {n : ℕ} {d : ℕ → Locations n} {a : Locations n}
    {ν : ℕ → Law} {μ : Law} (hd : Tendsto d atTop (𝓝 a))
    (hw : Tendsto ν atTop (𝓝 μ))
    (hi : ∀ᶠ k in atTop, iIndepFun (readAt (d k)) (ν k : Measure Kernel)) :
    iIndepFun (readAt a) (μ : Measure Kernel) := by
  let J (x : Locations n) (P : Law) := P.map (fun K i => readAt x i K)
  let M (x : Locations n) (P : Law) (i : Fin n) := P.map (readAt x i)
  have hj : Tendsto (fun k => J (d k) (ν k)) atTop (𝓝 (J a μ)) := moving hd hw
  have hmap (x : Locations n) (P : Law) (i : Fin n) :
      (J x P).map (fun v => v i) = M x P i := by
    apply Subtype.ext
    simp only [J, M, ProbabilityMeasure.val_eq_to_measure, ProbabilityMeasure.toMeasure_map]
    exact Measure.map_map (measurable_pi_apply i)
      (Measurable.of_eval fun j => (read_cont x j).measurable)
  have hm : Tendsto (fun k => M (d k) (ν k)) atTop (𝓝 (M a μ)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hj (continuous_apply i)
    simpa only [hmap] using h
  have hp : Tendsto (fun k => ProbabilityMeasure.pi (M (d k) (ν k))) atTop
      (𝓝 (ProbabilityMeasure.pi (M a μ))) :=
    ProbabilityMeasure.continuous_pi.continuousAt.tendsto.comp hm
  have eq : J a μ = ProbabilityMeasure.pi (M a μ) := by
    apply tendsto_nhds_unique_of_eventuallyEq hj hp
    filter_upwards [hi] with k hk
    apply Subtype.ext
    exact (iIndepFun_iff_map_fun_eq_pi_map
      (fun i => (read_cont (d k) i).measurable.aemeasurable)).mp hk
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (read_cont a i).measurable.aemeasurable)).mpr
  exact congrArg ProbabilityMeasure.toMeasure eq

def positions {n : ℕ} (q : Fin n → Times) : Locations n :=
  fun i z => ⟨((((q i).s : ℝ), (z.1:ℝ)), (((q i).t : ℝ), (z.2:ℝ))), (q i).lt⟩

end Slabs

/-- A rounded evaluation at every rational spatial pair, with independent
arrays when the original slabs have disjoint interiors. -/
def GridSlabs (laws : ℕ → Law) : Prop :=
  ∀ (n : ℕ) (q : Fin n → Times),
    (∀ i j, i ≠ j → (q i).t ≤ (q j).s ∨ (q j).t ≤ (q i).s) →
    ∃ d : ℕ → Slabs.Locations n, Tendsto d atTop (𝓝 (Slabs.positions q)) ∧
      ∀ᶠ k in atTop, iIndepFun (Slabs.readAt (d k)) (laws k : Measure Kernel)

theorem GridSlabs.limit {laws : ℕ → Law} (h : GridSlabs laws) {μ : Law} {φ : ℕ → ℕ}
    (hp : StrictMono φ) (hw : Tendsto (laws ∘ φ) atTop (𝓝 μ)) : SlabIndependent μ := by
  intro n q hq
  obtain ⟨d,hd,hi⟩ := h n q hq
  exact Slabs.independent_limit (hd.comp hp.tendsto_atTop) hw (hp.tendsto_atTop.eventually hi)

namespace Model
namespace Slabs

open KSZ.Slabs

/-- Use the same rounding rule on each occurrence of a time cut. -/
def layer (n : ℕ) (s : ℚ) : ℤ := ⌊N n * (s:ℝ)⌋

def cut (n : ℕ) (s : ℚ) : ℝ := (layer n s : ℝ) / N n

theorem Npos (n : ℕ) : 0 < N n := by unfold N; positivity

theorem cut_tendsto (s : ℚ) : Tendsto (fun n => cut n s) atTop (𝓝 (s:ℝ)) := by
  have h₁ : Tendsto (fun n => (s:ℝ) - 1 / N n) atTop (𝓝 (s:ℝ)) := by
    simpa only [N, sub_zero] using
      (tendsto_const_nhds (x := (s:ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le h₁ tendsto_const_nhds
  · intro n
    apply (le_div_iff₀ (Npos n)).mpr
    rw [sub_mul, div_mul_cancel₀ _ (Npos n).ne']
    unfold layer
    linarith [Int.lt_floor_add_one (N n * (s:ℝ))]
  · intro n
    apply (div_le_iff₀ (Npos n)).mpr
    rw [mul_comm]
    exact Int.floor_le _

theorem ordered (q : Times) : ∀ᶠ n in atTop, cut n q.s < cut n q.t :=
  (cut_tendsto q.s).eventually_lt (cut_tendsto q.t) q.lt

def point (n : ℕ) (q : Times) (z : Pair) : Domain :=
  if h : cut n q.s < cut n q.t then
    ⟨((cut n q.s, (z.1:ℝ)), (cut n q.t, (z.2:ℝ))), h⟩
  else ⟨(((q.s:ℝ), (z.1:ℝ)), ((q.t:ℝ), (z.2:ℝ))), q.lt⟩

theorem point_tendsto (q : Times) (z : Pair) :
    Tendsto (fun n => point n q z) atTop
      (𝓝 (⟨(((q.s:ℝ), (z.1:ℝ)), ((q.t:ℝ), (z.2:ℝ))), q.lt⟩ : Domain)) := by
  apply tendsto_subtype_rng.mpr
  refine (((cut_tendsto q.s).prodMk_nhds (tendsto_const_nhds (x := (z.1:ℝ)))).prodMk_nhds
    ((cut_tendsto q.t).prodMk_nhds (tendsto_const_nhds (x := (z.2:ℝ))))).congr' ?_
  filter_upwards [ordered q] with n hn
  simp only [point, dite_eq_left hn]

/-- The source is omitted. A grid value uses marks only on layers k+1 to l. -/
def rows (k l : ℤ) : Set Site := {z | k < z.1 + z.2 ∧ z.1 + z.2 ≤ l}

theorem height_local (r : Rule) {ω ω' : Noise} (p : Site) (n i : ℕ)
    (h : Set.EqOn ω ω' (rows (p.1+p.2) (p.1+p.2+n))) :
    height r ω p n i = height r ω' p n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have hu : ω (p.1 + i, p.2 + ((n+1 : ℕ) : ℤ) - i) =
        ω' (p.1 + i, p.2 + ((n+1 : ℕ) : ℤ) - i) := by
      apply h
      simp only [rows, Set.mem_ofPred_eq]
      omega
    have hh (j : ℕ) : height r ω p n j = height r ω' p n j := by
      apply ih
      intro z hz
      apply h
      exact ⟨hz.1, hz.2.trans (by omega)⟩
    simp only [height, hu, hh]

theorem grid_local (r : Rule) (c : Scales) (n : ℕ) {ω ω' : Noise}
    (k l i j : ℤ) (h : Set.EqOn ω ω' (rows k l)) :
    grid r c n ω k i l j = grid r c n ω' k i l j := by
  unfold grid
  split
  · have he : height r ω (i,k-i) (l-k).toNat (j-i).toNat =
        height r ω' (i,k-i) (l-k).toNat (j-i).toNat := by
      apply height_local
      intro p hp
      apply h
      simp only [rows, Set.mem_ofPred_eq] at hp ⊢
      omega
    rw [he]
  · rfl

def sites (n : ℕ) (q : Times) := rows (layer n q.s) (layer n q.t)

theorem slab_local (r : Rule) (c : Scales) (n : ℕ) (q : Times)
    (hq : cut n q.s < cut n q.t) {ω ω' : Noise} (h : Set.EqOn ω ω' (sites n q)) (z : Pair) :
    field r c n ω (point n q z) = field r c n ω' (point n q z) := by
  have hg (i j : ℤ) := grid_local r c n (layer n q.s) (layer n q.t) i j h
  simp only [point, dite_eq_left hq]
  simp only [field, ContinuousMap.coe_mk, interp, cut,
    mul_div_cancel₀ _ (Npos n).ne', lin_at, hg]

theorem layer_mono (n : ℕ) : Monotone (layer n) := by
  intro s t h
  exact Int.floor_mono (mul_le_mul_of_nonneg_left (by exact_mod_cast h) (Npos n).le)

theorem disjoint (n : ℕ) {p q : Times} (h : p.t ≤ q.s) :
    Disjoint (sites n p) (sites n q) := by
  apply Set.disjoint_left.mpr
  intro z hz hw
  exact (not_lt_of_ge (hz.2.trans (layer_mono n h))) hw.1


/-- Group the independent site marks into pairwise disjoint arrays. -/
theorem group_sites {m : ℕ} (e : Environment) (S : Fin m → Set Site)
    (hd : ∀ i j, i ≠ j → Disjoint (S i) (S j)) :
    iIndepFun (fun i (ω : Noise) (z : S i) => ω z) (e.law : Measure Noise) := by
  let T := fun i => ↥(S i)
  let P := (e.law : Measure Noise)
  let X := fun (i : Fin m) (z : T i) (ω : Noise) => ω (z:Site)
  let f := fun z : (i : Fin m) × T i => (z.2:Site)
  have hf : Function.Injective f := by
    rintro ⟨i,u⟩ ⟨j,v⟩ he
    change (u:Site) = (v:Site) at he
    have hij : i = j := by
      by_contra hn
      have hm : (v:Site) ∈ S i := he ▸ u.property
      exact Set.disjoint_left.mp (hd i j hn) hm v.property
    subst j
    have huv : u = v := Subtype.ext he
    rw [huv]
  have hind : iIndepFun (fun (z : (i : Fin m) × T i) ω => X z.1 z.2 ω) P :=
    e.independent.precomp hf
  have hi (i : Fin m) : iIndepFun (X i) P :=
    e.independent.precomp (show Function.Injective (fun z : T i => (z:Site)) from
      Subtype.val_injective)
  have hm (i : Fin m) (z : T i) : Measurable (X i z) := measurable_pi_apply _
  let curry := MeasurableEquiv.piCurry (fun (i : Fin m) (_ : T i) => ℝ)
  have eq : curry ∘ (fun ω (z : (i : Fin m) × T i) => X z.1 z.2 ω) =
      (fun ω i z => X i z ω) := by rfl
  have hjoint := (iIndepFun_iff_map_fun_eq_infinitePi_map
    (X := fun (z : (i : Fin m) × T i) ω => X z.1 z.2 ω) (P := P)
    (fun z => hm z.1 z.2)).mp hind
  change iIndepFun (fun i ω z => X i z ω) P
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map
    (fun i => Measurable.of_eval (hm i)), ← eq, ← Measure.map_map curry.measurable
      (Measurable.of_eval (fun z => hm z.1 z.2)), hjoint]
  unfold curry
  rw [Measure.infinitePi_map_piCurry (fun i j => P.map (X i j))]
  congrm Measure.infinitePi fun i => ?_
  exact ((iIndepFun_iff_map_fun_eq_infinitePi_map (X := X i) (P := P)
    (hm i)).mp (hi i)).symm

open Classical in
def extend (S : Set Site) (w : S → ℝ) (z : Site) :=
  if h : z ∈ S then w ⟨z,h⟩ else 0

theorem extend_meas (S : Set Site) : Measurable (extend S) := by
  apply Measurable.of_eval
  intro z
  by_cases h : z ∈ S
  · simp only [extend, dite_eq_left h]
    exact measurable_pi_apply _
  · simp only [extend, dite_eq_right h]
    exact measurable_const

theorem recover (S : Set Site) (ω : Noise) :
    Set.EqOn ω (extend S (fun z => ω z)) S := by
  intro z hz
  simp [extend, hz]

theorem independent_sites {m : ℕ} (e : Environment) (S : Fin m → Set Site)
    (hd : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (F : Fin m → Noise → Observations) (hm : ∀ i, Measurable (F i))
    (hl : ∀ i, ∀ ω ω', Set.EqOn ω ω' (S i) → F i ω = F i ω') :
    iIndepFun F (e.law : Measure Noise) := by
  have hin := (group_sites e S hd).comp (fun i => F i ∘ extend (S i))
    (fun i => (hm i).comp (extend_meas (S i)))
  exact hin.congr fun i => Eventually.of_forall fun ω =>
    (hl i ω _ (recover (S i) ω)).symm

/-- Moving from the environment measure to the law of the interpolated field. -/
theorem independent_map {m : ℕ} (e : Environment) (G : Noise → Kernel) (hg : Measurable G)
    (F : Fin m → Kernel → Observations) (hf : ∀ i, Measurable (F i))
    (h : iIndepFun (fun i => F i ∘ G) (e.law : Measure Noise)) :
    iIndepFun F ((e.law.map G) : Measure Kernel) := by
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hf i).aemeasurable)).mpr
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_map (Measurable.of_eval hf) hg]
  have he := (iIndepFun_iff_map_fun_eq_pi_map
    (fun i => ((hf i).comp hg).aemeasurable)).mp h
  refine he.trans ?_
  congrm Measure.pi fun i => ?_
  exact (Measure.map_map (hf i) hg).symm

end Slabs

/-- Every i.i.d. KSZ field has the rounded slab property. Spatial coordinates
can stay unrounded because station interpolation uses the same layers. -/
theorem gridSlabs (r : Rule) (c : Scales) (e : Environment) : GridSlabs (laws r c e) := by
  intro m q hq
  let d : ℕ → KSZ.Slabs.Locations m := fun n i => Slabs.point n (q i)
  refine ⟨d, tendsto_pi_nhds.mpr fun i =>
    tendsto_pi_nhds.mpr fun z => Slabs.point_tendsto (q i) z, ?_⟩
  have hgood : ∀ᶠ n in atTop, ∀ i, Slabs.cut n (q i).s < Slabs.cut n (q i).t :=
    eventually_all.mpr fun i => Slabs.ordered (q i)
  filter_upwards [hgood] with n hn
  apply Slabs.independent_map e _ (field_meas r c n)
    (KSZ.Slabs.readAt (d n)) (fun i => (KSZ.Slabs.read_cont _ i).measurable)
  have hd (i j : Fin m) (h : i ≠ j) :
      Disjoint (Slabs.sites n (q i)) (Slabs.sites n (q j)) := by
    rcases hq i j h with hl | hr
    · exact Slabs.disjoint n hl
    · exact (Slabs.disjoint n hr).symm
  apply Slabs.independent_sites e (fun i => Slabs.sites n (q i)) hd _
    (fun i => (KSZ.Slabs.read_cont _ i).measurable.comp (field_meas r c n))
  intro i ω ω' h
  funext z
  exact Slabs.slab_local r c n (q i) (hn i) h z

/-- Independence in a subsequential limit follows from the microscopic
environment and weak convergence, without an extra independence assumption. -/
theorem slabIndependent (r : Rule) (c : Scales) (e : Environment)
    {φ : ℕ → ℕ} {μ : Law} (hp : StrictMono φ)
    (hw : Tendsto (laws r c e ∘ φ) atTop (𝓝 μ)) : SlabIndependent μ :=
  (gridSlabs r c e).limit hp hw

end Model
end KSZ

import KSZ.Scales
import Mathlib.Probability.Independence.InfinitePi
open Filter Topology MeasureTheory ProbabilityTheory
open MeasureTheory.Measure
noncomputable section
namespace KSZ.Model

/-!
# Stationary layers

We start with independent differences and an independent layer of uniform
marks. A local resampling gives independent outgoing pairs. Separating the
horizontal and vertical edges into two independent arrays allows regrouping
at neighboring sites, including the case of an entire integer layer.
-/

namespace Stationary

abbrev iid (ι : Type*) {X : Type*} [MeasurableSpace X] (μ : Measure X) :=
  infinitePi (fun _ : ι => μ)

private theorem coord (ι : Type*) {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] {f : X → Y}
    (h : MeasurePreserving f μ ν) :
    MeasurePreserving (fun x : ι → X => fun i => f (x i)) (iid ι μ) (iid ι ν) := by
  refine ⟨Measurable.of_eval (fun i => h.measurable.comp (measurable_pi_apply i)), ?_⟩
  have hl := infinitePi_map_pi (fun _ : ι => μ) (f := fun _ => f)
    (fun _ => h.measurable)
  rw [h.map_eq] at hl
  exact hl

private theorem reindex {ι κ X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {a : κ → ι} (ha : Function.Injective a) :
    MeasurePreserving (fun x : ι → X => fun i => x (a i)) (iid ι μ) (iid κ μ) :=
  ⟨Measurable.of_eval (fun i => measurable_pi_apply (a i)),
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ => μ) ha⟩

private def zip {ι : Type*} (x : (ι → ℝ) × (ι → ℝ)) (i : ι) := (x.1 i, x.2 i)

private def unzip {ι : Type*} (x : ι → ℝ × ℝ) : (ι → ℝ) × (ι → ℝ) :=
  (fun i => (x i).1, fun i => (x i).2)

/-- Pairing two independent arrays coordinatewise preserves the product
structure. Prove this by viewing both as a single array on ι × Fin 2. -/
private theorem zip_law (ι : Type*) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasurePreserving zip ((iid ι μ).prod (iid ι ν)) (iid ι (μ.prod ν)) := by
  let m (j : Fin 2) := if j = 0 then μ else ν
  let : ∀ j, IsProbabilityMeasure (m j) := by
    intro j
    unfold m
    split <;> infer_instance
  let P := infinitePi (fun p : ι × Fin 2 => m p.2)
  let cols (w : ι × Fin 2 → ℝ) : (ι → ℝ) × (ι → ℝ) :=
    (fun i => w (i,0), fun i => w (i,1))
  have hc : MeasurePreserving cols P ((iid ι μ).prod (iid ι ν)) := by
    have hswap : MeasurePreserving (fun w : ι × Fin 2 → ℝ => fun p : Fin 2 × ι => w p.swap)
        P (infinitePi fun p : Fin 2 × ι => m p.1) :=
      ⟨Measurable.of_eval (fun i => measurable_pi_apply i.swap),
        Measure.map_infinitePi_infinitePi_of_inj (P := fun p : ι × Fin 2 => m p.2)
          (Equiv.prodComm (Fin 2) ι).injective⟩
    have hcur : MeasurePreserving (MeasurableEquiv.curry (Fin 2) ι ℝ)
        (infinitePi fun p : Fin 2 × ι => m p.1) (infinitePi fun j => iid ι (m j)) :=
      ⟨(MeasurableEquiv.curry _ _ _).measurable,
        infinitePi_map_curry (fun j (_ : ι) => m j)⟩
    have ht := measurePreserving_piFinTwo (fun j => iid ι (m j))
    rw [← infinitePi_eq_pi] at ht
    exact ht.comp (hcur.comp hswap)
  have hj : MeasurePreserving (zip ∘ cols) P (iid ι (μ.prod ν)) := by
    have hcur : MeasurePreserving (MeasurableEquiv.curry ι (Fin 2) ℝ) P
        (iid ι (infinitePi m)) :=
      ⟨(MeasurableEquiv.curry _ _ _).measurable, infinitePi_map_curry (fun _ : ι => m)⟩
    have ht := measurePreserving_piFinTwo m
    rw [← infinitePi_eq_pi] at ht
    exact (coord ι ht).comp hcur
  have hz : Measurable (zip (ι := ι)) := Measurable.of_eval fun i =>
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  refine ⟨hz, ?_⟩
  rw [← hc.map_eq, Measure.map_map hz hc.measurable]
  exact hj.map_eq

private theorem unzip_law (ι : Type*) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasurePreserving unzip (iid ι (μ.prod ν)) ((iid ι μ).prod (iid ι ν)) := by
  have hu : Measurable (unzip (ι := ι)) :=
    (Measurable.of_eval (fun i => (measurable_pi_apply i).fst)).prodMk
      (Measurable.of_eval (fun i => (measurable_pi_apply i).snd))
  have hz := zip_law ι μ ν
  refine ⟨hu, ?_⟩
  rw [← hz.map_eq, Measure.map_map hu hz.measurable]
  exact Measure.map_id

local instance : IsProbabilityMeasure Boundary.uniform where
  measure_univ := by
    rw [Boundary.uniform, Measure.restrict_apply_univ, Real.volume_Ioo]
    simp

local instance incoming_probability (b : Boundary) : IsProbabilityMeasure b.incoming := by
  unfold Boundary.incoming
  infer_instance

local instance diff_probability (b : Boundary) : IsProbabilityMeasure b.diffLaw := by
  have hm : Measurable Boundary.difference := measurable_fst.sub measurable_snd
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr
    (incoming_probability b)

/-- Incoming difference and fresh mark to outgoing edge increments. -/
def corner (r : Rule) (v : ℝ × ℝ) := (r.θ v.2 v.1, r.θ v.2 v.1 - v.1)

variable {b : Boundary} {r : Rule}

theorem corner_law (h : b.ConditionalQuantile r) :
    MeasurePreserving (corner r) (b.diffLaw.prod Boundary.uniform) b.incoming := by
  have hm : Measurable Boundary.difference := measurable_fst.sub measurable_snd
  have ht : Measurable (fun p : ℝ × ℝ => r.θ p.2 p.1) :=
    r.hθ.comp (measurable_snd.prodMk measurable_fst)
  have hf : Measurable (corner r) := ht.prodMk (ht.sub measurable_fst)
  have he := Measure.map_prod_map b.incoming Boundary.uniform hm measurable_id
  rw [Measure.map_id] at he
  refine ⟨hf, ?_⟩
  rw [Boundary.diffLaw, he, Measure.map_map hf (hm.prodMap measurable_id)]
  exact b.flip_product h

/-- Horizontal and vertical arrays are mutually independent, and each has
independent coordinates, after simultaneous resampling at all sites. -/
theorem edge_arrays (ι : Type*) (h : b.ConditionalQuantile r) :
    MeasurePreserving
      (fun p : (ι → ℝ) × (ι → ℝ) =>
        ((fun i => r.θ (p.2 i) (p.1 i)), (fun i => r.θ (p.2 i) (p.1 i) - p.1 i)))
      ((iid ι b.diffLaw).prod (iid ι Boundary.uniform))
      ((iid ι (b.μ : Measure ℝ)).prod (iid ι (b.ν : Measure ℝ))) :=
  (unzip_law ι _ _).comp
    ((coord ι (corner_law h)).comp (zip_law ι b.diffLaw Boundary.uniform))

/-- Select a horizontal edge at station a i and a vertical edge at station
d i for each new difference. The two selections may overlap each other. -/
def regroup {ι κ : Type*} (r : Rule) (a d : κ → ι)
    (p : (ι → ℝ) × (ι → ℝ)) (i : κ) :=
  r.θ (p.2 (a i)) (p.1 (a i)) - (r.θ (p.2 (d i)) (p.1 (d i)) - p.1 (d i))

theorem regroup_law {ι κ : Type*} {a d : κ → ι} (ha : Function.Injective a)
    (hd : Function.Injective d) (h : b.ConditionalQuantile r) :
    MeasurePreserving (regroup r a d)
      ((iid ι b.diffLaw).prod (iid ι Boundary.uniform)) (iid κ b.diffLaw) := by
  have hsel := (reindex (b.μ : Measure ℝ) ha).prod (reindex (b.ν : Measure ℝ) hd)
  have hpair := (zip_law κ (b.μ : Measure ℝ) (b.ν : Measure ℝ)).comp
    (hsel.comp (edge_arrays ι h))
  have hdiff : MeasurePreserving Boundary.difference b.incoming b.diffLaw :=
    ⟨measurable_fst.sub measurable_snd, rfl⟩
  exact (coord κ hdiff).comp hpair

/-- A finite window with n+1 input differences produces n independent
output differences. No identification of the two endpoints is made. -/
theorem finite_layer (n : ℕ) (h : b.ConditionalQuantile r) :
    MeasurePreserving (regroup r (@Fin.succ n) (@Fin.castSucc n))
      ((Measure.pi fun _ : Fin (n+1) => b.diffLaw).prod
       (Measure.pi fun _ : Fin (n+1) => Boundary.uniform))
      (Measure.pi fun _ : Fin n => b.diffLaw) := by
  have hl := regroup_law (Fin.succ_injective n) (Fin.castSucc_injective n) h
  simp only [iid, infinitePi_eq_pi] at hl
  exact hl

abbrev Layer := ℤ → ℝ

/-- The new difference at i is X'_i - Y'_{i-1}. -/
def update (r : Rule) : Layer × Layer → Layer := regroup r id (fun i => i-1)

/-- The gradient formula is exactly the difference of the original
height updates when the input is a profile H. -/
theorem gradient_update (r : Rule) (H U : Layer) (i : ℤ) :
    update r ((fun j => H j - H (j-1)), U) i =
      (H (i-1) + r.θ (U i) (H i - H (i-1))) -
      (H (i-1-1) + r.θ (U (i-1)) (H (i-1) - H (i-1-1))) := by
  simp only [update, regroup, id_eq]
  ring

theorem whole_layer (h : b.ConditionalQuantile r) :
    MeasurePreserving (update r) ((iid ℤ b.diffLaw).prod (iid ℤ Boundary.uniform))
      (iid ℤ b.diffLaw) :=
  regroup_law Function.injective_id (fun _ _ h' => sub_left_inj.mp h') h

/-- Iterate from one independent stationary profile through n fresh layers. -/
def run (r : Rule) : (n : ℕ) → Layer × (Fin n → Layer) → Layer
  | 0, p => p.1
  | n+1, p => run r n (update r (p.1, p.2 0), fun i => p.2 i.succ)

theorem run_law (h : b.ConditionalQuantile r) (n : ℕ) :
    MeasurePreserving (run r n)
      ((iid ℤ b.diffLaw).prod (Measure.pi fun _ : Fin n => iid ℤ Boundary.uniform))
      (iid ℤ b.diffLaw) := by
  induction n with
  | zero => exact measurePreserving_fst
  | succ n ih =>
    let starts := iid ℤ b.diffLaw
    let marks := iid ℤ Boundary.uniform
    let tail := Measure.pi fun _ : Fin n => marks
    have hhead := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => marks) 0
    have hsep := (MeasurePreserving.id starts).prod hhead
    have ha := (measurePreserving_prodAssoc starts marks tail).symm MeasurableEquiv.prodAssoc
    have hu := (whole_layer h).prod (MeasurePreserving.id tail)
    have he := ih.comp (hu.comp (ha.comp hsep))
    exact he

/-- Marks in layers k+1 through k+n of the given full-lattice array. -/
def innovations (k : ℤ) (n : ℕ) (ω : Noise) (t : Fin n) (i : ℤ) : ℝ :=
  ω (i, k + (t.val : ℤ) + 1 - i)

theorem innovations_law (e : Environment) (k : ℤ) (n : ℕ) :
    MeasurePreserving (innovations k n) (e.law : Measure Noise)
      (Measure.pi fun _ : Fin n => iid ℤ Boundary.uniform) := by
  have hω : (e.law : Measure Noise) = iid Site Boundary.uniform := by
    have hq := e.independent.map_fun_eq_infinitePi_map (fun p => measurable_pi_apply p)
    have hid : (fun ω : Noise => fun p => ω p) = id := rfl
    rw [hid, Measure.map_id] at hq
    simp_rw [e.uniform] at hq
    exact hq
  rw [hω, ← infinitePi_eq_pi]
  let pos (w : Fin n × ℤ) := (w.2, k + (w.1.val : ℤ) + 1 - w.2)
  have hinj : Function.Injective pos := by
    rintro ⟨t,i⟩ ⟨s,j⟩ he
    simp only [pos, Prod.mk.injEq] at he ⊢
    exact ⟨Fin.ext (by omega), he.1⟩
  have hcur : MeasurePreserving (MeasurableEquiv.curry (Fin n) ℤ ℝ)
      (iid (Fin n × ℤ) Boundary.uniform) (iid (Fin n) (iid ℤ Boundary.uniform)) :=
    ⟨(MeasurableEquiv.curry _ _ _).measurable,
      infinitePi_map_curry (fun (_ : Fin n) (_ : ℤ) => Boundary.uniform)⟩
  exact hcur.comp (reindex Boundary.uniform hinj)

/-- Starting from independent equilibrium differences on layer k, the whole
array of increments after n layers has its original product distribution. -/
theorem stationary (e : Environment) (h : b.ConditionalQuantile r) (k : ℤ) (n : ℕ) :
    MeasurePreserving
      (fun p : Layer × Noise => run r n (p.1, innovations k n p.2))
      ((iid ℤ b.diffLaw).prod (e.law : Measure Noise)) (iid ℤ b.diffLaw) :=
  (run_law h n).comp ((MeasurePreserving.id _).prod (innovations_law e k n))


/-- Integrate the initial differences to a two-sided walk pinned at zero. -/
def pinned (v : Layer) (i : ℤ) : ℝ :=
  (∑ j ∈ Finset.Ioc 0 i, v j) - ∑ j ∈ Finset.Ioc i 0, v j

def increments (H : Layer) (i : ℤ) : ℝ := H i - H (i-1)

theorem pinned_zero (v : Layer) : pinned v 0 = 0 := by simp [pinned]

theorem increments_pinned (v : Layer) : increments (pinned v) = v := by
  funext i
  unfold increments pinned
  by_cases hi : 0 < i
  · have he : Finset.Ioc 0 i = insert i (Finset.Ioc 0 (i-1)) := by
      ext j
      simp only [Finset.mem_insert, Finset.mem_Ioc]
      omega
    rw [he, Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega),
      Finset.Ioc_eq_empty (by omega : ¬ i < 0),
      Finset.Ioc_eq_empty (by omega : ¬ i-1 < 0)]
    simp
  · have he : Finset.Ioc (i-1) 0 = insert i (Finset.Ioc i 0) := by
      ext j
      simp only [Finset.mem_insert, Finset.mem_Ioc]
      omega
    rw [he, Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega),
      Finset.Ioc_eq_empty hi, Finset.Ioc_eq_empty (by omega : ¬ 0 < i-1)]
    ring

def advance (r : Rule) (H U : Layer) (i : ℤ) : ℝ :=
  H (i-1) + r.θ (U i) (H i - H (i-1))

def evolve (r : Rule) : (n : ℕ) → Layer → (Fin n → Layer) → Layer
  | 0, H, _ => H
  | n+1, H, U => evolve r n (advance r H (U 0)) (fun i => U i.succ)

theorem increments_evolve (r : Rule) (n : ℕ) (H : Layer) (U : Fin n → Layer) :
    increments (evolve r n H U) = run r n (increments H, U) := by
  induction n generalizing H with
  | zero => rfl
  | succ n ih =>
    rw [evolve, run, ih]
    have he : increments (advance r H (U 0)) = update r (increments H, U 0) :=
      funext (fun i => (gradient_update r H (U 0) i).symm)
    rw [he]

/-- Product invariance in terms of the actual height update. An independent
two-sided random walk at time k evolves under the given bulk environment.
Its differences at time k+n are again independent with the same marginal. -/
theorem stationary_heights (e : Environment) (h : b.ConditionalQuantile r) (k : ℤ) (n : ℕ) :
    MeasurePreserving
      (fun p : Layer × Noise =>
        increments (evolve r n (pinned p.1) (innovations k n p.2)))
      ((iid ℤ b.diffLaw).prod (e.law : Measure Noise)) (iid ℤ b.diffLaw) := by
  simp_rw [increments_evolve, increments_pinned]
  exact stationary e h k n

end Stationary
end KSZ.Model

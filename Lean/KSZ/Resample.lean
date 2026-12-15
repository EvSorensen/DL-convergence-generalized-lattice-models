import KSZ.PastFuture
import KSZ.Predict
import KSZ.StripMeas

/-!
# Resampling at deterministic cuts

A finite sum over possible tags reduces each restart to an ordinary
independence statement on a fixed pair of observation spaces.
-/

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace KSZ.Switch

variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]

theorem resample {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → X} {g : Ω → Y}
    (hi : IndepFun f g P) (hf : Measurable f) (hg : Measurable g)
    {E : Set (X × Y)} (he : MeasurableSet E) :
    P.real {ω | (f ω,g ω) ∈ E} =
    (P.prod P).real {w | (f w.1,g w.2) ∈ E} := by
  have hl := hi.map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable
  rw [Measure.map_prod_map P P hf hg] at hl
  have heq := congrArg (fun μ : Measure (X × Y) => μ E) hl
  simp only [Measure.map_apply (hf.prodMk hg) he,Measure.map_apply (hf.prodMap hg) he] at heq
  exact congrArg ENNReal.toReal heq

theorem split_tag {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    (k : Ω → ℕ) (hk : Measurable k) (hb : ∀ w, k w ≤ n)
    {E : Set Ω} (he : MeasurableSet E) :
    P.real E = ∑ j ∈ Finset.range (n+1), P.real {w | k w = j ∧ w ∈ E} := by
  let A (j : ℕ) := {w | k w = j ∧ w ∈ E}
  have ha (j : ℕ) : MeasurableSet (A j) := (measurableSet_eq_fun hk measurable_const).inter he
  have hd : (↑(Finset.range (n+1)) : Set ℕ).PairwiseDisjoint A := by
    rw [Set.pairwiseDisjoint_iff]
    rintro i _ j _ ⟨w,hw,hj⟩
    exact hw.1.symm.trans hj.1
  have hu : (⋃ j ∈ Finset.range (n+1), A j) = E := by
    ext w
    simp only [mem_iUnion]
    exact ⟨fun ⟨_,_,h⟩ => h.2,fun h =>
      ⟨k w,Finset.mem_range.mpr (Nat.lt_succ_of_le (hb w)),rfl,h⟩⟩
  exact (congrArg P.real hu.symm).trans (measureReal_biUnion_finset hd (fun j _ => ha j))

namespace Data

variable (e : Data) (ts : List ℝ) (n j : ℕ) (x : Carry)

def chosenStrip : Set Strip :=
  {p | (e.predict ts n j x p).tag = j ∧ (e.predict ts n j x p).live}

def stripCarry (p : Strip) := (e.predict ts n j x p).carry

theorem chosenStrip_meas : MeasurableSet (e.chosenStrip ts n j x) := by
  have h := family_strip e x.1 (startAt ts j)
  exact (measurableSet_eq_fun (h.first_tag ts n (show Measurable (fun _ : Strip => x)
    from measurable_const)) measurable_const).inter (h.first_live ts n measurable_const)

theorem stripCarry_meas : Measurable (e.stripCarry ts n j x) :=
  (family_strip e x.1 (startAt ts j)).first_carry ts n measurable_const

def testStrip (g : Carry → ℝ) := (e.chosenStrip ts n j x).indicator
  (fun p => g (e.stripCarry ts n j x p))

theorem testStrip_unit {g : Carry → ℝ} (hg : UnitTest g) :
    UnitTest (e.testStrip ts n j x g) := by
  refine ⟨(hg.meas.comp (e.stripCarry_meas ts n j x)).indicator
    (e.chosenStrip_meas ts n j x),?_⟩
  intro p
  unfold testStrip
  by_cases hp : p ∈ e.chosenStrip ts n j x
  · rw [indicator_of_mem hp]; exact hg.range _
  · rw [indicator_of_notMem hp]; exact ⟨le_rfl,zero_le_one⟩

def paired : Set (Strip × Remainder) :=
  {p | p.1 ∈ e.chosenStrip ts n j x ∧
    (e.fromRemainder p.2).resume ts (j-1) (e.stripCarry ts n j x p.1)}

theorem paired_meas : MeasurableSet (e.paired ts n j x) :=
  ((e.chosenStrip_meas ts n j x).preimage measurable_fst).inter
    (((family_remainder e).comp measurable_snd).resume ts (j-1)
      ((e.stripCarry_meas ts n j x).comp measurable_fst))

end Data
end KSZ.Switch

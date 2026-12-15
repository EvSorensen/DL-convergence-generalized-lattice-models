import KSZ.Cylinders
import KSZ.Observe
import KSZ.Tents

/-!
# Observations with a free vertical pin

The entire joint measure may be infinite. An observation at the input
origin suffices to recover any finite pin restriction.
-/
open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace KSZ.Probe

local instance (W : ProfileLaw) : SFinite (pinnedLaw W) := by
  unfold pinnedLaw
  infer_instance

def free (W : ProfileLaw) (μ : Law) (q : Times) : ArrayLaw :=
  ((pinnedLaw W).prod (μ : Measure Kernel)).map (record ∘ jointOutput q)

def box (k : ℕ) : Set (Index → ℝ) :=
  {v | v (Sum.inl 0) ∈ Icc (-(k:ℝ)) (k:ℝ)}

theorem restrict_free {W : ProfileLaw} (hw : TwoSided W) (μ : Law) (q : Times) (k : ℕ) :
    (free W μ q).restrict (box k) = (jointLaw W μ q k).map record := by
  have hs : MeasurableSet (box k) :=
    measurableSet_Icc.preimage (measurable_pi_apply _)
  have hz : ∀ᵐ b ∂pinnedLaw W, b.2 0 = 0 :=
    Measure.quasiMeasurePreserving_snd.ae (pinned_zero hw)
  have hp : ∀ᵐ p ∂(pinnedLaw W).prod (μ : Measure Kernel), p.1.2 0 = 0 :=
    Measure.quasiMeasurePreserving_fst.ae hz
  unfold free jointLaw pinWindow
  rw [Measure.restrict_map (record_measurable.comp (jointOutput_measurable q)) hs,
    Measure.map_map record_measurable (jointOutput_measurable q),
    Measure.restrict_prod_eq_prod_univ]
  apply congrArg (fun m : Measure (PinInput × Kernel) => m.map (record ∘ jointOutput q))
  apply Measure.restrict_congr_set
  filter_upwards [hp] with p h
  simp [box,record,jointOutput,pinBox,input,h]

/-- The output law in each finite list of constraints can be tested
against continuous tents. The assumptions describe each individual
evolution. A common sequence of test distributions approximates
deterministic tents, as in Section 6.8. -/
structure Admissible (W : ProfileLaw) (μ : Law) : Prop where
  paths : ∀ q, ∀ᵐ v ∂free W μ q, Regular v
  finite : ∀ q (s : Finset Index), Sum.inl 0 ∈ s → Sum.inr 0 ∈ s →
    ∀ a, free W μ q (cyl s a) ≠ ⊤

def Approximates {W : ProfileLaw} (μ : Law) (q : Times) (s : Finset Index)
    (a : Index → ℝ) (n : ℕ) (d : ℕ → Test W) : Prop :=
  Tendsto (fun j => ENNReal.ofReal (pairing μ (d j) 0))
    atTop (𝓝 (free W μ q (tent s a n)))

def TestApproximation (W : ProfileLaw) (μ ν : Law) : Prop :=
  ∀ q (s : Finset Index), Sum.inl 0 ∈ s → Sum.inr 0 ∈ s → ∀ a n,
    ∃ d : ℕ → Test W, Approximates μ q s a n d ∧ Approximates ν q s a n d

theorem determine {W : ProfileLaw} {μ ν : Law} (hw : TwoSided W)
    (hμ : Admissible W μ) (hν : Admissible W ν)
    (h : TestApproximation W μ ν)
    (he : ∀ d : Test W, pairing μ d 0 = pairing ν d 0) :
    JointWindows W μ ν := by
  intro q k
  have hall : free W μ q = free W ν q := by
    apply cylinders_unique_pair (Sum.inl 0) (Sum.inr 0)
    intro s a hi hj
    have ht : ∀ b n, free W μ q (tent s b n) = free W ν q (tent s b n) := by
      intro b n
      obtain ⟨d,hl,hr⟩ := h q s hi hj b n
      unfold Approximates at hl hr
      simp_rw [he] at hl
      exact tendsto_nhds_unique hl hr
    exact ⟨le_antisymm
      (cylinder_le s (hμ.paths q) (hν.finite q s hi hj) ht a)
      (cylinder_le s (hν.paths q) (hμ.finite q s hi hj) (fun b n => (ht b n).symm) a),
      hμ.finite q s hi hj a⟩
  apply of_record hw
  rw [← restrict_free hw, ← restrict_free hw, hall]

end KSZ.Probe

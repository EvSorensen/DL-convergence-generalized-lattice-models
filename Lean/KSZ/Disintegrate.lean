import KSZ.Limit
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
Recover almost-everywhere equality of the transition expectations from
equality of joint laws on bounded pin windows. The inputs to the transition
are evaluated on the full real line, even though the output is sampled on
the rationals. Products of measures always use an independent kernel.
-/

open Filter Topology MeasureTheory Set
noncomputable section
namespace KSZ

/-- Restriction to a dense countable set preserves the real supremum,
including the convention when a range is unbounded above. -/
theorem sup_rational {g : ℝ → ℝ} (hg : Continuous g) :
    (⨆ x : ℝ, g x) = ⨆ x : ℚ, g (x : ℝ) := by
  have den : DenseRange (fun q : ℚ => (q : ℝ)) := Rat.denseRange_cast
  have upper {c : ℝ} (h : ∀ q : ℚ, g (q : ℝ) ≤ c) (x : ℝ) : g x ≤ c :=
    den.induction_on (p := fun t => g t ≤ c) x (isClosed_le hg continuous_const) h
  by_cases h : BddAbove (range fun q : ℚ => g (q:ℝ))
  · have hu : ∀ x, g x ≤ ⨆ q : ℚ, g (q:ℝ) :=
      upper (fun q => le_ciSup h q)
    have hb : BddAbove (range g) := by
      refine ⟨⨆ q : ℚ, g (q:ℝ), ?_⟩
      rintro _ ⟨x,rfl⟩
      exact hu x
    exact le_antisymm (ciSup_le hu) (ciSup_le fun q => le_ciSup hb (q:ℝ))
  · have hn : ¬ BddAbove (range g) := by
      intro hb
      exact h (hb.mono (by
        rintro _ ⟨x,rfl⟩
        exact mem_range_self (x:ℝ)))
    exact (Real.sSup_of_not_bddAbove hn).trans (Real.sSup_of_not_bddAbove h).symm

/-- Joint measurability for a family of input paths and kernels on the
same measurable space. No independence or bound on the supremum is needed. -/
theorem measurable_transition_family {X : Type*} [MeasurableSpace X] (q : Times)
    {f : X → ℝ → ℝ} {K : X → Kernel}
    (hf : ∀ a, Continuous (f a)) (hm : ∀ x, Measurable fun a => f a x)
    (hk : Measurable K) : Measurable fun a => atRationals q (f a) (K a) := by
  apply Measurable.of_eval
  intro y
  let g := fun a x => f a x + q.sectionAt (K a) x (y:ℝ)
  have cg (a : X) : Continuous (g a) := (hf a).add
    ((q.continuous (K a)).comp (continuous_id.prodMk continuous_const))
  have eq : (fun a => atRationals q (f a) (K a) y) =
      (fun a => ⨆ r : ℚ, g a (r:ℝ)) := funext fun a => sup_rational (cg a)
  rw [eq]
  apply Measurable.iSup
  intro r
  have hd : Measurable fun a => q.sectionAt (K a) (r:ℝ) (y:ℝ) :=
    (ContinuousMap.measurable_eval
      (⟨((q.s,(r:ℝ)),(q.t,(y:ℝ))),q.lt⟩ : Domain)).comp hk
  exact (hm (r:ℝ)).add hd

theorem measurable_transition (q : Times) {f : ℝ → ℝ} (hf : Continuous f) :
    Measurable (atRationals q f) :=
  measurable_transition_family q (f := fun _ => f) (K := id)
    (fun _ => hf) (fun _ => measurable_const) measurable_id

abbrev PinInput := ℝ × Profile
abbrev JointOutput := PinInput × (ℚ → ℝ)

def pinBox (k : ℕ) : Set PinInput := Icc (-(k:ℝ)) (k:ℝ) ×ˢ univ

def pinWindow (W : ProfileLaw) (k : ℕ) := (pinnedLaw W).restrict (pinBox k)

instance (W : ProfileLaw) (k : ℕ) : IsFiniteMeasure (pinWindow W k) := by
  apply isFiniteMeasure_restrict.mpr
  unfold pinnedLaw pinBox
  rw [Measure.prod_prod, measure_univ, mul_one]
  exact measure_Icc_lt_top.ne

def jointOutput (q : Times) (p : PinInput × Kernel) : JointOutput :=
  (p.1, atRationals q (input p.1) p.2)

theorem jointOutput_measurable (q : Times) : Measurable (jointOutput q) := by
  refine measurable_fst.prodMk (measurable_transition_family q
    (f := fun p : PinInput × Kernel => input p.1) (K := Prod.snd) ?_ ?_ measurable_snd)
  · exact fun p => continuous_const.add p.1.2.continuous
  · intro x
    exact measurable_fst.fst.add ((ContinuousMap.measurable_eval x).comp measurable_fst.snd)

def jointLaw (W : ProfileLaw) (μ : Law) (q : Times) (k : ℕ) : Measure JointOutput :=
  ((pinWindow W k).prod (μ : Measure Kernel)).map (jointOutput q)

/-- The remaining input to the disintegration step is equality of the two
joint laws of the pin, centered initial path, and all rational outputs. -/
def JointWindows (W : ProfileLaw) (μ ν : Law) : Prop :=
  ∀ q k, jointLaw W μ q k = jointLaw W ν q k

theorem joint_integrable (W : ProfileLaw) (μ : Law) (q : Times) (ψ : Observable) (k : ℕ) :
    Integrable (fun p => ψ (jointOutput q p).2)
      ((pinWindow W k).prod (μ : Measure Kernel)) := by
  apply (integrable_const ‖ψ‖).mono'
    (ψ.continuous.measurable.comp (jointOutput_measurable q).snd).aestronglyMeasurable
  exact Eventually.of_forall fun p => ψ.norm_coe_le_norm _

/-- Fubini identifies the expectation integrated over each measurable input
set with an integral against the joint measure. -/
theorem joint_integral (W : ProfileLaw) (μ : Law) (q : Times) (ψ : Observable) (k : ℕ)
    {A : Set PinInput} (hA : MeasurableSet A) :
    (∫ b in A, expectation μ q ψ (input b) ∂pinWindow W k) =
      ∫ v in A ×ˢ univ, ψ v.2 ∂jointLaw W μ q k := by
  unfold jointLaw
  rw [setIntegral_map (f := fun v : JointOutput => ψ v.2) (hA.prod MeasurableSet.univ)
    (ψ.continuous.measurable.comp measurable_snd).aestronglyMeasurable
    (jointOutput_measurable q).aemeasurable]
  have he : jointOutput q ⁻¹' (A ×ˢ univ) = A ×ˢ (univ : Set Kernel) := by
    ext p; simp [jointOutput]
  rw [he, setIntegral_prod _ (joint_integrable W μ q ψ k).integrableOn]
  simp only [setIntegral_univ]
  rfl

namespace JointWindows
variable {W : ProfileLaw} {μ ν : Law}

theorem on_window (h : JointWindows W μ ν) (q : Times) (ψ : Observable) (k : ℕ) :
    ∀ᵐ b ∂pinWindow W k, expectation μ q ψ (input b) = expectation ν q ψ (input b) := by
  apply Integrable.ae_eq_of_forall_setIntegral_eq
    (fun b => expectation μ q ψ (input b)) (fun b => expectation ν q ψ (input b))
    (joint_integrable W μ q ψ k).integral_prod_left
    (joint_integrable W ν q ψ k).integral_prod_left
  intro s hs _
  rw [joint_integral W μ q ψ k hs, joint_integral W ν q ψ k hs, h q k]

/-- Equality for almost every Brownian input with integrated height.
The input measure on the full line is infinite. -/
theorem disintegrate (h : JointWindows W μ ν) (q : Times) (ψ : Observable) :
    ∀ᵐ b ∂pinnedLaw W, expectation μ q ψ (input b) = expectation ν q ψ (input b) := by
  have hgood : ∀ᵐ b ∂pinnedLaw W, ∀ k, b ∈ pinBox k →
      expectation μ q ψ (input b) = expectation ν q ψ (input b) := by
    apply ae_all_iff.mpr
    intro k
    exact (ae_restrict_iff' (measurableSet_Icc.prod MeasurableSet.univ)).mp
      (h.on_window q ψ k)
  filter_upwards [hgood] with b hb
  obtain ⟨k,hk⟩ := exists_nat_gt |b.1|
  exact hb k ⟨abs_le.mp hk.le, mem_univ _⟩

end JointWindows
end KSZ

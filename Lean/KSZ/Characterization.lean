import KSZ.Limit

/-!
The hypotheses in the common-landscape characterization. Only rational
source and target sites are needed here because the kernel is continuous.
The positive-duration case of monotonicity follows from superadditivity
alone. Independence is requested on the array of all rational entries
of each slab. This makes no independence assertion within one slab.
-/

open MeasureTheory ProbabilityTheory
noncomputable section
namespace KSZ

structure Seed where
  sites : Finset ℚ
  ne : sites.Nonempty
  height : ℚ → ℚ

def Seed.raise (f : Seed) (c : ℚ) : Seed :=
  {f with height := fun i => f.height i + c}

def response (K : Kernel) (q : Times) (f : Seed) (y : ℚ) : ℝ :=
  f.sites.sup' f.ne fun i => (f.height i : ℝ) + q.sectionAt K i y

theorem response_le_iff (K : Kernel) (q : Times) (f : Seed) (y : ℚ) (b : ℝ) :
    response K q f y ≤ b ↔
      ∀ i ∈ f.sites, (f.height i : ℝ) + q.sectionAt K i y ≤ b :=
  Finset.sup'_le_iff f.ne _

theorem response_shift (K : Kernel) (q : Times) (f : Seed) (c y : ℚ) :
    response K q (f.raise c) y = response K q f y + (c:ℝ) := by
  apply le_antisymm
  · apply (response_le_iff _ _ _ _ _).mpr
    intro i hi
    have h := (response_le_iff K q f y _).mp le_rfl i hi
    change ((f.height i + c : ℚ) : ℝ) + _ ≤ _
    rw [Rat.cast_add]
    linarith
  · apply (le_sub_iff_add_le).mp
    apply (response_le_iff _ _ _ _ _).mpr
    intro i hi
    have h := (response_le_iff K q (f.raise c) y _).mp le_rfl i hi
    change ((f.height i + c : ℚ) : ℝ) + q.sectionAt K i y ≤ _ at h
    rw [Rat.cast_add] at h
    linarith

def SuperadditiveAtCuts (K : Kernel) : Prop :=
  ∀ (p q r : Times), p.t = q.s → r.s = p.s → r.t = q.t →
    ∀ x z y : ℚ, p.sectionAt K x z + q.sectionAt K z y ≤ r.sectionAt K x y

def PreservesOrder (K : Kernel) : Prop :=
  ∀ (p q r : Times), p.t = q.s → r.s = p.s → r.t = q.t →
    ∀ f g : Seed, (∀ z ∈ g.sites, (g.height z : ℝ) ≤ response K p f z) →
      ∀ y : ℚ, response K q g y ≤ response K r f y

theorem order_of_superadditive {K : Kernel} (h : SuperadditiveAtCuts K) :
    PreservesOrder K := by
  intro p q r hp hq hr f g hg y
  apply (response_le_iff _ _ _ _ _).mpr
  intro z hz
  have hu : response K p f z ≤ response K r f y - q.sectionAt K z y := by
    apply (response_le_iff _ _ _ _ _).mpr
    intro i hi
    have hs := h p q r hp hq hr i z y
    have hm := (response_le_iff K r f y _).mp le_rfl i hi
    linarith
  exact (le_sub_iff_add_le).mp ((hg z hz).trans hu)

theorem order_same_start (K : Kernel) (q : Times) (f g : Seed)
    (h : ∀ z ∈ g.sites, z ∈ f.sites ∧ g.height z ≤ f.height z) (y : ℚ) :
    response K q g y ≤ response K q f y := by
  apply (response_le_iff _ _ _ _ _).mpr
  intro z hz
  have hs := h z hz
  have hm := (response_le_iff K q f y _).mp le_rfl z hs.1
  have ht : (g.height z : ℝ) ≤ f.height z := by exact_mod_cast hs.2
  linarith

def SlabIndependent (μ : Law) : Prop :=
  ∀ n : ℕ, ∀ q : Fin n → Times,
    (∀ i j, i ≠ j → (q i).t ≤ (q j).s ∨ (q j).t ≤ (q i).s) →
      iIndepFun (fun i (K : Kernel) (z : ℚ × ℚ) => (q i).sectionAt K z.1 z.2)
        (μ : Measure Kernel)

/-- External common-landscape input specialized to continuous kernels.
It is separate from verification of the hypotheses and does not depend
on the sequence of lattice laws or on any subsequence. -/
def Characterization (DL : Law) : Prop :=
  ∀ μ : Law, SlabIndependent μ →
    (∀ᵐ K ∂(μ : Measure Kernel), PreservesOrder K) →
    (∀ (K : Kernel) (q : Times) (f : Seed) (c y : ℚ), response K q (f.raise c) y = response K q f y + (c:ℝ)) →
    SameWedges μ DL → μ = DL

theorem identifyLaw {μ DL : Law} (dz : Characterization DL)
    (indep : SlabIndependent μ)
    (cut : ∀ᵐ K ∂(μ : Measure Kernel), SuperadditiveAtCuts K)
    (laws : SameWedges μ DL) : μ = DL :=
  dz μ indep (cut.mono fun _ hk => order_of_superadditive hk) response_shift laws

end KSZ

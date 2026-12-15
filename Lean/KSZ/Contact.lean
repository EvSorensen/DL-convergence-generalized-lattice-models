import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecificLimits.Basic

/-! The deterministic content of the one-sided contact estimate. -/

namespace KSZ
variable {X : Type*}

/-- Enlarge the upper barrier by η, the error in replacing the short-time
image of B by B itself. L does not yet include the independent shift S. -/
def Admissible (L U B : X → ℝ) (S η c : ℝ) : Prop :=
  ∀ z, L z + S ≤ B z + c ∧ B z + c ≤ U z + η

/-- Lower test expressed in the increments b of B about the cell center. -/
def LowerContact (L : X → ℝ) (x : X) (η : ℝ) (b : X → ℝ) : Prop :=
  ∀ z, L z - L x - b z ≤ 13 * η

/-- Upper test. The height u is the cell minimum of U. -/
def UpperContact (U : X → ℝ) (u η : ℝ) (b : X → ℝ) : Prop :=
  ∀ z, u + b z ≤ U z + 12 * η

theorem lower_inc (L : X → ℝ) (x : X) (η : ℝ) {b b' : X → ℝ}
    (h : b ≤ b') (e : LowerContact L x η b) : LowerContact L x η b' := by
  intro z
  linarith [h z, e z]

theorem upper_dec (U : X → ℝ) (u η : ℝ) {b b' : X → ℝ}
    (h : b ≤ b') (e : UpperContact U u η b') : UpperContact U u η b := by
  intro z
  linarith [h z, e z]

/-- The independent vertical shift and each admissible pin lie in intervals
of length at most 13η. The two necessary contact tests do not involve S.
Only L and B have oscillation bounds, at a minimizer y and a close point z. -/
theorem contactWindows {L U B : X → ℝ} {x y z : X} {η S c : ℝ}
    (hy : U y ≤ U z) (hLy : L x - L y ≤ η) (hLz : L z - L x ≤ η)
    (hBy : B x - B y ≤ η) (hgap : U z - (L z + S) < 10 * η)
    (ha : Admissible L U B S η c) :
    (U y - L x - 11 * η ≤ S ∧ S ≤ U y - L x + 2 * η) ∧
    (∀ c', Admissible L U B S η c' →
      L x + S - B x ≤ c' ∧ c' ≤ L x + S - B x + 13 * η) ∧
    LowerContact L x η (fun a => B a - B x) ∧
    UpperContact U (U y) η (fun a => B a - B x) := by
  have h₁ : U y ≤ L x + S + 11 * η := by linarith
  have h₂ : B x + c ≤ L x + S + 13 * η := by linarith [(ha y).2]
  refine ⟨⟨by linarith, by linarith [(ha y).1, (ha y).2]⟩, ?_, ?_, ?_⟩
  · intro c' h
    constructor
    · linarith [(h x).1]
    · linarith [(h y).2]
  · intro a
    dsimp
    linarith [(ha a).1]
  · intro a
    dsimp
    linarith [(ha x).1, (ha a).2]

/-- Pinning the bump at zero changes the objective by a constant only.
The minimizer after shifting must be in the enlarged cell D, with no
regularity hypothesis on U. -/
theorem bumpForcesHit (U B bump : X → ℝ) (D : Set X) (pin y z : X)
    {η : ℝ} (hη : 0 < η) (hBy : B y - B pin ≥ -η)
    (hH : UpperContact U (U y) η (fun a => B a - B pin))
    (hcell : bump y = 15 * η) (hoff : ∀ a ∉ D, bump a = 0)
    (c : ℝ) (hmin : ∀ a, U z - (B z + (bump z - c)) ≤
                              U a - (B a + (bump a - c))) : z ∈ D := by
  by_contra hz
  have h := hH z
  dsimp at h
  linarith [hoff z hz, hmin y]

/-- The upper grid must include a minimizer of U in each cell. -/
theorem upperGrid {U Y : X → ℝ} {y z : X} {ε : ℝ}
    (hmin : U y ≤ U z) (hosc : Y z - Y y ≤ ε) (htest : Y y ≤ U y) :
    Y z ≤ U z + ε := by
  linarith

/-- On a skipped step the margin of one state controls both tests and
the other state is safe at the next decision. -/
theorem skipSwitch {r m m' s : ℝ}
    (hr : 0 < r) (hlo : 29*r < 10*m) (hhi : m ≤ 4*r)
    (hosc : |m'-m| ≤ 11*r/10) (hsum : 99*r/10 ≤ m'+s) :
    18*r/10 < m' ∧ m' ≤ 51*r/10 ∧ 48*r/10 ≤ s ∧ 4*r < s := by
  obtain ⟨hl,hu⟩ := abs_le.mp hosc
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

end KSZ

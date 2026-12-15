import KSZ.SectionLaw

/-!
# Composition for the reference law

A least upper bound at every cut supplies the comparison against each
competitor as well as the supremum identity. The implicit boundedness
avoids relying on the default value of an unbounded real supremum.
-/
open MeasureTheory
noncomputable section
namespace KSZ

/-- Simultaneous composition at rational times, with arbitrary spatial sites. -/
def ReferenceComposition (ν : Law) : Prop :=
  ∀ᵐ K ∂(ν : Measure Kernel),
    ∀ p q r : Times, p.t = q.s → r.s = p.s → r.t = q.t → ∀ x y : ℝ,
      IsLUB (Set.range (fun z : ℝ => p.sectionAt K x z + q.sectionAt K z y))
        (r.sectionAt K x y)

namespace ReferenceComposition
variable {ν : Law}

theorem lower (h : ReferenceComposition ν) :
    ∀ᵐ K ∂(ν : Measure Kernel), SuperadditiveAtCuts K := by
  filter_upwards [h] with K hk p q r hp hs ht x z y
  exact (hk p q r hp hs ht x y).1 (Set.mem_range_self (z:ℝ))

theorem upper (h : ReferenceComposition ν) :
    ∀ᵐ K ∂(ν : Measure Kernel), UpperAtCuts K := by
  filter_upwards [h] with K hk p q r hp hs ht x y
  exact ((hk p q r hp hs ht x y).csSup_eq (Set.range_nonempty _)).symm.le

theorem semigroup (h : ReferenceComposition ν) (ht : TranslationInvariant ν)
    (hi : SlabIndependent ν) : SectionSemigroup ν :=
  sectionSemigroup ht hi h.lower h.upper

end ReferenceComposition
end KSZ


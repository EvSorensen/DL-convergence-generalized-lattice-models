import KSZ.EvenMark
import KSZ.WalkDonsker
import KSZ.WalkPin
import KSZ.WalkReverse
import KSZ.ReferencePin
import KSZ.ReferenceIntegrate

/-!
# The reference adjoint from any symmetric stationary lattice model

The exponential model is one instance of the following argument. Only
the two boundary laws of the reference must coincide. The candidate
kernel can have completely different boundary distributions.
-/
open MeasureTheory Filter Topology
noncomputable section
namespace KSZ.Model.Stationary
variable {b : Boundary} {r : Rule} {e : Environment} {μ : Law}

theorem lattice_balance (e : Environment) (h : b.PC r) (heq : b.μ = b.ν) :
    LatticeBalance b r e := stationary_reverse e h.toConditionalQuantile heq

theorem balance_of_symmetric_limit (h : b.PC r) (heq : b.μ = b.ν)
    (hk : Tendsto (laws r (b.pcScales h) e) atTop (𝓝 μ))
    (htail : SquareTail μ) (W : ProfileLaw) (hw : TwoSided W) :
    ReferenceBalance W μ := by
  rintro δ hd ⟨q,rfl⟩ T
  let p : Times := ⟨0,q,by rw [Rat.cast_zero]; exact hd⟩
  let φ := aligned q
  have hφ : StrictMono φ := aligned_mono q
  have hB := lattice_balance e h heq
  obtain ⟨ψ,_,hwk⟩ := pin_limit h htail hφ (hk.comp hφ.tendsto_atTop) hw
    (donsker h hw) p rfl T
  exact balance_at_limit T hwk fun n => hB.aligned_mark h heq p rfl (ψ n)

end KSZ.Model.Stationary

namespace KSZ
open Model

/-- A reference model on this project's grid whose two boundary laws
are equal. Instantiating this statement from rotated exponential LPP
requires matching the normalization and endpoint convention. -/
def SymmetricModelLimit (DL : Law) : Prop :=
  ∃ (b : Boundary) (r : Rule) (e : Environment) (h : b.PC r),
    b.μ = b.ν ∧ Tendsto (laws r (b.pcScales h) e) atTop (𝓝 DL)

theorem SymmetricModelLimit.adjoint {DL : Law} (h : SymmetricModelLimit DL)
    (ht : SquareTail DL) : ReferenceAdjoint DL := by
  obtain ⟨_,_,_,hpc,heq,hlim⟩ := h
  intro W hw δ hd hr T
  exact (Stationary.balance_of_symmetric_limit hpc heq hlim ht W hw _ hd hr T).integrated

end KSZ

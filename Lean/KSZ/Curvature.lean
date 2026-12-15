import KSZ.Average
import KSZ.Rigidity
import KSZ.ConvexMoment

/-!
# Strict curvature under polymer convexity

The difference law gives full support to I. Almost everywhere vanishing
would imply pointwise vanishing on I, followed by simultaneous rigidity
of the quantiles. This contradicts the product law with two nonconstant
marginals.
-/
open MeasureTheory Filter Topology Set TopologicalSpace
noncomputable section
namespace KSZ.Model.Boundary

variable {b : Boundary} {r : Rule}

private theorem mark_mem : ∀ᵐ u ∂uniform, u ∈ Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo

private theorem on_support {g : ℝ → ℝ} (hc : ContinuousOn g b.I)
    (h : g =ᵐ[b.diffLaw] 0) : ∀ x ∈ b.I, g x = 0 := by
  intro x hx
  by_contra hn
  have hd := dist_pos.mpr hn
  obtain ⟨δ,hδ,hm⟩ := Metric.continuousWithinAt_iff.mp (hc x hx) _ hd
  obtain ⟨y,hy,hI,he⟩ := ((frequently_ae_mem_iff.mpr (hx _ hδ).ne').and_eventually
    ((ae_I b).and h)).exists
  have hsmall := hm hI (Metric.mem_ball.mp hy)
  change g y = 0 at he
  rw [he,dist_comm] at hsmall
  exact lt_irrefl _ hsmall

private theorem mean_midpoint (h : b.PC r) (hz : ∀ x ∈ b.I, b.residual r x = 0)
    {v w : ℝ} (hv : v ∈ b.I) (hw : w ∈ b.I) (hm : (v+w)/2 ∈ b.I) :
    average r v + average r w - 2 * average r ((v+w)/2) = 0 := by
  have eq (x : ℝ) (hx : x ∈ b.I) :
      (average r x - meanOf b.μ) / b.A +
      (average r x - x - meanOf b.ν) / b.B = 0 :=
    (h.residual_eq hx).symm.trans (hz x hx)
  have hp : 0 < b.A⁻¹ + b.B⁻¹ := add_pos (inv_pos.mpr b.hA) (inv_pos.mpr b.hB)
  refine (mul_eq_zero.mp (show (average r v + average r w - 2 * average r ((v+w)/2)) *
      (b.A⁻¹ + b.B⁻¹) = 0 from ?_)).resolve_right hp.ne'
  have e₁ := eq v hv
  have e₂ := eq w hw
  have e₃ := eq _ hm
  simp only [div_eq_mul_inv] at e₁ e₂ e₃ ⊢
  linarith only [e₁,e₂,e₃]

private theorem rigid_pair_ae (h : b.PC r) (hz : ∀ x ∈ b.I, b.residual r x = 0)
    {v w : ℝ} (hv : v ∈ b.I) (hw : w ∈ b.I) :
    ∀ᵐ u ∂uniform, r.θ u v = r.θ u w ∨ r.θ u v - v = r.θ u w - w := by
  have hm : (v+w)/2 ∈ b.I := by
    rcases le_total v w with hh | hh
    · exact h.interval.out hv hw ⟨by linarith,by linarith⟩
    · exact h.interval.out hw hv ⟨by linarith,by linarith⟩
  let f := fun u => r.θ u v + r.θ u w - 2 * r.θ u ((v+w)/2)
  have hi := b.theta_integrable h _ hv
  have hj := b.theta_integrable h _ hw
  have hk := (b.theta_integrable h _ hm).const_mul (2:ℝ)
  have hfi : Integrable f uniform := (hi.add hj).sub hk
  have hfn : 0 ≤ᵐ[uniform] f :=
    mark_mem.mono fun _ hu => sub_nonneg.mpr (h.midpoint_le hu hv hw)
  have hzero : ∫ u, f u ∂uniform = 0 := by
    unfold f
    have hij : Integrable (fun u => r.θ u v + r.θ u w) uniform := hi.add hj
    rw [integral_sub hij hk, integral_add hi hj, integral_const_mul]
    exact mean_midpoint h hz hv hw hm
  filter_upwards [mark_mem,(integral_eq_zero_iff_of_nonneg_ae hfn hfi).mp hzero] with u hu he
  exact (h.midpoint_eq_iff hu hv hw).mp (sub_eq_zero.mp he).symm

theorem PC.residual_nonzero (h : b.PC r) : ¬ b.residual r =ᵐ[b.diffLaw] 0 := by
  intro hz
  have he := on_support h.residual_continuous hz
  let : Nonempty ↥b.I := b.support_nonempty.to_subtype
  let x := denseSeq ↥b.I
  have hd : DenseRange x := denseRange_denseSeq _
  let P (u : ℝ) (z : ↥b.I × ↥b.I) :=
    r.θ u z.1 = r.θ u z.2 ∨ r.θ u z.1 - z.1.val = r.θ u z.2 - z.2.val
  have hseq : ∀ᵐ u ∂uniform, ∀ k : ℕ × ℕ, P u (Prod.map x x k) := by
    apply ae_all_iff.mpr
    intro k
    exact rigid_pair_ae h he (x k.1).property (x k.2).property
  apply h.not_rigid
  filter_upwards [mark_mem,hseq] with u hu hs
  have hc : Continuous (fun v : ↥b.I => r.θ u v) := (h.continuousOn hu).domRestrict
  have hc' : Continuous (fun v : ↥b.I => r.θ u v - v.val) := hc.sub continuous_subtype_val
  have closed : IsClosed {z | P u z} := by
    unfold P
    rw [ofPred_or]
    exact (isClosed_eq (hc.comp continuous_fst) (hc.comp continuous_snd)).union
      (isClosed_eq (hc'.comp continuous_fst) (hc'.comp continuous_snd))
  apply rigid_of_pairs
  intro v hv w hw
  exact (hd.prodMap hd).induction_on (p := P u) (⟨v,hv⟩,⟨w,hw⟩) closed hs

/-- The strict sign in the normalization is a consequence of the model. -/
theorem PC.C3_pos (h : b.PC r) : 0 < b.C3 := by
  rw [← b.integral_sq_residual h]
  exact KSZ.convex_moment_pos (ae_I b) h.residual_convex
    (b.residual_integrable h) (b.mul_residual_integrable h) (b.sq_residual_integrable h)
    (b.integral_residual h) (b.integral_mul_residual h) h.residual_nonzero

/-- Working scales for the model, with no curvature hypothesis. -/
def pcScales (b : Boundary) {r : Rule} (h : b.PC r) : Scales := b.scales h.C3_pos

theorem PC.D_pos (h : b.PC r) : 0 < b.D := b.D_pos h.C3_pos

end KSZ.Model.Boundary

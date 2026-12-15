import KSZ.Lower

/-!
# Excluding a mixture of flat and unit-slope quantiles

If a quantile has zero midpoint deficit on every pair under (PC), at
least one of the two increments is constant as the difference varies.
A finite edge score then bounds the support of the difference on at
least one side. Any constant increment must be an extremum of its own
support. Two distinct support points in each coordinate give a rectangle
which this coupling misses, contradicting independence.
-/

open MeasureTheory Filter Topology Set
noncomputable section
namespace KSZ.Model.Boundary

variable {b : Boundary} {r : Rule}

/-- Everywhere in the support, the same coordinate is constant. -/
def Rigid (b : Boundary) (r : Rule) (u : ℝ) : Prop :=
  (∀ v ∈ b.I, ∀ w ∈ b.I, r.θ u v = r.θ u w) ∨
  (∀ v ∈ b.I, ∀ w ∈ b.I, r.θ u v - v = r.θ u w - w)

theorem rigid_of_pairs {u : ℝ}
    (h : ∀ v ∈ b.I, ∀ w ∈ b.I, r.θ u v = r.θ u w ∨
      r.θ u v - v = r.θ u w - w) : b.Rigid r u := by
  unfold Rigid
  by_cases he : ∀ v ∈ b.I, ∀ w ∈ b.I, r.θ u v = r.θ u w
  · exact Or.inl he
  push Not at he
  obtain ⟨x,hx,y,hy,hxy⟩ := he
  have eq := (h x hx y hy).resolve_left hxy
  have ha (z : ℝ) (hz : z ∈ b.I) : r.θ u z - z = r.θ u x - x := by
    rcases h z hz x hx with h₁ | h₁
    · exact ((h z hz y hy).resolve_left (fun h₂ => hxy (h₁.symm.trans h₂))).trans eq.symm
    · exact h₁
  exact Or.inr fun v hv w hw => (ha v hv).trans (ha w hw).symm

private theorem distinct_support (μ : ProbabilityMeasure ℝ) (h : 0 < varOf μ) :
    ∃ x ∈ supp (μ : Measure ℝ), ∃ y ∈ supp (μ : Measure ℝ), x < y := by
  by_contra! he
  obtain ⟨x,hx⟩ := (supp_ae (μ : Measure ℝ)).exists
  have hc : ∀ᵐ y ∂(μ : Measure ℝ), y = x :=
    (supp_ae _).mono fun y hy => le_antisymm (he x hx y hy) (he y hy x hx)
  have hm : meanOf μ = x := by
    unfold meanOf
    rw [integral_congr_ae (show (fun z => z) =ᵐ[(μ : Measure ℝ)] fun _ => x from hc)]
    simp
  have hz : (fun y => (y - meanOf μ)^2) =ᵐ[(μ : Measure ℝ)] fun _ => (0:ℝ) := by
    filter_upwards [hc] with y hy
    simp [hy,hm]
  rw [varOf_eq, integral_congr_ae hz] at h
  simp at h

private theorem shift_upper {s : Set ℝ} (hb : BddAbove s) (hn : s.Nonempty)
    {d : ℝ} (hs : ∀ z ∈ s, z+d ∈ s) : d ≤ 0 := by
  have hu : sSup s ≤ sSup s - d :=
    csSup_le hn (fun z hz => le_sub_iff_add_le.mpr (le_csSup hb (hs z hz)))
  linarith

private theorem shift_lower {s : Set ℝ} (hb : BddBelow s) (hn : s.Nonempty)
    {d : ℝ} (hs : ∀ z ∈ s, z+d ∈ s) : 0 ≤ d := by
  have hu : sInf s - d ≤ sInf s :=
    le_csInf hn (fun z hz => sub_le_iff_le_add.mpr (csInf_le hb (hs z hz)))
  linarith

theorem support_nonempty (b : Boundary) : b.I.Nonempty := by
  obtain ⟨x,hx⟩ := (supp_ae (b.μ : Measure ℝ)).exists
  obtain ⟨y,hy⟩ := (supp_ae (b.ν : Measure ℝ)).exists
  exact ⟨x-y,support_diff hx hy⟩

private theorem realize (h : b.PC r) (hr : ∀ᵐ u ∂uniform, b.Rigid r u)
    {A B : Set ℝ} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (hA : 0 < (b.μ : Measure ℝ) A) (hB : 0 < (b.ν : Measure ℝ) B) :
    ∃ u v : ℝ, v ∈ b.I ∧ r.θ u v ∈ A ∧ r.θ u v - v ∈ B ∧
      b.Rigid r u ∧ (∀ w ∈ b.I, Pairs b r u w) := by
  let : SFinite uniform := by unfold uniform; infer_instance
  have hm : Measurable difference := measurable_fst.sub measurable_snd
  have hf : Measurable (flip r) := by
    have hh := r.hθ.comp (measurable_snd.prodMk (hm.comp measurable_fst))
    exact hh.prodMk (hh.sub (hm.comp measurable_fst))
  have hs : (b.incoming.prod uniform) (flip r ⁻¹' (A ×ˢ B)) ≠ 0 := by
    rw [← Measure.map_apply hf (ha.prod hb), b.flip_product h.toConditionalQuantile,
      incoming, Measure.prod_prod]
    exact mul_ne_zero hA.ne' hB.ne'
  have hv : ∀ᵐ p ∂b.incoming.prod uniform, difference p.1 ∈ b.I :=
    Measure.quasiMeasurePreserving_fst.ae
      (ae_of_ae_map (p := fun x => x ∈ b.I) hm.aemeasurable (ae_I b))
  have hu : ∀ᵐ u ∂uniform, b.Rigid r u ∧ ∀ w ∈ b.I, Pairs b r u w := by
    have hi : ∀ᵐ u ∂uniform, u ∈ Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo
    filter_upwards [hr,hi,pair_ae h] with u h₁ h₂ h₃
    exact ⟨h₁,pair_all h h₂ h₃⟩
  obtain ⟨p,hp,hvp,hup⟩ := ((frequently_ae_mem_iff.mpr hs).and_eventually (hv.and (Measure.quasiMeasurePreserving_snd.ae hu))).exists
  exact ⟨p.2,difference p.1,hvp,hp.1,hp.2,hup⟩

private theorem displacement {u v x y : ℝ}
    (hu : b.Rigid r u) (hp : ∀ w ∈ b.I, Pairs b r u w) (hv : v ∈ b.I)
    (hx : x ∈ supp (b.μ : Measure ℝ)) (hy : y ∈ supp (b.ν : Measure ℝ)) :
    (∀ w ∈ b.I, w + (x - r.θ u v) ∈ b.I) ∨
    (∀ w ∈ b.I, w + (r.θ u v - v - y) ∈ b.I) := by
  rcases hu with hf | hf
  · left
    intro w hw
    rw [hf v hv w hw, show w + (x - r.θ u w) = x - (r.θ u w - w) by ring]
    exact support_diff hx (hp _ hw).2
  · right
    intro w hw
    rw [hf v hv w hw, show w + (r.θ u w - w - y) = r.θ u w - y by ring]
    exact support_diff (hp _ hw).1 hy

/-- Nondegenerate product marginals rule out almost sure rigidity. -/
theorem PC.not_rigid (h : b.PC r) : ¬ ∀ᵐ u ∂uniform, b.Rigid r u := by
  intro hr
  let : IsProbabilityMeasure uniform := by
    rw [isProbabilityMeasure_iff,uniform,Measure.restrict_apply_univ,Real.volume_Ioo]
    norm_num
  obtain ⟨x,hx,X,hX,ltx⟩ := distinct_support _ b.hA
  obtain ⟨y,hy,Y,hY,lty⟩ := distinct_support _ b.hB
  obtain ⟨u,hu,ha,hb⟩ := (hr.and h.edges).exists
  obtain ⟨z,hz⟩ := b.support_nonempty
  rcases hu with hf | hf
  · have bound : BddAbove b.I := by
      refine ⟨r.θ u z - r.b u, fun w hw => ?_⟩
      have hle := hb.1 (mem_image_of_mem _ hw)
      change r.b u ≤ r.θ u w - w at hle
      linarith [hf z hz w hw]
    obtain ⟨a,v,hv,hl,hh,hrg,hp⟩ := realize h hr measurableSet_Iio measurableSet_Ioi
      (hx (Iio X) (Iio_mem_nhds ltx)) (hY (Ioi y) (Ioi_mem_nhds lty))
    change r.θ a v < X at hl
    change y < r.θ a v - v at hh
    rcases displacement hrg hp hv hX hy with h₁ | h₁ <;>
      linarith [shift_upper bound b.support_nonempty h₁]
  · have bound : BddBelow b.I := by
      refine ⟨r.a u - (r.θ u z - z), fun w hw => ?_⟩
      have hle := ha.1 (mem_image_of_mem _ hw)
      change r.a u ≤ r.θ u w at hle
      linarith [hf z hz w hw]
    obtain ⟨a,v,hv,hh,hl,hrg,hp⟩ := realize h hr measurableSet_Ioi measurableSet_Iio
      (hX (Ioi x) (Ioi_mem_nhds ltx)) (hy (Iio Y) (Iio_mem_nhds lty))
    change x < r.θ a v at hh
    change r.θ a v - v < Y at hl
    rcases displacement hrg hp hv hx hY with h₁ | h₁ <;>
      linarith [shift_lower bound b.support_nonempty h₁]

end KSZ.Model.Boundary

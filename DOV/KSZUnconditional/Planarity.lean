import KSZ.CutLaw

/-!
# Order inequalities on the continuous domain

Select approximating environments once, before choosing any real
endpoints. The lattice inequalities hold at all vertices of each
sample. The rounded coordinates of each fixed test are eventually
feasible and converge to the requested real coordinates.
-/

open Filter Topology MeasureTheory KSZ.Model
noncomputable section
namespace KSZ.Unconditional

def Super (K : Kernel) : Prop :=
  ∀ {s u t : ℝ} (hs : s < u) (ht : u < t) (x z y : ℝ),
    atPair hs K x z + atPair ht K z y ≤ atPair (hs.trans ht) K x y

def Planar (K : Kernel) : Prop :=
  ∀ {s t : ℝ} (h : s < t) {x x' y y' : ℝ}, x ≤ x' → y ≤ y' →
    atPair h K x y' + atPair h K x' y ≤ atPair h K x y + atPair h K x' y'

variable {b : Boundary} {r : Rule} {e : Environment} {μ : Law} {φ : ℕ → ℕ}

theorem super_limit (pc : b.PC r) (hφ : StrictMono φ)
    (hl : Tendsto (laws r (b.pcScales pc) e ∘ φ) atTop (𝓝 μ)) :
    ∀ᵐ K ∂(μ : Measure Kernel), Super K := by
  let c := b.pcScales pc
  have good : ∀ᵐ ω ∂(e.law : Measure Noise), ∀ n k i l j m d,
      (i ≤ j ∧ k-i ≤ l-j) → (j ≤ d ∧ l-j ≤ m-d) →
        grid r c n ω k i l j + grid r c n ω l j m d ≤ grid r c n ω k i m d := by
    simp only [ae_all_iff]
    intro n k i l j m d h₁ h₂
    exact grid_super b r e pc pc.C3_pos n k i l j m d h₁ h₂
  filter_upwards [approximate_law hφ hl good] with K hK
  obtain ⟨ψ,ω,hψ,hω,hw⟩ := hK
  intro s u t hs ht x z y
  apply le_of_tendsto_of_tendsto
    ((fixed_grid_lim hψ hw hs x z).add (fixed_grid_lim hψ hw ht z y))
    (fixed_grid_lim hψ hw (hs.trans ht) x y)
  filter_upwards [hψ.eventually (feasible c hs x z), hψ.eventually (feasible c ht z y)]
    with n ha hb
  exact hω n _ _ _ _ _ _ _ ha.2 hb.2

theorem planar_limit (pc : b.PC r) (hφ : StrictMono φ)
    (hl : Tendsto (laws r (b.pcScales pc) e ∘ φ) atTop (𝓝 μ)) :
    ∀ᵐ K ∂(μ : Measure Kernel), Planar K := by
  let c := b.pcScales pc
  filter_upwards [approximate_law hφ hl (grid_monge b r e pc)] with K hK
  obtain ⟨ψ,ω,hψ,hω,hw⟩ := hK
  intro s t h x x' y y' hx hy
  apply le_of_tendsto_of_tendsto
    ((fixed_grid_lim hψ hw h x y').add (fixed_grid_lim hψ hw h x' y))
    ((fixed_grid_lim hψ hw h x y).add (fixed_grid_lim hψ hw h x' y'))
  filter_upwards [hψ.eventually (feasible c h x' y), hψ.eventually (feasible c h x y')]
    with n ha hb
  exact hω n _ _ _ _ _ _ _ (ri_mono c _ s hx) (ri_mono c _ t hy) ha.2.1 hb.2.2

end KSZ.Unconditional

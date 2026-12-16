import KSZ.Work.LAT12
import KSZ.Work.LAT13

/-!
# Lattice estimates on translated boxes, slabs and compact windows

The two moving-frame bounds hold throughout one common tilt interval.
At zero tilt use the original characteristic and plane. For the compact
estimate we put feasibility and the sharp bound on one event for all
endpoint pairs. Its constants precede the radius, minimum gap, lattice
threshold, environment and tail parameter. Slab estimates below use
the actual layer difference for spatial and vertical normalization.
-/

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace KSZ.Work.LAT80
open KSZ.Model KSZ.Work.LAT10

variable {b : Boundary} {r : Rule}

/-- A common tilt interval for both local estimates, with arbitrary translates.
The constants in the first estimate may depend on the chosen widths and
lower time cutoff. The two-box estimate allows arbitrary separation. -/
def Moving (J : TiltWindow b r) (δ : ℝ) : Prop :=
  (∀ t W : ℝ, 0 < t → 0 < W → ∃ A q : ℝ, 0 < A ∧ 0 < q ∧
    ∀ s ∈ Icc (-δ) δ, ∀ (e : Environment) (K U m a : ℝ), 1 ≤ m → 1 ≤ a →
      (e.law : Measure Noise) {ω | ∃ k i l j : ℤ,
        InBox (b.velocity s) K U (W*m) (W*m^(2/3:ℝ)) k i ∧
        InBox (b.velocity s) K U (W*m) (W*m^(2/3:ℝ)) l j ∧
        Feasible k i l j ∧ t*m ≤ (l:ℝ)-k ∧ A*a*m^(1/3:ℝ) < |centeredHeight J s ω k i l j|} ≤
          ENNReal.ofReal (A * Real.exp (-q*a))) ∧
  ∃ A q : ℝ, 0 < A ∧ 0 < q ∧
    ∀ s ∈ Icc (-δ) δ, ∀ (e : Environment) (K U L V m a : ℝ), 1 ≤ m → 1 ≤ a →
      (e.law : Measure Noise) {ω | ∃ k i l j : ℤ,
        InBox (b.velocity s) (K-m/2) (U-m^(2/3:ℝ)/2) m (m^(2/3:ℝ)) k i ∧
        InBox (b.velocity s) (L-m/2) (V-m^(2/3:ℝ)/2) m (m^(2/3:ℝ)) l j ∧
        Feasible k i l j ∧ m/2 ≤ (l:ℝ)-k ∧ (l:ℝ)-k ≤ 2*m ∧
        A*a*m^(1/3:ℝ) - q*(V-U)^2/m < centeredHeight J s ω k i l j} ≤
          ENNReal.ofReal (A * Real.exp (-q*a))

private theorem mass {μ : Measure Noise} [IsFiniteMeasure μ] {S : Set Noise} {A : ℝ}
    (h : μ.real S ≤ A) : μ S ≤ ENNReal.ofReal A := by
  simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ S)] using
    ENNReal.ofReal_le_ofReal h

theorem moving (src : IN01.Source) (pc : b.PC r) :
    ∃ (J : TiltWindow b r) (δ : ℝ), 0 < δ ∧ Icc (-δ) δ ⊆ Ioo J.lo J.hi ∧ Moving J δ := by
  obtain ⟨J,K,K₀,δ,_,hd,hs,hK,hi,hK₀,h₀,hm⟩ := exists_tiltWindow_with_K₀ pc
  refine ⟨J,δ,hd,hs,?_,?_⟩
  · intro t W ht hW
    obtain ⟨A,hA,q,hq,h⟩ := LAT11.box src J hK hi hK₀ h₀ ht hW
    exact ⟨A,q,hA,hq,fun s hδ e K U m a hm' ha =>
      mass (h s (hm s hδ).1 (hm s hδ).2 e K U m a hm' ha)⟩
  · obtain ⟨A,hA,q,hq,h⟩ := LAT11.two_box src J hK hi hK₀ h₀
    exact ⟨A,q,hA,hq,fun s hδ e K U L V m a hm' ha =>
      mass (h s (hm s hδ).1 (hm s hδ).2 e K U L V m a hm' ha)⟩

private theorem at_zero {b : Boundary} {r : Rule} (pc : b.PC r) (J : TiltWindow b r)
    (ω : Noise) (k i l j : ℤ) :
    LAT10.centeredHeight J 0 ω k i l j = LAT12.score r (b.pcScales pc) ω k i l j := by
  have hμ : tiltMoment b.μ 1 0 = (b.pcScales pc).mx := by
    simp only [tiltMoment, expTilt_zero, pow_one]
    rfl
  have hν : tiltMoment b.ν 1 0 = (b.pcScales pc).my := by
    simp only [tiltMoment, expTilt_zero, pow_one]
    rfl
  simp only [LAT10.centeredHeight,LAT12.score,TiltWindow.plane,neg_zero,hμ,hν]
  ring

private theorem to_box {v K U m w : ℝ} {k i : ℤ}
    (hk : |(k:ℝ)-K| ≤ m/2) (hi : |((i:ℝ)-v*k)-U| ≤ w/2) :
    LAT10.InBox v (K - m/2) (U - w/2) m w k i := by
  obtain ⟨hl,hr⟩ := abs_le.mp hk
  obtain ⟨hu,hv⟩ := abs_le.mp hi
  unfold LAT10.InBox LAT10.movingPos
  simp only [mem_Icc]
  exact ⟨⟨by linarith, by linarith⟩,by constructor <;> linarith⟩

/-- Specializing the common window to zero tilt recovers the global
envelope. The lattice index can be chosen arbitrarily. -/
theorem Moving.envelope {J : TiltWindow b r} {δ : ℝ} (h : Moving J δ) (hd : 0 < δ)
    (pc : b.PC r) (e : Environment) : ∃ q : ℝ, 0 < q ∧ LAT12.Envelope r (b.pcScales pc) e q := by
  obtain ⟨C,q,hC,hq,hbox⟩ := h.2
  refine LAT12.global_envelope ?_ hC hq
  intro m K L U V a hm _ ha
  have h₀ := hbox 0 ⟨by linarith,hd.le⟩ e K U L V m a hm ha
  rw [b.velocity_zero] at h₀
  refine (measure_mono ?_).trans h₀
  rintro ω ⟨k,i,l,j,hf,hf',ht,ht',hk,hl,hi,hj,hs⟩
  refine ⟨k,i,l,j,to_box hk hi,to_box hl hj,⟨hf,hf'⟩,ht,ht',?_⟩
  rw [at_zero pc]
  exact hs


/-- Simultaneous control of all pairs, including feasibility, with coefficient one. -/
def Sharp (r : Rule) (c : Scales) (n : ℕ) (T R ε a C ξ : ℝ) (ω : Noise) : Prop :=
  ∀ k i l j : ℤ, -T ≤ (k:ℝ)/N n → (l:ℝ)/N n ≤ T →
    ε ≤ (l:ℝ)/N n - (k:ℝ)/N n → |vertexSpace c n k i| ≤ R → |vertexSpace c n l j| ≤ R →
    let h := (l:ℝ)/N n - (k:ℝ)/N n
    Feasible k i l j ∧
      |grid r c n ω k i l j + (vertexSpace c n l j - vertexSpace c n k i)^2 / h| ≤
        C * h^(1/3:ℝ) * (a + max (Real.log (1/h)) 0 + Real.log (2+R)) + ξ

theorem compact (src : IN01.Source) (pc : b.PC r) :
    let c := b.pcScales pc
    ∃ q : ℝ, 0 < q ∧ ∀ T : ℝ, 1 ≤ T → ∃ C : ℝ, 0 < C ∧
      ∀ R ε : ℝ, 1 ≤ R → 0 < ε → ∃ rem : ℕ → ℝ, Tendsto rem atTop (𝓝 0) ∧
        ∀ᶠ n in atTop, ∀ (e : Environment) (a : ℝ), 1 ≤ a →
          (e.law : Measure Noise) {ω | ¬ Sharp r c n T R ε a C (rem n) ω} ≤
            ENNReal.ofReal (C * Real.exp (-q*a)) := by
  obtain ⟨q,hq,h⟩ := LAT13.compact_sharp src pc
  refine ⟨q,hq,?_⟩
  intro T hT
  obtain ⟨C,hC,h'⟩ := h T hT
  refine ⟨C,hC,?_⟩
  intro R ε hR hε
  obtain ⟨rem,hr,he⟩ := h' R ε hR hε
  refine ⟨rem,hr,?_⟩
  filter_upwards [he] with n hn
  intro e a ha
  refine (measure_mono ?_).trans (mass (hn.2 e a ha))
  intro ω hω
  by_contra hbad
  apply hω
  intro k i l j hk hl hd hi hj
  rw [← sub_div] at hd
  refine ⟨(hn.1 k i l j hk hl hd hi hj).2,?_⟩
  rw [← sub_div]
  exact le_of_not_gt (fun hlt => hbad ⟨k,i,l,j,hk,hl,hd,hi,hj,hlt⟩)

/-- Fixed lattice layers with arbitrary translates in their own slab units.
The small tilt condition controls the cubic error of the supporting plane. -/
theorem slab (src : IN01.Source) (pc : b.PC r) :
    let c := b.pcScales pc
    ∃ C q D η : ℝ, 0 < C ∧ 0 < q ∧ 0 < D ∧ 0 < η ∧
      ∀ (e : Environment) (k l : ℤ) (u v a : ℝ), k < l → 1 ≤ a →
        let m := (l:ℝ) - k
        let X := fun (t i : ℤ) => ((i:ℝ) - c.v*t) / (c.β * m^(2/3:ℝ))
        c.β * (|v-u| + 2) / m^(1/3:ℝ) < η →
        (e.law : Measure Noise) {ω | ∃ i j : ℤ, Feasible k i l j ∧
          X k i ∈ Icc u (u+2) ∧ X l j ∈ Icc v (v+2) ∧
          C*a + D*(|v-u|+2)^3 / m^(1/3:ℝ) <
            |LAT12.score r c ω k i l j / (c.α * m^(1/3:ℝ)) + (X k i - X l j)^2|} ≤
          ENNReal.ofReal (C * Real.exp (-q*a)) := by
  obtain ⟨J,C,q,D,η,_,hC,hq,hD,hη,h⟩ := LAT13.slab_fixed_cut_sharp src pc
  refine ⟨C,q,D,η,hC,hq,hD,hη,?_⟩
  intro e k l u v a hkl ha m X hs
  refine (measure_mono ?_).trans (mass (h e k l u v a hkl ha hs))
  rintro ω ⟨i,j,hf,hi,hj,ht⟩
  refine ⟨i,j,hf,hi,hj,?_⟩
  rw [at_zero pc]
  exact ht

/-- Two arbitrary translates on fixed cuts. The interval length uses the
continuum duration. The parabola uses the actual rounded duration, for
*any* choices of layers within one step of the prescribed cuts. -/
theorem cuts (src : IN01.Source) (pc : b.PC r) :
    let c := b.pcScales pc
    ∃ C q : ℝ, 0 < C ∧ 0 < q ∧ ∀ s t u v : ℝ, s < t → ∀ k l : ℕ → ℤ,
      (∀ n, |(k n:ℝ) - N n*s| ≤ 1) → (∀ n, |(l n:ℝ) - N n*t| ≤ 1) →
      ∃ rem : ℕ → ℝ, Tendsto rem atTop (𝓝 0) ∧
        ∀ᶠ n in atTop, ∀ (e : Environment) (a : ℝ), 1 ≤ a →
          let h := ((l n:ℝ) - k n) / N n
          let w := (t-s)^(2/3:ℝ)
          (e.law : Measure Noise) {ω | ¬ ∀ i j : ℤ,
            vertexSpace c n (k n) i ∈ Icc u (u+w) → vertexSpace c n (l n) j ∈ Icc v (v+w) →
            k n < l n ∧ Feasible (k n) i (l n) j ∧
              |grid r c n ω (k n) i (l n) j +
                (vertexSpace c n (l n) j - vertexSpace c n (k n) i)^2 / h| ≤
              C*a*h^(1/3:ℝ) + rem n} ≤ ENNReal.ofReal (C * Real.exp (-q*a)) := by
  obtain ⟨C,hC,q,hq,h⟩ := LAT13.fixed_cut_sharp src pc
  refine ⟨C,q,hC,hq,?_⟩
  intro s t u v hst k l hk hl
  obtain ⟨rem,hr,he⟩ := h s t u v hst k l hk hl
  refine ⟨rem,hr,?_⟩
  filter_upwards [he] with n hn
  intro e a ha
  refine (measure_mono ?_).trans (mass (hn.2 e a ha))
  intro ω hω
  by_contra hbad
  apply hω
  intro i j hi hj
  obtain ⟨hlt,hf⟩ := hn.1 i j hi hj
  exact ⟨hlt,hf,le_of_not_gt (fun he' => hbad ⟨i,j,hi,hj,he'⟩)⟩

-- Keep the original forms for consumers using scaled integer coordinates.
export LAT13 (compact_sharp compact_sharp_origin fixed_cut_slab_unit fixed_cut_rounded_sharp)

end KSZ.Work.LAT80

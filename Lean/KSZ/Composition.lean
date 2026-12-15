import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith
open Filter Topology

/-!
# The lattice cut in a locally uniform limit

Fix two endpoints and an intermediate time. The two endpoint pairs meeting
at a moving intermediate station are parametrized by maps on the real line.
All approximants may be evaluated at rounded endpoints and rounded times.

The envelope need hold only infinitely often on the given realization.
This permits compactness of maximizing stations without assuming a common
finite envelope for the whole sequence.
-/

noncomputable section
namespace KSZ

/-- Every real station can be approached by feasible stations of the successive cuts. -/
def GridApprox (grid : ℕ → Set ℝ) : Prop :=
  ∀ z : ℝ, ∃ w : ℕ → ℝ, Tendsto w atTop (𝓝 z) ∧ ∀ᶠ n in atTop, w n ∈ grid n

/-- A shifted station lattice truncated to the feasible interval of the diamond. -/
def cutGrid (shift mesh lo hi : ℕ → ℝ) (n : ℕ) : Set ℝ :=
  {x | x ∈ Set.Icc (lo n) (hi n) ∧ ∃ k : ℤ, x = shift n + k * mesh n}

/-- The shift may vary arbitrarily. The interval only needs to exhaust the line. -/
theorem cutGrid_approx {shift mesh lo hi : ℕ → ℝ}
    (hp : ∀ᶠ n in atTop, 0 < mesh n) (hm : Tendsto mesh atTop (𝓝 0))
    (hl : Tendsto lo atTop atBot) (hh : Tendsto hi atTop atTop) :
    GridApprox (cutGrid shift mesh lo hi) := by
  intro z
  let k (n : ℕ) : ℤ := ⌊(z - shift n) / mesh n⌋
  let w (n : ℕ) := shift n + k n * mesh n
  have hw : Tendsto w atTop (𝓝 z) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hm
      (Eventually.of_forall fun _ => dist_nonneg) ?_
    filter_upwards [hp] with n hn
    have h₁ : (k n : ℝ) * mesh n ≤ z - shift n :=
      (le_div_iff₀ hn).mp (Int.floor_le _)
    have h₂ : z - shift n < ((k n : ℝ) + 1) * mesh n :=
      (div_lt_iff₀ hn).mp (Int.lt_floor_add_one _)
    rw [Real.dist_eq]
    dsimp only [w]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨w, hw, ?_⟩
  filter_upwards [hl.eventually (eventually_le_atBot (z-1)),
    hh.eventually (eventually_ge_atTop (z+1)),
    hw.eventually_const_le (show z-1 < z by linarith),
    hw.eventually_le_const (show z < z+1 by linarith)] with n h₁ h₂ h₃ h₄
  exact ⟨⟨h₁.trans h₃, h₄.trans h₂⟩, k n, rfl⟩

/-- A constant multiple of the logarithmic cut loss disappears on the height scale. -/
theorem vanishingCutError (C₀ : ℝ) :
    Tendsto (fun n : ℕ => C₀ * (Real.log n / (n : ℝ) ^ (1/3 : ℝ))) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop (show 0 < (1/3 : ℝ) by norm_num)).tendsto_div_nhds_zero
  simpa [Function.comp_def] using (h.comp tendsto_natCast_atTop_atTop).const_mul C₀

/-- Apply the two-piece global upper bound to a near-maximizer.
The logarithm in the envelope is absorbed by half the parabolic loss. -/
theorem station_bound {A D c b z : ℝ} (hc : 0 < c) (hD : 0 ≤ D)
    (hz : b ≤ A + D * Real.log (2 + |z|) - c * z^2) :
    |z| ≤ 1 + (A + D + D^2 / (2*c) - b) / (c/2) := by
  have hlog := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (show 0 < 2 + |z| by linarith [abs_nonneg z])) hD
  have hs : D * |z| - c/2 * z^2 ≤ D^2 / (2*c) := by
    apply (le_div_iff₀ (by linarith : 0 < 2*c)).mpr
    have h := sq_nonneg (c * |z| - D)
    rw [sub_sq, mul_pow, sq_abs] at h
    linarith
  have hsq : z^2 ≤ (A + D + D^2 / (2*c) - b) / (c/2) := by
    apply (le_div_iff₀ (by linarith : 0 < c/2)).mpr
    linarith
  have h := sq_nonneg (|z| - 1)
  rw [sub_sq, sq_abs] at h
  linarith [sq_nonneg z]

/-- Extract a convergent subsequence of near-maximizing stations. The sum of
the two grid scores is `score`, and `root` is the one-piece score. -/
theorem compactCutSubsequence {grid : ℕ → Set ℝ} {score : ℕ → ℝ → ℝ}
    {root err : ℕ → ℝ} {m A D c : ℝ}
    (hr : Tendsto root atTop (𝓝 m)) (he : Tendsto err atTop (𝓝 0))
    (hnear : ∀ᶠ n in atTop, ∃ z ∈ grid n, root n - err n ≤ score n z)
    (hc : 0 < c) (hD : 0 ≤ D)
    (henv : ∃ᶠ n in atTop, ∀ z ∈ grid n, score n z ≤ A + D * Real.log (2 + |z|) - c * z^2) :
    ∃ (w : ℕ → ℝ) (z : ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (w ∘ φ) atTop (𝓝 z) ∧
      ∀ᶠ n in atTop, w n ∈ grid n ∧ root n - err n ≤ score n (w n) := by
  classical
  let P (n : ℕ) (z : ℝ) := z ∈ grid n ∧ root n - err n ≤ score n z
  have sel (n : ℕ) : ∃ z, (∃ y, P n y) → P n z := by
    by_cases h : ∃ y, P n y
    · obtain ⟨y, hy⟩ := h
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun hy => (h hy).elim⟩
  choose w hw using sel
  have near : ∀ᶠ n in atTop, P n (w n) := hnear.mono fun n hn => hw n hn
  have hl : ∀ᶠ n in atTop, m-1 ≤ root n - err n :=
    (hr.sub he).eventually_const_le (by linarith)
  let R := 1 + (A + D + D^2 / (2*c) - (m-1)) / (c/2)
  have hfreq : ∃ᶠ n in atTop, w n ∈ Set.Icc (-R) R := by
    refine (henv.and_eventually (near.and hl)).mono ?_
    rintro n ⟨hu, ⟨hg, hn⟩, hb⟩
    exact abs_le.mp (station_bound hc hD (hb.trans (hn.trans (hu (w n) hg))))
  obtain ⟨z, _, φ, hφ, hz⟩ := isCompact_Icc.tendsto_subseq' hfreq
  exact ⟨w, z, φ, hφ, hz, near⟩

/-- The deterministic max-plus composition step for an arbitrary fixed cut.
`X` is the endpoint-pair domain, `p n` the uncut pair, and `l n z`, `r n z`
the split pairs. Their compact-open convergence allows all rounded endpoints
and cut times to move. The convergence assumption on the kernel itself
is explicitly uniform on every compact subset of this domain.

The conclusion includes attainment in addition to the supremum identity. -/
theorem maxPlusOfCompactConvergence
    {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    {K : ℕ → C(X, ℝ)} {M : C(X, ℝ)}
    {p : ℕ → X} {p₀ : X} {l r : ℕ → C(ℝ, X)} {l₀ r₀ : C(ℝ, X)}
    {grid : ℕ → Set ℝ} {err : ℕ → ℝ} {A D c : ℝ}
    (hK : ∀ s, IsCompact s → TendstoUniformlyOn (fun n x => K n x) M atTop s)
    (hp : Tendsto p atTop (𝓝 p₀))
    (hl : Tendsto l atTop (𝓝 l₀)) (hr : Tendsto r atTop (𝓝 r₀))
    (hgrid : GridApprox grid) (he : Tendsto err atTop (𝓝 0))
    (hlower : ∀ᶠ n in atTop, ∀ z ∈ grid n, K n (l n z) + K n (r n z) ≤ K n (p n))
    (hupper : ∀ᶠ n in atTop, ∃ z ∈ grid n, K n (p n) - err n ≤ K n (l n z) + K n (r n z))
    (hc : 0 < c) (hD : 0 ≤ D)
    (henv : ∃ᶠ n in atTop, ∀ z ∈ grid n,
      K n (l n z) + K n (r n z) ≤ A + D * Real.log (2 + |z|) - c * z^2) :
    IsGreatest (Set.range fun z => M (l₀ z) + M (r₀ z)) (M p₀) := by
  have hM : Tendsto K atTop (𝓝 M) :=
    ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr hK
  have hroot := hM.eval hp
  -- Approximate each real station by feasible grid points.
  have hle (z : ℝ) : M (l₀ z) + M (r₀ z) ≤ M p₀ := by
    obtain ⟨w, hw, hwg⟩ := hgrid z
    have hsplit := (hM.eval (hl.eval hw)).add (hM.eval (hr.eval hw))
    refine le_of_tendsto_of_tendsto hsplit hroot ?_
    filter_upwards [hlower, hwg] with n hn hng
    exact hn (w n) hng
  -- To obtain equality, keep a compact subsequence of near-maximizers.
  obtain ⟨w, z, φ, hφ, hw, hn⟩ :=
    compactCutSubsequence (score := fun n z => K n (l n z) + K n (r n z))
      hroot he hupper hc hD henv
  have ht := hφ.tendsto_atTop
  have hM' := hM.comp ht
  have hsplit := (hM'.eval ((hl.comp ht).eval hw)).add (hM'.eval ((hr.comp ht).eval hw))
  have hge : M p₀ - 0 ≤ M (l₀ z) + M (r₀ z) := by
    refine le_of_tendsto_of_tendsto ((hroot.sub he).comp ht) hsplit ?_
    filter_upwards [ht.eventually hn] with n h
    exact h.2
  rw [sub_zero] at hge
  refine ⟨⟨z, le_antisymm (hle z) hge⟩, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact hle y


namespace Grid

/-- Pairs of space-time points in time-then-space order. -/
abbrev Domain := {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1.1 < p.2.1}

/-- Two endpoints and a cut between their times. -/
abbrev Cut := {q : (ℝ × ℝ) × ℝ × (ℝ × ℝ) |
  q.1.1 < q.2.1 ∧ q.2.1 < q.2.2.1}

local instance : LocallyCompactSpace Domain :=
  IsOpen.locallyCompactSpace (isOpen_lt continuous_fst.fst continuous_snd.fst)

def root : C(Cut, Domain) :=
  ⟨fun d => ⟨(d.val.1, d.val.2.2), d.property.1.trans d.property.2⟩,
    (continuous_subtype_val.fst.prodMk continuous_subtype_val.snd.snd).subtype_mk _⟩

def left : C(Cut, C(ℝ, Domain)) :=
  ContinuousMap.curry ⟨fun q => ⟨(q.1.val.1, q.1.val.2.1, q.2), q.1.property.1⟩,
    (continuous_fst.subtype_val.fst.prodMk
      (continuous_fst.subtype_val.snd.fst.prodMk continuous_snd)).subtype_mk _⟩

def right : C(Cut, C(ℝ, Domain)) :=
  ContinuousMap.curry ⟨fun q => ⟨((q.1.val.2.1, q.2), q.1.val.2.2), q.1.property.2⟩,
    ((continuous_fst.subtype_val.snd.fst.prodMk continuous_snd).prodMk
      continuous_fst.subtype_val.snd.snd).subtype_mk _⟩

def split (K : C(Domain, ℝ)) (d : Cut) (z : ℝ) : ℝ :=
  K (left d z) + K (right d z)

/-- Composition for the ordered space-time domain. Both endpoints and the
cut time may move. Convergence of kernels is in the metric on each compact.
The feasible stations are a moving, clipped lattice and the error in the
lattice cut is bounded by a constant times log(n) / n^(1/3). -/
theorem landscapeCut
    {K : ℕ → C(Domain, ℝ)} {M : C(Domain, ℝ)}
    {d : ℕ → Cut} {d₀ : Cut} {shift mesh lo hi : ℕ → ℝ} {C₀ A D c : ℝ}
    (hK : ∀ s, IsCompact s → ∀ ε > 0, ∀ᶠ n in atTop,
      ∀ x ∈ s, dist (M x) (K n x) < ε)
    (hd : Tendsto d atTop (𝓝 d₀))
    (hp : ∀ᶠ n in atTop, 0 < mesh n) (hm : Tendsto mesh atTop (𝓝 0))
    (hl : Tendsto lo atTop atBot) (hh : Tendsto hi atTop atTop)
    (hlower : ∀ᶠ n in atTop, ∀ z ∈ cutGrid shift mesh lo hi n,
      split (K n) (d n) z ≤ K n (root (d n)))
    (hupper : ∀ᶠ n in atTop, ∃ z ∈ cutGrid shift mesh lo hi n,
      K n (root (d n)) - C₀ * (Real.log n / (n : ℝ) ^ (1/3 : ℝ)) ≤ split (K n) (d n) z)
    (hc : 0 < c) (hD : 0 ≤ D)
    (henv : ∃ᶠ n in atTop, ∀ z ∈ cutGrid shift mesh lo hi n,
      split (K n) (d n) z ≤ A + D * Real.log (2 + |z|) - c * z^2) :
    M (root d₀) = ⨆ z, split M d₀ z ∧ ∃ z, split M d₀ z = M (root d₀) := by
  have hcompact : ∀ s, IsCompact s → TendstoUniformlyOn (fun n x => K n x) M atTop s :=
    fun s hs => Metric.tendstoUniformlyOn_iff.mpr (hK s hs)
  have h := maxPlusOfCompactConvergence hcompact
    ((root.continuous.tendsto _).comp hd)
    ((left.continuous.tendsto _).comp hd)
    ((right.continuous.tendsto _).comp hd)
    (cutGrid_approx (shift := shift) hp hm hl hh)
    (vanishingCutError C₀) hlower hupper hc hD henv
  exact ⟨h.csSup_eq.symm, h.1⟩

end Grid
end KSZ

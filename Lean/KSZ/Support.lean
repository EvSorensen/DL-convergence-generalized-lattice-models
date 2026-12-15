import KSZ.Limit
import KSZ.Interpolate
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
open Filter Topology MeasureTheory
noncomputable section
namespace KSZ

/-!
# Support for the Brownian test input

The integrated pin is a Lebesgue coordinate. The required path support
is in the weighted norm, even though the measurable space of profiles
uses the compact-open topology.
-/

def weightedBall (f : ℝ → ℝ) (r : ℝ) : Set Profile :=
  {b | ∀ x, |b x - f x| ≤ r * (1 + |x|)}

/-- Positive mass around every bounded continuous input pinned at zero. -/
def SmallBall (W : ProfileLaw) : Prop :=
  ∀ f, Continuous f → bounded f → f 0 = 0 → ∀ r, 0 < r →
    (W : Measure Profile) (weightedBall f r) ≠ 0

/-- A pin interval times a smaller weighted ball sits inside the desired
neighborhood. This uses positivity of the two factors separately. -/
theorem SmallBall.support {W : ProfileLaw} (h : SmallBall W) :
    ∀ f, Continuous f → bounded f → ∀ r, 0 < r →
      pinnedLaw W {b | nearInput f r b} ≠ 0 := by
  intro f hf hb r hr
  let g (x : ℝ) := f x - f 0
  have hg : Continuous g := hf.sub continuous_const
  obtain ⟨m, M, hM⟩ := hb
  have hbg : bounded g :=
    ⟨m - f 0, M - f 0, fun x =>
      ⟨sub_le_sub_right (hM x).1 _, sub_le_sub_right (hM x).2 _⟩⟩
  let J := Set.Ioo (f 0 - r/2) (f 0 + r/2)
  have hmass := h g hg hbg (sub_self _) (r/2) (by linarith)
  have hJ : (volume : Measure ℝ) J ≠ 0 := by
    unfold J
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  intro hz
  apply mul_ne_zero hJ hmass
  rw [← Measure.prod_prod]
  refine measure_mono_null ?_ hz
  rintro ⟨c,b⟩ ⟨hc,hb⟩ x
  change f 0 - r/2 < c ∧ c < f 0 + r/2 at hc
  have hp := abs_le.mp (hb x)
  dsimp only [g] at hp
  change |c + b x - f x| ≤ r * (1 + |x|)
  exact abs_le.mpr ⟨by linarith [mul_nonneg hr.le (abs_nonneg x)],
    by linarith [mul_nonneg hr.le (abs_nonneg x)]⟩

/-- Linear interpolation of the heights a on the grid of spacing δ. -/
def polygon (δ : ℝ) (a : ℤ → ℝ) : Profile :=
  ⟨fun x => Model.lin a (x/δ),
    Model.lin_cont (f := fun i _ => a i) (fun _ => continuous_const)
      (continuous_id.div_const δ)⟩

/-- Only shifts given by finitely supported grid heights are needed. -/
def PolygonAC (W : ProfileLaw) : Prop :=
  ∀ (δ : ℝ), 0 < δ → ∀ a : ℤ → ℝ, a 0 = 0 →
    (∃ R : ℝ, ∀ i : ℤ, R < |(i : ℝ)| → a i = 0) →
      (W : Measure Profile).map (fun b => b + polygon δ a) ≪ (W : Measure Profile)

def CenteredBall (W : ProfileLaw) : Prop :=
  ∀ r, 0 < r → (W : Measure Profile) (weightedBall (fun _ => 0) r) ≠ 0

private theorem lin_close {a : ℤ → ℝ} {x y ε : ℝ}
    (h₁ : |a ⌊x⌋ - y| ≤ ε) (h₂ : |a (⌊x⌋+1) - y| ≤ ε) :
    |Model.lin a x - y| ≤ ε := by
  have hpos := sub_nonneg.mpr (Int.floor_le x)
  have hneg : 0 ≤ 1 - (x - (⌊x⌋ : ℝ)) := by linarith [Int.lt_floor_add_one x]
  obtain ⟨hl, hu⟩ := abs_le.mp h₁
  obtain ⟨hl', hu'⟩ := abs_le.mp h₂
  unfold Model.lin
  apply abs_le.mpr
  constructor
  · linarith [mul_le_mul_of_nonneg_left hl hneg, mul_le_mul_of_nonneg_left hl' hpos]
  · linarith [mul_le_mul_of_nonneg_left hu hneg, mul_le_mul_of_nonneg_left hu' hpos]

/-- Approximate a bounded continuous pinned function in the weighted norm.
A fine mesh on a compact interval controls the central part. Outside that
interval, a uniform bound on the grid heights controls the weighted error. -/
theorem polygon_dense {f : ℝ → ℝ} (hf : Continuous f) (hb : bounded f)
    (h0 : f 0 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ a : ℤ → ℝ, a 0 = 0 ∧
      (∃ R : ℝ, ∀ i : ℤ, R < |(i : ℝ)| → a i = 0) ∧ polygon δ a ∈ weightedBall f ε := by
  obtain ⟨m, M, hm⟩ := hb
  let L := M-m
  have hm0 := hm 0
  rw [h0] at hm0
  have hL : 0 ≤ L := by unfold L; linarith
  have hfb (x : ℝ) : -L ≤ f x ∧ f x ≤ L := by
    unfold L
    constructor <;> linarith [hm x]
  let R := 2*L/ε
  have hR : 0 ≤ R := div_nonneg (by linarith) hε.le
  let K := Set.Icc (-(R+1)) (R+1)
  have hK : IsCompact K := isCompact_Icc
  obtain ⟨d, hd, hu⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hf.continuousOn) ε hε
  let δ := min d 1 / 2
  have hδ : 0 < δ := half_pos (lt_min hd zero_lt_one)
  have hδ' : δ < d := by unfold δ; linarith [min_le_left d (1 : ℝ)]
  have hδ1 : δ ≤ 1 := by unfold δ; linarith [min_le_right d (1 : ℝ)]
  let a (i : ℤ) := if |(i:ℝ)*δ| ≤ R+1 then f (i*δ) else 0
  refine ⟨δ,hδ,a,by simp [a,h0], ⟨(R+1)/δ, ?_⟩, ?_⟩
  · intro i hi
    have hg : R+1 < |(i:ℝ)*δ| := by
      rw [abs_mul, abs_of_pos hδ]
      exact (div_lt_iff₀ hδ).mp hi
    exact ite_eq_right hg.not_ge
  intro x
  change |Model.lin a (x/δ) - f x| ≤ ε * (1 + |x|)
  by_cases hx : |x| ≤ R
  · have hxK : x ∈ K := abs_le.mp (by linarith)
    have happ (i : ℤ) (hi : |(i:ℝ)*δ-x| ≤ δ) : |a i - f x| ≤ ε := by
      have hb : |(i:ℝ)*δ| ≤ R+1 := by
        linarith [show |(i:ℝ)*δ| ≤ |(i:ℝ)*δ - x| + |x| by simpa using abs_sub_le ((i:ℝ)*δ) x 0]
      have hh := hu _ (show (i:ℝ)*δ ∈ K from abs_le.mp hb) _ hxK
        (by rw [Real.dist_eq]; exact hi.trans_lt hδ')
      rw [Real.dist_eq] at hh
      simp only [a, ite_eq_left hb]
      exact hh.le
    have hl := (le_div_iff₀ hδ).mp (Int.floor_le (x/δ))
    have hh := (div_lt_iff₀ hδ).mp (Int.lt_floor_add_one (x/δ))
    refine (lin_close (happ _ ?_) (happ _ ?_)).trans ?_
    · exact abs_le.mpr ⟨by linarith, by linarith⟩
    · push_cast
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · linarith [mul_nonneg hε.le (abs_nonneg x)]
  · have hout : 2*L < |x| * ε := (div_lt_iff₀ hε).mp (lt_of_not_ge hx)
    have hab (i : ℤ) : |a i - f x| ≤ 2*L := by
      unfold a
      split <;> apply abs_le.mpr <;> constructor <;> linarith [hfb (i*δ), hfb x]
    exact (lin_close (hab _) (hab _)).trans (by linarith)

/-- Only the centered small ball and absolute continuity for the polygonal
translations are left as stochastic inputs to the support argument. -/
theorem CenteredBall.smallBall {W : ProfileLaw} (h : CenteredBall W) (hac : PolygonAC W) :
    SmallBall W := by
  intro f hf hb h0 r hr
  obtain ⟨δ,hδ,a,ha,hs,hf'⟩ := polygon_dense hf hb h0 (half_pos hr)
  intro hz
  have hs0 := hac δ hδ a ha hs hz
  have hm : Measurable (fun b : Profile => b + polygon δ a) :=
    ContinuousMap.measurable_iff_eval.mpr fun x =>
      (ContinuousMap.measurable_eval x).add measurable_const
  apply h (r/2) (half_pos hr)
  apply measure_mono_null _ ((Measure.le_map_apply hm.aemeasurable
    (weightedBall f r)).trans_eq hs0 |>.antisymm bot_le)
  intro b hb' x
  change |b x + polygon δ a x - f x| ≤ r * (1+|x|)
  have h₁ := abs_le.mp (hb' x)
  have h₂ := abs_le.mp (hf' x)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Almost-sure sublinear growth provides the control outside a compact
interval. The compact interval is allowed to depend on the path. -/
def SublinearPaths (W : ProfileLaw) : Prop :=
  ∀ᵐ b ∂(W : Measure Profile), ∀ r : ℝ, 0 < r → ∃ n : ℕ, ∀ x : ℝ,
    (n : ℝ) ≤ |x| → |b x| ≤ r * (1+|x|)

def scaledDifference (p : Profile × Profile) : Profile :=
  ⟨fun x => (p.1 x - p.2 x) / Real.sqrt 2,
    (p.1.continuous.sub p.2.continuous).div_const _⟩

/-- The normalized difference of independent copies has the original law. -/
def DifferenceLaw (W : ProfileLaw) : Prop :=
  MeasurePreserving scaledDifference
    ((W : Measure Profile).prod (W : Measure Profile)) (W : Measure Profile)

private theorem positive_piece (W : ProfileLaw) (A : Set Profile)
    (hA : (W : Measure Profile) A ≠ 0)
    (U : Profile → Set Profile) (ho : ∀ f, IsOpen (U f)) (hm : ∀ f, f ∈ U f) :
    ∃ f, (W : Measure Profile) (A ∩ U f) ≠ 0 := by
  by_contra! hn
  apply hA
  apply compl_mem_ae_iff.mp
  apply (HereditarilyLindelofSpace.isLindelof _).compl_mem_sets_of_nhdsWithin
  intro f _
  exact ⟨A ∩ U f, inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds ((ho f).mem_nhds (hm f))),
    compl_mem_ae_iff.mpr (hn f)⟩

/-- Two paths in the same compact-open neighborhood with the same tail
bound differ little in the weighted norm. Their independent occurrence
has positive probability. -/
theorem SublinearPaths.centered {W : ProfileLaw} (h : SublinearPaths W)
    (hd : DifferenceLaw W) : CenteredBall W := by
  intro r hr
  let A (n : ℕ) : Set Profile :=
    {b | ∀ x : ℝ, (n : ℝ) ≤ |x| → |b x| ≤ (r/2) * (1+|x|)}
  have hp : ∃ n, (W : Measure Profile) (A n) ≠ 0 := by
    by_contra! hz
    have hn : ∀ᵐ b ∂(W : Measure Profile), ∀ n, b ∉ A n := by
      apply ae_all_iff.mpr
      intro n
      exact compl_mem_ae_iff.mpr (hz n)
    obtain ⟨b,hb,hn'⟩ := (h.and hn).exists
    obtain ⟨n,hh⟩ := hb (r/2) (half_pos hr)
    exact hn' n hh
  obtain ⟨n,hn⟩ := hp
  let K := Set.Icc (-(n : ℝ)) (n : ℝ)
  let U (f : Profile) : Set Profile :=
    {g | Set.MapsTo (fun x => g x - f x) K (Set.Ioo (-(r/2)) (r/2))}
  have ho (f : Profile) : IsOpen (U f) :=
    (ContinuousMap.isOpen_setOfPred_mapsTo (show IsCompact K from isCompact_Icc)
       isOpen_Ioo).preimage (show Continuous (fun g : Profile => g - f) from
        continuous_id.sub continuous_const)
  have hm (f : Profile) : f ∈ U f := by
    intro x _
    simp only [Set.mem_Ioo, sub_self]
    constructor <;> linarith
  obtain ⟨f,hf⟩ := positive_piece W _ hn U ho hm
  have gap {b c : Profile} (hb : b ∈ A n ∩ U f) (hc : c ∈ A n ∩ U f) (x : ℝ) :
      |b x - c x| ≤ r * (1+|x|) := by
    rcases le_total (n:ℝ) |x| with ht | ht
    · have h₁ := abs_le.mp (hb.1 x ht)
      have h₂ := abs_le.mp (hc.1 x ht)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · have h₁ := hb.2 (show x ∈ K from abs_le.mp ht)
      have h₂ := hc.2 (show x ∈ K from abs_le.mp ht)
      change -(r/2) < b x - f x ∧ b x - f x < r/2 at h₁
      change -(r/2) < c x - f x ∧ c x - f x < r/2 at h₂
      have h₃ := mul_nonneg hr.le (abs_nonneg x)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  intro hz
  apply mul_ne_zero hf hf
  rw [← Measure.prod_prod]
  have he := Measure.le_map_apply hd.aemeasurable (weightedBall (fun _ => 0) r)
  rw [hd.map_eq, hz] at he
  refine measure_mono_null ?_ (le_bot_iff.mp he)
  rintro ⟨b,c⟩ ⟨hb,hc⟩ x
  change |(b x - c x) / Real.sqrt 2 - 0| ≤ r * (1+|x|)
  rw [sub_zero, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (div_le_self (abs_nonneg _) (Real.one_le_sqrt.mpr (by norm_num))).trans (gap hb hc x)

/-- The three path-law properties suffice for weighted support. -/
theorem SmallBall.of_path_laws {W : ProfileLaw} (h : SublinearPaths W)
    (hd : DifferenceLaw W) (hac : PolygonAC W) : SmallBall W :=
  (h.centered hd).smallBall hac

end KSZ

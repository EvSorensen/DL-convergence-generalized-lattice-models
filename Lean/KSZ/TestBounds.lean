import KSZ.RandomTests

/-!
# Approximating a fixed pair of barriers

The weighted tube has radius much smaller than the downward shift.
On each growing compact window this preserves every weak inequality.
Off that window we use the strictly smaller growth rate of the observations.
This also handles positive mass on an exact barrier contact.
-/
open Set MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace KSZ.Probe

def eps (k : ℕ) : ℝ := 1 / ((k:ℝ) + 1)
def radius (k : ℕ) : ℝ := eps k / ((k:ℝ) + 1)
def lowerSet (p : Profile × Profile) (k : ℕ) : Set (Index → ℝ) :=
  {v | v ∈ order p ∧ ∀ i, -(k:ℝ)/16 - 3*|pos i|/4 ≤ v i}
def upperSet (p : Profile × Profile) (k : ℕ) : Set (Index → ℝ) :=
  {v | ∀ i, level p i - eps k * (2+|pos i|) ≤ v i}

private theorem below {p z : Profile × Profile} {k : ℕ}
    (h : confined p (eps k) (radius k) z) :
    order z ⊆ upperSet p k := by
  intro v hv i
  have he : 0 ≤ eps k := by unfold eps; positivity
  have hr : radius k ≤ eps k := div_le_self he (by linarith [Nat.cast_nonneg (α := ℝ) k])
  linarith [(abs_le.mp (h i)).1,hv i,
    mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ 1+|pos i|)]

private theorem above {p z : Profile × Profile} {k : ℕ}
    (h : confined p (eps k) (radius k) z)
    (hb : ∀ i, level p i + |pos i| ≤ (k:ℝ)/16) (hk : 8 ≤ (k:ℝ)) :
    lowerSet p k ⊆ order z := by
  intro v hv i
  have he : 0 ≤ eps k := by unfold eps; positivity
  have hr : 0 ≤ radius k := by unfold radius; positivity
  have hs : radius k * ((k:ℝ) + 1) = eps k := div_mul_cancel₀ _ (by positivity)
  have hr' : radius k ≤ 1/8 := by
    have he' : eps k ≤ 1/8 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    exact (div_le_self he (by linarith)).trans he'
  have hu := (abs_le.mp (h i)).2
  rcases le_total |pos i| (k:ℝ) with hx | hx
  · linarith [hv.1 i,mul_le_mul_of_nonneg_left hx hr]
  · linarith [hv.2 i,hb i,mul_le_mul_of_nonneg_right hr' (abs_nonneg (pos i)),
      mul_nonneg hr (Nat.cast_nonneg (α := ℝ) k)]

private theorem lower_limit {W : ProfileLaw} {μ : Law} (hw : TwoSided W)
    (hu : UpperLaw μ) (q : Times) (p : Profile × Profile) :
    Tendsto (free W μ q ∘ lowerSet p) atTop (𝓝 (free W μ q (order p))) := by
  have hm : Monotone (lowerSet p) := by
    intro j k hj v hv
    have hjk : (j:ℝ) ≤ k := by exact_mod_cast hj
    exact ⟨hv.1,fun i => by linarith [hv.2 i]⟩
  have he : (⋃ k, lowerSet p k) =ᵐ[free W μ q] order p := by
    filter_upwards [slack hw hu q] with v hv
    obtain ⟨N,hN⟩ := hv
    constructor
    · intro h
      obtain ⟨k,hk⟩ := mem_iUnion.mp h
      exact hk.1
    · intro h
      refine mem_iUnion.mpr ⟨16*N,h,fun i => ?_⟩
      push_cast
      linarith [hN i]
  rw [← measure_congr he]
  exact tendsto_measure_iUnion_atTop hm

private theorem upper_limit {W : ProfileLaw} {μ : Law} (ha : Admissible W μ)
    (q : Times) (p : Profile × Profile) :
    Tendsto (free W μ q ∘ upperSet p) atTop (𝓝 (free W μ q (order p))) := by
  have hm : Antitone (upperSet p) := by
    intro j k hj v hv i
    have hjk : (j:ℝ) ≤ k := by exact_mod_cast hj
    have he : eps k ≤ eps j := one_div_le_one_div_of_le (by positivity) (by linarith)
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_right he (by positivity)) _).trans (hv i)
  have hx : (⋂ k, upperSet p k) = order p := by
    ext v
    rw [mem_iInter]
    constructor
    · intro h i
      have hz : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have ht : Tendsto (fun k => level p i - eps k * (2+|pos i|)) atTop (𝓝 (level p i)) := by
        simpa only [zero_mul,sub_zero] using (hz.mul_const (2+|pos i|)).const_sub (level p i)
      exact le_of_tendsto ht (Eventually.of_forall fun k => h k i)
    · intro h k i
      exact (sub_le_self _ (by unfold eps; positivity)).trans (h i)
  rw [← hx]
  apply tendsto_measure_iInter_atTop _ hm
  · let s : Finset Index := {Sum.inl 0, Sum.inr 0}
    have hf := ha.finite q s (by simp [s]) (by simp [s])
      (fun i => level p i - eps 0 * (2+|pos i|))
    exact ⟨0,ne_top_of_le_ne_top hf (measure_mono fun _ hv i _ => hv i)⟩
  · intro k
    apply MeasurableSet.nullMeasurableSet
    simp only [upperSet,ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)

/-- Convergence of the two-barrier masses for a common sequence of
shrinking weighted tubes. -/
theorem mixture_limit {W : ProfileLaw} {μ : Law} (hw : TwoSided W)
    (hu : UpperLaw μ) (ho : OriginMoment μ) (q : Times) (p : Profile × Profile)
    (h₁ : bounded (fun x => p.1 x + |x|)) (h₂ : bounded (fun x => p.2 x + |x|))
    (d : ℕ → Test W)
    (hd : ∀ k, ∀ᵐ z ∂(((d k).L : Measure Profile).prod ((d k).V : Measure Profile)),
      confined p (eps k) (radius k) z) :
    Tendsto (fun k => mixture W μ q (d k)) atTop (𝓝 (free W μ q (order p))) := by
  obtain ⟨_,A,hA⟩ := h₁
  obtain ⟨_,B,hB⟩ := h₂
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (lower_limit hw hu q p)
    (upper_limit (admissible hw hu ho) q p)
  · filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (max 8 (16*max A B)))] with k hk
    change max 8 (16*max A B) ≤ (k:ℝ) at hk
    have hb : ∀ i, level p i + |pos i| ≤ (k:ℝ)/16 := by
      rintro (x|y)
      · exact (hA x).2.trans (by linarith [max_le_iff.mp hk,le_max_left A B])
      · exact (hB y).2.trans (by linarith [max_le_iff.mp hk,le_max_right A B])
    let P := ((d k).L : Measure Profile).prod ((d k).V : Measure Profile)
    calc
      _ = ∫⁻ _ : Profile × Profile, free W μ q (lowerSet p k) ∂P := by simp
      _ ≤ _ := by
        apply lintegral_mono_ae
        filter_upwards [hd k] with z hz
        exact measure_mono (above hz hb (max_le_iff.mp hk).1)
  · apply Eventually.of_forall
    intro k
    let P := ((d k).L : Measure Profile).prod ((d k).V : Measure Profile)
    calc
      _ ≤ ∫⁻ _ : Profile × Profile, free W μ q (upperSet p k) ∂P := by
        apply lintegral_mono_ae
        filter_upwards [hd k] with z hz
        exact measure_mono (below hz)
      _ = _ := by simp

end KSZ.Probe

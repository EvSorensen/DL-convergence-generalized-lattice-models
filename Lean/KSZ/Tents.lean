import KSZ.Disintegrate

/-!
# Recovering cylinders from continuous tests

The signs in the observation array are input and negative output.
On either side we approximate finitely many lower constraints by
steep tents above a common floor. Heights are first relaxed by a
positive amount. This works even for laws with atoms on the boundary.
-/

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace KSZ.Probe

abbrev Index := ℚ ⊕ ℚ
abbrev ArrayLaw := Measure (Index → ℝ)

def pos : Index → ℝ := Sum.elim (fun x => (x:ℝ)) (fun x => (x:ℝ))

def side (i : Index) : ℚ → Index :=
  Sum.elim (fun _ => Sum.inl) (fun _ => Sum.inr) i

/-- A continuous extension with a lower linear bound suffices. -/
def Regular (v : Index → ℝ) : Prop :=
  (∃ C : ℝ, ∀ j, -C - |pos j| ≤ v j) ∧
    ∀ i, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x : ℚ, |(x:ℝ) - pos i| < δ → v i - ε ≤ v (side i x)

def cyl (s : Finset Index) (a : Index → ℝ) : Set (Index → ℝ) :=
  {v | ∀ i ∈ s, a i ≤ v i}

def tent (s : Finset Index) (a : Index → ℝ) (n : ℕ) : Set (Index → ℝ) :=
  {v | (∀ j, -(n:ℝ) - |pos j| ≤ v j) ∧
    ∀ i ∈ s, ∀ x : ℚ, a i - ((n:ℝ)+2)*|(x:ℝ)-pos i| ≤ v (side i x)}

theorem tent_sub (s : Finset Index) (a : Index → ℝ) (n : ℕ) :
    tent s a n ⊆ cyl s a := by
  intro v hv i hi
  cases i with
  | inl x => simpa [side,pos] using hv.2 _ hi x
  | inr x => simpa [side,pos] using hv.2 _ hi x

theorem increasing (s : Finset Index) (a : Index → ℝ) :
    Monotone (tent s a) := by
  intro m n h v hv
  have hm : (m:ℝ) ≤ n := by exact_mod_cast h
  constructor
  · intro i
    linarith [hv.1 i]
  · intro i hi x
    exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_right
      (add_le_add_left hm _) (abs_nonneg _)) _) (hv.2 i hi x)

def relax (a : Index → ℝ) (ε : ℝ) : Index → ℝ := fun i => a i - ε

theorem approximate {v : Index → ℝ} (hv : Regular v) {s : Finset Index}
    {a : Index → ℝ} (h : v ∈ cyl s a) {ε : ℝ} (he : 0 < ε) :
    v ∈ ⋃ n, tent s (relax a ε) n := by
  obtain ⟨⟨C,hC⟩,hc⟩ := hv
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hg : ∀ᶠ n : ℕ in atTop, ∀ i ∈ s, ∀ x : ℚ,
      a i - ε - ((n:ℝ)+2)*|(x:ℝ)-pos i| ≤ v (side i x) := by
    apply s.eventually_all.mpr
    intro i hi
    obtain ⟨δ,hd,ht⟩ := hc i ε he
    filter_upwards [(hn.atTop_mul_const hd).eventually
      (eventually_ge_atTop (a i + C + |pos i|))] with n hb x
    change a i + C + |pos i| ≤ (n:ℝ)*δ at hb
    rcases lt_or_ge |(x:ℝ)-pos i| δ with hx | hx
    · exact (sub_le_self _ (by positivity)).trans
        ((sub_le_sub_right (h i hi) ε).trans (ht x hx))
    · have hl := hC (side i x)
      have hp : pos (side i x) = (x:ℝ) := by cases i <;> rfl
      rw [hp] at hl
      have htri : |(x:ℝ)| ≤ |(x:ℝ)-pos i| + |pos i| := by
        simpa using abs_add_le ((x:ℝ)-pos i) (pos i)
      linarith [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) n)]
  obtain ⟨n,ha,hb⟩ := ((hn.eventually (eventually_ge_atTop C)).and hg).exists
  change C ≤ (n:ℝ) at ha
  exact mem_iUnion.mpr ⟨n,fun i => by linarith [hC i],hb⟩

theorem cyl_meas (s : Finset Index) (a : Index → ℝ) : MeasurableSet (cyl s a) := by
  unfold cyl
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurableSet_le measurable_const (measurable_pi_apply _)

theorem cylinder_le {μ ν : ArrayLaw} (s : Finset Index)
    (hr : ∀ᵐ v ∂μ, Regular v)
    (hf : ∀ a, ν (cyl s a) ≠ ⊤)
    (he : ∀ a n, μ (tent s a n) = ν (tent s a n)) (a : Index → ℝ) :
    μ (cyl s a) ≤ ν (cyl s a) := by
  let r := fun n : ℕ => 1 / ((n:ℝ)+1)
  let C := fun n => cyl s (relax a (r n))
  have ha : Antitone C := by
    intro m n h v hv i hi
    have hmn : (m:ℝ) ≤ n := by exact_mod_cast h
    have hh : r n ≤ r m :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    exact (sub_le_sub_left hh _).trans (hv i hi)
  have hc : (⋂ n, C n) = cyl s a := by
    ext v
    rw [mem_iInter]
    constructor
    · intro h i hi
      have hz : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have ht : Tendsto (fun n => a i - r n) atTop (𝓝 (a i)) := by
        simpa only [sub_zero] using hz.const_sub (a i)
      exact le_of_tendsto ht (Eventually.of_forall fun n => h n i hi)
    · intro h n i hi
      exact (sub_le_self _ (show 0 ≤ r n by unfold r; positivity)).trans (h i hi)
  have ht := tendsto_measure_iInter_atTop (μ := ν) (s := C)
    (fun n => (cyl_meas s _).nullMeasurableSet) ha ⟨0,hf _⟩
  rw [hc] at ht
  apply ge_of_tendsto ht
  apply Eventually.of_forall
  intro n
  let b := relax a (r n)
  have hs : cyl s a ≤ᵐ[μ] ⋃ j, tent s b j := by
    filter_upwards [hr] with v hv
    exact fun h => approximate hv h (show 0 < r n by unfold r; positivity)
  refine le_trans (measure_mono_ae hs) ?_
  apply le_of_tendsto (tendsto_measure_iUnion_atTop (μ := μ) (increasing s b))
  apply Eventually.of_forall
  intro j
  change μ (tent s b j) ≤ ν (cyl s b)
  rw [he]
  exact measure_mono (tent_sub s b j)

end KSZ.Probe

import KSZ.Work.REF02
import KSZ.Work.REF05
import KSZ.Work.CMP04
import KSZ.ReferenceTail
import KSZ.ReferenceForward
import KSZ.BrownianFarSup
import KSZ.TransposePins
import KSZ.BrownianIncrements
import KSZ.WalkRecover
import KSZ.SectionLaw

/-!
# Brownian equilibrium for the reference landscape (§6.1, T3)

Use symmetric lattice balance only at unit time and zero drift. After
proving integrability, compute the mean at time two in two ways. Independent
composition doubles the unit mean, while reference scaling multiplies it by
the cube root of two. Thus the unit mean vanishes. Scaling and a shear then
give every real duration and drift in the range of (T3).

`stationary` uses the REF-02 box bound for the same reference law as the
DOV and DV inputs. See `docs/proof-routes/REF-06.md` for the scope of this
argument and its relation to the general result in §5.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal
noncomputable section
namespace KSZ.Work.REF06
open Window KSZ.Model.Stationary.MovingTilt

/-! ### Brownian scaling and spatial shifts -/

/-- Brownian height and spatial scaling at the landscape normalization. -/
def scaleB (a : ℝ) (B : Profile) : Profile :=
  ⟨fun x => a * B (x / a^2), continuous_const.mul (B.continuous.comp
    (continuous_id.div_const _))⟩

/-- Move the spatial origin and pin the translated profile there. -/
def shiftB (r : ℝ) (B : Profile) : Profile :=
  ⟨fun x => B (x + r) - B r, (B.continuous.comp (continuous_id.add_const r)).sub
    continuous_const⟩

private theorem pinned {W : ProfileLaw} (hw : TwoSided W) :
    ∀ᵐ f ∂(W : Measure Profile), f 0 = 0 := by
  simpa using hw.1.eval_zero_ae_eq_zero

/-- Match joint disjoint increments after an increasing change of spatial coordinate.
The normalization preserves the variance of each increment. -/
private theorem preserve_increments {W : ProfileLaw} (hw : TwoSided W) (S : Profile → Profile)
    (hS : Measurable S) (hz : ∀ᵐ B ∂(W : Measure Profile), S B 0 = 0)
    (a : ℝ) (g : ℝ → ℝ) (hg : Monotone g)
    (hinc : ∀ B x y, S B y - S B x = a * (B (g y) - B (g x)))
    (hvar : ∀ x y, a ^ 2 * (2 * |g y - g x|) = 2 * |y - x|) :
    MeasurePreserving S (W : Measure Profile) (W : Measure Profile) := by
  have hm : W.map S = W := by
    refine Model.Stationary.profile_eq_of_increments ?_ (pinned hw) ?_
    · exact (ae_map_iff hS.aemeasurable (p := fun B : Profile => B 0 = 0)
        (isClosed_eq (continuous_eval_const _) continuous_const).measurableSet).mpr hz
    · intro ι _ x y hxy hdis
      let F (i : ι) (B : Profile) := a * (B (g (y i)) - B (g (x i)))
      let D (i : ι) (B : Profile) := B (y i) - B (x i)
      have hF (i : ι) : Measurable (F i) := measurable_const.mul
        ((ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _))
      have hD (i : ι) : Measurable (D i) :=
        (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
      have hiF : iIndepFun F (W : Measure Profile) :=
        (hw.increments (g ∘ x) (g ∘ y) (fun i => hg (hxy i).le)
          (fun i j h => (hdis i j h).imp (fun h => hg h) (fun h => hg h))).comp
          (fun _ z => a * z) (fun _ => measurable_const.mul measurable_id)
      have hiD : iIndepFun D (W : Measure Profile) := hw.increments x y (fun i => (hxy i).le) hdis
      have hsingle (i : ι) : (W : Measure Profile).map (F i) = (W : Measure Profile).map (D i) := by
        have hscale := gaussianReal_const_mul (hw.increment_law (g (x i)) (g (y i))) a
        have hv : (NNReal.mk (a ^ 2) (sq_nonneg a)) * (2 * |g (y i) - g (x i)|).toNNReal =
            (2 * |y i - x i|).toNNReal := by
          apply NNReal.eq
          simpa only [NNReal.coe_mul, NNReal.coe_mk,
            Real.coe_toNNReal _ (show 0 ≤ 2 * |g (y i) - g (x i)| by positivity),
            Real.coe_toNNReal _ (show 0 ≤ 2 * |y i - x i| by positivity)]
            using hvar (x i) (y i)
        rw [mul_zero, hv] at hscale
        exact hscale.map_eq.trans (hw.increment_law (x i) (y i)).map_eq.symm
      rw [ProbabilityMeasure.toMeasure_map, Measure.map_map (Measurable.of_eval hD) hS]
      have he : (fun B i => D i B) ∘ S = fun B i => F i B := by
        funext B i
        exact hinc B _ _
      change (W : Measure Profile).map ((fun B i => D i B) ∘ S) =
        (W : Measure Profile).map (fun B i => D i B)
      rw [he, (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hF i).aemeasurable)).mp hiF,
        (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hD i).aemeasurable)).mp hiD]
      exact congrArg Measure.pi (funext hsingle)
  exact ⟨hS, congrArg ProbabilityMeasure.toMeasure hm⟩

theorem scaleB_preserving {W : ProfileLaw} (hw : TwoSided W) {a : ℝ} (ha : 0 < a) :
    MeasurePreserving (scaleB a) (W : Measure Profile) (W : Measure Profile) := by
  refine preserve_increments hw (scaleB a)
    (ContinuousMap.measurable_iff_eval.mpr fun _ => measurable_const.mul
      (ContinuousMap.measurable_eval _)) ?_ a (fun x => x / a^2) ?_ ?_ ?_
  · filter_upwards [pinned hw] with B hB
    simp [scaleB, hB]
  · exact fun _ _ h => div_le_div_of_nonneg_right h (sq_nonneg _)
  · intro B x y
    simp only [scaleB, ContinuousMap.coe_mk, mul_sub]
  · intro x y
    rw [← sub_div, abs_div, abs_of_pos (sq_pos_of_pos ha)]
    field_simp

theorem shiftB_preserving {W : ProfileLaw} (hw : TwoSided W) (r : ℝ) :
    MeasurePreserving (shiftB r) (W : Measure Profile) (W : Measure Profile) := by
  refine preserve_increments hw (shiftB r)
    (ContinuousMap.measurable_iff_eval.mpr fun _ => (ContinuousMap.measurable_eval _).sub
      (ContinuousMap.measurable_eval _)) ?_ 1 (fun x => x+r) ?_ ?_ ?_
  · exact ae_of_all _ fun B => by simp [shiftB]
  · exact fun _ _ h => add_le_add_left h r
  · intro B x y
    simp [shiftB]
  · intro x y
    simp

theorem brownian_mean {W : ProfileLaw} (hw : TwoSided W) (r : ℝ) :
    Integrable (fun B : Profile => B r) (W : Measure Profile) ∧
      (∫ B : Profile, B r ∂(W : Measure Profile)) = 0 := by
  refine ⟨(hw.isGaussianProcess.hasGaussianLaw_eval r).integrable, ?_⟩
  have h := (hw.increment_law 0 r).congr (Y := fun B : Profile => B r) <|
    (pinned hw).mono fun B hB => by simp [hB]
  exact h.integral_eq.trans integral_id_gaussianReal

/-! ### Integrability at unit time -/

private def intervalOne : Times := ⟨0, 1, by norm_num⟩

/-- On shell j the common threshold k+j gives summable tails in both indices. -/
private def brownShell (k j : ℕ) : Set Profile :=
  {B | ∃ x : ℝ, |x| ≤ (j : ℝ)+1 ∧ (k : ℝ)+j < |B x - B 0|}

private def kernelBox (C : ℝ) (i : ℤ) (k j : ℕ) : Set Kernel :=
  {K | ∃ x ∈ Icc (i : ℝ) (i+1), C*((k : ℝ)+j) < |intervalOne.sectionAt K x 0 + x^2|}

private def shellEvent (C : ℝ) (k j : ℕ) : Set LocalSample :=
  Prod.fst ⁻¹' brownShell k j ∪
    (Prod.snd ⁻¹' kernelBox C j k j ∪ Prod.snd ⁻¹' kernelBox C (-(j : ℤ)-1) k j)

private theorem shell_measure {W : ProfileLaw} {μ : Law} (hw : TwoSided W)
    {C c r : ℝ} (hC : 0 < C) (hr₁ : r ≤ 1/4) (hr₂ : r ≤ c)
    (hb : ∀ i k j, 1 ≤ k → (μ : Measure Kernel) (kernelBox C i k j) ≤
      ENNReal.ofReal (C * Real.exp (-c*((k : ℝ)+j))))
    (k j : ℕ) (hk : 1 ≤ k) :
    inputLaw W μ (shellEvent C k j) ≤ ENNReal.ofReal
      ((8 + 2*C) * Real.exp (-r*((k : ℝ)+j))) := by
  let t := (k : ℝ)+j
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hrad : (0 : ℝ) < j+1 := by positivity
  have he : -(t^2)/(4*((j : ℝ)+1)) ≤ -r*t := by
    calc
      _ ≤ -(1/4)*t := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith only [mul_nonneg ht (show 0 ≤ t-((j : ℝ)+1) by dsimp [t]; linarith)]
      _ ≤ _ := by nlinarith only [mul_nonneg ht (sub_nonneg.mpr hr₁)]
  have he' : -c*t ≤ -r*t := by nlinarith only [mul_nonneg ht (sub_nonneg.mpr hr₂)]
  let E := Real.exp (-r*t)
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hB : (W : Measure Profile) (brownShell k j) ≤ ENNReal.ofReal (8*E) := by
    apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).mpr
    exact (by simpa only [brownShell, sub_zero, t] using hw.sup_tail 0 hrad ht :
      (W : Measure Profile).real (brownShell k j) ≤ 8*Real.exp (-(t^2)/(4*((j : ℝ)+1)))).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by norm_num))
  have hK (i : ℤ) : (μ : Measure Kernel) (kernelBox C i k j) ≤ ENNReal.ofReal (C*E) :=
    (hb i k j hk).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr he') hC.le))
  let P := inputLaw W μ
  have hf : MeasurePreserving Prod.fst P (W : Measure Profile) := measurePreserving_fst
  have hs : MeasurePreserving Prod.snd P (μ : Measure Kernel) := measurePreserving_snd
  refine (measure_union_le _ _).trans (add_le_add
    ((hf.measure_preimage_le _).trans hB) ((measure_union_le _ _).trans (add_le_add
      ((hs.measure_preimage_le _).trans (hK _)) ((hs.measure_preimage_le _).trans (hK _))))) |>.trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  dsimp [E, t]
  linarith

private theorem outside_shell {C : ℝ} {k : ℕ} (hk : 1 ≤ k)
    {p : LocalSample} (hz : p.1 0 = 0)
    (hgood : ∀ j, p ∉ shellEvent C k j) {v : ℝ}
    (hv : v = ⨆ x, p.1 x + intervalOne.sectionAt p.2 x 0)
    (hfin : BddAbove (range fun x => p.1 x + intervalOne.sectionAt p.2 x 0)) :
    |v| ≤ ((C+1)+(C+1)^2)*(k : ℝ) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hpoint (x : ℝ) :
      ∃ j : ℕ, (j : ℝ) ≤ |x| ∧ |p.1 x| ≤ (k : ℝ)+j ∧
        |intervalOne.sectionAt p.2 x 0+x^2| ≤ C*((k : ℝ)+j) := by
    let j := ⌊|x|⌋₊
    have hlo : (j : ℝ) ≤ |x| := Nat.floor_le (abs_nonneg x)
    have hhi : |x| ≤ (j : ℝ)+1 := (Nat.lt_floor_add_one _).le
    have hb : |p.1 x| ≤ (k : ℝ)+j := by
      by_contra! h
      exact hgood j (Or.inl ⟨x, hhi, by simpa [hz] using h⟩)
    refine ⟨j, hlo, hb, ?_⟩
    by_contra! h
    apply hgood j
    right
    rcases le_total 0 x with hx|hx
    · left
      refine ⟨x, ?_, h⟩
      simp only [Int.cast_natCast]
      simpa [Set.mem_Icc, abs_of_nonneg hx] using And.intro hlo hhi
    · right
      refine ⟨x, ?_, h⟩
      simp only [Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one]
      rw [abs_of_nonpos hx] at hlo hhi
      constructor <;> linarith
  have hCk := mul_nonneg (sq_nonneg (C+1)) (sub_nonneg.mpr hk')
  rw [abs_le]
  constructor
  · obtain ⟨j, hj, _, he⟩ := hpoint 0
    have hj0 : (j : ℝ) = 0 := le_antisymm (by simpa using hj) (by positivity)
    rw [hj0] at he
    have hlow := le_ciSup hfin (0 : ℝ)
    rw [← hv, hz, zero_add] at hlow
    simp only [zero_pow (by decide : 2 ≠ 0), add_zero] at he
    nlinarith only [(abs_le.mp he).1, hlow, hCk, hk', sq_nonneg (C+1)]
  · rw [hv]
    apply ciSup_le
    intro x
    obtain ⟨j, hj, hb, he⟩ := hpoint x
    have hsq : (j : ℝ)^2 ≤ x^2 := (pow_le_pow_left₀ (by positivity) hj 2).trans_eq (sq_abs x)
    nlinarith only [(abs_le.mp hb).2, (abs_le.mp he).2, hsq, sq_nonneg ((j : ℝ)-(C+1)/2),
      sq_nonneg (C+1), hCk]

/-- The variational height at the origin has a finite absolute first moment. -/
theorem unit_integrable {W : ProfileLaw} {μ : Law} (hw : TwoSided W) (hb : ReferenceBoxes μ)
    (T : Trial W μ 1) : Integrable (fun p => T.Y p 0) (inputLaw W μ) := by
  obtain ⟨C, c, hC, hc, hbox⟩ := hb intervalOne
  let A := (C+1)+(C+1)^2
  have hA : 0 < A := by dsimp [A]; positivity
  let r := min (1/4 : ℝ) c
  have hr : 0 < r := lt_min (by norm_num) hc
  let q := Real.exp (-r)
  have hq : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr)
  let H := 8+2*C
  let M := H*(1-q)⁻¹
  have hM : 0 ≤ M := mul_nonneg (by dsimp [H]; positivity) (inv_nonneg.mpr (sub_nonneg.mpr hq1.le))
  have hb' (i : ℤ) (k j : ℕ) (hk : 1 ≤ k) :
      (μ : Measure Kernel) (kernelBox C i k j) ≤ ENNReal.ofReal (C*Real.exp (-c*((k : ℝ)+j))) := by
    refine (measure_mono ?_).trans (hbox i 0 ((k : ℝ)+j) (by exact_mod_cast (show 1 ≤ k+j by omega)))
    rintro K ⟨x, hx, h⟩
    exact ⟨x, hx, 0, by norm_num, by simpa [intervalOne] using h⟩
  let P := inputLaw W μ
  have hp (k : ℕ) : P {p | (k : ℝ) < |T.Y p 0/A|} ≤ ENNReal.ofReal ((M+1)*q^k) := by
    by_cases hz : k = 0
    · subst k
      simp only [pow_zero, mul_one]
      exact (prob_le_one (μ := P)).trans (by
        simpa using ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ M + 1 by linarith))
    have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hz
    have hcover : P {p | (k : ℝ) < |T.Y p 0/A|} ≤ P (⋃ j, shellEvent C k j) := by
      apply measure_mono_ae
      filter_upwards [T.eq, Measure.quasiMeasurePreserving_fst.ae (KSZ.pinned_zero hw),
        Trial.finite hw hb.dyadic.upperLaw (δ := 1) one_pos ⟨1, by norm_num⟩] with p he hzero hfin
      intro hp
      by_contra hg
      have hgood (j : ℕ) : p ∉ shellEvent C k j := fun hj => hg (mem_iUnion.mpr ⟨j, hj⟩)
      have h := outside_shell (C := C) hk hzero hgood (v := T.Y p 0)
        (by simpa [flowAt, intervalOne, Times.sectionAt] using he 0)
        (by simpa [intervalOne, Times.sectionAt] using hfin 0)
      have hh : (k : ℝ) < |T.Y p 0| / A := by simpa [abs_div, abs_of_pos hA] using hp
      exact (not_lt_of_ge h) (by simpa [mul_comm, A] using (lt_div_iff₀ hA).mp hh)
    have hm (j : ℕ) : P (shellEvent C k j) ≤ ENNReal.ofReal ((H*q^k)*q^j) := by
      refine (shell_measure (r := r) hw hC (min_le_left _ _) (min_le_right _ _) hb' k j hk).trans ?_
      dsimp [H, q]
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
      apply ENNReal.ofReal_le_ofReal
      exact le_of_eq (by congr 2; ring)
    have ht := (measure_iUnion_le (μ := P) (shellEvent C k)).trans (tsum_le_tsum hm)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by dsimp [H]; positivity)
      ((summable_geometric_of_lt_one hq hq1).mul_left _), tsum_mul_left,
      tsum_geometric_of_lt_one hq hq1] at ht
    refine hcover.trans (ht.trans (ENNReal.ofReal_le_ofReal ?_))
    dsimp [M]
    nlinarith only [pow_nonneg hq k]
  have hi := integrable_of_integer_tails (P := P) (f := fun p => T.Y p 0/A)
    (((ContinuousMap.measurable_eval (0 : ℝ)).comp T.meas).div_const A)
    (p := fun k => ENNReal.ofReal ((M+1)*q^k)) (by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
        ((summable_geometric_of_lt_one hq hq1).mul_left _)]
      exact ENNReal.ofReal_ne_top) hp
  convert hi.const_mul A using 1
  ext p
  field_simp [hA.ne']

/-! ### Independent composition at the unit cut -/

/-- Finiteness of the two consecutive evolutions bounds every competing
decomposition. Continuity of the first section permits rational starts. -/
private theorem compose_at_zero (f g : Profile) (k : ℝ → ℝ → ℝ) (l : ℝ → ℝ)
    (ck : ∀ z, Continuous fun x => k x z)
    (hg : ∀ z, g z = ⨆ x : ℝ, f x + k x z)
    (hb : ∀ z, BddAbove (range fun x : ℝ => f x + k x z))
    (hl : BddAbove (range fun z : ℝ => (g z - g 0) + l z)) :
    (⨆ x : ℚ, f x + ⨆ z : ℝ, k x z + l z) =
      g 0 + ⨆ z : ℝ, (g z - g 0) + l z := by
  let A := ⨆ z : ℝ, (g z - g 0) + l z
  let D := fun x : ℚ => ⨆ z : ℝ, k x z + l z
  let E := ⨆ x : ℚ, f x + D x
  have h₁ (x z : ℝ) : f x + k x z ≤ g z := by
    rw [hg]
    exact le_ciSup (hb z) x
  have h₂ (z : ℝ) : g z - g 0 + l z ≤ A := le_ciSup hl z
  have h₃ (x : ℚ) (z : ℝ) : k x z + l z ≤ g 0 + A - f x := by
    linarith [h₁ x z, h₂ z]
  have bd (x : ℚ) : BddAbove (range fun z : ℝ => k x z + l z) :=
    ⟨_, forall_mem_range.mpr (h₃ x)⟩
  have h₄ (x : ℚ) : f x + D x ≤ g 0 + A := by
    have hh : D x ≤ g 0 + A - f x := ciSup_le (h₃ x)
    linarith
  have be : BddAbove (range fun x : ℚ => f x + D x) := ⟨_, forall_mem_range.mpr h₄⟩
  change E = g 0 + A
  refine le_antisymm (ciSup_le h₄) ?_
  suffices hh : A ≤ E - g 0 by linarith
  refine ciSup_le fun z => ?_
  suffices hh : g z ≤ E - l z by linarith
  rw [hg, sup_rational (g := fun x => f x + k x z) (f.continuous.add (ck z))]
  apply ciSup_le
  intro x
  have h₅ : k x z + l z ≤ D x := le_ciSup (bd x) z
  have h₆ : f x + D x ≤ E := le_ciSup be x
  linarith

private def readZero (w : Profile × SectionArray) : ℝ := ⨆ q : ℚ, w.1 q + w.2 (q, 0)

private theorem readZero_meas : Measurable readZero :=
  Measurable.iSup fun q : ℚ => ((ContinuousMap.measurable_eval (q : ℝ)).comp measurable_fst).add
    ((measurable_pi_apply (q, (0 : ℚ))).comp measurable_snd)

theorem mean_double {W : ProfileLaw} {μ : Law} (hw : TwoSided W) (hu : UpperLaw μ)
    (hs : SectionSemigroup μ) (T : Trial W μ 1) (hf : T.Forward)
    (hi : Integrable (fun p => T.Y p 0) (inputLaw W μ)) (U : Trial W μ 2) :
    (∫ p, U.Y p 0 ∂inputLaw W μ) = 2 * ∫ p, T.Y p 0 ∂inputLaw W μ := by
  let h₁ : (0 : ℝ) < 1 := zero_lt_one
  let h₂ : (0 : ℝ) < 2 := by norm_num
  have rat₁ : ∃ q : ℚ, (1 : ℝ) = (q : ℝ) := ⟨1, by norm_num⟩
  let L := (μ : Measure Kernel)
  let M := (inputLaw W μ).prod L
  let A := L.map (sectionArray h₂)
  let Q := (W : Measure Profile).prod A
  have hcomp : (L.prod L).map (productArray h₁ h₁) = A := by
    have he := hs 1 1 h₁ h₁ rat₁ rat₁
    apply he.trans
    unfold A L
    congr 1
    funext K q
    unfold sectionArray timeSlice
    congr 1
    apply Subtype.ext
    norm_num
  have hfull : MeasurePreserving
      (fun p : LocalSample => (p.1, sectionArray h₂ p.2)) (inputLaw W μ) Q :=
    (MeasurePreserving.id (W : Measure Profile)).prod ⟨SectionLaw.zero_meas h₂, rfl⟩
  have ha := measurePreserving_prodAssoc (W : Measure Profile) L L
  have hswa := (MeasurePreserving.id (W : Measure Profile)).prod
    (Measure.measurePreserving_swap (μ := L) (ν := L))
  have hsteps : MeasurePreserving (fun w : LocalSample × Kernel =>
      (w.1.1, productArray h₁ h₁ (w.2, w.1.2))) M Q :=
    ((MeasurePreserving.id (W : Measure Profile)).prod
      (show MeasurePreserving (productArray h₁ h₁) (L.prod L) A from
        ⟨BarrierOrbit.measurable_productArray h₁ h₁, hcomp⟩)).comp (hswa.comp ha)
  have hfirst : MeasurePreserving Prod.fst M (inputLaw W μ) := measurePreserving_fst
  let second (w : LocalSample × Kernel) : LocalSample := (T.centered w.1, w.2)
  have hsecond : MeasurePreserving second M (inputLaw W μ) := hf.preserving.prod (MeasurePreserving.id L)
  let pin (p : LocalSample) := T.Y p 0
  have hpin : Measurable pin := (ContinuousMap.measurable_eval (0 : ℝ)).comp T.meas
  have csection (K : Kernel) {t : ℝ} (ht : 0 < t) (z : ℝ) :
      Continuous (fun x => timeSlice ht K x z) := by
    apply K.continuous.comp
    exact ((continuous_const.prodMk continuous_id).prodMk continuous_const).subtype_mk _
  calc
    _ = ∫ p, readZero (p.1, sectionArray h₂ p.2) ∂inputLaw W μ := by
      apply integral_congr_ae
      filter_upwards [U.eq] with w he
      rw [he 0]
      simp only [flowAt, dite_eq_left h₂, readZero, sectionArray, timeSlice, Rat.cast_zero]
      exact sup_rational (w.1.continuous.add (csection w.2 h₂ 0))
    _ = ∫ w, readZero w ∂Q := Bridge.transport hfull readZero_meas
    _ = ∫ w, readZero (w.1.1, productArray h₁ h₁ (w.2, w.1.2)) ∂M :=
      (Bridge.transport hsteps readZero_meas).symm
    _ = ∫ w, pin w.1 + pin (second w) ∂M := by
      apply integral_congr_ae
      have hb := Trial.finite hw hu h₁ rat₁
      filter_upwards [hfirst.quasiMeasurePreserving.ae T.eq, hsecond.quasiMeasurePreserving.ae T.eq,
        hfirst.quasiMeasurePreserving.ae hb, hsecond.quasiMeasurePreserving.ae hb] with w hg he hf₁ hf₂
      change readZero _ = T.Y w.1 0 + T.Y (second w) 0
      rw [he 0]
      simp only [flowAt, dite_eq_left h₁, readZero, productArray, Rat.cast_zero]
      apply compose_at_zero _ _ _ _ (csection w.1.2 h₁) _ hf₁ (hf₂ 0)
      intro z
      simpa only [flowAt, dite_eq_left h₁, timeSlice] using hg z
    _ = (∫ w, pin w.1 ∂M) + ∫ w, pin (second w) ∂M :=
      integral_add (hfirst.integrable_comp_of_integrable hi) (hsecond.integrable_comp_of_integrable hi)
    _ = _ := by
      rw [Bridge.transport hfirst hpin, Bridge.transport hsecond hpin]
      ring

/-! ### Transport of zero-drift evolution by the DOV scaling -/

private theorem transport_integral {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure X} {Q : Measure Y} {f : X → Y} (hf : MeasurePreserving f P Q)
    {g : Y → ℝ} (hg : Integrable g Q) :
    (∫ x, g (f x) ∂P) = ∫ y, g y ∂Q := by
  rw [← hf.map_eq, integral_map hf.measurable.aemeasurable
    (by rw [hf.map_eq]; exact hg.aestronglyMeasurable)]

private def changeKernel (f : IN02.Landscape → IN02.Landscape) : Kernel → Kernel :=
  REF01.toKernel ∘ f ∘ REF01.toKernel.symm

private theorem changeKernel_preserving {P : IN02.NativeLaw}
    {f : IN02.Landscape → IN02.Landscape}
    (hf : MeasurePreserving f (P : Measure IN02.Landscape) (P : Measure IN02.Landscape)) :
    MeasurePreserving (changeKernel f) (REF01.law P : Measure Kernel)
      (REF01.law P : Measure Kernel) :=
  (REF01.preserves P).comp (hf.comp (REF01.preserves_inv P))

private def down {a : ℝ} (ha : 0 < a) : LocalSample → LocalSample :=
  Prod.map (scaleB a⁻¹) (changeKernel (IN02.dilate (inv_pos.mpr ha)))

private theorem down_score {a h : ℝ} (ha : 0 < a) (hh : 0 < h) (he : a ^ 3 = h)
    (w : LocalSample) (x y : ℝ) :
    a * ((down ha w).1 (x / a ^ 2) +
      timeSlice (show (0 : ℝ) < 1 by norm_num) (down ha w).2 (x / a ^ 2) (y / a ^ 2)) =
        w.1 x + timeSlice hh w.2 x y := by
  subst h
  change a * (a⁻¹ * w.1 (x / a ^ 2 / (a⁻¹) ^ 2) + a⁻¹ * w.2
    ⟨((0 / (a⁻¹) ^ 3, x / a ^ 2 / (a⁻¹) ^ 2), (1 / (a⁻¹) ^ 3, y / a ^ 2 / (a⁻¹) ^ 2)), _⟩) = _
  simp [timeSlice, mul_add, ha.ne']

private theorem down_flow {a h : ℝ} (ha : 0 < a) (hh : 0 < h) (he : a ^ 3 = h)
    (w : LocalSample) (y : ℝ) :
    a * flowAt (down ha w).2 1 (down ha w).1 (y / a ^ 2) = flowAt w.2 h w.1 y := by
  rw [flowAt, dite_eq_left zero_lt_one, flowAt, dite_eq_left hh, Real.mul_iSup_of_nonneg ha.le]
  symm
  refine Function.Surjective.iSup_congr (fun x : ℝ => x / a ^ 2) ?_ (down_score ha hh he w · y)
  exact fun z => ⟨z * a ^ 2, mul_div_cancel_right₀ _ (by positivity)⟩

private def FiniteFlow {h : ℝ} (hh : 0 < h) (p : LocalSample) : Prop :=
  ∀ y, BddAbove (range fun x => p.1 x + timeSlice hh p.2 x y)

private theorem down_finite {a h : ℝ} (ha : 0 < a) (hh : 0 < h) (he : a ^ 3 = h)
    (w : LocalSample) (hf : FiniteFlow zero_lt_one (down ha w)) : FiniteFlow hh w := by
  intro y
  obtain ⟨M, hM⟩ := hf (y / a ^ 2)
  refine ⟨a * M, ?_⟩
  rintro _ ⟨x, rfl⟩
  change w.1 x + timeSlice hh w.2 x y ≤ _
  rw [← down_score ha hh he w x y]
  exact mul_le_mul_of_nonneg_left (hM (mem_range_self _)) ha.le

private theorem scale_trial {P : IN02.NativeLaw} {W : ProfileLaw} (hw : TwoSided W)
    (hs : IN02.Symmetries P) (hu : UpperLaw (REF01.law P))
    (T : Trial W (REF01.law P) 1) (hf : T.Forward)
    (hi : Integrable (fun p => T.Y p 0) (inputLaw W (REF01.law P)))
    {a h : ℝ} (ha : 0 < a) (hh : 0 < h) (he : a ^ 3 = h) :
    ∃ U : Trial W (REF01.law P) h, U.Forward ∧
      (∀ᵐ p ∂inputLaw W (REF01.law P), FiniteFlow hh p) ∧
      Integrable (fun p => U.Y p 0) (inputLaw W (REF01.law P)) ∧
      (∫ p, U.Y p 0 ∂inputLaw W (REF01.law P)) =
        a * ∫ p, T.Y p 0 ∂inputLaw W (REF01.law P) := by
  have hr : MeasurePreserving (down ha) (inputLaw W (REF01.law P)) (inputLaw W (REF01.law P)) :=
    (scaleB_preserving hw (inv_pos.mpr ha)).prod
      (changeKernel_preserving (P := P)
        ⟨IN02.dilate_meas _, hs.scaling _ (inv_pos.mpr ha)⟩)
  let U : Trial W (REF01.law P) h := {
    Y := scaleB a ∘ T.Y ∘ down ha
    meas := (scaleB_preserving hw ha).measurable.comp (T.meas.comp hr.measurable)
    eq := by
      filter_upwards [hr.quasiMeasurePreserving.ae T.eq] with w hw' y
      change a * T.Y (down ha w) (y / a ^ 2) = _
      rw [hw', down_flow ha hh he] }
  have hz : (fun p => U.Y p 0) = fun p => a * T.Y (down ha p) 0 := by
    funext p
    change a * T.Y (down ha p) (0 / a ^ 2) = _
    rw [zero_div]
  refine ⟨U, ?_, ?_, ?_, ?_⟩
  · have hc : U.centered = scaleB a ∘ T.centered ∘ down ha := by
      funext p
      ext x
      change a * T.Y (down ha p) (x / a ^ 2) - a * T.Y (down ha p) (0 / a ^ 2) =
        a * (T.Y (down ha p) (x / a ^ 2) - T.Y (down ha p) 0)
      rw [zero_div, mul_sub]
    rw [Trial.Forward, hc]
    exact ((scaleB_preserving hw ha).comp (hf.preserving.comp hr)).map_eq
  · have hfin := Trial.finite hw hu zero_lt_one ⟨1, by simp⟩
    filter_upwards [hr.quasiMeasurePreserving.ae hfin] with w hw'
    exact down_finite ha hh he w hw'
  · rw [hz]
    exact (hr.integrable_comp_of_integrable hi).const_mul a
  · change (∫ p, (fun p => U.Y p 0) p ∂_) = _
    rw [hz, integral_const_mul]
    exact congrArg (a * ·) (transport_integral hr hi)

/-- Scaling transports the entire unit-time law. The means at times one
and two are related both by independent composition and by scaling. -/
private theorem zero_drift_aux {A : IN02.SheetLaw} {W : ProfileLaw} (hw : TwoSided W)
    (dov : IN02.Source A) (dv : IN03.Source (REF01.DL dov))
    (hb : ReferenceBoxes (REF01.DL dov)) {h : ℝ} (hh : 0 < h) :
    ∃ U : Trial W (REF01.DL dov) h, U.Forward ∧
      (∀ᵐ p ∂inputLaw W (REF01.DL dov), FiniteFlow hh p) ∧
      Integrable (fun p => U.Y p 0) (inputLaw W (REF01.DL dov)) ∧
      (∫ p, U.Y p 0 ∂inputLaw W (REF01.DL dov)) = 0 := by
  let μ := REF01.DL dov
  have ht : SquareTail μ := hb.sharp.squareTail (φ := id) strictMono_id tendsto_const_nhds
  obtain ⟨_, _, _, hpc, heq, hlim⟩ := REF05.reference dov dv
  have hbal := Model.Stationary.balance_of_symmetric_limit hpc heq hlim ht W hw
  have hu : UpperLaw μ := hb.dyadic.upperLaw
  have rat : ∃ q : ℚ, (1 : ℝ) = (q : ℝ) := ⟨1, by simp⟩
  obtain ⟨T⟩ := trial_exists hw hu zero_lt_one rat
  have hf := hbal.forward hw zero_lt_one rat T
  have hi := unit_integrable hw hb T
  have hs := (REF01.native_spec dov).2.1
  have sem := (REF01.reference dov).2.2.2.2.2
  have root (u : ℝ) (hu' : 0 < u) : ∃ a : ℝ, 0 < a ∧ a ^ 3 = u :=
    ⟨u ^ ((3 : ℕ) : ℝ)⁻¹, Real.rpow_pos_of_pos hu' _,
      Real.rpow_inv_natCast_pow hu'.le (by decide : (3 : ℕ) ≠ 0)⟩
  obtain ⟨b, hb', hb3⟩ := root 2 (by norm_num)
  obtain ⟨V, -, -, -, hV⟩ :=
    scale_trial (P := REF01.native dov) hw hs hu T hf hi hb' (by norm_num : (0 : ℝ) < 2) hb3
  have hunit : (∫ p, T.Y p 0 ∂inputLaw W μ) = 0 := by
    have hdiff : b - 2 ≠ 0 := by
      intro he
      rw [sub_eq_zero.mp he] at hb3
      norm_num at hb3
    apply (mul_eq_zero.mp (show (b - 2) * (∫ p, T.Y p 0 ∂inputLaw W μ) = 0 from ?_)).resolve_left hdiff
    rw [sub_mul, sub_eq_zero]
    exact hV.symm.trans (mean_double hw hu sem T hf hi V)
  obtain ⟨a, ha, ha3⟩ := root h hh
  obtain ⟨U, hU, hfin, hint, hmean⟩ :=
    scale_trial (P := REF01.native dov) hw hs hu T hf hi ha hh ha3
  exact ⟨U, hU, hfin, hint, hmean.trans ((congrArg (a * ·) hunit).trans (mul_zero a))⟩

/-- Zero-drift equilibrium and the unpinned mean for every positive real time. -/
theorem zero_drift {A : IN02.SheetLaw} {W : ProfileLaw} (hw : TwoSided W)
    (dov : IN02.Source A) (dv : IN03.Source (REF01.DL dov))
    (hb : ReferenceBoxes (REF01.DL dov)) {h : ℝ} (hh : 0 < h) :
    ∃ U : Trial W (REF01.DL dov) h, U.Forward ∧
      Integrable (fun p => U.Y p 0) (inputLaw W (REF01.DL dov)) ∧
      (∫ p, U.Y p 0 ∂inputLaw W (REF01.DL dov)) = 0 := by
  obtain ⟨U, hU, -, hi, he⟩ := zero_drift_aux hw dov dv hb hh
  exact ⟨U, hU, hi, he⟩

/-! ### Changing the drift by skew stationarity -/

/-- Shear the landscape, leaving the independent Brownian input alone. -/
private def shearInput (m : ℝ) : LocalSample → LocalSample :=
  Prod.map id (changeKernel (IN02.shear (-(m / 2))))

private theorem shearInput_preserving {W : ProfileLaw} {P : IN02.NativeLaw}
    (hs : IN02.Symmetries P) (m : ℝ) :
    MeasurePreserving (shearInput m) (inputLaw W (REF01.law P)) (inputLaw W (REF01.law P)) :=
  (MeasurePreserving.id (W : Measure Profile)).prod
    (changeKernel_preserving (P := P) ⟨IN02.shear_meas _, hs.skew _⟩)

/-- The sign of the shear is fixed by the requirement that the shifted
target returns to y in the original landscape. -/
private theorem shear_score (m : ℝ) {h : ℝ} (hh : 0 < h) (p : LocalSample) (x y : ℝ) :
    addSlope m p.1 x + timeSlice hh p.2 x y =
      ((shearInput m p).1 x + timeSlice hh (shearInput m p).2 x (y + h * m / 2)) +
        (m*y + h * m ^ 2 / 4) := by
  change p.1 x + m*x + timeSlice hh p.2 x y = (p.1 x +
    (timeSlice hh p.2 (x + -(m/2)*0) (y + h * m / 2 + -(m/2)*h) +
      (((x - (y + h * m / 2) - (h-0) * -(m/2))^2 -
        (x - (y + h * m / 2))^2) / (h-0)))) + _
  rw [mul_zero, add_zero, show y + h * m / 2 + -(m/2)*h = y by ring]
  field_simp
  ring

private theorem sup_shift {f g : ℝ → ℝ} {a : ℝ}
    (hg : BddAbove (range g)) (he : ∀ x, f x = g x + a) :
    BddAbove (range f) ∧ (⨆ x, f x) = (⨆ x, g x) + a := by
  have hb (x : ℝ) : f x ≤ (⨆ z, g z) + a :=
    (he x).trans_le (add_le_add_left (le_ciSup hg x) _)
  have bf : BddAbove (range f) := ⟨_, forall_mem_range.mpr hb⟩
  refine ⟨bf, le_antisymm (ciSup_le hb) (le_sub_iff_add_le.mp (ciSup_le fun x => ?_))⟩
  rw [sub_eq_add_neg]
  exact le_add_neg_iff_add_le.mpr ((he x).symm.trans_le (le_ciSup bf x))

private theorem shear_flow (m : ℝ) {h : ℝ} (hh : 0 < h) (p : LocalSample)
    (hf : FiniteFlow hh (shearInput m p)) (y : ℝ) :
    BddAbove (range fun x => addSlope m p.1 x + timeSlice hh p.2 x y) ∧
    flowAt p.2 h (addSlope m p.1) y =
      flowAt (shearInput m p).2 h (shearInput m p).1 (y + h * m / 2) + (m*y + h * m ^ 2 / 4) := by
  simp only [flowAt, dite_eq_left hh]
  exact sup_shift (hf _) (fun x => shear_score m hh p x y)

/-- The continuous output before repinning. -/
private def driftOutput (h m : ℝ) (Y : LocalSample → Profile) (p : LocalSample) : Profile :=
  ⟨fun y => Y (shearInput m p) (y + h * m / 2) + (m*y + h * m ^ 2 / 4), by fun_prop⟩

/-- Subtract the value at the spatial origin. -/
def repin (B : Profile) : Profile :=
  ⟨fun x => B x - B 0, B.continuous.sub continuous_const⟩

private theorem repin_output {W : ProfileLaw} {μ : Law} {h : ℝ}
    (T : Trial W μ h) (m : ℝ) :
    repin ∘ driftOutput h m T.Y =
      addSlope m ∘ shiftB (h * m / 2) ∘ T.centered ∘ shearInput m := by
  funext p
  ext x
  simp only [Function.comp_apply, repin, driftOutput, shiftB, Trial.centered,
    addSlope, ContinuousMap.coe_mk, zero_add]
  ring

private theorem drift_meas {W : ProfileLaw} {μ : Law} {h : ℝ} (T : Trial W μ h)
    (m : ℝ) (hm : Measurable (shearInput m)) :
    Measurable (driftOutput h m T.Y) :=
  ContinuousMap.measurable_iff_eval.mpr fun y =>
    ((ContinuousMap.measurable_eval (y + h * m / 2)).comp (T.meas.comp hm)).add measurable_const

/-- Stationarity of the entire repinned output, including the independent
input law, boundedness of the scores at every spatial target,
and the absolute first moment of the unpinned height at zero. -/
def BrownianEvolution (W : ProfileLaw) (μ : Law) : Prop :=
  ∀ (h : ℝ) (hh : 0 < h) (m : ℝ), ∃ Y : LocalSample → Profile,
    Measurable Y ∧
    (∀ᵐ p ∂inputLaw W μ, ∀ y : ℝ,
      BddAbove (range fun x => addSlope m p.1 x + timeSlice hh p.2 x y) ∧
      Y p y = flowAt p.2 h (addSlope m p.1) y) ∧
    MeasurePreserving (repin ∘ Y) (inputLaw W μ) ((W : Measure Profile).map (addSlope m)) ∧
    Integrable (fun p => Y p 0) (inputLaw W μ) ∧
    (∫ p, Y p 0 ∂inputLaw W μ) = h * m ^ 2 / 4

/-- The Brownian part of the shifted pin has expectation zero even
though it may be dependent on the original pin. -/
private theorem drift_pin {W : ProfileLaw} {μ : Law} {h : ℝ} (hw : TwoSided W)
    (T : Trial W μ h) (hf : T.Forward)
    (hi : Integrable (fun p => T.Y p 0) (inputLaw W μ))
    (hz : (∫ p, T.Y p 0 ∂inputLaw W μ) = 0)
    (m : ℝ) (hs : MeasurePreserving (shearInput m) (inputLaw W μ) (inputLaw W μ)) :
    Integrable (fun p => driftOutput h m T.Y p 0) (inputLaw W μ) ∧
    (∫ p, driftOutput h m T.Y p 0 ∂inputLaw W μ) = h * m ^ 2 / 4 := by
  let r := h * m / 2
  obtain ⟨hb, hmean⟩ := brownian_mean hw r
  have hc := hf.preserving.comp hs
  have he : (fun p => driftOutput h m T.Y p 0) =
      fun p => T.centered (shearInput m p) r + T.Y (shearInput m p) 0 + h * m ^ 2 / 4 := by
    funext p
    simp [driftOutput, Trial.centered, r]
  have hi₁ : Integrable (fun p => T.centered (shearInput m p) r) (inputLaw W μ) :=
    hc.integrable_comp_of_integrable hb
  have hi₂ : Integrable (fun p => T.Y (shearInput m p) 0) (inputLaw W μ) :=
    hs.integrable_comp_of_integrable hi
  rw [he]
  refine ⟨(hi₁.add hi₂).add (integrable_const _), ?_⟩
  have e₁ : (∫ p, T.centered (shearInput m p) r ∂inputLaw W μ) = 0 :=
    (transport_integral hc hb).trans hmean
  have e₂ : (∫ p, T.Y (shearInput m p) 0 ∂inputLaw W μ) = 0 :=
    (transport_integral hs hi).trans hz
  change (∫ p, T.centered (shearInput m p) r + T.Y (shearInput m p) 0 + h * m ^ 2 / 4
    ∂inputLaw W μ) = _
  have hsum : Integrable (fun p => T.centered (shearInput m p) r + T.Y (shearInput m p) 0)
      (inputLaw W μ) := hi₁.add hi₂
  rw [integral_add hsum (integrable_const _), integral_add hi₁ hi₂, e₁, e₂]
  simp

/-- Reference equilibrium (T3). The only bound used beyond the two source
interfaces is the fixed-duration box estimate supplied by REF-02. -/
theorem stationary {A : IN02.SheetLaw} {W : ProfileLaw} (hw : TwoSided W)
    (dov : IN02.Source A) (dv : IN03.Source (REF01.DL dov))
    (hb : ReferenceBoxes (REF01.DL dov)) :
    BrownianEvolution W (REF01.DL dov) := by
  intro h hh m
  obtain ⟨T, hf, hfin, hi, hz⟩ := zero_drift_aux hw dov dv hb hh
  have hs : MeasurePreserving (shearInput m) (inputLaw W (REF01.DL dov))
      (inputLaw W (REF01.DL dov)) :=
    shearInput_preserving (P := REF01.native dov) (REF01.native_spec dov).2.1 m
  refine ⟨driftOutput h m T.Y, drift_meas T m hs.measurable, ?_, ?_,
    drift_pin hw T hf hi hz m hs⟩
  · filter_upwards [hs.quasiMeasurePreserving.ae hfin,
      hs.quasiMeasurePreserving.ae T.eq] with p hp he y
    obtain ⟨hbdd, hout⟩ := shear_flow m hh p hp y
    refine ⟨hbdd, ?_⟩
    change T.Y (shearInput m p) (y + h * m / 2) + _ = _
    rw [he, hout]
  · rw [repin_output]
    have hlin : MeasurePreserving (addSlope m) (W : Measure Profile)
        ((W : Measure Profile).map (addSlope m)) :=
      ⟨(continuous_addSlope.comp (continuous_const.prodMk continuous_id)).measurable, rfl⟩
    exact hlin.comp ((shiftB_preserving hw _).comp (hf.preserving.comp hs))

/-- The integrability and mean apply to the variational supremum itself. -/
theorem BrownianEvolution.height {W : ProfileLaw} {μ : Law} (he : BrownianEvolution W μ)
    {h : ℝ} (hh : 0 < h) (m : ℝ) :
    Integrable (fun p : LocalSample => flowAt p.2 h (addSlope m p.1) 0) (inputLaw W μ) ∧
      (∫ p, flowAt p.2 h (addSlope m p.1) 0 ∂inputLaw W μ) = h * m ^ 2 / 4 := by
  obtain ⟨Y, -, hY, -, hi, hm⟩ := he h hh m
  have ha : (fun p => Y p 0) =ᵐ[inputLaw W μ]
      (fun p => flowAt p.2 h (addSlope m p.1) 0) := hY.mono fun _ he' => (he' 0).2
  exact ⟨hi.congr ha, (integral_congr_ae ha.symm).trans hm⟩

/-- The named reference law satisfies (T3) for every variance-two Brownian input.
The same DOV witness determines both the box bound and the DV target. -/
theorem reference {A : IN02.SheetLaw} {W : ProfileLaw} (hw : TwoSided W)
    (dov : IN02.Source A) (dv : IN03.Source (REF01.DL dov)) :
    BrownianEvolution W (REF01.DL dov) :=
  stationary hw dov dv (REF02.boxes dov)

end KSZ.Work.REF06

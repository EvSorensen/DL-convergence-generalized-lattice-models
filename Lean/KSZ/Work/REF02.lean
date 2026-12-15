import KSZ.Work.REF01
import KSZ.ReferenceFar
import KSZ.MongeTail

/-!
# Uniform parabolic estimates for the reference landscape (§6.1)

We work with the single DOV witness of REF-01. The spatial shift at
the two endpoints is different in general. The shear correction disappears
only after the parabola has been restored. At duration q³, a physical unit
interval has length 1/q² in the normalized coordinates.
-/

open MeasureTheory Filter Topology Set KSZ.Work.IN02
noncomputable section
namespace KSZ.Work.REF02

variable {P : NativeLaw} {A : SheetLaw}

/-- Strict exceedance somewhere in the closed square of side l. -/
def box {Ω : Type} (F : Ω → ℝ → ℝ → ℝ) (i j l z : ℝ) : Set Ω :=
  {ω | ∃ x ∈ Set.Icc i (i+l), ∃ y ∈ Set.Icc j (j+l), z < |F ω x y|}

private theorem box_meas {Ω : Type} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] {F : Ω → ℝ → ℝ → ℝ}
    (hf : ∀ x y, Continuous (fun ω => F ω x y)) (i j l z : ℝ) :
    MeasurableSet (box F i j l z) := by
  have ho : IsOpen (box F i j l z) := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro ω ⟨x,hx,y,hy,h⟩
    exact Filter.mem_of_superset ((isOpen_lt continuous_const (hf x y).abs).mem_nhds h)
      (fun _ h' => ⟨x,hx,y,hy,h'⟩)
  exact ho.measurableSet

/-- The unit section in the source coordinates with its parabola restored. -/
def unit (L : Landscape) (x y : ℝ) :=
  increment (show (0:ℝ) < 1 by norm_num) L (x,y) + (x-y)^2

/-- Real endpoints in the time-first coordinates. -/
def restored {s t : ℝ} (hst : s < t) (K : Kernel) (x y : ℝ) :=
  K ⟨((s,x),(t,y)),hst⟩ + (x-y)^2/(t-s)

/-- For duration one the weight is bounded on the unit square. -/
private theorem unit_bound {P : NativeLaw} (ht : Tail P) :
    ∃ A d : ℝ, 0 < A ∧ 0 < d ∧ ∀ a : ℝ, 1 ≤ a →
      (P : Measure Landscape) {L | ∃ x ∈ Set.Icc (0:ℝ) 1, ∃ y ∈ Set.Icc (0:ℝ) 1,
        a < |increment (show (0:ℝ) < 1 by norm_num) L (x,y) + (x-y)^2|} ≤
          ENNReal.ofReal (A * Real.exp (-d*a)) := by
  let q : ℝ × ℝ → Point := fun z => ⟨((z.1,0),(z.2,1)),zero_lt_one⟩
  have hw : Continuous (fun z => weight (q z)) := by
    have hr : Continuous (fun z => radius (q z) + 2) := by unfold radius q; fun_prop
    have hz : ∀ z, 0 < radius (q z) + 2 := fun _ => by unfold radius; positivity
    simp only [weight, show ∀ z, duration (q z) = 1 by simp [q,duration],
      Real.one_rpow, one_mul, div_one]
    exact (((continuous_const.mul hr).log (fun z => (mul_pos two_pos (hz z)).ne')).rpow_const
      (fun _ => Or.inr (by norm_num))).mul
      ((hr.log (fun z => (hz z).ne')).rpow_const (fun _ => Or.inr (by norm_num)))
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hw.continuousOn
    (K := Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1)
  let M := max 1 B
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨c,d,hc,hd,h⟩ := ht
  refine ⟨c,d/M^(3/2 : ℝ),hc,by positivity,fun a ha => ?_⟩
  have ha' : 0 < a := zero_lt_one.trans_le ha
  have hm := div_pos ha' hM
  refine (measure_mono ?_).trans ((h (a/M) hm).trans ?_)
  · rintro L ⟨x,hx,y,hy,hL⟩
    have hu : weight (q (x,y)) ≤ M :=
      (hB ⟨(x,y),⟨hx,hy⟩,rfl⟩).trans (le_max_right _ _)
    refine ⟨q (x,y), (mul_le_mul_of_nonneg_left hu hm.le).trans_lt ?_⟩
    rw [div_mul_cancel₀ _ hM.ne']
    simpa only [excess,q,increment,ContinuousMap.coe_mk,duration,sub_zero,div_one] using hL
  · have hpow : a ≤ a ^ (3/2 : ℝ) :=
      (Real.rpow_one a).symm.le.trans (Real.rpow_le_rpow_of_exponent_le ha (by norm_num))
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc.le)
    rw [Real.div_rpow ha'.le hM.le, ← neg_div, ← mul_div_assoc, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonpos_left hpow (neg_nonpos.mpr hd.le))
      (by positivity)

private theorem translate_box (hs : Symmetries P) (i j a : ℝ) :
    (P : Measure Landscape) (box unit i j 1 a) ≤ (P : Measure Landscape) (box unit 0 0 1 a) := by
  have hu : (0:ℝ) < 1 := by norm_num
  have hm := hs.moveEnds_preserving hu i j
  have ho : MeasurableSet (box unit 0 0 1 a) :=
    box_meas (fun x y => (continuous_eval_const (⟨((x,0),(y,1)),hu⟩ : Point)).add
      continuous_const) _ _ _ _
  rw [← hm.measure_preimage ho.nullMeasurableSet]
  apply measure_mono
  rintro L ⟨x,⟨hix,hxi⟩,y,⟨hjy,hyj⟩,h⟩
  refine ⟨x-i,⟨by linarith,by linarith⟩,y-j,⟨by linarith,by linarith⟩,?_⟩
  have he : unit (moveEnds hu i j L) (x-i) (y-j) = unit L x y := by
    simpa only [unit,sub_zero,div_one,sub_add_cancel] using
      moveEnds_corrected hu i j (x-i) (y-j) L
  rw [he]
  exact h

private theorem scaled_preserves (hs : Symmetries P) (s : ℝ) {q : ℝ} (hq : 0 < q) :
    MeasurePreserving (REF01.toKernel ∘ shiftTime (-s) ∘ dilate hq) (P : Measure Landscape)
      (REF01.law P : Measure Kernel) := by
  have hd : MeasurePreserving (dilate hq) (P : Measure Landscape) (P : Measure Landscape) :=
    ⟨dilate_meas _,hs.scaling _ hq⟩
  have ht : MeasurePreserving (shiftTime (-s)) (P : Measure Landscape) (P : Measure Landscape) :=
    ⟨shiftTime_meas _,hs.time _⟩
  exact (REF01.preserves P).comp (ht.comp hd)

private theorem scaled_value {s t q : ℝ} (hst : s < t) (hq : 0 < q) (ht : q^3 = t-s)
    (L : Landscape) (x y : ℝ) :
    restored hst ((REF01.toKernel ∘ shiftTime (-s) ∘ dilate hq) L) x y =
      q * unit L (x/q^2) (y/q^2) := by
  have hp : (⟨((x/q^2,(s + -s)/q^3),(y/q^2,(t + -s)/q^3)), by
      exact div_lt_div_of_pos_right (by linarith) (pow_pos hq 3)⟩ : Point) =
      ⟨((x/q^2,0),(y/q^2,1)),by norm_num⟩ := by
    apply Subtype.ext
    simp [← sub_eq_add_neg,ht,sub_ne_zero.mpr hst.ne']
  change q * L ⟨((x/q^2,(s + -s)/q^3),(y/q^2,(t + -s)/q^3)),_⟩ + (x-y)^2/(t-s) =
    q * (L ⟨((x/q^2,0),(y/q^2,1)),_⟩ + (x/q^2 - y/q^2)^2)
  rw [hp,← ht]
  field_simp

/-- Translated unit estimates at duration one, with a common pair of constants. -/
theorem unit_boxes (h : Source A) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ i j a : ℝ, 1 ≤ a →
      (REF01.native h : Measure Landscape) (box unit i j 1 a) ≤
        ENNReal.ofReal (C * Real.exp (-c*a)) := by
  obtain ⟨_,hs,ht,_⟩ := REF01.native_spec h
  obtain ⟨C,c,hC,hc,hb⟩ := unit_bound ht
  refine ⟨C,c,hC,hc,fun i j a ha => (translate_box hs i j a).trans ?_⟩
  simpa only [box,unit,zero_add] using hb a ha

/-- The restored normalized section in (T2), for a positive real duration. -/
def normalized {u : ℝ} (hu : 0 < u) (K : Kernel) (x y : ℝ) :=
  u ^ (-1/3 : ℝ) * timeSlice hu K (u ^ (2/3 : ℝ) * x) (u ^ (2/3 : ℝ) * y) + (x-y)^2

private theorem cube {u : ℝ} (hu : 0 < u) : (u ^ (1/3 : ℝ))^3 = u := by
  rw [← Real.rpow_mul_natCast hu.le]
  norm_num

private theorem normalized_value {u : ℝ} (hu : 0 < u)
    (L : Landscape) (x y : ℝ) :
    let q := u ^ (1/3 : ℝ)
    normalized hu ((REF01.toKernel ∘ shiftTime (-0) ∘ dilate (show 0 < q by positivity)) L)
      x y = unit L x y := by
  intro q
  have hq : 0 < q := Real.rpow_pos_of_pos hu _
  have he : u ^ (2/3 : ℝ) = q^2 := by
    unfold q
    rw [← Real.rpow_mul_natCast hu.le]
    norm_num
  have h₃ : q^3 = u - 0 := by rw [sub_zero]; exact cube hu
  have hv := scaled_value hu hq h₃ L (q^2*x) (q^2*y)
  rw [mul_div_cancel_left₀ _ (pow_ne_zero _ hq.ne'),
    mul_div_cancel_left₀ _ (pow_ne_zero _ hq.ne')] at hv
  rw [normalized,he,show (-1/3 : ℝ) = -(1/3) by norm_num,Real.rpow_neg hu.le]
  change q⁻¹ * _ + _ = _
  apply mul_left_cancel₀ hq.ne'
  rw [← hv,restored,← h₃,timeSlice]
  field_simp

/-- (T2). The interval locations, the duration and the threshold are
quantified after the constants. -/
theorem normalized_boxes (h : Source A) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ u : ℝ, ∀ hu : 0 < u, ∀ i j a : ℝ, 1 ≤ a →
      (REF01.DL h : Measure Kernel) (box (normalized hu) i j 1 a) ≤
        ENNReal.ofReal (C * Real.exp (-c*a)) := by
  obtain ⟨C,c,hC,hc,hb⟩ := unit_boxes h
  refine ⟨C,c,hC,hc,?_⟩
  intro u hu i j a ha
  have hm := scaled_preserves (REF01.native_spec h).2.1 0 (Real.rpow_pos_of_pos hu (1/3 : ℝ))
  have ho : MeasurableSet (box (normalized hu) i j 1 a) := by
    apply box_meas
    intro x y
    exact (continuous_const.mul (continuous_eval_const _)).add continuous_const
  rw [REF01.DL,← hm.measure_preimage ho.nullMeasurableSet]
  refine (measure_mono ?_).trans (hb i j a ha)
  rintro L ⟨x,hx,y,hy,hL⟩
  exact ⟨x,hx,y,hy,by rw [normalized_value hu L x y] at hL; exact hL⟩

private theorem cover_boxes {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {F : Ω → ℝ → ℝ → ℝ} {B z : ℝ} (hB : 0 ≤ B)
    (hb : ∀ i j : ℝ, P (box F i j 1 z) ≤ ENNReal.ofReal B) (i j l : ℝ) :
    P (box F i j l z) ≤ ENNReal.ofReal (((⌊l⌋₊ + 1 : ℕ) : ℝ)^2 * B) := by
  let T := Finset.range (⌊l⌋₊ + 1)
  let E := fun p : ℕ × ℕ => box F (i+p.1) (j+p.2) 1 z
  have cover {a x : ℝ} (hx : x ∈ Icc a (a+l)) :
      ∃ k ∈ T, x ∈ Icc (a+k) (a+k+1) := by
    refine ⟨⌊x-a⌋₊, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono ?_)), ?_, ?_⟩
    · linarith [hx.2]
    · linarith [Nat.floor_le (sub_nonneg.mpr hx.1)]
    · linarith [Nat.lt_floor_add_one (x-a)]
  refine le_trans (measure_mono ?_) ((measure_biUnion_finset_le (T ×ˢ T) E).trans ?_)
  · rintro ω ⟨x,hx,y,hy,h⟩
    obtain ⟨p,hp,hx'⟩ := cover hx
    obtain ⟨q,hq,hy'⟩ := cover hy
    exact Set.mem_biUnion (Finset.mem_product.mpr ⟨hp,hq⟩)
      (show ω ∈ E (p,q) from ⟨x,hx',y,hy',h⟩)
  · refine (Finset.sum_le_sum (fun p _ => hb (i+p.1) (j+p.2))).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul' hB, Finset.card_product, Nat.cast_mul, ← sq]
    simp [T]

/-- Absorb the cost of covering a unit box by squares with side length
q². The constants are uniform as the duration q³ decreases to zero. -/
private theorem cover_cost {A d T : ℝ} (hA : 0 < A) (hd : 0 < d) (hT : 0 < T) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {q a : ℝ}, 0 < q → q^3 ≤ T → 1 ≤ a →
      1 ≤ C*a/q ∧ ((⌊1 / q^2⌋₊ + 1 : ℕ) : ℝ)^2 * (A * Real.exp (-d * (C*a/q))) ≤
        C * Real.exp (-c*a) := by
  let C := max A (max (T+1) (5/d))
  let c := 1 / (T+1)
  have h₁ : A ≤ C := le_max_left _ _
  have h₂ : T+1 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : 5 ≤ d*C := by
    rw [mul_comm]
    exact (div_le_iff₀ hd).mp ((le_max_right _ _).trans (le_max_right _ _))
  have hC := hA.trans_le h₁
  refine ⟨C,c,hC,by unfold c; positivity,?_⟩
  intro q a hq hqt ha
  have ha' : 0 < a := by linarith
  have hb : q ≤ T+1 := by
    rcases le_total q 1 with hl|hl
    · linarith
    · have hq₂ : 1 ≤ q^2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hq₂ hq.le]
  refine ⟨(le_div_iff₀ hq).mpr ?_,?_⟩
  · rw [one_mul]
    exact (hb.trans h₂).trans (le_mul_of_one_le_right hC.le ha)
  have hn : ((⌊1 / q^2⌋₊ + 1 : ℕ) : ℝ) ≤ Real.exp (1/q)^2 := by
    rw [Nat.cast_add, Nat.cast_one]
    refine (add_le_add_left (Nat.floor_le (by positivity : 0 ≤ 1/q^2)) 1).trans ?_
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (1/q)) 2)
    rw [← one_div_pow]
    nlinarith [show 0 < 1/q by positivity]
  have hcost : ((⌊1 / q^2⌋₊ + 1 : ℕ) : ℝ)^2 ≤ Real.exp (4/q) := by
    refine (pow_le_pow_left₀ (by positivity) hn 2).trans_eq ?_
    rw [← pow_mul, ← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  have he : 4/q + -d * (C*a/q) ≤ -c*a := by
    have hc : c*a ≤ a/q := by
      unfold c
      rw [one_div, ← div_eq_inv_mul]
      exact div_le_div_of_nonneg_left ha'.le hq hb
    have he' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h₃ ha'.le) hq.le
    have hx := div_le_div_of_nonneg_right ha hq.le
    simp only [div_eq_mul_inv] at hc he' hx ⊢
    linarith
  refine (mul_le_mul_of_nonneg_right hcost (by positivity : 0 ≤ A * Real.exp (-d * (C*a/q)))).trans ?_
  rw [mul_left_comm, ← Real.exp_add]
  exact mul_le_mul h₁ (Real.exp_le_exp.mpr he) (Real.exp_pos _).le hC.le

private theorem in_scaled {i x q : ℝ} (hq : 0 < q) (hx : x ∈ Icc i (i+1)) :
    x/q^2 ∈ Icc (i/q^2) (i/q^2 + 1/q^2) := by
  rw [← add_div]
  exact ⟨div_le_div_of_nonneg_right hx.1 (pow_pos hq 2).le,
    div_le_div_of_nonneg_right hx.2 (pow_pos hq 2).le⟩

/-- Physical unit squares uniformly over all real sections in the given
duration range. A unit square rescales to side length 1/q² and the
threshold is divided by q. -/
theorem real_boxes (h : Source A) (T : ℝ) (hT : 0 < T) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ s t : ℝ, ∀ hst : s < t, t-s ≤ T →
      ∀ i j a : ℝ, 1 ≤ a →
        (REF01.DL h : Measure Kernel) (box (restored hst) i j 1 (C*a)) ≤
          ENNReal.ofReal (C * Real.exp (-c*a)) := by
  obtain ⟨B,d,hB,hd,hb⟩ := unit_boxes h
  obtain ⟨C,c,hC,hc,hcost⟩ := cover_cost hB hd hT
  refine ⟨C,c,hC,hc,?_⟩
  intro s t hst ht i j a ha
  let q := (t-s) ^ (1/3 : ℝ)
  have hq : 0 < q := Real.rpow_pos_of_pos (sub_pos.mpr hst) _
  have hq₃ : q^3 = t-s := cube (sub_pos.mpr hst)
  obtain ⟨hz,hsum⟩ := hcost hq (hq₃.trans_le ht) ha
  have hm := scaled_preserves (REF01.native_spec h).2.1 s hq
  have ho : MeasurableSet (box (restored hst) i j 1 (C*a)) :=
    box_meas (fun x y => (continuous_eval_const _).add continuous_const) _ _ _ _
  rw [REF01.DL,← hm.measure_preimage ho.nullMeasurableSet]
  have hb' := cover_boxes (mul_nonneg hB.le (Real.exp_pos _).le)
    (fun x y => hb x y _ hz) (i/q^2) (j/q^2) (1/q^2)
  refine (measure_mono ?_).trans (hb'.trans (ENNReal.ofReal_le_ofReal hsum))
  rintro L ⟨x,hx,y,hy,hL⟩
  refine ⟨x/q^2,in_scaled hq hx,y/q^2,in_scaled hq hy,?_⟩
  rw [scaled_value hst hq hq₃,abs_mul,abs_of_pos hq] at hL
  exact (div_lt_iff₀' hq).mpr hL

private theorem sum_boxes {F : Kernel → ℝ → ℝ → ℝ} {P : Measure Kernel} {C c : ℝ}
    (hC : 0 < C) (hc : 0 < c)
    (hb : ∀ i j a : ℝ, 1 ≤ a → P (box F i j 1 (C*a)) ≤ ENNReal.ofReal (C * Real.exp (-c*a))) :
    ∃ B : ℝ, 0 < B ∧ (∑' n : ℕ, P (box F (-((2:ℝ)^(n+1))) (-((2:ℝ)^(n+1)))
      (2 * 2^(n+1)) (B * ((n:ℝ) + 1)))) ≠ ⊤ := by
  let L := 1 + 3/c
  have hL : 1 ≤ L := le_add_of_nonneg_right (by positivity)
  have hs : Summable (fun n : ℕ => 9*C * Real.exp (-1)^n) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by norm_num : (-1:ℝ) < 0))).mul_left _
  have ht : (∑' n : ℕ, ENNReal.ofReal (9*C * Real.exp (-1)^n)) ≠ ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs]
    exact ENNReal.ofReal_ne_top
  refine ⟨C*L, by positivity, ne_top_of_le_ne_top ht (tsum_le_tsum ?_)⟩
  intro n
  have hn : 1 ≤ (n:ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have ha : 1 ≤ L * ((n:ℝ) + 1) := one_le_mul_of_one_le_of_one_le hL hn
  dsimp only
  rw [mul_assoc C L]
  refine (cover_boxes (mul_nonneg hC.le (Real.exp_pos _).le)
    (fun i j => hb i j _ ha) _ _ _).trans (ENNReal.ofReal_le_ofReal ?_)
  have hpow : (2:ℝ)^(n+1) ≤ Real.exp ((n:ℝ)+1) := by
    rw [← Nat.cast_succ, ← mul_one (↑(n+1 : ℕ) : ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
  have hs' : 1 ≤ Real.exp ((n:ℝ)+1) := Real.one_le_exp_iff.mpr (by linarith)
  have hside : ((⌊(2:ℝ) * 2^(n+1)⌋₊ + 1 : ℕ) : ℝ) ≤ 3 * Real.exp ((n:ℝ)+1) := by
    rw [Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le (by positivity : 0 ≤ (2:ℝ)*2^(n+1))]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hside 2)
    (mul_nonneg hC.le (Real.exp_pos _).le)).trans ?_
  have hcl : c*L = c+3 := by unfold L; rw [mul_add,mul_one,mul_div_cancel₀ _ hc.ne']
  calc
    _ = 9*C * (Real.exp ((n:ℝ)+1) * Real.exp ((n:ℝ)+1) *
        Real.exp (-c * (L * ((n:ℝ)+1)))) := by ring
    _ ≤ 9*C * Real.exp (-1)^n := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_nat_mul]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      rw [← mul_assoc (-c), neg_mul c, hcl]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- Borel–Cantelli on growing squares gives two-sided logarithmic control.
The first good square also controls every smaller scale. -/
private theorem log_of_sum {F : Kernel → ℝ → ℝ → ℝ} {P : Measure Kernel} {C : ℝ}
    (hC : 0 < C) (hsum : (∑' n : ℕ, P (box F (-((2:ℝ)^(n+1))) (-((2:ℝ)^(n+1)))
      (2 * 2^(n+1)) (C * ((n:ℝ) + 1)))) ≠ ⊤) :
    ∀ᵐ K ∂P, ∃ B : ℝ, 0 < B ∧ ∀ x y : ℝ, |F K x y| ≤ B * Real.log (2 + |x| + |y|) := by
  filter_upwards [ae_eventually_notMem hsum] with K hK
  obtain ⟨k,hk⟩ := eventually_atTop.mp hK
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C * (((k:ℝ) + 2) / Real.log 2), by positivity, ?_⟩
  intro x y
  let R := 2 + |x| + |y|
  have hR : 2 ≤ R := by unfold R; linarith [abs_nonneg x, abs_nonneg y]
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near (show 1 ≤ R by linarith)
    (by norm_num : (1:ℝ) < 2)
  have hRn : R ≤ 2 ^ (k+n+1) :=
    hn'.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hlog := Real.log_le_log (by positivity) hn
  rw [Real.log_pow] at hlog
  have hlow := Real.log_le_log (by norm_num) hR
  have hbound : ((k+n:ℕ):ℝ) + 1 ≤ ((k:ℝ) + 2) / Real.log 2 * Real.log R := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h₂, Nat.cast_add]
    linarith [mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ (k:ℝ) + 1)]
  have hbox {z : ℝ} (hz : |z| ≤ R) :
      z ∈ Set.Icc (-(2^(k+n+1))) (-(2^(k+n+1)) + 2 * 2^(k+n+1)) := by
    obtain ⟨hl,hu⟩ := abs_le.mp (hz.trans hRn)
    exact ⟨hl, by linarith⟩
  rw [mul_assoc C]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hbound hC.le)
  exact le_of_not_gt fun bad => hk (k+n) (Nat.le_add_right _ _)
    ⟨x, hbox (by unfold R; linarith [abs_nonneg y]),
     y, hbox (by unfold R; linarith [abs_nonneg x]), bad⟩

/-- For each fixed real time pair the two-sided logarithmic bound holds
simultaneously at all spatial endpoints, including nonrational sites. -/
theorem spatial_growth (h : Source A) {s t : ℝ} (hst : s < t) :
    ∀ᵐ K ∂(REF01.DL h : Measure Kernel), ∃ B : ℝ, 0 < B ∧ ∀ x y : ℝ,
      |restored hst K x y| ≤ B * Real.log (2 + |x| + |y|) := by
  obtain ⟨C,c,hC,hc,hb⟩ := real_boxes h (t-s) (sub_pos.mpr hst)
  obtain ⟨B,hB,hf⟩ := sum_boxes hC hc (hb s t hst le_rfl)
  exact log_of_sum hB hf

theorem uniform (h : Source A) : UniformReferenceBoxes (REF01.DL h) := by
  intro T hT
  obtain ⟨C,c,hC,hc,hb⟩ := real_boxes h T hT
  exact ⟨C,c,hC,hc,fun q => hb q.s q.t q.lt⟩

theorem boxes (h : Source A) : ReferenceBoxes (REF01.DL h) := (uniform h).boxes

theorem dyadic (h : Source A) : DyadicTail (REF01.DL h) := (boxes h).dyadic

theorem origin (h : Source A) : OriginMoment (REF01.DL h) := (boxes h).origin

theorem square (h : Source A) : SquareTail (REF01.DL h) :=
  (boxes h).sharp.squareTail (φ := id) strictMono_id tendsto_const_nhds

theorem upper (h : Source A) : UpperLaw (REF01.DL h) := (dyadic h).upperLaw

theorem linear (h : Source A) (t : ℝ) (ht : 0 < t) :
    ∃ C M k : ℝ, 0 < C ∧ 0 < M ∧ 0 < k ∧
      ∀ x u : ℝ, ∀ hu : 0 < u, u ≤ t → (∃ q : ℚ, u = (q : ℝ)) →
      ∀ A : ℝ, 1 ≤ A →
        (REF01.DL h : Measure Kernel).real (UniformReferenceBoxes.linearExcess hu x C A) ≤
          M * Real.exp (-k*A) :=
  (uniform h).linear t ht

theorem far (h : Source A) (t : ℝ) (ht : 0 < t) :
    ∃ c M k : ℝ, 0 < c ∧ 0 < M ∧ 0 < k ∧ ∀ᶠ a : ℝ in atTop,
      ∀ x u : ℝ, ∀ hu : 0 < u, u ≤ t → (∃ q : ℚ, u = (q : ℝ)) →
      (REF01.DL h : Measure Kernel).real {K | ∃ y ∈ Set.Icc (x-1) (x+1), ∃ v : ℝ,
        a < |v-x| ∧ timeSlice hu K y y < timeSlice hu K y v + |v-y| + c*(v-x)^2} ≤
        M * Real.exp (-k*a^2) :=
  (uniform h).far t ht

end KSZ.Work.REF02

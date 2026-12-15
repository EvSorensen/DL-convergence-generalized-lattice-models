import KSZ.Work.REF05
import KSZ.Work.CMP01

/-!
# Local copies of the reference landscape (§6.1, (T4))

A score changed by resampling outside a strip has a maximizing path crossing its
boundary. Extend the time slab by one unit on each side so every comparison uses
macroscopic time gaps. The DOV parabolic bound and REF05 convergence then exclude
exits with high probability. CMP01 and CMP80 transfer the unit-time coupling.
Finally dilate the original field, keeping every normalized copy unchanged.

`reference` gives the packaged property and `copies` spells out its quantifiers.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace KSZ.Work.REF08
open KSZ.SectionCopies KSZ.StripResampling KSZ.Model KSZ.Model.Exponential KSZ.Work.REF04

/-- Rotated space and time scales of exponential last passage. -/
abbrev scales := boundary.pcScales pc

/-- The duration at which we perform strip resampling. -/
def unitTime : Duration := ⟨1, (zero_lt_one : (0 : ℝ) < 1)⟩

/-- Uniform parabolic control on the extended slab, away from the time diagonal. -/
def WindowGood (R z : ℝ) (K : Kernel) : Prop :=
  ∀ s t x y : ℝ, ∀ h : s < t, -1 ≤ s → t ≤ 2 → 1 ≤ t-s → t-s ≤ 2 →
    |x-z| ≤ R+2 → |y-z| ≤ R+2 →
    |K ⟨((s, x), (t, y)), h⟩ + (x-y)^2/(t-s)| < R^2/100

/-- At durations between one and two the two logarithms in the DOV weight
are bounded by one logarithm squared. A linear bound in the radius suffices. -/
private theorem window_weight {R s t x y : ℝ} (hR : 2 ≤ R) (h : s < t)
    (hs : -1 ≤ s) (ht : t ≤ 2) (hd : 1 ≤ t-s) (hd' : t-s ≤ 2)
    (hx : |x| ≤ R+2) (hy : |y| ≤ R+2) :
    IN02.weight (⟨((x, s), (y, t)), h⟩ : IN02.Point) ≤ 80*R := by
  let p : IN02.Point := ⟨((x, s), (y, t)), h⟩
  let Z := IN02.radius p + 2
  have hZ : 2 ≤ Z := by dsimp [Z, IN02.radius]; linarith [Real.sqrt_nonneg (x^2+s^2+y^2+t^2)]
  have hs' : |s| ≤ R+2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have ht' : |t| ≤ R+2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have square (u : ℝ) (hu : |u| ≤ R+2) : u^2 ≤ (R+2)^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg u) hu 2
  have hrad : IN02.radius p ≤ 2*(R+2) := by
    apply Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
    change x^2+s^2+y^2+t^2 ≤ _
    nlinarith only [square x hx, square s hs', square y hy, square t ht']
  have hz' : 2*Z ≤ 10*R := by dsimp [Z]; linarith
  have hdpos : 0 < t-s := by linarith
  have harg : 1 ≤ 2*Z/(t-s) := (le_div_iff₀ hdpos).mpr (by nlinarith)
  have harg' : 2*Z/(t-s) ≤ 2*Z := div_le_self (by linarith) hd
  let L := Real.log (2*Z)
  have hL : 0 < L := Real.log_pos (by linarith)
  have hlog₁ : Real.log (2*Z/(t-s)) ≤ L :=
    Real.log_le_log (by linarith) harg'
  have hlog₂ : Real.log Z ≤ L := Real.log_le_log (by linarith) (by linarith)
  have hlog₁' : 0 ≤ Real.log (2*Z/(t-s)) := Real.log_nonneg harg
  have hlog₂' : 0 ≤ Real.log Z := Real.log_nonneg (by linarith)
  have htime : (t-s)^(1/3 : ℝ) ≤ 2 := by
    calc
      _ ≤ (t-s)^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hd (by norm_num)
      _ ≤ _ := by rwa [Real.rpow_one]
  have hln : L ≤ 2*Real.sqrt (2*Z) := by
    have hh := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith : 0 < 2*Z))
    rw [Real.log_sqrt (by linarith)] at hh
    dsimp [L]
    linarith
  have hsq := pow_le_pow_left₀ hL.le hln 2
  change (t-s)^(1/3 : ℝ) * Real.log (2*Z/(t-s))^(4/3 : ℝ) * Real.log Z^(2/3 : ℝ) ≤ _
  calc
    _ ≤ 2*L^(4/3 : ℝ)*L^(2/3 : ℝ) := by
      gcongr
    _ = 2*L^2 := by
      rw [mul_assoc, ← Real.rpow_add hL]
      norm_num [Real.rpow_two]
    _ ≤ _ := by
      nlinarith only [hsq, Real.sq_sqrt (by linarith : 0 ≤ 2*Z), hz']

/-- Exponential window tail, uniform in the spatial center. -/
theorem window_tail {A : IN02.SheetLaw} (dov : IN02.Source A) :
    ∃ C c R₀ : ℝ, 0 < C ∧ 0 < c ∧ ∀ R : ℝ, 1 ≤ R → R₀ ≤ R → ∀ z : ℝ,
      (REF01.DL dov : Measure Kernel) {K | ¬ WindowGood R z K} ≤ budget C c R := by
  let P := REF01.native dov
  obtain ⟨C, c, hC, hc, hbound⟩ := (REF01.native_spec dov).2.2.1
  refine ⟨C, c/10000, 10000, hC, by positivity, ?_⟩
  intro R hR hbig z
  let m := R/10000
  have hm : 1 ≤ m := by dsimp [m]; linarith
  have hm' : 0 < m := by linarith
  let F : Kernel → IN02.Landscape := IN02.shiftSpace z ∘ REF01.toKernel.symm
  have hF : MeasurePreserving F (REF01.DL dov : Measure Kernel) (P : Measure IN02.Landscape) :=
    (show MeasurePreserving (IN02.shiftSpace z) (P : Measure IN02.Landscape) _ from
      ⟨IN02.shiftSpace_meas z, (REF01.native_spec dov).2.1.space z⟩).comp (REF01.preserves_inv P)
  let E := {L : IN02.Landscape | ∃ p, m * IN02.weight p < IN02.excess L p}
  have hh : {K | ¬ WindowGood R z K} ⊆ F ⁻¹' E := by
    intro K hK
    change ¬ WindowGood R z K at hK
    unfold WindowGood at hK
    push Not at hK
    obtain ⟨s, t, x, y, h, hs, ht, hd, hd', hx, hy, hbad⟩ := hK
    let p : IN02.Point := ⟨((x-z, s), (y-z, t)), h⟩
    refine ⟨p, ?_⟩
    have hw := window_weight (by linarith : 2 ≤ R) h hs ht hd hd' hx hy
    have hlt : m * IN02.weight p < R^2/100 := (mul_le_mul_of_nonneg_left hw hm'.le).trans_lt (by
      dsimp [m]; nlinarith only [sq_pos_of_pos (by linarith : 0 < R)])
    apply hlt.trans_le
    change _ ≤ |K ⟨((s, x-z+z), (t, y-z+z)), h⟩ + ((x-z)-(y-z))^2/(t-s)|
    simpa only [sub_add_cancel, sub_sub_sub_cancel_right] using hbad
  have hpow : m ≤ m^(3/2 : ℝ) :=
    (Real.rpow_one m).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hm (by norm_num))
  refine (measure_mono hh).trans ((hF.measure_preimage_le E).trans ((hbound m hm').trans ?_))
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply Real.exp_le_exp.mpr
  dsimp [m] at hpow ⊢
  nlinarith only [mul_le_mul_of_nonneg_left hpow hc.le]

/-! ### Portmanteau on a compact window of macroscopic time gaps -/

private theorem closed_window_failure (R z : ℝ) :
    IsClosed {K : Kernel | ¬ WindowGood R z K} := by
  let I := Icc (z-(R+2)) (z+(R+2))
  let D := (Icc (-1 : ℝ) 1 ×ˢ Icc (1 : ℝ) 2) ×ˢ (I ×ˢ I)
  have hc : IsCompact D :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)
  let _ : CompactSpace ↥D := isCompact_iff_compactSpace.mp hc
  let d : ↥D → Domain := fun v =>
    ⟨((v.val.1.1, v.val.2.1), (v.val.1.1 + v.val.1.2, v.val.2.2)),
      lt_add_of_pos_right _ (lt_of_lt_of_le zero_lt_one v.property.1.2.1)⟩
  have hd : Continuous d := by unfold d; fun_prop
  let err : Kernel × ↥D → ℝ := fun w =>
    |w.1 (d w.2) + (w.2.val.2.1 - w.2.val.2.2)^2 / w.2.val.1.2|
  have he : Continuous err := by
    have hx : Continuous (fun w : Kernel × ↥D => (w.2.val.2.1 - w.2.val.2.2)^2) := by
      fun_prop
    have hu : Continuous (fun w : Kernel × ↥D => w.2.val.1.2) := by fun_prop
    refine ((continuous_fst.eval (hd.comp continuous_snd)).add (hx.div hu ?_)).abs
    exact fun w => (lt_of_lt_of_le zero_lt_one w.2.property.1.2.1).ne'
  let bad : Set (Kernel × ↥D) := {w | w.2.val.1.1 + w.2.val.1.2 ≤ 2 ∧ R^2/100 ≤ err w}
  have hsum : Continuous (fun w : Kernel × ↥D => w.2.val.1.1 + w.2.val.1.2) := by fun_prop
  have hb : IsClosed bad :=
    (isClosed_le hsum (continuous_const (y := (2 : ℝ)))).inter
      (isClosed_le (continuous_const (y := R^2/100)) he)
  suffices hh : {K : Kernel | ¬ WindowGood R z K} = Prod.fst '' bad by
    rw [hh]
    exact isClosedMap_fst_of_compactSpace _ hb
  ext K
  constructor
  · intro hn
    change ¬ WindowGood R z K at hn
    unfold WindowGood at hn
    push Not at hn
    obtain ⟨s, t, x, y, h, hs, ht, hu, hv, hx, hy, hbad⟩ := hn
    let v : ↥D := ⟨((s, t-s), (x, y)), ⟨⟨hs, by linarith⟩, hu, hv⟩,
      ⟨by linarith [(abs_le.mp hx).1], by linarith [(abs_le.mp hx).2]⟩,
      ⟨by linarith [(abs_le.mp hy).1], by linarith [(abs_le.mp hy).2]⟩⟩
    refine ⟨(K, v), ⟨show s+(t-s) ≤ 2 by linarith, ?_⟩, rfl⟩
    simpa [err, d, v] using hbad
  · rintro ⟨⟨L, v⟩, ⟨ht, he'⟩, rfl⟩ hg
    rcases v with ⟨⟨⟨s, u⟩, x, y⟩, ⟨⟨hs, _⟩, hu, hv⟩, ⟨hx₁, hx₂⟩, hy₁, hy₂⟩
    change z-(R+2) ≤ x at hx₁
    change x ≤ z+(R+2) at hx₂
    change z-(R+2) ≤ y at hy₁
    change y ≤ z+(R+2) at hy₂
    change 1 ≤ u at hu
    change u ≤ 2 at hv
    have h := hg s (s+u) x y (by linarith) hs ht (by linarith) (by linarith)
      (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith)
    apply he'.not_gt
    simpa [err, d] using h

private theorem grid_failure {DL : Law} (dv : IN03.Source DL)
    {C c R z : ℝ} (hC : 0 < C)
    (ht : (DL : Measure Kernel) {K | ¬ WindowGood R z K} ≤ budget C c R) :
    ∀ᶠ n in atTop, (Environment.iidUniform.law : Measure Noise)
      {ω | ¬ WindowGood R z (field rule scales n ω)} ≤ budget (2*C) c R := by
  have h := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
    (REF05.convergence dv) (closed_window_failure R z)
  have he : budget C c R < budget (2*C) c R :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 2*C * Real.exp (-c*R))).mpr
      (mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos _))
  filter_upwards [eventually_lt_of_limsup_lt (lt_of_le_of_lt (h.trans ht) he)] with n hn
  rw [laws, ProbabilityMeasure.toMeasure_map, Measure.map_apply (field_meas _ _ _)
    (closed_window_failure R z).measurableSet] at hn
  exact hn.le

/-! ### A first exit on an exponential maximizing path -/

private def Prev (a q : Site) : Prop :=
  a = (q.1 - 1, q.2) ∨ a = (q.1, q.2 - 1)

private theorem Prev.le {a q : Site} (h : Prev a q) : a ≤ q := by
  rcases h with rfl | rfl <;> constructor <;> dsimp <;> omega

private theorem Prev.layer {a q : Site} (h : Prev a q) : a.1 + a.2 + 1 = q.1 + q.2 := by
  rcases h with rfl | rfl <;> dsimp <;> omega

/-- Reassemble the terminal-charging recursion from the two endpoint identities of REF-04. -/
private theorem step_eq (ω : Noise) {p q : Site} (hpq : p ≤ q) (hne : p ≠ q) :
    rawHeight ω p q =
      (if p.1 = q.1 then rawHeight ω p (q.1, q.2-1)
       else if p.2 = q.2 then rawHeight ω p (q.1-1, q.2)
       else max (rawHeight ω p (q.1-1, q.2)) (rawHeight ω p (q.1, q.2-1))) + mark (ω q) := by
  rw [← interiorHeight_eq_prevMax ω hpq hne]
  linarith [rawHeight_sub_interiorHeight ω hpq hne]

private theorem step_le (ω : Noise) {p a q : Site} (hp : p ≤ a) (h : Prev a q) :
    rawHeight ω p a + mark (ω q) ≤ rawHeight ω p q := by
  have ht := h.layer
  have hp₁ := hp.1
  have hp₂ := hp.2
  have hn : p ≠ q := by rintro rfl; omega
  rw [step_eq ω (hp.trans h.le) hn]
  apply add_le_add_left
  rcases h with rfl | rfl
  · have hn₁ : p.1 ≠ q.1 := by dsimp at hp₁; omega
    rw [ite_eq_right hn₁]
    split <;> first | exact le_rfl | exact le_max_left _ _
  · have hn₂ : p.2 ≠ q.2 := by dsimp at hp₂; omega
    rw [ite_eq_right hn₂]
    split <;> first | exact le_rfl | exact le_max_right _ _

private theorem best_prev (ω : Noise) {p q : Site} (hpq : p ≤ q) (hne : p ≠ q) :
    ∃ a : Site, p ≤ a ∧ Prev a q ∧ rawHeight ω p q = rawHeight ω p a + mark (ω q) := by
  have hp₁ := hpq.1
  have hp₂ := hpq.2
  rw [step_eq ω hpq hne]
  by_cases h₁ : p.1 = q.1
  · have h₂ : p.2 ≠ q.2 := fun h₂ => hne (Prod.ext h₁ h₂)
    exact ⟨_, ⟨by dsimp; omega, by dsimp; omega⟩, Or.inr rfl, by rw [ite_eq_left h₁]⟩
  rw [ite_eq_right h₁]
  by_cases h₂ : p.2 = q.2
  · exact ⟨_, ⟨by dsimp; omega, by dsimp; omega⟩, Or.inl rfl, by rw [ite_eq_left h₂]⟩
  rw [ite_eq_right h₂]
  rcases le_total (rawHeight ω p (q.1-1, q.2)) (rawHeight ω p (q.1, q.2-1)) with hl | hr
  · exact ⟨_, ⟨by dsimp; omega, by dsimp; omega⟩, Or.inr rfl, by rw [max_eq_right hl]⟩
  · exact ⟨_, ⟨by dsimp; omega, by dsimp; omega⟩, Or.inl rfl, by rw [max_eq_left hr]⟩

private theorem shorter {p a q : Site} (hp : p ≤ a) (h : Prev a q) :
    (a.1 + a.2 - (p.1+p.2)).toNat < (q.1 + q.2 - (p.1+p.2)).toNat := by
  have := hp.1
  have := hp.2
  have := h.layer
  omega

theorem raw_super (ω : Noise) {p q r : Site} (hpq : p ≤ q) (hqr : q ≤ r) :
    rawHeight ω p q + rawHeight ω q r ≤ rawHeight ω p r := by
  by_cases he : q = r
  · subst r
    simp [rawHeight_self]
  obtain ⟨a, hqa, hprev, ha⟩ := best_prev ω hqr he
  have h₁ := raw_super ω hpq hqa
  have h₂ := step_le ω (hpq.trans hqa) hprev
  linarith
termination_by (r.1 + r.2 - (q.1+q.2)).toNat
decreasing_by exact shorter hqa hprev

private theorem Prev.coord_step {H : ℤ} {a q : Site} (h : Prev a q)
    (hs : 1 ≤ slabSpace scales H) :
    |KSZ.StripResampling.coord scales H a - KSZ.StripResampling.coord scales H q| ≤ 1 := by
  have hp : 0 < slabSpace scales H := lt_of_lt_of_le zero_lt_one hs
  have hv := scales.hv
  unfold KSZ.StripResampling.coord
  rw [← sub_div, abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul]
  rcases h with rfl | rfl <;> dsimp <;> push_cast <;> rw [abs_le] <;> constructor <;> nlinarith

/-- Follow maximizing predecessors backwards until they first leave the strip.
The strict score advantage persists as long as both arrays charge the same sites. -/
theorem exit_vertex {ω ω' : Noise} {H : ℤ} {R z : ℝ} {p q : Site}
    (hH : 0 < H) (hspace : 1 ≤ slabSpace scales H) (hpq : p ≤ q) (hp : 0 ≤ p.1+p.2)
    (hq : q ∈ strip scales H R z) (heq : Set.EqOn ω' ω (strip scales H R z))
    (hgt : rawHeight ω' p q < rawHeight ω p q) :
    ∃ v : Site, p ≤ v ∧ v ≤ q ∧ R < |KSZ.StripResampling.coord scales H v - z| ∧
      |KSZ.StripResampling.coord scales H v - z| ≤ R + 1 ∧
      rawHeight ω p q ≤ rawHeight ω p v + rawHeight ω v q := by
  have hn : p ≠ q := by rintro rfl; simp [rawHeight_self] at hgt
  obtain ⟨a, hpa, ha, hm⟩ := best_prev ω hpq hn
  have hother := step_le ω' hpa ha
  have he := heq hq
  rw [he] at hother
  have hl : rawHeight ω' p a < rawHeight ω p a := by linarith
  by_cases hin : a ∈ strip scales H R z
  · obtain ⟨v, hpv, hva, hout, hbound, hcut⟩ := exit_vertex hH hspace hpa hp hin heq hl
    have hh := step_le ω hva ha
    exact ⟨v, hpv, hva.trans ha.le, hout, hbound, by linarith⟩
  have hsum₁ := hpa.1
  have hsum₂ := hpa.2
  have htime := ha.layer
  obtain ⟨_, hstop, hsp⟩ := hq
  have hout : R < |KSZ.StripResampling.coord scales H a - z| := lt_of_not_ge
    fun h => hin ⟨by omega, by omega, h⟩
  have hh := step_le ω (le_refl a) ha
  rw [rawHeight_self, zero_add] at hh
  have hd := abs_sub_le (KSZ.StripResampling.coord scales H a) (KSZ.StripResampling.coord scales H q) z
  exact ⟨a, hpa, ha.le, hout, by linarith [ha.coord_step hspace], by linarith⟩
termination_by (q.1+q.2 - (p.1+p.2)).toNat
decreasing_by exact shorter hpa ha

/-! ### Scores on an extended slab -/

private def layer (p : Site) := p.1 + p.2
private def time (n : ℕ) (p : Site) := (layer p : ℝ) / N n

private def score (n : ℕ) (ω : Noise) (p q : Site) :=
  (rawHeight ω p q - 2 * (((layer q - layer p : ℤ) : ℝ))) /
    (2 * N n ^ (1 / 3 : ℝ))

private theorem layers_unit (n : ℕ) : (rk n unitTime : ℝ) = N n := by
  have he : N n = (((n : ℤ) + 1 : ℤ) : ℝ) := by simp [N]
  change ((⌊N n * 1⌋ : ℤ) : ℝ) = _
  rw [mul_one, he, Int.floor_intCast]

private theorem layer_vertex (k i : ℤ) : layer (vertex k i) = k := by
  simp [layer, vertex]

private theorem score_eq (n : ℕ) (ω : Noise) {p q : Site} (hpq : p ≤ q) :
    grid rule scales n ω (layer p) p.1 (layer q) q.1 = score n ω p q := by
  have hf : p.1 ≤ q.1 ∧ layer p - p.1 ≤ layer q - q.1 :=
    ⟨hpq.1, by simpa [layer] using hpq.2⟩
  rw [grid_of_feasible _ _ _ _ _ _ hf]
  have hl : layer q - layer p = (q.1 - p.1) + (q.2 - p.2) := by unfold layer; ring
  have hs : (p.1, layer p - p.1) = p := by simp [layer]
  simp only [hs, score, rawHeight, hl]

private theorem score_at (n : ℕ) (ω : Noise) {p q : Site} (hpq : p ≤ q)
    (ht : time n p < time n q) :
    field rule scales n ω
      ⟨((time n p, coord scales (rk n unitTime) p),
        (time n q, coord scales (rk n unitTime) q)), ht⟩ = score n ω p q := by
  have he : slabSpace scales (rk n unitTime) = space scales n := by
    rw [slabSpace, layers_unit, space]
  rw [← score_eq n ω hpq, ← at_grid]
  simp only [field, ContinuousMap.coe_mk, StripResampling.coord, he, time, layer]

private theorem score_bound {R z : ℝ} {n : ℕ} {ω : Noise}
    (hw : WindowGood R z (field rule scales n ω)) {p q : Site} (hpq : p ≤ q)
    {s t : ℝ} (hp : time n p = s) (hq : time n q = t)
    (hs : -1 ≤ s) (ht : t ≤ 2) (hd : 1 ≤ t-s) (hd' : t-s ≤ 2)
    (hx : |coord scales (rk n unitTime) p - z| ≤ R+2)
    (hy : |coord scales (rk n unitTime) q - z| ≤ R+2) :
    |score n ω p q +
        (coord scales (rk n unitTime) p - coord scales (rk n unitTime) q)^2 / (t-s)| <
      R^2/100 := by
  subst s t
  have hk := hw _ _ _ _ (by linarith : time n p < time n q) hs ht hd hd' hx hy
  rwa [score_at _ _ hpq] at hk

private theorem extended_score {n : ℕ} {ω : Noise} {a p v q b : Site}
    (hap : a ≤ p) (hpv : p ≤ v) (hvq : v ≤ q) (hqb : q ≤ b)
    (hs : rawHeight ω p q ≤ rawHeight ω p v + rawHeight ω v q) :
    score n ω a p + score n ω p q + score n ω q b ≤ score n ω a v + score n ω v b := by
  unfold score
  rw [← add_div, ← add_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (by unfold N; positivity)
  push_cast
  linarith only [hs, raw_super ω hap hpv, raw_super ω hvq hqb]

/-- Add one full unit of time on each side, following the characteristic
direction to within one station. -/
private theorem padded_endpoints {H i j : ℤ} (hH : 0 < H) (hS : 1 ≤ slabSpace scales H) :
    ∃ a b : Site, a ≤ vertex 0 i ∧ vertex H j ≤ b ∧ layer a = -H ∧ layer b = 2*H ∧
      |coord scales H a - coord scales H (vertex 0 i)| ≤ 1 ∧
      |coord scales H (vertex H j) - coord scales H b| ≤ 1 := by
  let k := ⌊scales.v * (H : ℝ)⌋
  have hp : (0 : ℝ) < H := by exact_mod_cast hH
  have hk : 0 ≤ k := Int.floor_nonneg.mpr (mul_nonneg scales.hv.1.le hp.le)
  have hk' : k ≤ H := by
    apply Int.cast_le (R := ℝ) |>.mp
    exact (Int.floor_le _).trans (mul_le_of_le_one_left hp.le scales.hv.2.le)
  have h : |(k : ℝ) - scales.v * H| ≤ 1 :=
    Neighbor.error (x := scales.v * H) (i := k) (Or.inl rfl)
  have hdiv : |(scales.v * H - k) / slabSpace scales H| ≤ 1 := by
    rw [abs_div, abs_of_pos (slabSpace_pos scales hH), abs_sub_comm]
    exact div_le_one_of_le₀ (h.trans hS) (slabSpace_pos scales hH).le
  refine ⟨vertex (-H) (i-k), vertex (2*H) (j+k), ?_, ?_,
    layer_vertex _ _, layer_vertex _ _, ?_, ?_⟩
  · constructor <;> simp only [vertex] <;> omega
  · constructor <;> simp only [vertex] <;> omega
  · rw [coord_vertex, coord_vertex, ← sub_div]
    convert hdiv using 3
    push_cast
    ring
  · rw [coord_vertex, coord_vertex, ← sub_div]
    convert hdiv using 3
    push_cast
    ring

private theorem penalty {R z a x y b v u A B C D E : ℝ} (hR : 40 ≤ R) (hu : 0 ≤ u)
    (hu' : u ≤ 1) (hx : |x-z| ≤ R/2+1) (hy : |y-z| ≤ 1) (ha : |a-x| ≤ 1)
    (hb : |y-b| ≤ 1) (hv : R < |v-z|) (hA : |A + (a-x)^2| < R^2/100)
    (hB : |B + (x-y)^2| < R^2/100) (hC : |C + (y-b)^2| < R^2/100)
    (hD : |D + (a-v)^2/(u+1)| < R^2/100)
    (hE : |E + (v-b)^2/(2-u)| < R^2/100) : D + E < A + B + C := by
  have triangle (p q r : ℝ) : |p-r| ≤ |p-q| + |q-r| := by
    simpa [Real.dist_eq] using dist_triangle p q r
  have hxy : |x-y| ≤ R/2+2 := by
    linarith [triangle x z y, abs_sub_comm z y]
  have hvb : R-2 ≤ |v-b| := by
    linarith [triangle v b z, triangle b y z, abs_sub_comm b y]
  have square {s t : ℝ} (h : |s| ≤ t) : s^2 ≤ t^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg s) h 2
  have hvb' : (R-2)^2 ≤ (v-b)^2 := by
    simpa using pow_le_pow_left₀ (by linarith : 0 ≤ R-2) hvb 2
  have hcost : (R-2)^2/2 ≤ (v-b)^2/(2-u) := by
    apply (div_le_div_of_nonneg_right hvb' (by norm_num : (0 : ℝ) ≤ 2)).trans
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith)
  have hother : 0 ≤ (a-v)^2/(u+1) := by positivity
  nlinarith only [(abs_lt.mp hA).1, (abs_lt.mp hB).1, (abs_lt.mp hC).1,
    (abs_lt.mp hD).2, (abs_lt.mp hE).2, hcost, hother, square ha, square hxy, square hb,
    mul_nonneg (by linarith : 0 ≤ R-40) (by linarith : 0 ≤ R+1), hR]

private theorem no_exit {n : ℕ} {R z : ℝ} {ω : Noise} (hR : 40 ≤ R)
    (hw : WindowGood R z (field rule scales n ω)) {a p v q b : Site}
    (hap : a ≤ p) (hpv : p ≤ v) (hvq : v ≤ q) (hqb : q ≤ b)
    (hta : time n a = -1) (htp : time n p = 0) (htq : time n q = 1) (htb : time n b = 2)
    (hx : |coord scales (rk n unitTime) p - z| ≤ R/2+1)
    (hy : |coord scales (rk n unitTime) q - z| ≤ 1)
    (ha : |coord scales (rk n unitTime) a - coord scales (rk n unitTime) p| ≤ 1)
    (hb : |coord scales (rk n unitTime) q - coord scales (rk n unitTime) b| ≤ 1)
    (hv : R < |coord scales (rk n unitTime) v - z|)
    (hnear : |coord scales (rk n unitTime) v - z| ≤ R+1)
    (hs : rawHeight ω p q ≤ rawHeight ω p v + rawHeight ω v q) : False := by
  let X := coord scales (rk n unitTime)
  have hmono : Monotone (time n) := by
    intro i j hij
    exact div_le_div_of_nonneg_right (Int.cast_le.mpr (add_le_add hij.1 hij.2))
      (by unfold N; positivity)
  have hu : 0 ≤ time n v := htp ▸ hmono hpv
  have hu' : time n v ≤ 1 := htq ▸ hmono hvq
  have ha' : |X a - z| ≤ R+2 := (abs_sub_le _ (X p) _).trans
    ((add_le_add ha hx).trans (by linarith))
  have hb' : |X b - z| ≤ R+2 := (abs_sub_le _ (X q) _).trans
    ((add_le_add ((abs_sub_comm _ _).le.trans hb) hy).trans (by linarith))
  have hx' : |X p - z| ≤ R+2 := hx.trans (by linarith)
  have hy' : |X q - z| ≤ R+2 := hy.trans (by linarith)
  have hv' : |X v - z| ≤ R+2 := hnear.trans (by linarith)
  apply (extended_score (n := n) hap hpv hvq hqb hs).not_gt
  apply penalty hR hu hu' hx hy ha hb hv
  · simpa using score_bound hw hap hta htp (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ha' hx'
  · simpa using score_bound hw (hpv.trans hvq) htp htq (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hx' hy'
  · simpa only [show (2 : ℝ) - 1 = 1 by norm_num, div_one] using
      score_bound hw hqb htq htb (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hy' hb'
  · simpa only [sub_neg_eq_add] using score_bound hw (hap.trans hpv) hta rfl
      (by norm_num) (by linarith) (by linarith) (by linarith) ha' hv'
  · exact score_bound hw (hvq.trans hqb) rfl htb (by linarith) le_rfl
      (by linarith) (by linarith) hv' hb'

/-- The good array cannot beat a second array agreeing on the closed strip.
Following a maximizing path backwards to its first disagreement would
give a forbidden split at an exterior site. -/
private theorem compare {n : ℕ} {R z : ℝ} {ω ω' : Noise} (hR : 40 ≤ R)
    (hw : WindowGood R z (field rule scales n ω))
    (hH : 0 < rk n unitTime) (hS : 1 ≤ slabSpace scales (rk n unitTime))
    (heq : EqOn ω' ω (strip scales (rk n unitTime) R z))
    {i j : ℤ} (hpq : vertex 0 i ≤ vertex (rk n unitTime) j)
    (hx : |coord scales (rk n unitTime) (vertex 0 i) - z| ≤ R/2+1)
    (hy : |coord scales (rk n unitTime) (vertex (rk n unitTime) j) - z| ≤ 1) :
    rawHeight ω (vertex 0 i) (vertex (rk n unitTime) j) ≤
      rawHeight ω' (vertex 0 i) (vertex (rk n unitTime) j) := by
  by_contra! hgt
  have hq : vertex (rk n unitTime) j ∈ strip scales (rk n unitTime) R z :=
    ⟨by simpa [vertex] using hH.le, by simp [vertex], hy.trans (by linarith)⟩
  obtain ⟨v, hpv, hvq, hv, hnear, hs⟩ := exit_vertex hH hS hpq (by simp [vertex]) hq heq hgt
  obtain ⟨a, b, hap, hqb, hla, hlb, ha, hb⟩ := padded_endpoints (i := i) (j := j) hH hS
  have hn : N n ≠ 0 := by unfold N; positivity
  apply no_exit hR hw hap hpv hvq hqb _ _ _ _ hx hy ha hb hv hnear hs
  · rw [time, hla, Int.cast_neg, layers_unit, neg_div, div_self hn]
  · simp [time, layer_vertex]
  · rw [time, layer_vertex, layers_unit, div_self hn]
  · rw [time, hlb, Int.cast_mul, Int.cast_ofNat, layers_unit, mul_div_cancel_right₀ _ hn]

/-- At unit duration the two discrete sections agree exactly at every
interpolation vertex on the intersection of their good events. -/
theorem unit_grid {DL : Law} (dv : IN03.Source DL) {C c R z : ℝ}
    (hC : 0 < C) (hR : 40 ≤ R)
    (ht : (DL : Measure Kernel) {K | ¬ WindowGood R z K} ≤ budget C c R) :
    GridEstimate rule scales Environment.iidUniform unitTime R z (budget (2*C) c R) := by
  refine ⟨fun n => {ω | WindowGood R z (field rule scales n ω)}, fun _ => 0,
    tendsto_const_nhds, grid_failure dv hC ht, ?_⟩
  filter_upwards [neighbors_feasible scales unitTime R, rounded_eventually unitTime,
    (slabSpace_tendsto scales unitTime).eventually (eventually_ge_atTop 1)]
    with n hf hn hS ω hω ω' hω' heq w i j hi hj
  let H := rk n unitTime
  have hpq : vertex 0 i ≤ vertex H j := by
    obtain ⟨h₁, h₂⟩ := hf z w i j hi hj
    exact ⟨h₁, by simpa [vertex, H] using h₂⟩
  have hu : 1 / slabSpace scales H ≤ 1 :=
    div_le_one_of_le₀ hS (slabSpace_pos scales hn.1).le
  have hx : |coord scales H (vertex 0 i) - z| ≤ R/2+1 := by
    refine (abs_sub_le _ (z+w) _).trans ?_
    have hw : |(w : ℝ)| ≤ R/2 := abs_le.mpr w.property
    rw [add_sub_cancel_left, add_comm (R/2)]
    exact add_le_add ((neighbor_coord hn.1 hi).trans hu) hw
  have hy := (neighbor_coord hn.1 hj).trans hu
  have hs := le_antisymm (compare hR hω hn.1 hS heq hpq hx hy)
    (compare hR hω' hn.1 hS heq.symm hpq hx hy)
  have he : grid rule scales n ω 0 i H j = grid rule scales n ω' 0 i H j := by
    have hg := score_eq n ω hpq
    have hg' := score_eq n ω' hpq
    simp only [layer_vertex] at hg hg'
    exact hg.trans ((show score n ω (vertex 0 i) (vertex H j) =
      score n ω' (vertex 0 i) (vertex H j) by rw [score, score, hs]).trans hg'.symm)
  rw [he, sub_self, abs_zero, mul_zero]

/-! ### Transfer of the entire coupling to arbitrary real durations -/

/-- DOV scaling of the full kernel from unit time to time h. -/
private def dilateKernel (h : Duration) : Kernel → Kernel :=
  REF01.toKernel ∘ IN02.dilate (Real.rpow_pos_of_pos h.property (1/3 : ℝ)) ∘ REF01.toKernel.symm

private theorem dilate_preserves {A : IN02.SheetLaw} (dov : IN02.Source A) (h : Duration) :
    MeasurePreserving (dilateKernel h) (REF01.DL dov : Measure Kernel)
      (REF01.DL dov : Measure Kernel) :=
  (REF01.preserves _).comp ((show MeasurePreserving _ _ _ from
    ⟨IN02.dilate_meas _, (REF01.native_spec dov).2.1.scaling _ _⟩).comp (REF01.preserves_inv _))

private theorem dilate_section (h : Duration) (R z : ℝ) (K : Kernel) :
    sectionPath R z (h, dilateKernel h K) = sectionPath R z (unitTime, K) := by
  let q := (h : ℝ)^(1/3 : ℝ)
  have hq : 0 < q := Real.rpow_pos_of_pos h.property _
  have h₃ : q^3 = (h : ℝ) := by
    unfold q
    rw [← Real.rpow_mul_natCast h.property.le]
    norm_num
  have h₂ : (h : ℝ)^(2/3 : ℝ) = q^2 := by
    unfold q
    rw [← Real.rpow_mul_natCast h.property.le]
    norm_num
  have hinv : (h : ℝ)^(-1/3 : ℝ) = q⁻¹ := by
    rw [show (-1/3 : ℝ) = -(1/3) by norm_num, Real.rpow_neg h.property.le]
  ext w
  rw [sectionPath_apply, sectionPath_apply, hinv]
  change q⁻¹ * (q * K ⟨((0 / q^3, ((h : ℝ)^(2/3 : ℝ) * (z + (w : ℝ)))/q^2),
    ((h : ℝ)/q^3, ((h : ℝ)^(2/3 : ℝ) * z)/q^2)), _⟩) =
      (1 : ℝ)^(-1/3 : ℝ) * K (endpoints unitTime z w)
  rw [h₂]
  simp [endpoints, unitTime, h₃, (show 0 < (h : ℝ) from h.property).ne', hq.ne']

/-- Push forward only the kernel coordinate. Every normalized section is then
the original unit-time section, with the same copies on the same closed segment. -/
theorem localized_of_unit {A : IN02.SheetLaw} (dov : IN02.Source A) {ι : Type} [Fintype ι]
    {R : ℝ} {z : ι → ℝ} {ε : ℝ≥0∞}
    (hu : Localized (REF01.DL dov) unitTime R z ε) (h : Duration) :
    Localized (REF01.DL dov) h R z ε := by
  let μ := REF01.DL dov
  obtain ⟨π, hπ⟩ := hu
  let D := dilateKernel h
  let change (p : Joint Kernel ι (Path R)) : Joint Kernel ι (Path R) := (D p.1, p.2)
  have hD : MeasurePreserving D (μ : Measure Kernel) (μ : Measure Kernel) := dilate_preserves dov h
  have hm : Measurable change := (hD.measurable.comp measurable_fst).prodMk measurable_snd
  let s (t : Duration) (i : ι) (K : Kernel) := sectionPath R (z i) (t, K)
  have sm (t : Duration) (i : ι) : Measurable (s t i) :=
    ((sectionPath R (z i)).continuous.comp (continuous_const.prodMk continuous_id)).measurable
  have cm (i : ι) : Measurable (copy (X := Kernel) (Y := Path R) i) :=
    (measurable_pi_apply i).comp measurable_snd
  have hs (i : ι) : s h i ∘ D = s unitTime i := funext (dilate_section h R (z i))
  refine ⟨π.map change, ?_, ?_, ?_, ?_⟩
  · apply Subtype.ext
    have hh := congrArg ProbabilityMeasure.toMeasure hπ.original
    change (π : Measure (Joint Kernel ι (Path R))).map Prod.fst = (μ : Measure Kernel) at hh
    change ((π : Measure (Joint Kernel ι (Path R))).map change).map Prod.fst = (μ : Measure Kernel)
    rw [Measure.map_map measurable_fst hm]
    change (π : Measure (Joint Kernel ι (Path R))).map (D ∘ Prod.fst) = (μ : Measure Kernel)
    rw [← Measure.map_map hD.measurable measurable_fst, hh, hD.map_eq]
  · intro i
    apply Subtype.ext
    change ((π : Measure (Joint Kernel ι (Path R))).map change).map (copy i) =
      (μ : Measure Kernel).map (s h i)
    rw [Measure.map_map (cm i) hm]
    change (π : Measure (Joint Kernel ι (Path R))).map (copy i) = (μ : Measure Kernel).map (s h i)
    rw [show (π : Measure (Joint Kernel ι (Path R))).map (copy i) =
        (μ : Measure Kernel).map (s unitTime i) from
      congrArg ProbabilityMeasure.toMeasure (hπ.marginal i), ← hs i,
      ← Measure.map_map (sm h i) hD.measurable, hD.map_eq]
  · intro n G hsep
    let B (k : Fin n) := block (X := Kernel) (Y := Path R) (G k)
    have hB (k : Fin n) : Measurable (B k) :=
      Measurable.of_eval fun j => (measurable_pi_apply j.val).comp measurable_snd
    have hi : iIndepFun (fun k => B k ∘ change) (π : Measure (Joint Kernel ι (Path R))) :=
      hπ.groups n G hsep
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun k => (hB k).aemeasurable)).mpr
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_map (Measurable.of_eval hB) hm]
    refine (hi.map_fun_eq_pi_map (fun k => ((hB k).comp hm).aemeasurable)).trans ?_
    congrm Measure.pi fun k => ?_
    exact (Measure.map_map (hB k) hm).symm
  · intro i
    have hmE : MeasurableSet {p : Joint Kernel ι (Path R) | s h i p.1 ≠ copy i p} :=
      (measurableSet_eq_fun ((sm h i).comp measurable_fst) (cm i)).compl
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hm hmE]
    change (π : Measure (Joint Kernel ι (Path R))) {p | s h i (D p.1) ≠ copy i p} ≤ ε
    simpa only [s, D, dilate_section] using hπ.failure i

/-- Transfer large-radius grid estimates to (T4). The two arrays each contribute
one error term, and the bounded radii are covered by increasing the prefactor. -/
theorem t4_of_unit {A : IN02.SheetLaw} (dov : IN02.Source A) (dv : IN03.Source (REF01.DL dov))
    {C c R₀ : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hu : ∀ R : ℝ, 1 ≤ R → R₀ ≤ R → ∀ z,
      GridEstimate rule scales Environment.iidUniform unitTime R z (budget C c R)) :
    T4 (REF01.DL dov) := by
  apply t4_of_large_radii (R₀ := R₀) (add_pos hC hC) hc
  intro h R hr hlarge F
  apply localized_of_unit dov _ h
  have hadd : budget (C + C) c R = budget C c R + budget C c R := by
    unfold budget
    rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [hadd]
  exact localized_of_approximation (REF05.convergence dv) (k := id) tendsto_id
    (approximation_of_grid rule scales Environment.iidUniform unitTime R (fun i : F => (i : ℝ))
      tendsto_id (zero_le_one.trans hr) (fun i => hu R hr hlarge i))

/-- Local copies of the reference landscape, with a single exponential
error budget for all durations, finite center sets and radii at least one. -/
theorem reference {A : IN02.SheetLaw} (dov : IN02.Source A) (dv : IN03.Source (REF01.DL dov)) :
    T4 (REF01.DL dov) := by
  obtain ⟨C, c, R₀, hC, hc, ht⟩ := window_tail dov
  apply t4_of_unit dov dv (R₀ := max R₀ 40) (mul_pos two_pos hC) hc
  intro R hr hlarge z
  exact unit_grid dv hC ((le_max_right _ _).trans hlarge)
    (ht R hr ((le_max_left _ _).trans hlarge) z)

/-- A single coupling for all the centers. Each agreement event concerns the entire
closed interval. Any finite family of groups with disjoint enlarged sets is independent. -/
theorem copies {A : IN02.SheetLaw} (dov : IN02.Source A) (dv : IN03.Source (REF01.DL dov)) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (h : Duration) (R : ℝ), 1 ≤ R → ∀ F : Finset ℝ,
      ∃ π : ProbabilityMeasure (Joint Kernel ↥F (Path R)),
        π.map Prod.fst = REF01.DL dov ∧
        (∀ i : F, π.map (copy i) =
          (REF01.DL dov).map (fun K => sectionPath R (i : ℝ) (h, K))) ∧
        (∀ i : F, 1 - budget C c R ≤ (π : Measure (Joint Kernel ↥F (Path R))) {p |
          ∀ w : Segment R, (h : ℝ) ^ (-1/3 : ℝ) * p.1 (endpoints h (i : ℝ) w) = copy i p w}) ∧
        (∀ (m : ℕ) (G : Fin m → Set ↥F),
          Pairwise (fun i j => Disjoint (enlarged R (fun a : F => (a : ℝ)) (G i))
            (enlarged R (fun a : F => (a : ℝ)) (G j))) →
          iIndepFun (fun k => block (G k)) (π : Measure (Joint Kernel ↥F (Path R)))) := by
  obtain ⟨C, c, hC, hc, H⟩ := reference dov dv
  exact ⟨C, c, hC, hc, fun h R hr F => (H h R hr F).spec⟩

end KSZ.Work.REF08

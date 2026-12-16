import KSZ.Monge
import KSZ.Work.CMP01

/-!
# An exterior split loses a quadratic amount (§5.1)

Add one slab *before* the original slab. A Monge comparison replaces an
arbitrary exterior vertex by a nearby interior probe on the same layer,
at the price of changing the padded start. Superadditivity absorbs the
actual exterior vertex into one long score. Every score still to be
estimated has duration between one and two, in a single compact window.
-/

open MeasureTheory Filter Topology Set
noncomputable section
namespace KSZ.Work.CMP02
open KSZ.Model KSZ.StripResampling KSZ.SectionCopies

/-- Station coordinate in the moving frame of the H-layer slab. -/
def X (c : Scales) (H k i : ℤ) := coord c H (vertex k i)

/-- Simultaneous feasibility and parabolic accuracy in a compact window. -/
def Good (r : Rule) (c : Scales) (n : ℕ) (H : ℤ) (R z L : ℝ) (ω : Noise) : Prop :=
  ∀ k i l j : ℤ, -H ≤ k → l ≤ H → H ≤ l-k → |X c H k i-z| ≤ R → |X c H l j-z| ≤ R →
    (i ≤ j ∧ k-i ≤ l-j) ∧
    |grid r c n ω k i l j + (X c H k i - X c H l j)^2 / (((l:ℝ)-k)/H)| ≤ L

-- Specialize the private translation argument of KSZ.Invariance to the
-- lattice array itself, before interpolation.
private def offset (z : Site) (ω : Noise) : Noise := fun p => ω (p + z)

private theorem offset_law (e : Environment) (z : Site) :
    MeasurePreserving (offset z) (e.law : Measure Noise) (e.law : Measure Noise) := by
  have h : Function.Injective (fun p : Site => p + z) := fun _ _ h => add_right_cancel h
  have h₁ := (e.independent.precomp h).map_fun_eq_infinitePi_map
    (fun p => measurable_pi_apply (p + z))
  have h₂ := e.independent.map_fun_eq_infinitePi_map (fun p => measurable_pi_apply p)
  have hid : (fun (ω : Noise) (p : Site) => ω p) = id := rfl
  rw [hid, Measure.map_id] at h₂
  simp_rw [e.uniform] at h₁ h₂
  exact ⟨.of_eval (fun p => measurable_pi_apply (p + z)), h₁.trans h₂.symm⟩

/-- Every mark in the recursion moves by the same lattice vector. -/
private theorem height_offset (r : Rule) (ω : Noise) (z p : Site) (t i : ℕ) :
    height r ω (p+z) t i = height r (offset z ω) p t i := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    have hmark : ω ((p+z).1 + i, (p+z).2 + ((t+1 : ℕ):ℤ) - i) =
        offset z ω (p.1 + i, p.2 + ((t+1 : ℕ):ℤ) - i) := by
      unfold offset
      congr 1
      ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega
    simp only [height, ih, hmark]

private theorem grid_offset (r : Rule) (c : Scales) (n : ℕ) (ω : Noise)
    (a k i l j : ℤ) :
    grid r c n (offset (a,-a) ω) k (i-a) l (j-a) = grid r c n ω k i l j := by
  unfold grid
  have hf : i-a ≤ j-a ∧ k-(i-a) ≤ l-(j-a) ↔ i ≤ j ∧ k-i ≤ l-j := by omega
  simp only [hf]
  rw [show j-a-(i-a) = j-i by omega, show l-(j-a)-(k-(i-a)) = l-j-(k-i) by omega,
    ← height_offset, show (i-a,k-(i-a)) + (a,-a) = (i,k-i) by ext <;> simp; omega]

/-- An integer translation takes a slab to the origin at the cost of at most
one extra spatial unit. It preserves the parabolic correction exactly. -/
theorem translated (r : Rule) (c : Scales) (e : Environment) (n : ℕ) {H : ℤ}
    (hH : 0 < H) (hS : 1 ≤ slabSpace c H) (R z L : ℝ) :
    (e.law : Measure Noise) {ω | ¬ Good r c n H R z L ω} ≤
      (e.law : Measure Noise) {ω | ¬ Good r c n H (R+1) 0 L ω} := by
  let a := round (slabSpace c H * z)
  have hshift (k i : ℤ) (hi : |X c H k i - z| ≤ R) : |X c H k (i-a) - 0| ≤ R+1 := by
    have he := translate_coord (c := c) hH (vertex k i) z
    have hv : vertex k (i-a) = (i-a,k-i+a) := by unfold vertex; congr 1; omega
    change |coord c H (i-a,k-i+a) - (X c H k i - z)| ≤ (1/2) / slabSpace c H at he
    rw [← hv] at he
    have hb : (1/2) / slabSpace c H ≤ 1 := (div_le_iff₀ (slabSpace_pos c hH)).mpr (by linarith)
    refine (abs_sub_le _ (X c H k i - z) _).trans ?_
    rw [sub_zero, add_comm R]
    exact add_le_add (he.trans hb) hi
  refine le_trans (measure_mono ?_) ((offset_law e (a,-a)).measure_preimage_le _)
  intro ω hω hgood
  apply hω
  intro k i l j hk hl ht hi hj
  obtain ⟨hf, hg⟩ := hgood k (i-a) l (j-a) hk hl ht (hshift k i hi) (hshift l j hj)
  have hx : X c H k (i-a) - X c H l (j-a) = X c H k i - X c H l j := by
    simp only [X, coord_vertex, Int.cast_sub]
    ring
  rw [grid_offset, hx] at hg
  exact ⟨by omega, hg⟩

variable {r : Rule} {c : Scales} {H k i j w : ℤ} {R z : ℝ} {n : ℕ} {ω : Noise}

private theorem choose_station (c : Scales) (hH : 0 < H) (hS : 1 ≤ slabSpace c H)
    (k : ℤ) (x : ℝ) : ∃ i : ℤ, |X c H k i - x| ≤ 1 :=
  ⟨⌊slabStation c H k x⌋, (neighbor_coord (z := x) (k := k) (c := c) hH (Or.inl rfl)).trans
    (div_le_self zero_le_one hS)⟩

private theorem station_order {i j : ℤ} (hH : 0 < H) (h : X c H k i ≤ X c H k j) : i ≤ j := by
  simp only [X, coord_vertex, div_le_div_iff_of_pos_right (slabSpace_pos c hH),
    sub_le_sub_iff_right] at h
  exact_mod_cast h

/-- On either side, round two probes at the same moving position,
one on the padded layer and one on the split layer. -/
private theorem probes {a : ℤ} (hH : 0 < H) (hS : 1 ≤ slabSpace c H) (hR : 100 ≤ R)
    (ha : |X c H (-H) a - z| ≤ R/2+3) (hw : R < |X c H k w - z|) :
    ∃ b v : ℤ, |X c H (-H) b - z| ≤ R ∧ |X c H k v - z| ≤ R ∧
      9*R/10-1 ≤ |X c H (-H) b - z| ∧ |X c H (-H) b - X c H k v| ≤ 2 ∧
      ((a ≤ b ∧ v ≤ w) ∨ (b ≤ a ∧ w ≤ v)) := by
  obtain ⟨u, hu⟩ : ∃ u : ℝ, (u = z + 9*R/10 ∧ z+R < X c H k w) ∨
      (u = z - 9*R/10 ∧ X c H k w < z-R) := by
    rcases lt_abs.mp hw with hh | hh
    · exact ⟨_, Or.inl ⟨rfl, by linarith⟩⟩
    · exact ⟨_, Or.inr ⟨rfl, by linarith⟩⟩
  obtain ⟨b, hb⟩ := choose_station c hH hS (-H) u
  obtain ⟨v, hv⟩ := choose_station c hH hS k u
  rw [abs_le] at ha hb hv
  refine ⟨b, v, ?_, ?_, ?_, ?_, ?_⟩
  · rw [abs_le]; rcases hu with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> constructor <;> linarith
  · rw [abs_le]; rcases hu with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> constructor <;> linarith
  · rcases hu with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact le_trans (by linarith) (le_abs_self _)
    · exact le_trans (by linarith) (neg_le_abs _)
  · rw [abs_le]; constructor <;> linarith
  · rcases hu with ⟨rfl, hx⟩ | ⟨rfl, hx⟩
    · left
      exact ⟨station_order (c := c) (k := -H) hH (by linarith),
        station_order (c := c) (k := k) hH (by linarith)⟩
    · right
      exact ⟨station_order (c := c) (k := -H) hH (by linarith),
        station_order (c := c) (k := k) hH (by linarith)⟩

/-- The extra parabolic cost of visiting the exterior side pays for both
endpoint roundings and all five approximation errors. -/
theorem penalty {R z a x y b v d A B C D E : ℝ} (hR : 100 ≤ R) (hd : 1 ≤ d)
    (hx : |x-z| ≤ R/2+1) (hy : |y-z| ≤ 1) (ha : |a-x| ≤ 2)
    (hb : 9*R/10-1 ≤ |b-z|) (hv : |b-v| ≤ 2)
    (hA : |A + (a-x)^2| ≤ R^2/100) (hB : |B + (x-y)^2| ≤ R^2/100)
    (hC : |C + (a-v)^2/d| ≤ R^2/100) (hD : |D + (b-v)^2/d| ≤ R^2/100)
    (hE : |E + (b-y)^2/2| ≤ R^2/100) : C - D + E - A ≤ B - R^2/20 := by
  have hxy : (x-y)^2 ≤ (52*R/100)^2 := by
    apply sq_le_sq.mpr
    rw [abs_of_nonneg (show 0 ≤ 52*R/100 by linarith only [hR])]
    have ht := abs_sub_le x z y
    rw [abs_sub_comm z y] at ht
    linarith only [hx, hy, hR, ht]
  have hby : (88*R/100)^2 ≤ (b-y)^2 := by
    apply sq_le_sq.mpr
    rw [abs_of_nonneg (show 0 ≤ 88*R/100 by linarith only [hR])]
    linarith only [hb, hy, hR, abs_sub_le b y z]
  have hax : (a-x)^2 ≤ 2^2 := sq_le_sq.mpr (ha.trans (le_abs_self _))
  have hbv : (b-v)^2/d ≤ 2^2 :=
    (div_le_self (sq_nonneg _) hd).trans (sq_le_sq.mpr (hv.trans (le_abs_self _)))
  have hav := div_nonneg (sq_nonneg (a-v)) (show 0 ≤ d by linarith only [hd])
  have hR2 := (sq_le_sq₀ (by norm_num) (by linarith only [hR])).mpr hR
  linarith only [hxy, hby, hax, hbv, hav, hR2, (abs_le.mp hA).1, (abs_le.mp hB).1,
    (abs_le.mp hC).2, (abs_le.mp hD).1, (abs_le.mp hE).2]

/-- Only the usual superadditive inequality for reachable pairs is used. -/
def Super (r : Rule) (c : Scales) (n : ℕ) (ω : Noise) : Prop :=
  ∀ k i l j m d : ℤ, (i ≤ j ∧ k-i ≤ l-j) → (j ≤ d ∧ l-j ≤ m-d) →
    grid r c n ω k i l j + grid r c n ω l j m d ≤ grid r c n ω k i m d

/-- Swap the exterior endpoint with a probe on the same layer.
The two uncrossed pairs are then feasible, even on an endpoint layer. -/
private theorem swap {B : Boundary} (pc : B.PC r) (hg : Gradients B r ω) (hm : Marks B r ω)
    (hs : Super r c n ω) {a b v : ℤ}
    (hap : a ≤ i ∧ -H-a ≤ 0-i) (hpw : i ≤ w ∧ 0-i ≤ k-w)
    (hwq : w ≤ j ∧ k-w ≤ H-j) (hbv : b ≤ v ∧ -H-b ≤ k-v)
    (ho : (a ≤ b ∧ v ≤ w) ∨ (b ≤ a ∧ w ≤ v)) :
    grid r c n ω 0 i k w + grid r c n ω k w H j ≤
      grid r c n ω (-H) a k v - grid r c n ω (-H) b k v +
        grid r c n ω (-H) b H j - grid r c n ω (-H) a 0 i := by
  have hp := hs _ _ _ _ _ _ hap hpw
  have hq := hs (-H) b k w H j (by omega) hwq
  rcases ho with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · have hh := grid_monge_pointwise pc hg hm c n (-H) a b k v w hl hr hbv.1 (by omega)
    linarith only [hp, hq, hh]
  · have hh := grid_monge_pointwise pc hg hm c n (-H) b a k w v hl hr (by omega) hbv.2
    linarith only [hp, hq, hh]

/-- Deterministic loss for every exterior split. The hypothesis on scores
covers only compact pairs with time gaps of one to two slab lengths. -/
theorem exterior_at {B : Boundary} (pc : B.PC r) (hg : Gradients B r ω) (hm : Marks B r ω)
    (hs : Super r c n ω) (hH : 0 < H) (hS : 1 ≤ slabSpace c H) (hR : 100 ≤ R)
    (hw : Good r c n H R z (R^2/100) ω)
    (hi : |X c H 0 i - z| ≤ R/2+1) (hj : |X c H H j - z| ≤ 1)
    (hpw : i ≤ w ∧ 0-i ≤ k-w) (hwq : w ≤ j ∧ k-w ≤ H-j)
    (he : R < |X c H k w - z|) :
    grid r c n ω 0 i k w + grid r c n ω k w H j ≤ grid r c n ω 0 i H j - R^2/20 := by
  obtain ⟨a, ha⟩ := choose_station c hH hS (-H) (X c H 0 i)
  have haz : |X c H (-H) a - z| ≤ R/2+3 := by
    linarith only [abs_sub_le (X c H (-H) a) (X c H 0 i) z, hi, ha]
  obtain ⟨b, v, hb, hv, hb', hbv, ho⟩ := probes hH hS hR haz he
  have haR : |X c H (-H) a - z| ≤ R := by linarith only [haz, hR]
  have hiR : |X c H 0 i - z| ≤ R := by linarith only [hi, hR]
  have hjR : |X c H H j - z| ≤ R := by linarith only [hj, hR]
  obtain ⟨hap, hA⟩ := hw _ _ _ _ le_rfl hH.le (by omega) haR hiR
  have hB := (hw _ _ _ _ (by omega) le_rfl (by omega) hiR hjR).2
  have hC := (hw _ _ _ _ le_rfl (by omega) (by omega) haR hv).2
  obtain ⟨hprobe, hD⟩ := hw _ _ _ _ le_rfl (by omega) (by omega) hb hv
  have hE := (hw _ _ _ _ le_rfl le_rfl (by omega) hb hjR).2
  have hpos : (0:ℝ) < H := by exact_mod_cast hH
  have ht : ((H:ℝ) - ↑(-H)) / H = 2 := by
    rw [Int.cast_neg, div_eq_iff hpos.ne']; ring
  rw [ht] at hE
  have hd : 1 ≤ ((k:ℝ) - ↑(-H)) / H := by
    rw [Int.cast_neg, le_div_iff₀ hpos]
    linarith only [show (0:ℝ) ≤ k by exact_mod_cast (show 0 ≤ k by omega)]
  simp only [Int.cast_zero, Int.cast_neg, zero_sub, neg_neg, sub_zero, div_self hpos.ne',
    div_one] at hA hB
  exact (swap pc hg hm hs hap hpw hwq hprobe ho).trans
    (penalty hR hd hi hj (by linarith only [ha]) hb' hbv hA hB hC hD hE)

/-- Required part of the pending LAT-80 estimate `eq:sharp`. Only the
origin window at times in [-1,1], with durations in [1,2], is used.
The fixed-window remainder is absorbed into one unit of slack. -/
def CompactSharp (r : Rule) (c : Scales) (e : Environment) (C b : ℝ) : Prop :=
  ∀ L a : ℝ, 1 ≤ L → 1 ≤ a → ∀ᶠ n : ℕ in atTop,
    (e.law : Measure Noise)
      {ω | ¬ Good r c n ((n:ℤ)+1) L 0 (C * (a + Real.log (2+L)) + 1) ω} ≤ budget C b a

/-- Grid index giving precisely H layers, since `N m = m+1`. -/
def index (H : ℤ) := H.toNat - 1

theorem index_eq (hH : 0 < H) : N (index H) = (H : ℝ) := by
  have he : (index H : ℤ) + 1 = H := by unfold index; omega
  unfold N
  exact_mod_cast he

theorem index_tendsto (h : Duration) : Tendsto (fun n => index (rk n h)) atTop atTop := by
  have hn : Tendsto N atTop atTop := tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n => rk n h) atTop atTop :=
    tendsto_floor_atTop.comp (hn.atTop_mul_const h.property)
  refine tendsto_atTop.mpr fun m => ?_
  filter_upwards [ht.eventually_ge_atTop ((m:ℤ)+1)] with n hn'
  unfold index
  omega

/-- A single event for all interpolating pairs and reachable exterior
sites in the slab, in the slab's own spatial and height units. -/
def Exterior (r : Rule) (c : Scales) (H : ℤ) (R z : ℝ) (ω : Noise) : Prop :=
  ∀ (u : Segment R) (i j : ℤ),
    Neighbor (slabStation c H 0 (z+u)) i → Neighbor (slabStation c H H z) j →
    ∀ k w : ℤ, (i ≤ w ∧ 0-i ≤ k-w) → (w ≤ j ∧ k-w ≤ H-j) → vertex k w ∉ strip c H R z →
      grid r c (index H) ω 0 i k w + grid r c (index H) ω k w H j ≤
        grid r c (index H) ω 0 i H j - R^2/20

private theorem to_exterior {B : Boundary} (pc : B.PC r) (hg : Gradients B r ω)
    (hm : Marks B r ω) (hs : Super r c (index H) ω) (hH : 0 < H)
    (hS : 1 ≤ slabSpace c H) (hR : 100 ≤ R) {L : ℝ} (hL : L ≤ R^2/100)
    (hw : Good r c (index H) H R z L ω) : Exterior r c H R z ω := by
  intro u i j hi hj k w hpw hwq he
  have hx : |X c H 0 i - z| ≤ R/2+1 := by
    have hh := abs_sub_le (X c H 0 i) (z+(u:ℝ)) z
    rw [add_sub_cancel_left] at hh
    have hu : |(u:ℝ)| ≤ R/2 := abs_le.mpr u.property
    have hi' : |X c H 0 i - (z+(u:ℝ))| ≤ 1 := (neighbor_coord hH hi).trans (div_le_self zero_le_one hS)
    linarith only [hh, hu, hi']
  have hy : |X c H H j - z| ≤ 1 := (neighbor_coord hH hj).trans (div_le_self zero_le_one hS)
  have he' : R < |X c H k w - z| := by
    by_contra! h
    apply he
    exact ⟨by simp only [vertex]; omega, by simp only [vertex]; omega, h⟩
  apply exterior_at pc hg hm hs hH hS hR _ hx hy hpw hwq he'
  intro k i l j hk hl hd hi hj
  obtain ⟨hf, hh⟩ := hw _ _ _ _ hk hl hd hi hj
  exact ⟨hf, hh.trans hL⟩

private theorem slack {C : ℝ} (hC : 0 < C) (hR : 100 ≤ R) (hbig : 500*C + 100 ≤ R) :
    C * (R + Real.log (2+(R+1))) + 1 ≤ R^2/100 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < 2+(R+1) by linarith)
  have he : R + Real.log (2+(R+1)) ≤ 5*R := by linarith
  nlinarith only [mul_le_mul_of_nonneg_left he hC.le, hR,
    mul_le_mul_of_nonneg_right hbig (show 0 ≤ R by linarith)]

/-- The probability budget is per center. For fixed radius and duration
the lattice threshold works for all translates. -/
theorem exterior {B : Boundary} {e : Environment} (pc : B.PC r) {C b : ℝ}
    (hs : CompactSharp r (B.pcScales pc) e C b) (hC : 0 < C) (h : Duration)
    (hR : 500*C + 100 ≤ R) :
    ∀ᶠ n : ℕ in atTop, ∀ z : ℝ, (e.law : Measure Noise)
      {ω | ¬ Exterior r (B.pcScales pc) (rk n h) R z ω} ≤ budget C b R := by
  let c := B.pcScales pc
  let L := C * (R + Real.log (2+(R+1))) + 1
  have hr : 100 ≤ R := by linarith
  have ht := hs (R+1) R (by linarith) (by linarith)
  filter_upwards [(index_tendsto h).eventually ht, rounded_eventually h,
    (slabSpace_tendsto c h).eventually_ge_atTop 1] with n he hn hS z
  have hH := hn.1
  have hid : (index (rk n h) : ℤ) + 1 = rk n h := by unfold index; omega
  rw [hid] at he
  have hs' : ∀ᵐ ω ∂(e.law : Measure Noise), Super r c (index (rk n h)) ω := by
    simp only [Super, ae_all_iff]
    exact grid_super B r e pc pc.C3_pos _
  refine le_trans (measure_mono_ae ?_) ((translated r c e _ hH hS R z L).trans he)
  filter_upwards [valid_of_PC B r e pc, marks_ae B r e pc, hs'] with ω hg hm hsup
  exact fun hbad hw => hbad (to_exterior pc hg hm hsup hH hS hr (slack hC hr hR) hw)

end KSZ.Work.CMP02

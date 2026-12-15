import KSZ.Work.CMP80

/-!
# Resampling localized sections on the lattice

The construction in §5.1 uses one original array and one fresh array per
center. Reindexing the countable iid environment supplies all of them on one
probability space. Theorems `retained` and `fresh` specify the marks pointwise.
`draw_groups` factors each block through the union of the sites that it reads.

The field and section laws are given by `kernelLaw_spec` and `sectionLaw_spec`.
The geometry lemmas track both neighbors at each endpoint, their feasibility
and the exact change to slab units. `rounded_section_error` passes the error
through both interpolations with constant one.

For CMP-03 it remains to prove `GridEstimate` by the exterior deficit and
deletion bounds. Apply `t4_of_grid` to obtain the multisite conclusion via
the weak-limit transfer in CMP-80.
-/

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace KSZ.StripResampling
open Model SectionCopies

/-! ### Independent arrays of marks -/

variable {ι : Type} [Fintype ι]

/-- Divide one countable iid field into independent arrays. The label
`none` denotes the original, and `some i` supplies fresh marks for center i. -/
private def slot (ι : Type) [Fintype ι] : (Option ι × Site) ↪ Site := by
  let h := Countable.exists_injective_nat (Option ι × Site)
  refine ⟨fun z => (h.choose z, 0), ?_⟩
  intro x y he
  apply h.choose_spec
  exact_mod_cast (show (h.choose x : ℤ) = h.choose y from congrArg Prod.fst he)

/-- The array at one label in the independent collection. -/
def marks (a : Option ι) (ω : Noise) (p : Site) : ℝ := ω (slot ι (a, p))

private theorem select_law (e : Environment) {f : Site → Site} (hf : Function.Injective f) :
    MeasurePreserving (fun ω : Noise => ω ∘ f) (e.law : Measure Noise) (e.law : Measure Noise) := by
  have h := e.independent.map_fun_eq_infinitePi_map (fun p => measurable_pi_apply p)
  change (e.law : Measure Noise).map id = _ at h
  rw [Measure.map_id] at h
  simp_rw [e.uniform] at h
  have h' := (e.independent.precomp hf).map_fun_eq_infinitePi_map
    (fun p => measurable_pi_apply (f p))
  simp_rw [e.uniform] at h'
  exact ⟨Measurable.of_eval (fun p => measurable_pi_apply (f p)), h'.trans h.symm⟩

theorem marks_law (e : Environment) (a : Option ι) :
    MeasurePreserving (marks a) (e.law : Measure Noise) (e.law : Measure Noise) :=
  select_law e (f := fun p => slot ι (a, p))
    (fun _ _ h => congrArg Prod.snd ((slot ι).injective h))

/-- Every finite list of distinct labels gives mutually independent full arrays. -/
theorem marks_independent (e : Environment) {m : ℕ} (a : Fin m → Option ι)
    (ha : Function.Injective a) :
    iIndepFun (fun k => marks (a k)) (e.law : Measure Noise) := by
  let T (k : Fin m) := range fun p => slot ι (a k, p)
  have hd : ∀ i j, i ≠ j → Disjoint (T i) (T j) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    exact hij (ha (congrArg Prod.fst ((slot ι).injective hq.symm)))
  let j (k : Fin m) (p : Site) : T k := ⟨slot ι (a k, p), ⟨p, rfl⟩⟩
  exact (Model.Slabs.group_sites e T hd).comp (fun k x p => x (j k p))
    (fun k => Measurable.of_eval fun p => measurable_pi_apply _)

/- The region can depend on the center. All retained marks come from the same
original array, including where two regions overlap. -/
open Classical in
private def address (S : ι → Set Site) (i : ι) (p : Site) : Site :=
  slot ι (if p ∈ S i then none else some i, p)

/-- Retain the common marks on the selected sites and resample elsewhere. -/
def resample (S : ι → Set Site) (i : ι) (ω : Noise) : Noise :=
  ω ∘ address S i

theorem retained (S : ι → Set Site) (i : ι) (ω : Noise) :
    EqOn (resample S i ω) (marks (none : Option ι) ω) (S i) := by
  intro p hp
  simp [resample, address, hp, marks]

theorem fresh (S : ι → Set Site) (i : ι) (ω : Noise) :
    EqOn (resample S i ω) (marks (some i) ω) (S i)ᶜ := by
  intro p hp
  simp [resample, address, show p ∉ S i from hp, marks]

theorem resample_law (e : Environment) (S : ι → Set Site) (i : ι) :
    MeasurePreserving (resample S i) (e.law : Measure Noise) (e.law : Measure Noise) := by
  apply select_law
  intro p q h
  exact congrArg Prod.snd ((slot ι).injective h)

/-! ### Joint laws for arbitrary measurable readings -/

private def used (S : ι → Set Site) (A : Set ι) : Set Site :=
  {z | ∃ i ∈ A, ∃ p, address S i p = z}

private theorem used_disjoint {S : ι → Set Site} {A B : Set ι}
    (hne : ∀ i ∈ A, ∀ j ∈ B, i ≠ j) (hd : ∀ i ∈ A, ∀ j ∈ B, Disjoint (S i) (S j)) :
    Disjoint (used S A) (used S B) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨i, hi, p, rfl⟩ ⟨j, hj, q, he⟩
  have heq : q = p := congrArg Prod.snd ((slot ι).injective he)
  subst q
  have h := congrArg Prod.fst ((slot ι).injective he)
  by_cases hp : p ∈ S i
  · have hq : p ∉ S j := fun hq => Set.disjoint_left.mp (hd i hi j hj) hp hq
    simp [hp, hq] at h
  · by_cases hq : p ∈ S j
    · simp [hp, hq] at h
    · exact hne i hi j hj (by simpa [hp, hq] using h.symm)

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

/-- Joint sample of an original observation and a reading from each copied array. -/
def draw (S : ι → Set Site) (f : Noise → X) (g : ι → Noise → Y) (ω : Noise) :
    Joint X ι Y :=
  (f (marks (none : Option ι) ω), fun i => g i (resample S i ω))

theorem draw_meas (e : Environment) (S : ι → Set Site) {f : Noise → X} {g : ι → Noise → Y}
    (hf : Measurable f) (hg : ∀ i, Measurable (g i)) : Measurable (draw S f g) :=
  (hf.comp (marks_law e (none : Option ι)).measurable).prodMk
    (Measurable.of_eval (fun i => (hg i).comp (resample_law e S i).measurable))

/-- The first coordinate and every individual reading have their original law. -/
theorem draw_marginals (e : Environment) (S : ι → Set Site) {f : Noise → X} {g : ι → Noise → Y}
    (hf : Measurable f) (hg : ∀ i, Measurable (g i)) :
    (e.law.map (draw S f g)).map Prod.fst = e.law.map f ∧
    ∀ i, (e.law.map (draw S f g)).map (copy i) = e.law.map (g i) := by
  have hm := draw_meas e S hf hg
  constructor
  · apply Subtype.ext
    have h := marks_law e (none : Option ι)
    exact (Measure.map_map measurable_fst hm).trans
      ((Measure.map_map hf h.measurable).symm.trans (congrArg (Measure.map f) h.map_eq))
  · intro i
    apply Subtype.ext
    have hc : Measurable (copy (X := X) (Y := Y) i) :=
      (measurable_pi_apply i).comp measurable_snd
    have h := resample_law e S i
    exact (Measure.map_map hc hm).trans
      ((Measure.map_map (hg i) h.measurable).symm.trans (congrArg (Measure.map (g i)) h.map_eq))

/-- All the readings in a group use only its own set of marks. Within a group
the retained regions may overlap. No independence from the field is asserted. -/
theorem draw_groups (e : Environment) (S : ι → Set Site) {f : Noise → X} {g : ι → Noise → Y}
    (hf : Measurable f) (hg : ∀ i, Measurable (g i)) {sep : ι → ι → Prop}
    (hirr : ∀ i, ¬sep i i) (hd : ∀ i j, sep i j → Disjoint (S i) (S j)) :
    Groups sep (e.law.map (draw S f g)) := by
  intro m G hG
  let T (k : Fin m) := used S (G k)
  have ht : ∀ k l, k ≠ l → Disjoint (T k) (T l) := by
    intro k l hkl
    have h := hG k l hkl
    apply used_disjoint
    · rintro i hi j hj rfl
      exact hirr i (h i hi i hj)
    · exact fun i hi j hj => hd i j (h i hi j hj)
  let get (k : Fin m) (i : G k) (p : Site) : T k :=
    ⟨address S i p, i, i.property, p, rfl⟩
  let read (k : Fin m) (w : T k → ℝ) (i : G k) := g i (w ∘ get k i)
  have hr (k : Fin m) : Measurable (read k) := Measurable.of_eval fun i =>
    (hg i).comp (Measurable.of_eval fun p => measurable_pi_apply (get k i p))
  let B (k : Fin m) := block (X := X) (Y := Y) (G k)
  have hb (k : Fin m) : Measurable (B k) := Measurable.of_eval fun i =>
    (measurable_pi_apply _).comp measurable_snd
  have hi : iIndepFun (fun k => B k ∘ draw S f g) (e.law : Measure Noise) :=
    (Model.Slabs.group_sites e T ht).comp read hr
  have hm := draw_meas e S hf hg
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun k => (hb k).aemeasurable)).2
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_map (Measurable.of_eval hb) hm]
  refine (hi.map_fun_eq_pi_map (fun k => ((hb k).comp hm).aemeasurable)).trans ?_
  congrm Measure.pi fun k => ?_
  exact (Measure.map_map (hb k) hm).symm

/-! ### The slab geometry and both spatial interpolations -/

/-- Slab spatial scale for a slab of H layers. -/
def slabSpace (c : Scales) (H : ℤ) := c.β * (H : ℝ) ^ (2/3 : ℝ)

/-- Moving spatial coordinate in units of the slab. -/
def coord (c : Scales) (H : ℤ) (p : Site) :=
  ((p.1 : ℝ) - c.v * ((p.1 + p.2 : ℤ) : ℝ)) / slabSpace c H

/-- A closed strip in the moving frame, including both endpoint layers. -/
def strip (c : Scales) (H : ℤ) (R y : ℝ) : Set Site :=
  {p | 0 ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ H ∧ |coord c H p - y| ≤ R}

def slabStation (c : Scales) (H k : ℤ) (z : ℝ) : ℝ := c.v*k + slabSpace c H*z

/-- Site at layer k and station i. -/
def vertex (k i : ℤ) : Site := (i,k-i)

theorem slabSpace_pos (c : Scales) {H : ℤ} (h : 0 < H) : 0 < slabSpace c H :=
  mul_pos c.hb (Real.rpow_pos_of_pos (by exact_mod_cast h) _)

theorem station_eq_slab (c : Scales) (n : ℕ) {H : ℤ} (hH : 0 ≤ H) (k : ℤ) (z : ℝ) :
    station c n k (((H : ℝ) / N n)^(2/3 : ℝ) * z) = slabStation c H k z := by
  have hn : 0 < N n := by unfold N; positivity
  unfold station space slabStation slabSpace
  rw [Real.div_rpow (by exact_mod_cast hH) hn.le]
  field_simp [(Real.rpow_pos_of_pos hn (2/3 : ℝ)).ne']

/-- Rounding the duration makes the two temporal interpolation factors exact. -/
theorem rounded_section (r : Rule) (c : Scales) (h : Duration) :
    ∀ᶠ n in atTop, ∀ (ω : Noise) (R y : ℝ) (w : Segment R),
      sectionPath R y (rounded h n, field r c n ω) w =
        (rounded h n : ℝ)^(-1/3 : ℝ) *
          lin (fun i => lin (fun j => grid r c n ω 0 i (rk n h) j)
            (slabStation c (rk n h) (rk n h) y))
          (slabStation c (rk n h) 0 (y+w)) := by
  filter_upwards [rounded_eventually h] with n hh ω R y w
  have hn : 0 < N n := by unfold N; positivity
  rw [sectionPath_apply]
  congr 1
  change interp r c n ω 0 ((rounded h n : ℝ)^(2/3:ℝ) * (y+w)) (rounded h n)
    ((rounded h n : ℝ)^(2/3:ℝ) * y) = _
  have lin_zero (f : ℤ → ℝ) : lin f 0 = f 0 := lin_at f 0
  unfold interp
  rw [mul_zero, lin_zero, hh.2, mul_div_cancel₀ _ hn.ne', lin_at,
    station_eq_slab c n hh.1.le, station_eq_slab c n hh.1.le]

/-- At fixed layer the two station indices used by linear interpolation. -/
def Neighbor (x : ℝ) (i : ℤ) : Prop := i = ⌊x⌋ ∨ i = ⌊x⌋ + 1

theorem Neighbor.error {x : ℝ} {i : ℤ} (h : Neighbor x i) : |(i : ℝ) - x| ≤ 1 := by
  rcases h with rfl | rfl <;> rw [abs_le] <;> push_cast <;>
    constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x]

theorem coord_vertex (c : Scales) (H k i : ℤ) :
    coord c H (vertex k i) = ((i : ℝ) - c.v*k) / slabSpace c H := by
  simp [coord, vertex]

theorem neighbor_coord {c : Scales} {H k i : ℤ} {z : ℝ} (hH : 0 < H)
    (hi : Neighbor (slabStation c H k z) i) :
    |coord c H (vertex k i) - z| ≤ 1 / slabSpace c H := by
  rw [coord_vertex, div_sub' (slabSpace_pos c hH).ne', abs_div,
    abs_of_pos (slabSpace_pos c hH)]
  apply div_le_div_of_nonneg_right _ (slabSpace_pos c hH).le
  simpa only [slabStation, sub_add_eq_sub_sub, mul_comm z] using hi.error

private theorem layers_tendsto (h : Duration) :
    Tendsto (fun n => (rk n h : ℝ)) atTop atTop := by
  have hn : Tendsto N atTop atTop := tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  exact tendsto_intCast_atTop_atTop.comp (tendsto_floor_atTop.comp (hn.atTop_mul_const h.property))

theorem slabSpace_tendsto (c : Scales) (h : Duration) :
    Tendsto (fun n => slabSpace c (rk n h)) atTop atTop :=
  Tendsto.const_mul_atTop c.hb ((tendsto_rpow_atTop (show (0:ℝ) < 2/3 by norm_num)).comp
    (layers_tendsto h))

/-- The start and end interpolation vertices are both in the original closed strip. -/
theorem neighbors_in_strip (c : Scales) (h : Duration) {R : ℝ} (hR : 0 < R) :
    ∀ᶠ n in atTop, ∀ (y : ℝ) (w : Segment R) (i j : ℤ),
      Neighbor (slabStation c (rk n h) 0 (y+w)) i →
      Neighbor (slabStation c (rk n h) (rk n h) y) j →
      vertex 0 i ∈ strip c (rk n h) R y ∧ vertex (rk n h) j ∈ strip c (rk n h) R y := by
  have herr := (slabSpace_tendsto c h).inv_tendsto_atTop.eventually_lt_const (half_pos hR)
  filter_upwards [rounded_eventually h,herr] with n hn he y w i j hi hj
  change (slabSpace c (rk n h))⁻¹ < R/2 at he
  have hstart := neighbor_coord hn.1 hi
  have hend := neighbor_coord hn.1 hj
  have hw : |(w : ℝ)| ≤ R/2 := abs_le.mpr w.property
  have htri := abs_sub_le (coord c (rk n h) (vertex 0 i)) (y+(w:ℝ)) y
  simp only [add_sub_cancel_left] at htri
  rw [one_div] at hstart hend
  constructor <;> refine ⟨?_, ?_, ?_⟩
  · simp [vertex]
  · simpa [vertex] using hn.1.le
  · linarith
  · simpa [vertex] using hn.1.le
  · simp [vertex]
  · linarith

/-- Translating the spatial origin by a nearest lattice station costs at most half a mesh. -/
theorem translate_coord (c : Scales) {H : ℤ} (hH : 0 < H) (p : Site) (y : ℝ) :
    let a := round (slabSpace c H * y)
    |coord c H (p.1-a,p.2+a) - (coord c H p - y)| ≤ (1/2) / slabSpace c H := by
  let s := slabSpace c H
  have hs : 0 < s := slabSpace_pos c hH
  change |((↑(p.1 - round (s*y)) : ℝ) - c.v * ↑(p.1 - round (s*y) + (p.2+round (s*y)))) / s -
    (((p.1 : ℝ) - c.v * ↑(p.1+p.2)) / s - y)| ≤ (1/2) / s
  rw [show p.1 - round (s*y) + (p.2+round (s*y)) = p.1+p.2 by abel, Int.cast_sub]
  have he : (((p.1 : ℝ) - ↑(round (s*y)) - c.v * ↑(p.1+p.2)) / s -
      (((p.1 : ℝ) - c.v * ↑(p.1+p.2)) / s - y)) = (s*y-↑(round (s*y)))/s := by
    field_simp [hs.ne']
    ring
  rw [he, abs_div, abs_of_pos hs]
  exact div_le_div_of_nonneg_right (abs_sub_round _) hs.le

/-- Normalizing the centered grid score at the rounded duration uses the slab's own height divisor. -/
theorem vertical_eq_slab (c : Scales) (n : ℕ) {H : ℤ} (hH : 0 < H) :
    ((H : ℝ) / N n)^(-1/3 : ℝ) / vertical c n = 1 / (c.α * (H : ℝ)^(1/3 : ℝ)) := by
  have hn : 0 < N n := by unfold N; positivity
  have hp : (0 : ℝ) < H := by exact_mod_cast hH
  rw [show (-1/3 : ℝ) = -(1/3 : ℝ) by norm_num, Real.rpow_neg (div_pos hp hn).le,
    Real.div_rpow hp.le hn.le, vertical]
  field_simp [(Real.rpow_pos_of_pos hn (1/3 : ℝ)).ne', (Real.rpow_pos_of_pos hp (1/3 : ℝ)).ne',
    c.ha.ne']

private theorem relative_mesh (c : Scales) (h : Duration) :
    Tendsto (fun n => slabSpace c (rk n h) / (rk n h : ℝ)) atTop (𝓝 0) := by
  have ht := ((tendsto_rpow_neg_atTop (show (0:ℝ) < 1/3 by norm_num)).comp
    (layers_tendsto h)).const_mul c.β
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards [rounded_eventually h] with n hn
  have hp : (0 : ℝ) < rk n h := by exact_mod_cast hn.1
  change c.β * (rk n h : ℝ)^(-(1/3) : ℝ) = _
  rw [show -(1/3 : ℝ) = 2/3 - 1 by norm_num, Real.rpow_sub hp, Real.rpow_one, slabSpace,
    mul_div_assoc]

/-- Every pair used by the spatial interpolation is reachable, uniformly over translated centers. -/
theorem neighbors_feasible (c : Scales) (h : Duration) (R : ℝ) :
    ∀ᶠ n in atTop, ∀ (y : ℝ) (w : Segment R) (i j : ℤ),
      Neighbor (slabStation c (rk n h) 0 (y+w)) i →
      Neighbor (slabStation c (rk n h) (rk n h) y) j →
      i ≤ j ∧ -i ≤ rk n h - j := by
  have ht : Tendsto (fun n => (slabSpace c (rk n h) * (R/2) + 2) / (rk n h : ℝ)) atTop (𝓝 0) := by
    have hlim := ((relative_mesh c h).mul_const (R/2)).add
      ((layers_tendsto h).inv_tendsto_atTop.const_mul 2)
    convert hlim using 1
    · funext n
      simp only [Pi.inv_apply, div_eq_mul_inv]
      ring
    · simp
  filter_upwards [rounded_eventually h, ht.eventually_lt_const c.hv.1,
    ht.eventually_lt_const (sub_pos.mpr c.hv.2)] with n hn h₁ h₂ y w i j hi hj
  have hp : (0 : ℝ) < rk n h := by exact_mod_cast hn.1
  have ha := (div_lt_iff₀ hp).mp h₁
  have hb := (div_lt_iff₀ hp).mp h₂
  have hs := (slabSpace_pos c hn.1).le
  have hw₁ := mul_le_mul_of_nonneg_left w.property.1 hs
  have hw₂ := mul_le_mul_of_nonneg_left w.property.2 hs
  have hx := abs_le.mp hi.error
  have hy := abs_le.mp hj.error
  simp only [slabStation, Int.cast_zero, mul_zero, zero_add] at hx hy
  exact_mod_cast (show (i:ℝ) ≤ j ∧ -(i:ℝ) ≤ (rk n h : ℝ)-j from
    ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩)

private theorem lin_pair_error {f g : ℤ → ℝ} {x M : ℝ}
    (h : ∀ i, Neighbor x i → |f i - g i| ≤ M) : |lin f x - lin g x| ≤ M := by
  let a := x - (⌊x⌋ : ℝ)
  have ha : 0 ≤ a := sub_nonneg.mpr (Int.floor_le x)
  have hb : 0 ≤ 1 - a := by
    change 0 ≤ 1 - (x - (⌊x⌋ : ℝ))
    linarith [Int.lt_floor_add_one x]
  have h₀ := h _ (Or.inl rfl)
  have h₁ := h _ (Or.inr rfl)
  have he : lin f x - lin g x =
      (1-a) * (f ⌊x⌋ - g ⌊x⌋) + a * (f (⌊x⌋+1) - g (⌊x⌋+1)) := by
    unfold lin
    dsimp [a]
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hb, abs_of_nonneg ha]
  linarith only [mul_le_mul_of_nonneg_left h₀ hb, mul_le_mul_of_nonneg_left h₁ ha]

/-- Uniform agreement up to δ at the four neighboring grid pairs implies the same
bound everywhere on the closed interpolated section, in slab height units. -/
theorem rounded_section_error (r : Rule) (c : Scales) (h : Duration) :
    ∀ᶠ n in atTop, ∀ (R y : ℝ) (ω ω' : Noise) (δ : ℝ),
      (∀ (w : Segment R) (i j : ℤ), Neighbor (slabStation c (rk n h) 0 (y+w)) i →
        Neighbor (slabStation c (rk n h) (rk n h) y) j →
        (rounded h n : ℝ)^(-1/3 : ℝ) *
          |grid r c n ω 0 i (rk n h) j - grid r c n ω' 0 i (rk n h) j| ≤ δ) →
      ∀ w : Segment R, |sectionPath R y (rounded h n, field r c n ω) w -
        sectionPath R y (rounded h n, field r c n ω') w| ≤ δ := by
  filter_upwards [rounded_section r c h] with n hn R y ω ω' δ he w
  have hp := Real.rpow_pos_of_pos (show 0 < (rounded h n : ℝ) from (rounded h n).property) (-1/3 : ℝ)
  rw [hn ω, hn ω', ← mul_sub, abs_mul, abs_of_pos hp]
  apply (le_div_iff₀' hp).mp
  apply lin_pair_error
  intro i hi
  exact lin_pair_error fun j hj => (le_div_iff₀' hp).mpr (he w i j hi hj)

/-! ### Resampled kernels and sections on the actual mesh -/

theorem strip_disjoint (c : Scales) (H : ℤ) {R y z : ℝ} (hd : 2 * R < |y - z|) :
    Disjoint (strip c H R y) (strip c H R z) := by
  apply Set.disjoint_left.mpr
  intro p hy hz
  have ht := abs_sub_le y (coord c H p) z
  rw [abs_sub_comm y (coord c H p)] at ht
  exact hd.not_ge (ht.trans (by linarith [hy.2.2, hz.2.2]))

variable (r : Rule) (c : Scales) (e : Environment) (h : Duration) (R : ℝ) (y : ι → ℝ)

/-- The retained sites for each center at the selected lattice size. -/
def regions (n : ℕ) (i : ι) : Set Site := strip c (rk n h) R (y i)

omit [Fintype ι] in
private theorem apart_irrefl (hR : 0 ≤ R) : ∀ i, ¬apart R y i i := by
  intro i
  rw [apart, sub_self, abs_zero]
  linarith

/-- Each different center has its own full copied field. The first field can
be correlated with every one of them. -/
def kernelLaw (n : ℕ) : ProbabilityMeasure (Joint Kernel ι Kernel) :=
  e.law.map (draw (regions c h R y n) (field r c n) (fun _ => field r c n))

theorem kernelLaw_spec (n : ℕ) (hR : 0 ≤ R) :
    (kernelLaw r c e h R y n).map Prod.fst = laws r c e n ∧
    (∀ i, (kernelLaw r c e h R y n).map (copy i) = laws r c e n) ∧
    Groups (apart R y) (kernelLaw r c e h R y n) := by
  have hm := field_meas r c n
  obtain ⟨hl, hr⟩ := draw_marginals e (regions c h R y n) hm (g := fun _ => field r c n)
    (fun _ => hm)
  exact ⟨hl, hr, draw_groups e _ hm (fun _ => hm) (apart_irrefl R y hR)
    (fun _ _ hij => strip_disjoint c _ hij)⟩

/-- Joint law of the whole original field and the finite family of sections
on the half-radius interval, at the rounded duration. -/
def sectionLaw (n : ℕ) : ProbabilityMeasure (Joint Kernel ι (Path R)) :=
  (kernelLaw r c e h R y n).map (readCopies (readings id h R y n))

omit [Fintype ι] in
private theorem reading_continuous (n : ℕ) (i : ι) :
    Continuous (readings id h R y n i) :=
  (sectionPath R (y i)).continuous.comp (continuous_const.prodMk continuous_id)

theorem sectionLaw_spec (n : ℕ) (hR : 0 ≤ R) :
    (sectionLaw r c e h R y n).map Prod.fst = laws r c e n ∧
    (∀ i, (sectionLaw r c e h R y n).map (copy i) =
      (laws r c e n).map (readings id h R y n i)) ∧
    Groups (apart R y) (sectionLaw r c e h R y n) := by
  obtain ⟨hl, hr, hg⟩ := kernelLaw_spec r c e h R y n hR
  have hm := (read_continuous (reading_continuous h R y n)).measurable
  refine ⟨?_, fun i => ?_, read_groups hg (reading_continuous h R y n)⟩
  · rw [← hl]
    exact Subtype.ext (Measure.map_map measurable_fst hm)
  · rw [← hr i]
    have hc : Measurable (copy (X := Kernel) (Y := Kernel) i) :=
      (measurable_pi_apply i).comp measurable_snd
    exact Subtype.ext ((Measure.map_map ((measurable_pi_apply i).comp measurable_snd) hm).trans
      (Measure.map_map (reading_continuous h R y n i).measurable hc).symm)

/-! ### The input needed from the deletion estimate -/

/-- It suffices to control the original field on a single good set for each
center. Both arrays have that same law. Only two exceptional masses occur,
even when the other centers are arbitrarily numerous. -/
theorem approximation_of_good {k : ℕ → ℕ} (hR : 0 ≤ R)
    {good : ℕ → ι → Set Noise} {δ : ι → ℕ → ℝ} {ε : ι → ℝ≥0∞}
    (hδ : ∀ i, Tendsto (δ i) atTop (𝓝 0))
    (hbad : ∀ i, ∀ᶠ n in atTop, (e.law : Measure Noise) (good n i)ᶜ ≤ ε i)
    (hclose : ∀ i, ∀ᶠ n in atTop, ∀ ω ∈ good n i, ∀ ω' ∈ good n i,
      EqOn ω' ω (regions c h R y (k n) i) → ∀ w : Segment R,
      |readings k h R y n i (field r c (k n) ω) w -
        readings k h R y n i (field r c (k n) ω') w| ≤ δ i n) :
    Approximation (laws r c e ∘ k) (readings k h R y) (apart R y)
      (fun i => ε i + ε i) (sectionLaw r c e h R y ∘ k) := by
  let Q := kernelLaw r c e h R y ∘ k
  have hs : ∀ n i, Continuous (readings k h R y n i) :=
    fun n => reading_continuous h R y (k n)
  have hl (n : ℕ) := kernelLaw_spec r c e h R y (k n) hR
  apply of_resampling (Q := Q) hs (Eventually.of_forall fun n => (hl n).1)
    (fun i => Eventually.of_forall fun n => (hl n).2.1 i)
    (Eventually.of_forall fun n => (hl n).2.2) (δ := fun i n => |δ i n|)
    (fun i => by simpa only [abs_zero] using (hδ i).abs)
  intro i
  filter_upwards [hbad i, hclose i] with n hn hcomp
  let S := regions c h R y (k n)
  let a := marks (none : Option ι)
  let b := resample S i
  have hm := field_meas r c (k n)
  have hdr := draw_meas e S hm (g := fun _ => field r c (k n)) (fun _ => hm)
  have hc : Measurable (copy (X := Kernel) (Y := Kernel) i) :=
    (measurable_pi_apply i).comp measurable_snd
  have hmeas := (hs n i).measurable
  have hset : MeasurableSet {p : Joint Kernel ι Kernel |
      |δ i n| < dist (readings k h R y n i p.1) (readings k h R y n i (copy i p))} :=
    measurableSet_lt measurable_const ((hmeas.comp measurable_fst).dist (hmeas.comp hc))
  refine le_trans (le_of_eq (ProbabilityMeasure.map_apply' e.law hdr.aemeasurable hset)) ?_
  refine le_trans (measure_mono (t := (a ⁻¹' (good n i)ᶜ) ∪ (b ⁻¹' (good n i)ᶜ)) ?_)
    ((measure_union_le _ _).trans (add_le_add
      (((marks_law e (none : Option ι)).measure_preimage_le _).trans hn)
      (((resample_law e S i).measure_preimage_le _).trans hn)))
  intro ω hω
  by_contra hboth
  have ha : a ω ∈ good n i := by
    by_contra hfail
    exact hboth (Or.inl hfail)
  have hb : b ω ∈ good n i := by
    by_contra hfail
    exact hboth (Or.inr hfail)
  have hw := hcomp _ ha _ hb (retained S i ω)
  have he : dist (readings k h R y n i (field r c (k n) (a ω)))
      (readings k h R y n i (field r c (k n) (b ω))) ≤ |δ i n| := by
    refine (ContinuousMap.dist_le (abs_nonneg _)).mpr fun w => ?_
    rw [Real.dist_eq]
    exact (hw w).trans (le_abs_self _)
  exact he.not_gt hω

/-- The remaining estimate concerns one center in a single environment.
For two good arrays agreeing on the closed strip it controls the normalized
grid discrepancy at the four neighboring endpoint pairs. -/
def GridEstimate (z : ℝ) (ε : ℝ≥0∞) : Prop :=
  ∃ (good : ℕ → Set Noise) (δ : ℕ → ℝ), Tendsto δ atTop (𝓝 0) ∧
    (∀ᶠ n in atTop, (e.law : Measure Noise) (good n)ᶜ ≤ ε) ∧
    ∀ᶠ n in atTop, ∀ ω ∈ good n, ∀ ω' ∈ good n,
      EqOn ω' ω (strip c (rk n h) R z) →
      ∀ (w : Segment R) (i j : ℤ),
        Neighbor (slabStation c (rk n h) 0 (z+w)) i →
        Neighbor (slabStation c (rk n h) (rk n h) z) j →
        (rounded h n : ℝ)^(-1/3 : ℝ) *
          |grid r c n ω 0 i (rk n h) j - grid r c n ω' 0 i (rk n h) j| ≤ δ n

/-- Assemble the separately proved estimates. The exceptional sets and the
index from which estimates hold are allowed to depend on the center. -/
theorem approximation_of_grid {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    (hR : 0 ≤ R) {ε : ℝ≥0∞} (he : ∀ i, GridEstimate r c e h R (y i) ε) :
    Approximation (laws r c e ∘ k) (readings k h R y) (apart R y)
      (fun _ => ε + ε) (sectionLaw r c e h R y ∘ k) := by
  unfold GridEstimate at he
  choose good δ hδ hbad hclose using he
  refine approximation_of_good r c e h R y hR
    (good := fun n i => good i (k n)) (δ := fun i => δ i ∘ k)
    (fun i => (hδ i).comp hk) (fun i => hk.eventually (hbad i)) ?_
  intro i
  filter_upwards [hk.eventually (hclose i), hk.eventually (rounded_section_error r c h)]
    with n hn hlin ω hω ω' hω' heq
  exact hlin R (y i) ω ω' _ (hn _ hω _ hω' heq)

/-- Handoff to CMP-03. A one-center estimate at all large radii suffices
for (T4) along every weakly convergent subsequence. Only the prefactor is
doubled for the two arrays, before the bounded-radius adjustment in CMP-80. -/
theorem t4_of_grid {k : ℕ → ℕ} {μ : Law} (hw : Tendsto (laws r c e ∘ k) atTop (𝓝 μ))
    (hk : Tendsto k atTop atTop) {C b R₀ : ℝ} (hC : 0 < C) (hb : 0 < b)
    (he : ∀ (t : Duration) (ρ : ℝ), 1 ≤ ρ → R₀ ≤ ρ →
      ∀ z, GridEstimate r c e t ρ z (budget C b ρ)) :
    T4 μ := by
  apply t4_of_approximations hw hk (R₀ := R₀) (add_pos hC hC) hb
  intro t ρ hr hlarge F
  have hadd : budget (C + C) b ρ = budget C b ρ + budget C b ρ := by
    unfold budget
    rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [hadd]
  exact ⟨_, approximation_of_grid r c e t ρ (fun i : F => (i : ℝ)) hk
    (zero_le_one.trans hr) (fun i => he t ρ hr hlarge i)⟩

end KSZ.StripResampling

import KSZ.SwitchLaw
import KSZ.Strip

/-!
# Exceptional mass on a finite switching schedule

The failure estimates concern one site or one pair of sites. Taking
the union over the actual observed sites requires no independence between
these failures.
-/
open MeasureTheory Set
noncomputable section
namespace KSZ.Window
variable {W : ProfileLaw} {σ : ProbabilityMeasure ℝ} {μ : Law} {δ : ℝ}

/-- All coordinates in F are in the normalized spatial scale. -/
structure Exceptions (d : Window W σ) (t : Trial W μ δ) (c : Copies W μ)
    (F : Finset ℝ) (m : ℕ) : Prop where
  pin : (c.law : Measure LocalizedSample).real
    {w | d.η/10 < |w.1.1 d.P.a - w.1.1 d.pin|} ≤ ((m:ℝ)^1000)⁻¹
  agree : ∀ x ∈ F, (c.law : Measure LocalizedSample).real
    {w | w.2 (d.physical x) ≠ t.Y w.1 (d.physical x)} ≤ ((m:ℝ)^1000)⁻¹
  change : ∀ x ∈ F, (c.law : Measure LocalizedSample).real
    {w | d.η/10 < |w.2 (d.physical x) - w.1.1 (d.physical x)|} ≤ ((m:ℝ)^1000)⁻¹
  input : ∀ x ∈ F, ∀ y ∈ F, |d.physical x - d.physical y| ≤ d.step →
    (c.law : Measure LocalizedSample).real
      {w | d.η/10 < |w.1.1 (d.physical x) - w.1.1 (d.physical y)|} ≤ ((m:ℝ)^1000)⁻¹
  output : ∀ x ∈ F, ∀ y ∈ F, |d.physical x - d.physical y| ≤ d.step →
    (c.law : Measure LocalizedSample).real
      {w | d.η/10 < |w.2 (d.physical x) - w.2 (d.physical y)|} ≤ ((m:ℝ)^1000)⁻¹

private theorem union_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F : Finset ℝ) (E : ℝ → Set Ω) {r : ℝ} (h : ∀ x ∈ F, P.real (E x) ≤ r) :
    P.real (⋃ x ∈ F, E x) ≤ F.card * r := by
  refine (measureReal_biUnion_finset_le F E).trans ?_
  simpa using F.sum_le_card_nsmul (fun x => P.real (E x)) r h

private theorem budget {n m : ℕ} (hm : 4 ≤ m) (hc : n ≤ m^370) :
    let ε := ((m:ℝ)^1000)⁻¹
    ε + n * (ε + ε + n * (ε + ε)) ≤ ((m:ℝ)^140)⁻¹ := by
  intro ε
  have hm4 : 4 ≤ (m:ℝ) := by exact_mod_cast hm
  have hm1 : 1 ≤ (m:ℝ) := by linarith
  have hp : 0 < (m:ℝ) := by linarith
  have hn : (n:ℝ) ≤ (m:ℝ)^370 := by exact_mod_cast hc
  have he : 0 ≤ ε := by unfold ε; positivity
  have h1 : 1 ≤ (m:ℝ)^740 := one_le_pow₀ hm1
  have h2 : (m:ℝ)^370 ≤ (m:ℝ)^740 := pow_le_pow_right₀ hm1 (by decide)
  have h5 : 5 ≤ (m:ℝ)^120 := by
    refine le_trans ?_ (pow_le_pow_right₀ hm1 (show 2 ≤ 120 by decide))
    exact (by norm_num : (5:ℝ) ≤ 4^2).trans (pow_le_pow_left₀ (by norm_num) hm4 _)
  calc
    _ ≤ ε + (m:ℝ)^370 * (ε + ε + (m:ℝ)^370 * (ε + ε)) := by gcongr
    _ = (1 + 2 * (m:ℝ)^370 + 2 * (m:ℝ)^740) * ε := by ring
    _ ≤ (5 * (m:ℝ)^740) * ε := mul_le_mul_of_nonneg_right (by linarith) he
    _ ≤ ((m:ℝ)^120 * (m:ℝ)^740) * ε :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h5 (by positivity)) he
    _ = _ := by unfold ε; field_simp

variable {d : Window W σ} {t : Trial W μ δ} {c : Copies W μ}

/-- Pay once for the pin and, at each site, for agreement and displacement.
For a close pair pay for both oscillations. -/
theorem Exceptions.bound {S : Finset ℝ} {ts : List ℝ} {m : ℕ}
    (h : d.Exceptions t c (Switch.sites (S.image d.normalized) ts) m)
    (hm : 4 ≤ m) (hc : (Switch.sites (S.image d.normalized) ts).card ≤ m^370) :
    d.exceptional t c S ts ≤ ((m:ℝ)^140)⁻¹ := by
  let P := (c.law : Measure LocalizedSample)
  let F := Switch.sites (S.image d.normalized) ts
  let ε := ((m:ℝ)^1000)⁻¹
  let D : Set LocalizedSample := {w | d.η/10 < |w.1.1 d.P.a - w.1.1 d.pin|}
  let A (x : ℝ) : Set LocalizedSample := {w | w.2 (d.physical x) ≠ t.Y w.1 (d.physical x)}
  let B (x : ℝ) : Set LocalizedSample :=
    {w | d.η/10 < |w.2 (d.physical x) - w.1.1 (d.physical x)|}
  let C (x y : ℝ) : Set LocalizedSample := {w |
    |d.physical x - d.physical y| ≤ d.step ∧
      (d.η/10 < |w.1.1 (d.physical x) - w.1.1 (d.physical y)| ∨
       d.η/10 < |w.2 (d.physical x) - w.2 (d.physical y)|)}
  let E (x : ℝ) := A x ∪ B x ∪ ⋃ y ∈ F, C x y
  have mem (x : ℝ) : x ∈ F ↔ x = 0 ∨ x ∈ ts ∨ x ∈ S.image d.normalized := by
    simp only [F,Switch.sites,Finset.mem_insert,Finset.mem_union,List.mem_toFinset]
  have hs : {w | ¬ d.OnSites t S ts w} ⊆ D ∪ ⋃ x ∈ F, E x := by
    intro w hw
    by_contra hn
    have hx (x : ℝ) (hF : x ∈ F) : w ∉ E x :=
      fun hE => hn (Or.inr (mem_iUnion₂_of_mem hF hE))
    apply hw
    constructor
    · exact le_of_not_gt (fun hb => hn (Or.inl hb))
    · intro x hS
      have hy := (mem (d.normalized x)).mpr (Or.inr <| Or.inr <|
        Finset.mem_image_of_mem d.normalized hS)
      have he : w.2 (d.physical (d.normalized x)) = t.Y w.1 (d.physical (d.normalized x)) :=
        Classical.byContradiction fun ha => hx _ hy (Or.inl (Or.inl ha))
      simpa only [physical_normalized] using he
    · intro x hx'
      exact le_of_not_gt fun hb => hx x ((mem x).mpr hx') (Or.inl (Or.inr hb))
    · intro x hx' y hy' hxy
      have hnot : w ∉ C x y := fun he => hx x ((mem x).mpr hx')
        (Or.inr (mem_iUnion₂_of_mem ((mem y).mpr hy') he))
      exact ⟨le_of_not_gt fun hu => hnot ⟨hxy,Or.inl hu⟩,
        le_of_not_gt fun hu => hnot ⟨hxy,Or.inr hu⟩⟩
  have hp (x : ℝ) (hx : x ∈ F) (y : ℝ) (hy : y ∈ F) : P.real (C x y) ≤ ε+ε := by
    by_cases hxy : |d.physical x - d.physical y| ≤ d.step
    · simp only [C,hxy,true_and,Set.ofPred_or]
      exact (measureReal_union_le _ _).trans (add_le_add (h.input x hx y hy hxy)
        (h.output x hx y hy hxy))
    · simp only [C,hxy,false_and,ofPred_false,measureReal_empty]
      unfold ε
      positivity
  have he (x : ℝ) (hx : x ∈ F) : P.real (E x) ≤ ε+ε + F.card*(ε+ε) := by
    refine (measureReal_union_le _ _).trans (add_le_add ?_ (union_bound P F _ (hp x hx)))
    exact (measureReal_union_le _ _).trans (add_le_add (h.agree x hx) (h.change x hx))
  exact (measureReal_mono (μ := P) hs).trans ((measureReal_union_le _ _).trans
    ((add_le_add h.pin (union_bound P F E he)).trans (budget hm hc)))

end KSZ.Window

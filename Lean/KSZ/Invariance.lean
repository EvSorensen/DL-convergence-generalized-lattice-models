import KSZ.Slabs
import KSZ.Round
import KSZ.Translate

/-!
# Translation invariance of subsequential limits

Integer translations preserve the product noise and commute with the
height recursion, centering and interpolation. In the moving frame this
gives exact invariance under the rounded displacements. These approach
all real space-time displacements as the mesh shrinks.
-/

open Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace KSZ.Model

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

/-- Feasibility and the centering plane depend only on coordinate
differences, including for grid pairs outside the forward cone. -/
private theorem grid_offset (r : Rule) (c : Scales) (n : ℕ) (ω : Noise)
    (u v k i l j : ℤ) :
    grid r c n ω (k+u) (i+v) (l+u) (j+v) =
      grid r c n (offset (v,u-v) ω) k i l j := by
  unfold grid
  have h₁ : i + v ≤ j + v ∧ k + u - (i + v) ≤ l + u - (j + v) ↔
      i ≤ j ∧ k-i ≤ l-j := by omega
  simp only [h₁]
  rw [show l + u - (k + u) = l-k by omega, show j + v - (i + v) = j-i by omega,
    show l + u - (j + v) - (k + u - (i + v)) = l-j-(k-i) by omega,
    show (i+v,k+u-(i+v)) = (i,k-i) + (v,u-v) by ext <;> simp; omega,
    height_offset]

private theorem lin_offset (f : ℤ → ℝ) (x : ℝ) (u : ℤ) :
    lin f (x+u) = lin (fun i => f (i+u)) x := by
  rw [lin, lin, Int.floor_add_intCast, Int.cast_add, add_sub_add_right_eq_sub,
    show ⌊x⌋ + u + 1 = ⌊x⌋ + 1 + u by omega]

/-- The spatial origins move with the layer. The correction by the
velocity makes the same integer station shift valid at all four vertices
of each interpolation square. -/
private theorem interp_offset (r : Rule) (c : Scales) (n : ℕ) (ω : Noise)
    (u v : ℤ) (s x t y : ℝ) :
    interp r c n ω (s + u / N n) (x + (v - c.v * u) / space c n)
        (t + u / N n) (y + (v - c.v * u) / space c n) =
      interp r c n (offset (v,u-v) ω) s x t y := by
  have hn := (Slabs.Npos n).ne'
  have hs : 0 < space c n := mul_pos c.hb (Real.rpow_pos_of_pos (Slabs.Npos n) _)
  have hst (k : ℤ) (a : ℝ) :
      station c n (k+u) (a + (v - c.v * u) / space c n) = station c n k a + v := by
    unfold station
    rw [Int.cast_add, mul_add (space c n), mul_div_cancel₀ _ hs.ne']
    ring
  have htm (a : ℝ) : N n * (a + u / N n) = N n * a + u := by
    rw [mul_add, mul_div_cancel₀ _ hn]
  simp only [interp, htm, lin_offset, hst, grid_offset]

/-- At each size, translation by a rounded displacement preserves the
law of the entire interpolated kernel. -/
theorem roundedInvariant (r : Rule) (c : Scales) (e : Environment) (n : ℕ) (d : ℝ × ℝ) :
    (laws r c e n).map (translate (loc c n d.1 d.2)) = laws r c e n := by
  let u := rk n d.1
  let v := ri c n d.1 d.2
  let z : Site := (v,u-v)
  have he : translate (loc c n d.1 d.2) ∘ field r c n = field r c n ∘ offset z := by
    funext ω
    ext p
    exact interp_offset r c n ω u v p.val.1.1 p.val.1.2 p.val.2.1 p.val.2.2
  have ho := offset_law e z
  apply Subtype.ext
  simp only [laws, ProbabilityMeasure.val_eq_to_measure, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (translate_meas _) (field_meas _ _ _), he,
    ← Measure.map_map (field_meas _ _ _) ho.measurable, ho.map_eq]

/-- Translate by deterministic displacements that move with the approximating
laws. Joint continuity permits both limits to be taken at once. -/
private theorem movingTranslate {d : ℕ → ℝ × ℝ} {a : ℝ × ℝ} {ν : ℕ → Law} {μ : Law}
    (hd : Tendsto d atTop (𝓝 a)) (hw : Tendsto ν atTop (𝓝 μ)) :
    Tendsto (fun k => (ν k).map (translate (d k))) atTop (𝓝 (μ.map (translate a))) := by
  let F := fun p : (ℝ × ℝ) × Kernel => translate p.1 p.2
  have hf : Continuous F := translate_cont
  have eq (x : ℝ × ℝ) (P : Law) :
      ((diracProba x).prod P).map F = P.map (translate x) := by
    apply Subtype.ext
    change (((Measure.dirac x).prod (P : Measure Kernel)).map F) = _
    have hmk : Measurable (Prod.mk x : Kernel → (ℝ × ℝ) × Kernel) :=
      measurable_const.prodMk measurable_id
    rw [Measure.dirac_prod, Measure.map_map hf.measurable hmk]
    rfl
  have hprod : Tendsto (fun k => (diracProba (d k)).prod (ν k)) atTop
      (𝓝 ((diracProba a).prod μ)) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
      ((continuous_diracProba.continuousAt.tendsto.comp hd).prodMk_nhds hw)
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hprod hf
  simpa only [eq] using h

/-- Translation invariance of every weak subsequential limit follows from
the i.i.d. environment and the exact integer equivariance of the fields. -/
theorem translationInvariant (r : Rule) (c : Scales) (e : Environment)
    {φ : ℕ → ℕ} {μ : Law} (hp : StrictMono φ)
    (hw : Tendsto (laws r c e ∘ φ) atTop (𝓝 μ)) : TranslationInvariant μ := by
  intro d
  have hs := movingTranslate ((loc_lim c d.1 d.2).comp hp.tendsto_atTop) hw
  have he : μ.map (translate d) = μ := by
    apply tendsto_nhds_unique_of_eventuallyEq hs hw
    exact Eventually.of_forall fun k => roundedInvariant r c e (φ k) d
  exact congrArg ProbabilityMeasure.toMeasure he

end KSZ.Model

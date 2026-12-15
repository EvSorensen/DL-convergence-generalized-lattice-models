import KSZ.Scales
open Filter Topology MeasureTheory
noncomputable section
namespace KSZ.Model

/-!
# The lower cut inequality on the lattice

The continuation of a point source dominates the solution whose profile
at the cut is reduced to one site. The two outer rays use the edge infima,
while the interior comparison uses only the monotone Lipschitz property.
-/

def arrive (p : Site) (t i : ℕ) : Site := (p.1 + i, p.2 + (t : ℤ) - i)

theorem arrive_add (p : Site) (t i s j : ℕ) :
    arrive (arrive p t i) s j = arrive p (t+s) (i+j) := by
  ext <;> simp only [arrive] <;> omega

/-- The differences presented to every two-parent update lie in the
support of the equilibrium difference law. -/
def Gradients (b : Boundary) (r : Rule) (ω : Noise) : Prop :=
  ∀ (p : Site) (t i : ℕ), 0 < i → i ≤ t →
    height r ω p t i - height r ω p t (i-1) ∈ b.I

def Valid (b : Boundary) (r : Rule) (e : Environment) : Prop :=
  ∀ᵐ ω ∂(e.law : Measure Noise), Gradients b r ω

def Marks (b : Boundary) (r : Rule) (ω : Noise) : Prop :=
  ∀ q : Site, ω q ∈ Set.Ioo (0 : ℝ) 1 ∧
    IsGLB (r.θ (ω q) '' b.I) (r.a (ω q)) ∧
    IsGLB ((fun v => r.θ (ω q) v - v) '' b.I) (r.b (ω q))

theorem marks_ae (b : Boundary) (r : Rule) (e : Environment) (h : b.PC r) :
    ∀ᵐ ω ∂(e.law : Measure Noise), Marks b r ω := by
  apply ae_all_iff.mpr
  intro q
  let P (u : ℝ) := u ∈ Set.Ioo (0 : ℝ) 1 ∧
    IsGLB (r.θ u '' b.I) (r.a u) ∧ IsGLB ((fun v => r.θ u v - v) '' b.I) (r.b u)
  have hm : Measurable (fun ω : Noise => ω q) := measurable_pi_apply q
  refine ae_of_ae_map (p := P) hm.aemeasurable ?_
  rw [e.uniform]
  exact (ae_restrict_mem measurableSet_Ioo).and h.edges

private theorem height_step (r : Rule) (ω : Noise) (p : Site) (t i : ℕ) :
    height r ω p (t+1) i =
      if i = 0 then height r ω p t 0 + r.b (ω (arrive p (t+1) i))
      else if i = t+1 then height r ω p t t + r.a (ω (arrive p (t+1) i))
      else height r ω p t (i-1) + r.θ (ω (arrive p (t+1) i))
        (height r ω p t i - height r ω p t (i-1)) := by
  rw [height]
  rfl

variable {b : Boundary} {r : Rule} {ω : Noise}

/-- A single update dominates its west predecessor plus the horizontal edge. -/
theorem west_le (hg : Gradients b r ω) (hm : Marks b r ω) (p : Site)
    (t i : ℕ) (hi : 0 < i) (ht : i ≤ t+1) :
    height r ω p t (i-1) + r.a (ω (arrive p (t+1) i)) ≤ height r ω p (t+1) i := by
  rw [height_step, ite_eq_right hi.ne']
  split
  · next he => rw [he, Nat.add_sub_cancel]
  · exact add_le_add le_rfl ((hm _).2.1.1
      (Set.mem_image_of_mem _ (hg p t i hi (by omega))))

/-- A single update dominates its south predecessor plus the vertical edge. -/
theorem south_le (hg : Gradients b r ω) (hm : Marks b r ω) (p : Site)
    (t i : ℕ) (ht : i ≤ t) :
    height r ω p t i + r.b (ω (arrive p (t+1) i)) ≤ height r ω p (t+1) i := by
  rw [height_step]
  split
  · next he => rw [he]
  · rw [ite_eq_right (by omega : i ≠ t+1)]
    have h := (hm (arrive p (t+1) i)).2.2.1
      (Set.mem_image_of_mem _ (hg p t i (by omega) ht))
    linarith

private theorem two_parent (h : b.PC r) {u x y a d c : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hxy : y-x ∈ b.I) (had : d-a ∈ b.I) (hx : c+x ≤ a) (hy : c+y ≤ d) :
    c + (x + r.θ u (y-x)) ≤ a + r.θ u (d-a) := by
  rcases le_total (y-x) (d-a) with hlo | hhi
  · linarith [(h.monoLip u hu _ hxy _ had hlo).1]
  · linarith [(h.monoLip u hu _ had _ hxy hhi).2]

/-- The one-site initial condition at a cut gives a lower bound for the
full field. The first displacement has length t and station increment i,
and the second has length s and station increment j. -/
theorem height_super (h : b.PC r) (hg : Gradients b r ω) (hm : Marks b r ω)
    (p : Site) (t i s j : ℕ) (hi : i ≤ t) (hj : j ≤ s) :
    height r ω p t i + height r ω (arrive p t i) s j ≤ height r ω p (t+s) (i+j) := by
  induction s generalizing j with
  | zero =>
    have hj0 : j = 0 := by omega
    simp [hj0, height]
  | succ s ih =>
    rw [height_step r ω (arrive p t i), arrive_add, Nat.add_succ]
    split
    · next h0 =>
        subst j
        simp only [Nat.add_zero]
        have h₀ := ih 0 (by omega)
        rw [Nat.add_zero] at h₀
        linarith [south_le hg hm p (t+s) i (by omega)]
    · split
      · next he =>
          subst j
          have h₁ := west_le hg hm p (t+s) (i+(s+1)) (by omega) (by omega)
          rw [show i+(s+1)-1 = i+s by omega] at h₁
          linarith [ih s le_rfl]
      · have hj0 : 0 < j := by omega
        have hjs : j ≤ s := by omega
        have ht : i+j ≤ t+s := by omega
        rw [height_step r ω p, ite_eq_right (by omega : i+j ≠ 0),
            ite_eq_right (by omega : i+j ≠ t+s+1)]
        refine two_parent h (hm _).1 (hg _ s j hj0 hjs) (hg p (t+s) (i+j) (by omega) ht)
          ?_ (ih j hjs)
        rw [Nat.add_sub_assoc hj0]
        exact ih (j-1) (by omega)

/- The next lemmas use a neighborhood description of support. This lets
us derive gradient validity for all point sources on a single event. -/

def supp (μ : Measure ℝ) : Set ℝ := {x | ∀ s ∈ 𝓝 x, 0 < μ s}

theorem supp_closed (μ : Measure ℝ) : IsClosed (supp μ) := by
  rw [isClosed_iff_frequently]
  intro x hx s hs
  obtain ⟨t, ht, ho, hm⟩ := mem_nhds_iff.mp hs
  obtain ⟨y, hy, hys⟩ := (hx.and_eventually (ho.mem_nhds hm)).exists
  exact (hy t (ho.mem_nhds hys)).trans_le (measure_mono ht)

theorem supp_ae (μ : Measure ℝ) : ∀ᵐ x ∂μ, x ∈ supp μ := by
  change supp μ ∈ ae μ
  rw [← compl_compl (supp μ)]
  apply (HereditarilyLindelofSpace.isLindelof _).compl_mem_sets_of_nhdsWithin
  intro x hx
  change ¬∀ s ∈ 𝓝 x, 0 < μ s at hx
  push Not at hx
  obtain ⟨s, hs, hz⟩ := hx
  exact ⟨s, mem_nhdsWithin_of_mem_nhds hs, compl_mem_ae_iff.mpr (nonpos_iff_eq_zero.mp hz)⟩

theorem ae_I (b : Boundary) : ∀ᵐ x ∂b.diffLaw, x ∈ b.I :=
  (supp_ae b.diffLaw).mono fun _ hx _ hε => hx _ (Metric.ball_mem_nhds _ hε)

theorem support_diff {x y : ℝ} (hx : x ∈ supp (b.μ : Measure ℝ))
    (hy : y ∈ supp (b.ν : Measure ℝ)) : x-y ∈ b.I := by
  intro ε hε
  have hm : Measurable Boundary.difference := measurable_fst.sub measurable_snd
  rw [Boundary.diffLaw, Measure.map_apply hm measurableSet_ball]
  have he : 0 < ε/2 := by linarith
  have hsub : Metric.ball x (ε/2) ×ˢ Metric.ball y (ε/2) ⊆
      Boundary.difference ⁻¹' Metric.ball (x-y) ε := by
    rintro ⟨a,d⟩ ⟨ha,hd⟩
    simp only [Set.mem_preimage, Boundary.difference, Metric.mem_ball, Real.dist_eq,
      abs_lt] at ha hd ⊢
    constructor <;> linarith
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Boundary.incoming, Measure.prod_prod]
  exact pos_iff_ne_zero.mpr (mul_ne_zero (hx _ (Metric.ball_mem_nhds x he)).ne'
    (hy _ (Metric.ball_mem_nhds y he)).ne')

private theorem support_extend {f : ℝ → ℝ} {μ : Measure ℝ}
    (hf : ∀ᵐ x ∂b.diffLaw, f x ∈ supp μ)
    (hL : ∀ x ∈ b.I, ∀ y ∈ b.I, dist (f x) (f y) ≤ dist x y)
    (x : ℝ) (hx : x ∈ b.I) : f x ∈ supp μ := by
  apply (supp_closed _).closure_subset
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨y, hb, hy, hfy⟩ := ((frequently_ae_mem_iff.mpr (hx ε hε).ne').and_eventually
    ((ae_I b).and hf)).exists
  exact ⟨f y, hfy, (hL x hx y hy).trans_lt (by rw [dist_comm]; exact hb)⟩

def Pairs (b : Boundary) (r : Rule) (u : ℝ) (v : ℝ) : Prop :=
  r.θ u v ∈ supp (b.μ : Measure ℝ) ∧ r.θ u v - v ∈ supp (b.ν : Measure ℝ)

theorem pair_ae (h : b.PC r) :
    ∀ᵐ u ∂Boundary.uniform, ∀ᵐ v ∂b.diffLaw, Pairs b r u v := by
  let : SFinite Boundary.uniform := by unfold Boundary.uniform; infer_instance
  let : SFinite b.diffLaw := by unfold Boundary.diffLaw Boundary.incoming; infer_instance
  let g (p : ℝ × ℝ) := (r.θ p.2 p.1, r.θ p.2 p.1 - p.1)
  have hm : Measurable Boundary.difference := measurable_fst.sub measurable_snd
  have hr : Measurable (fun p : ℝ × ℝ => r.θ p.2 p.1) :=
    r.hθ.comp (measurable_snd.prodMk measurable_fst)
  have hg : Measurable g := hr.prodMk (hr.sub measurable_fst)
  have hmap : (b.diffLaw.prod Boundary.uniform).map g = b.incoming := by
    have hh := Measure.map_prod_map b.incoming Boundary.uniform hm measurable_id
    rw [Measure.map_id] at hh
    rw [Boundary.diffLaw, hh, Measure.map_map hg (hm.prodMap measurable_id)]
    exact b.flip_product h.toConditionalQuantile
  have hgood : ∀ᵐ p ∂b.incoming, p.1 ∈ supp (b.μ : Measure ℝ) ∧
      p.2 ∈ supp (b.ν : Measure ℝ) := by
    unfold Boundary.incoming
    apply Eventually.and
    · refine ae_of_ae_map (p := fun x => x ∈ supp (b.μ : Measure ℝ))
        measurable_fst.aemeasurable ?_
      rw [Measure.map_fst_prod, measure_univ, one_smul]
      exact supp_ae _
    · refine ae_of_ae_map (p := fun x => x ∈ supp (b.ν : Measure ℝ))
        measurable_snd.aemeasurable ?_
      rw [Measure.map_snd_prod, measure_univ, one_smul]
      exact supp_ae _
  rw [← hmap] at hgood
  have hp : ∀ᵐ p ∂b.diffLaw.prod Boundary.uniform, Pairs b r p.2 p.1 :=
    ae_of_ae_map hg.aemeasurable hgood
  have hs : ∀ᵐ p ∂Boundary.uniform.prod b.diffLaw, Pairs b r p.1 p.2 := by
    refine ae_of_ae_map (p := fun p : ℝ × ℝ => Pairs b r p.2 p.1)
      measurable_swap.aemeasurable ?_
    rw [Measure.prod_swap]
    exact hp
  exact Measure.ae_ae_of_ae_prod hs


private theorem edge_mem {f : ℝ → ℝ} {a : ℝ} {μ : Measure ℝ}
    (he : IsGLB (f '' b.I) a) (hf : ∀ v ∈ b.I, f v ∈ supp μ) :
    a ∈ supp μ := by
  obtain ⟨c, hc, _⟩ := he.exists_between (show a < a+1 by linarith)
  apply closure_minimal _ (supp_closed _) (he.mem_closure ⟨c, hc⟩)
  rintro _ ⟨v, hv, rfl⟩
  exact hf v hv

/-- On a common set of marks, both output increments belong to their
respective supports for every possible incoming difference. -/
theorem pair_all (h : b.PC r) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hp : ∀ᵐ v ∂b.diffLaw, Pairs b r u v) :
    ∀ v ∈ b.I, Pairs b r u v := by
  have hl (x : ℝ) (hx : x ∈ b.I) (y : ℝ) (hy : y ∈ b.I) :
      dist (r.θ u x) (r.θ u y) ≤ dist x y ∧
      dist (r.θ u x-x) (r.θ u y-y) ≤ dist x y := by
    simp only [Real.dist_eq, abs_le]
    have h₁ := le_abs_self (x-y)
    have h₂ := neg_le_abs (x-y)
    rcases le_total x y with hxy | hyx
    · have h₃ := h.monoLip _ hu _ hx _ hy hxy
      constructor <;> constructor <;> linarith
    · have h₃ := h.monoLip _ hu _ hy _ hx hyx
      constructor <;> constructor <;> linarith
  intro v hv
  exact ⟨support_extend (f := r.θ u) (hp.mono fun _ hp' => hp'.1)
      (fun x hx y hy => (hl x hx y hy).1) v hv,
    support_extend (f := fun x => r.θ u x-x) (hp.mono fun _ hp' => hp'.2)
      (fun x hx y hy => (hl x hx y hy).2) v hv⟩

/-- The product resampling identity and continuity in the difference
give gradient validity simultaneously for every source, layer and station. -/
theorem valid_of_PC (b : Boundary) (r : Rule) (e : Environment) (h : b.PC r) :
    Valid b r e := by
  have hall : ∀ᵐ ω ∂(e.law : Measure Noise), ∀ q : Site, ∀ᵐ v ∂b.diffLaw,
      Pairs b r (ω q) v := by
    apply ae_all_iff.mpr
    intro q
    have hm : Measurable (fun ω : Noise => ω q) := measurable_pi_apply q
    refine ae_of_ae_map (p := fun u => ∀ᵐ v ∂b.diffLaw, Pairs b r u v) hm.aemeasurable ?_
    rw [e.uniform]
    exact pair_ae h
  unfold Valid
  filter_upwards [hall, marks_ae b r e h] with ω hw hm
  have hp (q : Site) := pair_all h (hm q).1 (hw q)
  intro p t
  induction t with
  | zero => intro i hi ht; omega
  | succ t ih =>
    intro i hi ht
    let q := arrive p (t+1) i
    let q' := arrive p (t+1) (i-1)
    have hx : height r ω p (t+1) i - height r ω p t (i-1) ∈ supp (b.μ : Measure ℝ) := by
      rw [height_step, ite_eq_right hi.ne']
      split
      · next he =>
          rw [show i-1 = t by omega, add_sub_cancel_left]
          exact edge_mem (hm q).2.1 (fun v hv => (hp q v hv).1)
      · rw [add_sub_cancel_left]
        exact (hp q _ (ih i hi (by omega))).1
    have hy : height r ω p (t+1) (i-1) - height r ω p t (i-1) ∈ supp (b.ν : Measure ℝ) := by
      rw [height_step]
      split
      · next he =>
          have hmem := edge_mem (hm q').2.2 (fun v hv => (hp q' v hv).2)
          unfold q' at hmem
          rw [he] at hmem
          rw [he, add_sub_cancel_left]
          exact hmem
      · rw [ite_eq_right (show i-1 ≠ t+1 by omega)]
        have hmem := (hp q' _ (ih (i-1) (by omega) (by omega))).2
        rw [show ∀ x y z : ℝ, x + y - z = y - (z-x) from fun x y z => by ring]
        exact hmem
    have hd := support_diff (b := b) hx hy
    rw [sub_sub_sub_cancel_right] at hd
    exact hd

/-- Scaled grid superadditivity for any ordered triple of lattice sites,
with the mean plane exactly cancelled on the two pieces. -/
theorem grid_super (b : Boundary) (r : Rule) (e : Environment) (h : b.PC r) (hsign : 0 < b.C3)
    (n : ℕ) (k i l j m d : ℤ)
    (h₁ : i ≤ j ∧ k-i ≤ l-j) (h₂ : j ≤ d ∧ l-j ≤ m-d) :
    ∀ᵐ ω ∂(e.law : Measure Noise), grid r (b.scales hsign) n ω k i l j +
      grid r (b.scales hsign) n ω l j m d ≤ grid r (b.scales hsign) n ω k i m d := by
  filter_upwards [valid_of_PC b r e h, marks_ae b r e h] with ω hg hm
  have h₃ : i ≤ d ∧ k-i ≤ m-d := by omega
  have hs := height_super h hg hm (i,k-i) (l-k).toNat (j-i).toNat
    (m-l).toNat (d-j).toNat (by omega) (by omega)
  have hq : arrive (i,k-i) (l-k).toNat (j-i).toNat = (j,l-j) := by
    ext <;> simp only [arrive] <;> omega
  rw [hq, show (l-k).toNat + (m-l).toNat = (m-k).toNat by omega,
      show (j-i).toNat + (d-j).toNat = (d-i).toNat by omega] at hs
  simp only [grid, ite_eq_left h₁, ite_eq_left h₂, ite_eq_left h₃]
  rw [← add_div]
  have hn : 0 < N n := by unfold N; positivity
  have hd : 0 < vertical (b.scales hsign) n := mul_pos (b.scales hsign).ha (Real.rpow_pos_of_pos hn _)
  apply div_le_div_of_nonneg_right _ hd.le
  push_cast
  linarith

end KSZ.Model

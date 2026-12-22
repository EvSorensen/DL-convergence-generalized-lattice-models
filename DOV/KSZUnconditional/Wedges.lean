import KSZ.Slabs

/-!
# From rational wedge observations to arbitrary finite data

The comparison in KSZ gives a law on rational targets for one rational
initial wedge at a time. Approximate the two times, all heights and all
stations together. Equality of probability measures is passed through
bounded continuous tests, so there is no atomlessness condition.
-/

open Filter Topology MeasureTheory
noncomputable section
namespace KSZ.Unconditional

theorem lowerApprox (x : ℝ) :
    ∃ a : ℕ → ℚ, (∀ n, (a n : ℝ) < x) ∧ Tendsto (fun n => (a n : ℝ)) atTop (𝓝 x) := by
  choose a ha using fun n : ℕ =>
    exists_rat_btwn (show x - 1 / ((n : ℝ) + 1) < x by
      exact sub_lt_self _ (by positivity))
  refine ⟨a, fun n => (ha n).2, ?_⟩
  have ht := tendsto_const_nhds (x := x) |>.sub tendsto_one_div_add_atTop_nhds_zero_nat
  rw [sub_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
    (fun n => (ha n).1.le) (fun n => (ha n).2.le)

theorem timeApprox {s t : ℝ} (hst : s < t) :
    ∃ q : ℕ → Times, Tendsto (fun n => ((q n).s : ℝ)) atTop (𝓝 s) ∧
      Tendsto (fun n => ((q n).t : ℝ)) atTop (𝓝 t) := by
  obtain ⟨a,ha,la⟩ := lowerApprox s
  obtain ⟨b,hb,lb⟩ := lowerApprox (-t)
  refine ⟨fun n => ⟨a n, -b n, ?_⟩, la, ?_⟩
  · rw [Rat.cast_neg]
    linarith [ha n, hb n]
  · simpa only [Rat.cast_neg, neg_neg] using lb.neg

variable {I J : Type} [Fintype I] [Nonempty I] [Fintype J]

def wedge {s t : ℝ} (hst : s < t) (x a : I → ℝ) (y : J → ℝ) (K : Kernel) (j : J) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => a i + K ⟨((s,x i),(t,y j)),hst⟩

omit [Fintype J] in
theorem wedge_cont {s t : ℝ} (hst : s < t) (x a : I → ℝ) (y : J → ℝ) :
    Continuous (wedge hst x a y) := by
  apply continuous_pi
  intro j
  exact Continuous.finset_sup'_apply (f := fun i (K : Kernel) =>
    a i + K ⟨((s,x i),(t,y j)),hst⟩) _ fun _ _ => continuous_const.add (continuous_eval_const _)

variable {μ ν : Law}

omit [Fintype J] in
theorem rational_wedge (h : SameWedges μ ν) (q : Times) (x a : I → ℚ)
    (y : J → ℚ) (hx : Function.Injective x) :
    (μ : Measure Kernel).map (wedge q.lt (fun i => x i) (fun i => a i) (fun j => y j)) =
    (ν : Measure Kernel).map (wedge q.lt (fun i => x i) (fun i => a i) (fun j => y j)) := by
  let S := Finset.univ.image x
  have hs : S.Nonempty := Finset.univ_nonempty.image x
  let b := Function.extend x a (fun _ => 0)
  let Y (K : Kernel) (z : ℚ) := wedgeOut (q.sectionAt K) hs (fun i => i) (fun i => b i) z
  have hm : Measurable Y := by
    apply Measurable.of_eval
    intro z
    exact (Continuous.finset_sup'_apply (f := fun i (K : Kernel) =>
      (b i : ℝ) + q.sectionAt K i z) hs fun _ _ =>
      continuous_const.add (continuous_eval_const _)).measurable
  let R (v : ℚ → ℝ) := fun j => v (y j)
  have hr : Measurable R := Measurable.of_eval fun j => measurable_pi_apply (y j)
  have eq : R ∘ Y = wedge q.lt (fun i => x i) (fun i => a i) (fun j => y j) := by
    funext K j
    unfold Function.comp R Y wedgeOut wedge
    rw [Finset.sup'_image]
    simp only [Function.comp_def, b, hx.extend_apply, Times.sectionAt]
  rw [← eq, ← Measure.map_map hr hm, ← Measure.map_map hr hm]
  exact congrArg (fun m : Measure (ℚ → ℝ) => m.map R) (h q S hs b)

private theorem test_limit {F : ℕ → Kernel → J → ℝ} {G : Kernel → J → ℝ}
    (hF : ∀ n, Continuous (F n)) (hG : Continuous G)
    (hl : ∀ K, Tendsto (fun n => F n K) atTop (𝓝 (G K)))
    (ρ : Law) (f : BoundedContinuousFunction (J → ℝ) ℝ) :
    Tendsto (fun n => ∫ x, f x ∂(ρ : Measure Kernel).map (F n)) atTop
      (𝓝 (∫ x, f x ∂(ρ : Measure Kernel).map G)) := by
  simp_rw [integral_map (hF _).measurable.aemeasurable f.continuous.aestronglyMeasurable,
    integral_map hG.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    (fun n => (f.continuous.comp (hF n)).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun K => f.norm_coe_le_norm (F n K)) ?_
  exact ae_of_all _ fun K => (f.continuous.tendsto _).comp (hl K)

/-- Same finite-wedge laws at all real times and stations. The initial support
is an indexed finite set. No ordering is imposed on the observations. -/
theorem real_wedge (h : SameWedges μ ν) {s t : ℝ} (hst : s < t)
    (x a : I → ℝ) (y : J → ℝ) (hx : Function.Injective x) :
    (μ : Measure Kernel).map (wedge hst x a y) = (ν : Measure Kernel).map (wedge hst x a y) := by
  obtain ⟨q,hs,ht⟩ := timeApprox hst
  choose X _ hX using fun i => lowerApprox (x i)
  choose A _ hA using fun i => lowerApprox (a i)
  choose Y _ hY using fun j => lowerApprox (y j)
  have hinj : ∀ᶠ n in atTop, Function.Injective (fun i => X i n) := by
    suffices hp : ∀ᶠ n in atTop, ∀ i j, X i n = X j n → i = j from
      hp.mono fun _ hn _ _ => hn _ _
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact .of_forall fun _ _ => hij
    have ne := sub_ne_zero.mpr (hx.ne hij)
    filter_upwards [((hX i).sub (hX j)).eventually (eventually_ne_nhds ne)] with n hn he
    exact False.elim (hn (by rw [he, sub_self]))
  let F (n : ℕ) := wedge (q n).lt (fun i => X i n) (fun i => A i n) (fun j => Y j n)
  have hc (n : ℕ) : Continuous (F n) := wedge_cont _ _ _ _
  have lim (K : Kernel) : Tendsto (fun n => F n K) atTop (𝓝 (wedge hst x a y K)) := by
    refine tendsto_pi_nhds.mpr fun j => ?_
    have hmax : Continuous (fun v : I → ℝ => Finset.univ.sup' Finset.univ_nonempty v) :=
      Continuous.finset_sup'_apply (f := fun i (v : I → ℝ) => v i)
        _ fun i _ => continuous_apply i
    have hval : Tendsto (fun n i => (A i n : ℝ) + (q n).sectionAt K (X i n) (Y j n))
        atTop (𝓝 fun i => a i + K ⟨((s,x i),(t,y j)),hst⟩) := by
      refine tendsto_pi_nhds.mpr fun i => (hA i).add ?_
      exact (K.continuous.tendsto _).comp (tendsto_subtype_rng.mpr
        ((hs.prodMk_nhds (hX i)).prodMk_nhds (ht.prodMk_nhds (hY j))))
    exact (hmax.tendsto _).comp hval
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  refine tendsto_nhds_unique_of_eventuallyEq (test_limit hc (wedge_cont _ _ _ _) lim μ f)
    (test_limit hc (wedge_cont _ _ _ _) lim ν f) ?_
  filter_upwards [hinj] with n hn
  have e : (μ : Measure Kernel).map (F n) = (ν : Measure Kernel).map (F n) :=
    rational_wedge h (q n) (fun i => X i n) (fun i => A i n) (fun j => Y j n) hn
  rw [e]

end KSZ.Unconditional

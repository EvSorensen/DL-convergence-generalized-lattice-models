import KSZUnconditional.Crossing
import KSZUnconditional.Wedges
import KSZ.Work.REF01

/-!
# Simultaneous composition at every real cut

The rational cut identities in the one-sided proof and the recurrence
argument give a single event of full measure on which all the real cut
suprema are attained. This is the composition required for identification
of a continuous field. No symmetry of the candidate is assumed.
-/

open Filter Topology Set MeasureTheory KSZ.Model
noncomputable section
namespace KSZ.Unconditional

private theorem between {a b : ℝ} (h : a < b) :
    ∃ q : ℕ → ℚ, (∀ n, a < (q n : ℝ) ∧ (q n : ℝ) < b) ∧
      Tendsto (fun n => (q n : ℝ)) atTop (𝓝 b) := by
  obtain ⟨p,hp,hl⟩ := lowerApprox b
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hl.eventually_const_lt h)
  exact ⟨fun n => p (n+N), fun n => ⟨hN _ (Nat.le_add_left _ _),hp _⟩,
    hl.comp (tendsto_add_atTop_nat N)⟩

variable {K : Kernel}

private theorem near_rational (hu : UpperAtCuts K)
    {s u t : ℚ} (hs : (s:ℝ) < u) (ht : (u:ℝ) < t) (x y : ℚ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ z : ℝ, atPair (hs.trans ht) K x y - ε ≤ atPair hs K x z + atPair ht K z y := by
  have h₁ : atPair (hs.trans ht) K x y ≤
      ⨆ z : ℝ, atPair hs K x z + atPair ht K z y :=
    hu ⟨s,u,hs⟩ ⟨u,t,ht⟩ ⟨s,t,hs.trans ht⟩ rfl rfl rfl x y
  by_contra! hg
  have h₂ : (⨆ z : ℝ, atPair hs K x z + atPair ht K z y) ≤ atPair (hs.trans ht) K x y - ε :=
    ciSup_le fun z => (hg z).le
  linarith only [h₁,h₂,he]

theorem all_cuts (h : Super K) (hm : Planar K) (hw : Walls K) (hu : UpperAtCuts K)
    {s u t : ℝ} (hs : s < u) (ht : u < t) (x y : ℝ) :
    IsGreatest (range fun z => atPair hs K x z + atPair ht K z y)
      (atPair (hs.trans ht) K x y) := by
  refine ⟨?_,?_⟩
  · obtain ⟨a,ha⟩ := exists_rat_lt s
    obtain ⟨b,hb⟩ := exists_rat_gt t
    let p : Times := ⟨a,b,ha.trans ((hs.trans ht).trans hb)⟩
    obtain ⟨S,hS,ls⟩ := between ha
    obtain ⟨U,hU,lu⟩ := between hs
    obtain ⟨T,hT,lt⟩ := between ht
    obtain ⟨X,_,lx⟩ := lowerApprox x
    obtain ⟨Y,_,ly⟩ := lowerApprox y
    have hl (n : ℕ) : (S n : ℝ) < U n := (hS n).2.trans (hU n).1
    have hr (n : ℕ) : (U n : ℝ) < T n := (hU n).2.trans (hT n).1
    let ε (n : ℕ) := 1 / ((n:ℝ) + 1)
    have he : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    choose Z hz using fun n => near_rational hu (hl n) (hr n) (X n) (Y n)
      (show 0 < ε n by unfold ε; positivity)
    obtain ⟨l,r,hz'⟩ := confine (p := p) h hm hw ha hs ht hb
      (fun n => (hS n).1) hl hr (fun n => (hT n).2.trans hb) ls lu lt lx ly he hz
    obtain ⟨z,_,φ,hφ,hlim⟩ := isCompact_Icc.tendsto_subseq' hz'.frequently
    have hφ' := hφ.tendsto_atTop
    have left := value_lim K hs (fun n => hl (φ n)) (ls.comp hφ') (lu.comp hφ')
      (lx.comp hφ') hlim
    have right := value_lim K ht (fun n => hr (φ n)) (lu.comp hφ') (lt.comp hφ')
      hlim (ly.comp hφ')
    have whole := ((value_lim K (hs.trans ht) (fun n => (hl n).trans (hr n))
      ls lt lx ly).sub he).comp hφ'
    rw [sub_zero] at whole
    exact ⟨z, le_antisymm (h hs ht x z y) (le_of_tendsto_of_tendsto whole (left.add right)
      (.of_forall fun n => hz (φ n)))⟩
  · rintro _ ⟨z,rfl⟩
    exact h hs ht x z y

theorem composition {b : Boundary} {r : Rule} {e : Environment} {μ : Law} {φ : ℕ → ℕ}
    (pc : b.PC r) (sharp : VertexSharp r (b.pcScales pc) e) (hφ : StrictMono φ)
    (hl : Tendsto (laws r (b.pcScales pc) e ∘ φ) atTop (𝓝 μ)) :
    Work.REF01.RealComposition μ := by
  have hw := walls_of_tail (translationInvariant _ _ _ hφ hl) (sharp.interpolate.squareTail hφ hl)
  filter_upwards [super_limit pc hφ hl,planar_limit pc hφ hl,hw,upperAtCuts pc sharp hφ hl]
    with K h hm hw' hu s u t hs ht x y
  exact all_cuts h hm hw' hu hs ht x y

end KSZ.Unconditional

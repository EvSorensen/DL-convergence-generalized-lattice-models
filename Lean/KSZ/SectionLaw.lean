import KSZ.BarrierOrbit
import KSZ.Characterization
import KSZ.Translate

/-!
# Composition in law from independent rational slabs

The later slab is the first coordinate of the independent pair, as
required for transposed evolution. Continuity replaces each spatial
supremum by a countable one. Superadditivity supplies the upper bound
on the range of the summands without any parabolic estimate.
-/

open MeasureTheory ProbabilityTheory Filter
noncomputable section
namespace KSZ

/-- Only the upper variational inequality at rational times and rational
external sites. The intermediate spatial coordinate is unrestricted. -/
def UpperAtCuts (K : Kernel) : Prop :=
  ∀ (p q r : Times), p.t = q.s → r.s = p.s → r.t = q.t →
    ∀ x y : ℚ, r.sectionAt K x y ≤ ⨆ z : ℝ, p.sectionAt K x z + q.sectionAt K z y

namespace SectionLaw

def array (p : Times) (K : Kernel) : SectionArray := fun z => p.sectionAt K z.1 z.2

def compose (w : SectionArray × SectionArray) : SectionArray :=
  fun z => ⨆ a : ℚ, w.2 (z.1,a) + w.1 (a,z.2)

theorem array_meas (p : Times) : Measurable (array p) := by
  apply Measurable.of_eval
  intro z
  exact ContinuousMap.measurable_eval (⟨((p.s,(z.1:ℝ)),(p.t,(z.2:ℝ))),p.lt⟩ : Domain)

theorem compose_meas : Measurable compose := by
  apply Measurable.of_eval
  intro z
  exact Measurable.iSup fun a : ℚ =>
    ((measurable_pi_apply (z.1,a)).comp measurable_snd).add
      ((measurable_pi_apply (a,z.2)).comp measurable_fst)

theorem zero_meas {t : ℝ} (ht : 0 < t) : Measurable (sectionArray ht) := by
  apply Measurable.of_eval
  intro z
  exact ContinuousMap.measurable_eval (⟨((0,(z.1:ℝ)),(t,(z.2:ℝ))),ht⟩ : Domain)

theorem product_eq {u δ : ℝ} (hu : 0 < u) (hδ : 0 < δ) :
    productArray hu hδ = compose ∘ Prod.map (sectionArray hu) (sectionArray hδ) := by
  funext w z
  apply sup_rational
  apply Continuous.add
  · apply w.2.continuous.comp
    exact (continuous_const.prodMk (continuous_const.prodMk continuous_id)).subtype_mk _
  · apply w.1.continuous.comp
    exact ((continuous_const.prodMk continuous_id).prodMk continuous_const).subtype_mk _

theorem variational {K : Kernel} (hl : SuperadditiveAtCuts K) (hv : UpperAtCuts K)
    (p q r : Times) (hp : p.t = q.s) (hs : r.s = p.s) (ht : r.t = q.t) :
    compose (array q K, array p K) = array r K := by
  funext z
  apply le_antisymm
  · exact ciSup_le fun a => hl _ _ _ hp hs ht z.1 a z.2
  · refine (hv _ _ _ hp hs ht z.1 z.2).trans_eq (sup_rational ?_)
    exact ((p.continuous K).comp (continuous_const.prodMk continuous_id)).add
      ((q.continuous K).comp (continuous_id.prodMk continuous_const))

variable {μ : Law}

theorem pair_law (hi : SlabIndependent μ) (p q : Times) (hp : p.t = q.s) :
    (μ : Measure Kernel).map (fun K => (array q K, array p K)) =
      ((μ : Measure Kernel).map (array q)).prod ((μ : Measure Kernel).map (array p)) := by
  let f : Fin 2 → Times := fun i => if i = 0 then q else p
  have hsep : ∀ i j, i ≠ j → (f i).t ≤ (f j).s ∨ (f j).t ≤ (f i).s := by
    simp [Fin.forall_fin_two,f,hp]
  have hind : IndepFun (array q) (array p) (μ : Measure Kernel) :=
    (hi 2 f hsep).indepFun (show (0 : Fin 2) ≠ 1 by decide)
  exact hind.map_prod_eq_prod_map_map (array_meas _).aemeasurable (array_meas _).aemeasurable

theorem marginal (ht : TranslationInvariant μ) (p : Times) {u : ℝ} (hu : 0 < u)
    (he : (p.t:ℝ) = u + p.s) :
    (μ : Measure Kernel).map (array p) = (μ : Measure Kernel).map (sectionArray hu) := by
  have h : array p = sectionArray hu ∘ translate ((p.s:ℝ),0) := by
    funext K z
    change K _ = K (moveBy ((p.s:ℝ),0) ⟨((0,(z.1:ℝ)),(u,(z.2:ℝ))),hu⟩)
    apply congrArg K
    apply Subtype.ext
    simp [moveBy,he]
  rw [h, ← Measure.map_map (zero_meas hu) (translate_meas _),ht]

end SectionLaw

open SectionLaw

/-- Independence provides the joint law of the two arrays. Time
translation identifies their marginals. The two cut inequalities then
identify the image of this joint law under countable max-plus composition. -/
theorem sectionSemigroup {μ : Law} (ht : TranslationInvariant μ) (hi : SlabIndependent μ)
    (hl : ∀ᵐ K ∂(μ : Measure Kernel), SuperadditiveAtCuts K)
    (hv : ∀ᵐ K ∂(μ : Measure Kernel), UpperAtCuts K) : SectionSemigroup μ := by
  rintro _ _ hu hδ ⟨a,rfl⟩ ⟨b,rfl⟩
  let p : Times := ⟨0,b,by rwa [Rat.cast_zero]⟩
  let q : Times := ⟨b,a+b,by rw [Rat.cast_add]; linarith⟩
  let r : Times := ⟨0,a+b,by rw [Rat.cast_zero,Rat.cast_add]; exact add_pos hu hδ⟩
  have hp := marginal ht p hδ (by simp [p])
  have hq := marginal ht q hu (by simp [q])
  have hr := marginal ht r (add_pos hu hδ) (by simp [r])
  rw [product_eq, ← Measure.map_map compose_meas ((zero_meas hu).prodMap (zero_meas hδ)),
    ← Measure.map_prod_map _ _ (zero_meas hu) (zero_meas hδ),
    ← hp, ← hq, ← hr, ← pair_law hi p q rfl,
    Measure.map_map compose_meas ((array_meas q).prodMk (array_meas p))]
  apply Measure.map_congr
  filter_upwards [hl,hv] with K hlK hvK
  exact variational hlK hvK p q r rfl rfl rfl

end KSZ


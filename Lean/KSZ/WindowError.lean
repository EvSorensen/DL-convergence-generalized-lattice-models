import KSZ.WindowGood

/-!
# Discarding bad samples by Cauchy–Schwarz

The envelope at zero controls the true length and the pin cutoff
controls the finite test. Only one second moment is needed.
-/
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace KSZ.Window
variable {W : ProfileLaw} {σ : ProbabilityMeasure ℝ} {μ : Law} {δ : ℝ}
variable (d : Window W σ) (t : Trial W μ δ)

def envelope (p : WindowSample) : ℝ :=
  |p.1.1 0| + |p.1.2 0| + |p.2.1.1 0| + |t.Y p.2.1 0| + |p.2.2| + 2*d.radius

theorem envelope_pos (p : WindowSample) : 0 ≤ d.envelope t p := by
  have hr := d.rpos
  unfold envelope
  positivity

theorem full_bound (p : WindowSample) : full t p + 2*d.radius ≤ d.envelope t p :=
  add_le_add (Passes.bound (mem_univ _)) le_rfl

/-- The exceptional set is allowed to contain any sample. No independence
of the good event and observations inside it is assumed. -/
structure ErrorControl (ε : ℝ) where
  E : Set WindowSample
  meas : MeasurableSet E
  good : ∀ p ∉ E, d.Good t p
  moment : MemLp (d.envelope t) (ENNReal.ofReal 2) (d.law μ)
  small : (∫ p, (d.envelope t p) ^ (2:ℝ) ∂d.law μ) ^ (1/2:ℝ) *
    ((d.law μ).real E) ^ (1/2:ℝ) ≤ ε

namespace ErrorControl
variable {d t} {ε : ℝ} (h : d.ErrorControl t ε)

def loss := h.E.indicator (d.envelope t)
def budget (p : WindowSample) := d.total t p + h.loss p

theorem loss_pos (p : WindowSample) : 0 ≤ h.loss p :=
  indicator_nonneg (fun x _ => d.envelope_pos t x) p

theorem loss_integrable : Integrable h.loss (d.law μ) :=
  (h.moment.integrable (by norm_num)).indicator h.meas

theorem budget_integrable : Integrable h.budget (d.law μ) :=
  (d.total_integrable t).add h.loss_integrable

include h in
theorem full_integrable : Integrable (full t) (d.law μ) := by
  have hm : Measurable (full t) :=
    Passes.measurable_length univ measurable_fst.fst measurable_fst.snd
      measurable_snd.fst.fst (t.meas.comp measurable_snd.fst) measurable_snd.snd
  apply (h.moment.integrable (by norm_num)).mono' hm.aestronglyMeasurable
  filter_upwards with p
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ full t p from Passes.nonneg)]
  linarith [d.full_bound t p,d.rpos]

theorem loss_le : (∫ p, h.loss p ∂d.law μ) ≤ ε := by
  let g := h.E.indicator (fun _ => (1:ℝ))
  have hc : Real.HolderConjugate 2 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hg : 0 ≤ᵐ[d.law μ] g :=
    ae_of_all _ fun p => indicator_nonneg (fun _ _ => zero_le_one) p
  have hf : 0 ≤ᵐ[d.law μ] d.envelope t := ae_of_all _ (d.envelope_pos t)
  have hi := integral_mul_le_Lp_mul_Lq_of_nonneg hc hf hg h.moment
    ((memLp_const 1).indicator h.meas.nullMeasurableSet)
  have he : (fun p => d.envelope t p * g p) = h.loss := by
    funext p
    by_cases hp : p ∈ h.E <;> simp [g,loss,hp]
  have hp : (fun p => (g p) ^ (2:ℝ)) = g := by
    funext p
    by_cases hp : p ∈ h.E <;> simp [g,hp]
  have ha : (∫ p, g p ∂d.law μ) = (d.law μ).real h.E := integral_indicator_one h.meas
  rw [he,hp,ha] at hi
  exact hi.trans h.small

theorem budget_le : (∫ p, h.budget p ∂d.law μ) ≤ (∑ i, (d.data t i).cost) + ε := by
  unfold budget
  rw [integral_add (d.total_integrable t) h.loss_integrable,d.total_cost]
  exact add_le_add le_rfl h.loss_le

theorem near (p : WindowSample) (hn : ¬ d.separated p.1.1 p.1.2 p.2.2) :
    full t p ≤ h.budget p := by
  by_cases hp : p ∈ h.E
  · unfold budget loss
    rw [indicator_of_mem hp]
    linarith [d.full_bound t p,d.rpos,d.total_nonneg t p]
  · exact ((h.good p hp).contact hn).trans (le_add_of_nonneg_right (h.loss_pos p))

theorem grid (p : WindowSample) :
    |full t p - d.clipped t (d.mesh p.1.2) p.1.1 p.1.2 p.2.2 p.2.1| ≤
      h.budget p + 4*d.fine := by
  have hp := d.total_nonneg t p
  by_cases he : p ∈ h.E
  · unfold budget loss
    rw [indicator_of_mem he,abs_le]
    have hb := d.clipped_bound t (d.mesh p.1.2) p.1.1 p.1.2 p.2.2 p.2.1
    have hn : 0 ≤ full t p := Passes.nonneg
    constructor <;> linarith [hb.1,hb.2,d.full_bound t p,d.fpos,d.rpos]
  · exact (h.good p he).mesh_bound.trans (le_add_of_nonneg_left (add_nonneg hp (h.loss_pos p)))

end ErrorControl
end KSZ.Window

import KSZ.PinIntegral
import KSZ.WindowFamily

/-!
# Reducing the infinite tests to separated finite tests

Only the two barriers and the independent shift determine whether to
use the finite test. The error on the complement is charged to an
actual cell or to a bad sample. No regularity estimate on U is used.
-/
open MeasureTheory Set Filter
noncomputable section
namespace KSZ.Window

variable {W : ProfileLaw} {σ : ProbabilityMeasure ℝ} {μ ν : Law} {δ : ℝ}

def varies (S : Set ℝ) (f : Profile) (r ε : ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, |x-y| ≤ r → |f x - f y| ≤ ε

variable (d : Window W σ)

def separated (L U : Profile) (s : ℝ) : Prop :=
  varies d.P.J L d.step d.η ∧
  ∀ x ∈ d.P.J, L x + s + 10*d.η ≤ U x

structure Good (t : Trial W μ δ) (p : WindowSample) : Prop where
  lower : varies d.P.J p.1.1 d.step d.η
  input : varies d.P.J p.2.1.1 d.step d.η
  change : ∀ z ∈ d.P.D, p.2.1.1 z - t.Y p.2.1 z ≤ d.η
  nearL : varies d.P.J p.1.1 d.Q.w d.fine
  nearB : varies d.P.J p.2.1.1 d.Q.w d.fine
  nearY : varies d.P.J (t.Y p.2.1) d.Q.w d.fine
  localize : passes d.P.J p.1.1 p.1.2 p.2.1.1 (t.Y p.2.1) p.2.2 ⊆
    passes univ p.1.1 p.1.2 p.2.1.1 (t.Y p.2.1) p.2.2
  box : ∀ c ∈ passes {0} p.1.1 p.1.2 p.2.1.1 (t.Y p.2.1) p.2.2,
    |c + p.2.1.1 d.pin| ≤ d.radius

variable {d} {t : Trial W μ δ} {p : WindowSample}

theorem Good.contact (h : d.Good t p) (hn : ¬ d.separated p.1.1 p.1.2 p.2.2) :
    full t p ≤ d.total t p := by
  have hz : ¬ ∀ x ∈ d.P.J, p.1.1 x + p.2.2 + 10*d.η ≤ p.1.2 x :=
    fun hs => hn ⟨h.lower,hs⟩
  push Not at hz
  obtain ⟨z,hz,hgap⟩ := hz
  obtain ⟨i,hi⟩ := d.P.cover hz
  have hxi := d.P.center_mem i
  have hx := d.P.subset i hxi
  have hyi := d.select_mem t i p.1.2
  have hy := d.P.subset i hyi
  have hxy := (d.P.close i hxi hyi).trans d.rough
  have hzx := (d.P.close i hi hxi).trans d.rough
  have hL := (abs_le.mp (h.lower _ hx _ hy hxy)).2
  have hB := (abs_le.mp (h.input _ hx _ hy hxy)).2
  have hZ := (abs_le.mp (h.lower _ hz _ hx hzx)).2
  have hmin := (leftmost_spec (d.P.ordered i) p.1.2).2 z hi
  refine le_trans ?_ (d.charge_le_total t p i)
  unfold full pinLength charge CellData.mass Continuum.windowMass Cell.mass
  apply measureReal_mono
  · intro c hc
    exact ⟨fun a => hc a (mem_univ _),fun a => h.change _ a.property,
      hL,hB,⟨z,d.P.inner hz⟩,hmin,hZ,by change p.1.2 z - (p.1.1 z + p.2.2) < 10*d.η; linarith⟩
  · apply ne_of_lt
    refine lt_of_le_of_lt (measure_mono (t := Icc
      (p.1.1 (d.P.center i) + p.2.2 - p.2.1.1 (d.P.center i))
      (p.1.1 (d.P.center i) + p.2.2 - p.2.1.1 (d.P.center i) + 13*d.η))
      ?_) measure_Icc_lt_top
    intro c hc
    exact (Cell.necessary hc).2.1

variable (d) (t)

def mesh (U : Profile) : Set ℝ := ↑(d.Q.net U)

theorem mesh_zero (U : Profile) : 0 ∈ d.mesh U := d.Q.net_zero U

theorem mesh_sub (U : Profile) : d.mesh U ⊆ d.P.J := by
  rw [d.same]
  exact d.Q.net_sub U (d.same ▸ d.zero)

variable {d t}

theorem Good.mesh_bound (h : d.Good t p) :
    |full t p - d.clipped t (d.mesh p.1.2) p.1.1 p.1.2 p.2.2 p.2.1| ≤ 4*d.fine := by
  have he := Set.Subset.antisymm h.localize (Passes.mono (subset_univ _))
  rw [d.clipped_eq _ _ _ _ _ _ (d.mesh_zero _) h.box]
  unfold full
  change |volume.real _ - _| ≤ _
  rw [← he]
  apply Passes.discretize d.fpos (d.mesh_zero _) (d.mesh_sub _)
  intro z hz
  obtain ⟨y,hy,hclose,hmin⟩ := d.Q.net_close p.1.2 (d.same ▸ hz)
  have hj := d.mesh_sub p.1.2 hy
  exact ⟨y,hy,hmin,(abs_le.mp (h.nearL z hz y hj hclose)).2,
    (abs_le.mp (h.nearB y hj z hz ((abs_sub_comm _ _).trans_le hclose))).2,
    (abs_le.mp (h.nearY z hz y hj hclose)).2⟩

end KSZ.Window

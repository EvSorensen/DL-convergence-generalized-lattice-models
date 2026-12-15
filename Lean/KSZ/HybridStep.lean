import KSZ.HybridBridge
import KSZ.WindowValue

/-!
# Consecutive values of the barrier integral

Both short-time laws use exactly the same pair of barrier laws.
The argument with the reference action is the only one that requires
detailed balance.
-/

open MeasureTheory
noncomputable section
namespace KSZ.Test
open Bridge

variable {W : ProfileLaw} {μ ν : Law} {σ : ProbabilityMeasure ℝ} {m j : ℕ} {a b e : ℝ}
variable (D : Test W) (A : BarrierOrbit D.L ν) (B : BarrierOrbit D.V μ)
variable (d : Window W σ)

structure AtCut (m j : ℕ) : Prop where
  left : d.L = A.law (D.clock m j)
  right : MeasurePreserving (fun f : Profile => -f)
    (B.law (D.clock m (m^36-(j+1))) : Measure Profile) (d.U : Measure Profile)

variable {D A B d}
variable {t : Trial W μ (D.duration m)} {u : Trial W ν (D.duration m)}

theorem AtCut.first (hc : D.AtCut A B d m j) (hm : 0 < m) (hj : j < m^36)
    (hu : UpperLaw μ) (h : d.ErrorControl t a) :
    D.bridge A B σ m j = d.value t := by
  rw [d.value_eq t h hc.left hc.right]
  let k := m^36-(j+1)
  have he : D.clock m (m^36-j) = D.clock m k + D.duration m := by
    rw [← D.clock_next]
    congr 1
    omega
  obtain ⟨r,hr,hg⟩ := B.evolve (D.clock m k) (D.duration m) (D.clock_nonneg hm k)
    (D.duration_pos hm) (D.clock_rat m k) (D.duration_rat m)
  unfold bridge
  rw [he]
  apply integral_congr_ae
  filter_upwards with s
  exact (t.move d.brownian hu (D.duration_pos hm) (D.duration_rat m) r hr hg _ s).symm

theorem AtCut.next (hc : D.AtCut A B d m j) (hm : 0 < m) (hv : UpperLaw ν)
    (hb : ReferenceBalance W ν) (k : d.ErrorControl u b) :
    D.bridge A B σ m (j+1) = d.value u := by
  rw [d.value_eq u k hc.left hc.right]
  obtain ⟨r,hr,hg⟩ := A.evolve (D.clock m j) (D.duration m) (D.clock_nonneg hm j)
    (D.duration_pos hm) (D.clock_rat m j) (D.duration_rat m)
  unfold bridge
  rw [D.clock_next]
  apply integral_congr_ae
  filter_upwards with s
  refine (Bridge.swap _ _ _ d.brownian s).trans ?_
  refine (u.move d.brownian hv (D.duration_pos hm) (D.duration_rat m) r hr hg _ s).symm.trans ?_
  exact u.balance_test (hb _ (D.duration_pos hm) (D.duration_rat m) u) _ _ s

theorem AtCut.adjacent (hc : D.AtCut A B d m j) (hm : 0 < m) (hj : j < m^36)
    (hu : UpperLaw μ) (hv : UpperLaw ν) (hb : ReferenceBalance W ν)
    (sc : d.Scaled m) (hl : d.Localized m)
    (h : d.ErrorControl t a) (k : d.ErrorControl u b)
    (he : 0 ≤ e) (ht : d.FiniteTests t u e)
    (hr : (m:ℝ)^38*(a+b+8*d.fine+2*d.radius*e) ≤ 1) :
    Nonempty (Step m (D.bridge A B σ m j) (D.bridge A B σ m (j+1))) := by
  rw [hc.first hm hj hu h,hc.next hm hv hb k]
  exact ⟨(Window.measuredStep sc hl h k he ht hr).toStep (Nat.cast_nonneg _)⟩

end KSZ.Test

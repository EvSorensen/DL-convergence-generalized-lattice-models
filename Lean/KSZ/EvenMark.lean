import KSZ.SymmetricScale
import KSZ.PairMark

/-!
# From unscaled edge reversal to the scaled pair law

The reversed profiles are centered at the same two stations. Since the
two boundary means are equal, subtracting their plane commutes with
the swap after pinning. The absolute height above the plane is kept.
-/
open MeasureTheory Filter Topology
noncomputable section
namespace KSZ.Model.Stationary

attribute [local instance] diff_probability
variable {b : Boundary} {r : Rule} {e : Environment}

/-- Only the lattice identity, before centering or interpolation. -/
def LatticeBalance (b : Boundary) (r : Rule) (e : Environment) : Prop :=
  ∀ k : ℤ, ∀ m : ℕ,
    let P := (iid ℤ b.diffLaw).prod (e.law : Measure Noise)
    P.map (fun w => (w.1, shift m (increments (H r w k (2*m))), H r w k (2*m) m)) =
      P.map (fun w => (-shift m (increments (H r w k (2*m))), -w.1, H r w k (2*m) m))

private def scaledMark (c : Scales) (n m : ℕ) (z : Layer × Layer × ℝ) : PairMark :=
  ((walk c n z.1,walk c n z.2.1),
    ((z.2.2 - (c.mx * (m:ℤ) + c.my * (((2*m:ℕ):ℝ) - (m:ℤ)))) / vertical c n : ℝ))

private theorem scaledMark_meas (c : Scales) (n m : ℕ) :
    Measurable (scaledMark c n m) :=
  (((walk_meas c n).comp measurable_fst).prodMk
    ((walk_meas c n).comp measurable_snd.fst)).prodMk
      ((measurable_snd.snd.sub measurable_const).div_const _).coe_real_ereal

private theorem H_coordinate (r : Rule) (k : ℤ) (t : ℕ) (i : ℤ) :
    Measurable (fun w => H r w k t i) := by
  induction t generalizing i with
  | zero =>
    simp only [H_zero]
    exact (pinned_eval_meas _).comp measurable_fst
  | succ t ih =>
    simp only [H_step,increments]
    exact (ih _).add (r.hθ.comp (((measurable_pi_apply _).comp measurable_snd).prodMk
      ((ih _).sub (ih _))))

theorem LatticeBalance.aligned_mark (hb : LatticeBalance b r e) (h : b.PC r)
    (hs : b.μ = b.ν) (p : Times) (hp : p.s = 0) (i : ℕ) :
    let n := aligned p.t i
    let J := (sourceLaw b e).map (markedPair r (b.pcScales h) p n)
    J.map exchange = J := by
  intro n J
  let c := b.pcScales h
  let k := rk n p.s
  let m := halfCount p.t i
  have ht := p.lt
  rw [hp,Rat.cast_zero] at ht
  have hk : k = 0 := by simp [k,hp,rk]
  have htime : (rk n p.t - rk n p.s).toNat = 2*m := by
    rw [show rk n p.s = 0 from hk,sub_zero,even_layer _ ht.le]
    exact Int.toNat_natCast (2*m)
  have hpos : ri c n p.t 0 = (m:ℤ) := aligned_station (symmetric_velocity h hs) p.t ht.le i
  let B := fun w => shift m (increments (H r w k (2*m)))
  let Z := fun w => H r w k (2*m) m
  let X := fun w : Layer × Noise => (w.1,B w,Z w)
  let Y := fun w : Layer × Noise => (-B w,-w.1,Z w)
  have hm : Measurable B := Measurable.of_eval fun j =>
    (H_coordinate r k (2*m) ((m:ℤ)+j)).sub (H_coordinate r k (2*m) ((m:ℤ)+j-1))
  have hz : Measurable Z := H_coordinate _ _ _ _
  have hx : Measurable X := measurable_fst.prodMk (hm.prodMk hz)
  have hy : Measurable Y := hm.neg.prodMk (measurable_fst.neg.prodMk hz)
  have hXY : (sourceLaw b e : Measure (Layer × Noise)).map X =
      (sourceLaw b e : Measure (Layer × Noise)).map Y := hb k m
  have eq : markedPair r c p n = scaledMark c n m ∘ X := by
    funext w
    unfold markedPair evolved pin
    dsimp only
    rw [htime,hpos]
    rfl
  have he : exchange ∘ markedPair r c p n = scaledMark c n m ∘ Y := by
    rw [eq]
    funext w
    simp only [Function.comp_apply,X,Y,scaledMark,exchange]
    rw [walk_neg (c := c) (symmetric_mean h hs),walk_neg (c := c) (symmetric_mean h hs)]
  apply Subtype.ext
  change ((sourceLaw b e : Measure (Layer × Noise)).map (markedPair r c p n)).map exchange =
    (sourceLaw b e : Measure (Layer × Noise)).map (markedPair r c p n)
  rw [Measure.map_map exchange_cont.measurable (markedPair_meas _ _ _ _),he,eq,
    ← Measure.map_map (scaledMark_meas c n m) hy,← Measure.map_map (scaledMark_meas c n m) hx,hXY]

end KSZ.Model.Stationary

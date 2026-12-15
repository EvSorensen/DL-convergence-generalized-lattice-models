import KSZ.WalkForward

/-!
# Profiles marked by the actual height above the centering plane

The pin is a signed real number. Its embedding in the compact extended
real line lets us pass to a joint limit before the localization argument
rules out both infinite endpoints.
-/

open MeasureTheory
noncomputable section
namespace KSZ.Model.Stationary

def pin (r : Rule) (c : Scales) (p : Times) (n : ℕ) (w : Layer × Noise) : ℝ :=
  let k := rk n p.s
  let t := (rk n p.t - k).toNat
  scaled c n t (H r w k t) (ri c n p.t 0)

def markedPair (r : Rule) (c : Scales) (p : Times) (n : ℕ) (w : Layer × Noise) :
    (Profile × Profile) × EReal :=
  ((walk c n w.1, evolved r c p n w), (pin r c p n w : EReal))

def trialPair {W : ProfileLaw} {μ : Law} {δ : ℝ} (T : Trial W μ δ) (a : LocalSample) :
    (Profile × Profile) × EReal :=
  ((a.1,T.centered a), (T.Y a 0 : EReal))

private theorem height_eval_meas (r : Rule) (k : ℤ) (t : ℕ) (i : ℤ) :
    Measurable (fun w => H r w k t i) := by
  induction t generalizing i with
  | zero =>
    simp only [H_zero]
    exact (pinned_eval_meas _).comp measurable_fst
  | succ t ih =>
    simp only [H_step,increments]
    exact (ih _).add (r.hθ.comp (((measurable_pi_apply _).comp measurable_snd).prodMk
      ((ih _).sub (ih _))))

theorem pin_meas (r : Rule) (c : Scales) (p : Times) (n : ℕ) :
    Measurable (pin r c p n) := by
  unfold pin scaled
  exact ((height_eval_meas _ _ _ _).sub measurable_const).div_const _

theorem evolved_meas (r : Rule) (c : Scales) (p : Times) (n : ℕ) :
    Measurable (evolved r c p n) := by
  apply (walk_meas c n).comp
  apply Measurable.of_eval
  intro i
  exact (height_eval_meas r _ _ _).sub (height_eval_meas r _ _ _)

theorem markedPair_meas (r : Rule) (c : Scales) (p : Times) (n : ℕ) :
    Measurable (markedPair r c p n) :=
  (((walk_meas c n).comp measurable_fst).prodMk (evolved_meas r c p n)).prodMk
    (pin_meas r c p n).coe_real_ereal

theorem trialPair_meas {W : ProfileLaw} {μ : Law} {δ : ℝ} (T : Trial W μ δ) :
    Measurable (trialPair T) :=
  (measurable_fst.prodMk T.centered_meas).prodMk
    ((ContinuousMap.measurable_eval 0).comp T.meas).coe_real_ereal

end KSZ.Model.Stationary


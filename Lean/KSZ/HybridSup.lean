import KSZ.ProfileGrowth

/-!
# A countable variational formula for two consecutive kernels

Uniform lower bounds on the joint objective pass through both suprema.
For the reverse bound each individual triple is admissible. Only the
joint objective needs to be continuous to restrict the infimum to rationals.
-/

open Set
noncomputable section
namespace KSZ

def objective (f : ℝ → ℝ) (L K : ℝ → ℝ → ℝ) (V : ℝ → ℝ) (x z y : ℝ) : ℝ :=
  -V y - (f x + L x z + K z y)

theorem hybrid_sup {f : ℝ → ℝ} {L K : ℝ → ℝ → ℝ} {V : ℝ → ℝ}
    (hf : Continuous f) (hL : Continuous (Function.uncurry L))
    (hK : Continuous (Function.uncurry K)) (hV : Continuous V)
    (hb : ∀ z, BddAbove (range fun x => f x + L x z))
    (hm : ∃ m : ℝ, ∀ x z y, m ≤ objective f L K V x z y) :
    (∀ y, BddAbove (range fun z => profileOut L f z + K z y)) ∧
    BddBelow (range fun y => -V y - profileOut K (profileOut L f) y) ∧
    (⨅ y : ℝ, -V y - profileOut K (profileOut L f) y) =
      (⨅ p : ℚ × ℚ × ℚ, objective f L K V p.1 p.2.1 p.2.2) ∧
    (⨅ y : ℝ, -V y - profileOut K (profileOut L f) y) ≤ objective f L K V 0 0 0 := by
  obtain ⟨m, hmin⟩ := hm
  let G := fun y => -V y - profileOut K (profileOut L f) y
  let F := fun p : ℝ × ℝ × ℝ => objective f L K V p.1 p.2.1 p.2.2
  let Q := fun p : ℚ × ℚ × ℚ => objective f L K V p.1 p.2.1 p.2.2
  have hfirst (c : ℝ) (hc : ∀ x z y, c ≤ objective f L K V x z y) (z y : ℝ) :
      profileOut L f z + K z y ≤ -V y - c := by
    apply (le_sub_iff_add_le.mpr ?_ : _ ≤ -V y - c)
    have hs : profileOut L f z ≤ -V y - c - K z y := by
      apply ciSup_le
      intro x
      have hx := hc x z y
      unfold objective at hx
      linarith
    linarith
  have hsecond (c : ℝ) (hc : ∀ x z y, c ≤ objective f L K V x z y) (y : ℝ) :
      c ≤ G y := by
    have hs : profileOut K (profileOut L f) y ≤ -V y - c :=
      ciSup_le fun z => hfirst c hc z y
    unfold G
    linarith
  have hu (y : ℝ) : BddAbove (range fun z => profileOut L f z + K z y) := by
    refine ⟨-V y - m, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hfirst m hmin z y
  have hlo : BddBelow (range G) := by
    refine ⟨m, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact hsecond m hmin y
  have hpoint (x z y : ℝ) : (⨅ t, G t) ≤ objective f L K V x z y := by
    refine (ciInf_le hlo y).trans ?_
    have hx : f x + L x z ≤ profileOut L f z := le_ciSup (hb z) x
    have hz : profileOut L f z + K z y ≤ profileOut K (profileOut L f) y := le_ciSup (hu y) z
    unfold G objective
    linarith
  refine ⟨hu, hlo, le_antisymm (le_ciInf fun p => hpoint p.1 p.2.1 p.2.2) ?_, hpoint 0 0 0⟩
  have hQ : BddBelow (range Q) := by
    refine ⟨m, ?_⟩
    rintro _ ⟨p, rfl⟩
    exact hmin p.1 p.2.1 p.2.2
  have hF : Continuous F :=
    (hV.comp continuous_snd.snd).neg.sub
      (((hf.comp continuous_fst).add (hL.comp (continuous_fst.prodMk continuous_snd.fst))).add
        (hK.comp continuous_snd))
  have hd : DenseRange (fun q : ℚ => (q:ℝ)) := Rat.denseRange_cast
  refine le_ciInf (hsecond (⨅ p, Q p) ?_)
  intro x z y
  exact (hd.prodMap (hd.prodMap hd)).induction_on (p := fun r => (⨅ p, Q p) ≤ F r)
    (x, z, y) (isClosed_le continuous_const hF) (ciInf_le hQ)

end KSZ

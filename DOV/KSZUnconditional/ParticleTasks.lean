import KSZUnconditional.Encoding
import KPZDirectedLandscape.TASEP.Config.Attempt
import Mathlib.Order.Fin.Basic
import Mathlib.Data.Int.Interval

/-!
# The partially ordered tasks for a finite particle system

The row of a particle is its zero-based label j. Its column is its
position plus j, so the columns are nonincreasing down the rows. The
tasks needed to reach several targets form the region weakly below
some target and strictly ahead of the initial column in that row.
-/

open scoped Classical
noncomputable section
namespace KSZ.Unconditional.Particles

open KPZDirectedLandscape.TASEP

variable {N : ℕ}

def col (y : Config (N+1)) (j : Fin (N+1)) : ℤ := y.val j + j.val

theorem col_anti (y : Config (N+1)) : Antitone (col y) := by
  apply Fin.antitone_iff_succ_le.mpr
  intro j
  have h := y.property (show j.castSucc < j.succ from Fin.castSucc_lt_succ)
  simp only [col,Fin.val_succ,Fin.val_castSucc]
  omega

def tasks (Q : Finset (ℤ × ℤ)) (y : Config (N+1)) : Finset (ℤ × ℤ) :=
  Q.biUnion fun q => Finset.univ.biUnion fun j : Fin (N+1) =>
    if (j.val : ℤ) ≤ q.2 then (Finset.Ioc (col y j) q.1).image fun i => (i,(j.val : ℤ))
    else ∅

theorem mem_tasks {Q : Finset (ℤ × ℤ)} {y : Config (N+1)} {p : ℤ × ℤ} :
    p ∈ tasks Q y ↔ (∃ j, p.2 = ((j : Fin (N+1)).val : ℤ) ∧ col y j < p.1) ∧
      ∃ q ∈ Q, p ≤ q := by
  unfold tasks
  constructor
  · intro hp
    obtain ⟨q,hq,hp⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨j,_,hp⟩ := Finset.mem_biUnion.mp hp
    split at hp
    next hj =>
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨h₁,h₂⟩ := Finset.mem_Ioc.mp hi
      exact ⟨⟨j,rfl,h₁⟩,q,hq,h₂,hj⟩
    next => simp at hp
  · rintro ⟨⟨j,hj,hc⟩,q,hq,hp⟩
    refine Finset.mem_biUnion.mpr ⟨q,hq,Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,?_⟩⟩
    rw [ite_eq_left (hj.symm.trans_le hp.2)]
    exact Finset.mem_image.mpr ⟨p.1,Finset.mem_Ioc.mpr ⟨hc,hp.1⟩,Prod.ext rfl hj.symm⟩

def clock (y : Config (N+1)) (j : Fin (N+1)) : ℤ × ℤ :=
  (col (attempt y j) j, j.val)

theorem clock_inj (y : Config (N+1)) : Function.Injective (clock y) := by
  intro i j h
  have e : (i.val : ℤ) = j.val := congrArg Prod.snd h
  exact Fin.ext (by exact_mod_cast e)

private theorem col_other (y : Config (N+1)) {i j : Fin (N+1)} (h : i ≠ j) :
    col (attempt y j) i = col y i := by
  unfold col attempt
  dsimp only
  split <;> simp [h]

private theorem col_step (y : Config (N+1)) (j : Fin (N+1)) :
    col (attempt y j) j = col y j ∨ col (attempt y j) j = col y j + 1 := by
  unfold col attempt
  dsimp only
  split
  · right
    simp [add_right_comm]
  · exact Or.inl rfl

private theorem next (Q : Finset (ℤ × ℤ)) (y : Config (N+1)) (j : Fin (N+1)) :
    tasks Q (attempt y j) = (tasks Q y).erase (clock y j) := by
  ext p
  rw [Finset.mem_erase,mem_tasks,mem_tasks]
  constructor
  · rintro ⟨⟨k,hk,hc⟩,hq⟩
    have h : col y k < p.1 := by
      by_cases he : k = j
      · subst k
        have := col_step y j
        omega
      · rwa [col_other y he] at hc
    refine ⟨?_,⟨k,hk,h⟩,hq⟩
    rintro rfl
    have he : j = k := Fin.ext (by exact_mod_cast (show (j.val : ℤ) = k.val from hk))
    subst k
    exact lt_irrefl _ hc
  · rintro ⟨hne,⟨k,hk,hc⟩,hq⟩
    refine ⟨⟨k,hk,?_⟩,hq⟩
    by_cases he : k = j
    · subst k
      have hn : p.1 ≠ col (attempt y j) j := fun e => hne (Prod.ext e hk)
      have := col_step y j
      omega
    · rwa [col_other y he]

private theorem ready_iff (Q : Finset (ℤ × ℤ)) (y : Config (N+1))
    (p : ℤ × ℤ) (hp : p ∈ tasks Q y) :
    Tasks.Ready (tasks Q y) p ↔ ∃ j, clock y j = p := by
  constructor
  · intro hr
    obtain ⟨⟨j,hj,hc⟩,q,hq,hpq⟩ := mem_tasks.mp hp
    have hmin : p = (col y j + 1, (j.val : ℤ)) := by
      have hle : (col y j + 1,(j.val : ℤ)) ≤ p := ⟨by dsimp; omega,hj.ge⟩
      exact hr.2 _ (mem_tasks.mpr ⟨⟨j,rfl,by dsimp; omega⟩,q,hq,hle.trans hpq⟩) hle
    have hs : (attempt y j).val j = y.val j + 1 := by
      apply (attempt_succeeds_iff y j).mpr
      intro i hi
      by_contra! h
      have hle : (p.1,(i.val : ℤ)) ≤ p := ⟨le_rfl,by dsimp; omega⟩
      have he : (p.1,(i.val : ℤ)) ∈ tasks Q y := by
        refine mem_tasks.mpr ⟨⟨i,rfl,?_⟩,q,hq,hle.trans hpq⟩
        simp only [col] at hc ⊢
        omega
      have := congrArg Prod.snd (hr.2 _ he hle)
      dsimp only at this
      omega
    refine ⟨j,?_⟩
    rw [hmin]
    simp only [clock,col,hs,add_right_comm]
  · rintro ⟨j,rfl⟩
    refine ⟨hp,?_⟩
    intro p hq hle
    obtain ⟨⟨k,hk,hc⟩,_⟩ := mem_tasks.mp hq
    have h1 : p.1 ≤ col (attempt y j) j := hle.1
    have h2 : p.2 ≤ (j.val : ℤ) := hle.2
    by_cases he : k = j
    · subst k
      have := col_step y j
      exact Prod.ext (show col (attempt y j) j = p.1 by omega) hk.symm
    have hkj : k ≤ j := by omega
    have hh := col_anti (attempt y j) hkj
    rw [col_other y he] at hh
    omega

def encoding (Q : Finset (ℤ × ℤ)) :
    Tasks.Encoding (attempt (N := N+1)) (tasks Q) where
  clock := clock
  inj := clock_inj
  active := ready_iff Q
  next y i := by
    refine (next Q y i).trans ?_
    ext p
    simp only [Finset.mem_erase]

end KSZ.Unconditional.Particles

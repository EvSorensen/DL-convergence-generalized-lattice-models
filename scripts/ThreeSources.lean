import KSZ.Work.END04

open Filter Topology KSZ KSZ.Model KSZ.Work KSZ.Work.FIN01 KSZ.Work.FIN01.Input

#print axioms LAT16.rains_ejs
example : IN01.Source := LAT16.rains_ejs

#check @END04.theorem_1_1
#print END04.Joint
#print axioms END04.theorem_1_1
#print axioms END04.Joint
#check FIN04.limit_fst
#check FIN04.limit_apply
#check Paper.pc_of_quantile
#print Boundary.TiltDomain
#print Paper.Matches
#print FIN01.Converges
#print FIN04.outputLaw
#print FIN04.limitLaw
#print IN01.Source
#print IN02.Source
#print IN03.Source
#print IN04.Source

section
variable {S : IN02.SheetLaw} (dov : IN02.Source S)
    (dv : IN03.Source (REF01.DL dov)) (dz : IN04.Source (REF01.DL dov))
    {b : Boundary} {r : Rule} (pc : b.PC r) (e : Environment)
    {γ : ℝ} (hg : Rate b r γ)
    {J : Type} [Finite J] {ι : J → Type} [∀ j, Fintype (ι j)] [∀ j, Nonempty (ι j)]
    {d : ℕ → ∀ j, Input (ι j)} {t : J → ℝ} {x a : ∀ j, ι j → ℝ}

include dv dz in
example : Tendsto (laws r (b.pcScales pc) e) atTop (𝓝 (REF01.DL dov)) :=
  (END04.theorem_1_1 dov dv dz pc e).1.2.2.1

include dv dz hg in
example (hd : Converges (b.pcScales pc) d t x a) :
    Tendsto (FIN04.outputLaw b r γ (b.pcScales pc) e t d) atTop
      (𝓝 (FIN04.limitLaw (REF01.DL dov) t x a)) :=
  (END04.theorem_1_1 dov dv dz pc e).1.2.2.2.2 hg hd

variable (s : ℝ) (hs : b.TiltDomain s)

include dv dz in
example : Tendsto (laws r ((b.tilt hs).pcScales (pc.tilt hs)) e) atTop
    (𝓝 (REF01.DL dov)) :=
  ((END04.theorem_1_1 dov dv dz pc e).2 s hs).2.2.1

include dv dz hg in
example (hd : Converges ((b.tilt hs).pcScales (pc.tilt hs)) d t x a) :
    Tendsto (FIN04.outputLaw (b.tilt hs) r γ ((b.tilt hs).pcScales (pc.tilt hs)) e t d)
      atTop (𝓝 (FIN04.limitLaw (REF01.DL dov) t x a)) :=
  ((END04.theorem_1_1 dov dv dz pc e).2 s hs).2.2.2.2 (IN01.rate_tilt hg hs) hd
end

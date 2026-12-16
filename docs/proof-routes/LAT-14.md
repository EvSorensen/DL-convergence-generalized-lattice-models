# LAT-14 · Charge only the ancestors of a cut station

Section 5, `prop:tightness`, begins by confining all the rounded
midpoints. [LAT14.confinement_pc](../../Lean/KSZ/Work/LAT14.lean)
derives confinement from PC and the permitted `IN01.Source`. It uses
LAT-11 at zero tilt for the lower one-box and separated-box estimates.
[LAT-12](LAT-12.md) supplies the simultaneous global envelope. The
specialization `envelope_pc` discharges its remaining box hypothesis.
Both statements use the original characteristic and canonical scales.

## Suggested argument for the manuscript

Write $F$ for the scaled grid score. At each rounded midpoint choose
a station maximizing the sum of the two scores. There are finitely many
feasible stations, and the cut bound ensures that the loss is at most
$e_N=O_T(\log(2+N)/N^{1/3})$.

Fix a selected station $z$. If it lies in the left subtree of the
first split $w$, use the comparison through $z$ for the left child
and combine $F(z,w)+F(w,y)\le F(z,y)$. The right subtree is symmetric.
Induction on the depth gives

$$
 F(x,y)\le F(x,z)+F(z,y)+J e_N
$$

for every interior station through depth $J$. Summing instead over all
leaves gives the original loss $(2^J-1)e_N$.

For the root lower bound, take $m=N$ and a single centered box of
width parameter $W>\max(2T,2\beta R,\varepsilon)$. The lower half
of `eq:box` gives $F(x,y)\ge -C a$ simultaneously for the whole root
window with durations at least $\varepsilon$. Thus whenever $J e_N\le1$,
the sum through $z$ is at least $-Ca-1$. The global upper envelope
bounds that same sum by a constant plus a logarithm minus a positive
quadratic in the moving position of $z$. This confines the stations
to a compact interval independent of $J$.

## Scope

`Confined.grouped` records the sharper inequality along with the compact
bound. `Control.at_depth` gives the simultaneous leaf-sum estimate with
the exceptional probability and compact radius chosen before the depth.
The confinement event itself covers every $J$ with $J e_N\le1$,
including varying depths. This does not give a varying-depth modulus.
The sharp compact estimate is still used for the subsequent control
of midpoint deviations in LAT-15.

# CMP-15 · One localization event for the lower barrier

In §6.5, the proof of `lem:regularity` derives `eq:transfer` by restricting
the starting locations, changing the drift and restoring the unrestricted
evolution. [CMP15](../../Lean/KSZ/Work/CMP15.lean) connects the existing
`LocalWeight.transfer` construction to the actual transposed barrier orbit.

## Agreement at the maximizer

Fix a center $x$ and $a\ge1$. On $[x-a,x+a]$ the actual input and the
modified input differ by a constant. Both deterministic drifts are
1-Lipschitz. For $|y-x|\le1$ and $|v-x|>a$, it suffices to have

$$
B(v)-B(y)\le k(v-x)^2,\qquad
K(y,v)+|v-y|+k(v-x)^2\le K(y,y).
$$

On this event the diagonal start $y$ beats every exterior start for
both scores, allowing ties. A maximizer of the first score on the compact
interval maximizes the second as well. The two unrestricted outputs
therefore agree in increments throughout the unit neighborhood.
The two displayed bounds cost one Brownian tail and one kernel tail.
The first absorbs the bounded density of the initial test law.
Absolute continuity of the modified input justifies using the chosen
Brownian output version after the change of law.

## Rate and scope

With $a=\log^{2/3}(1/\delta)$ the sixth norm costs
$C\exp(5a/2)$ and the error is bounded by $M\exp(-b a^2)$.
On the mesh $\delta=t/m^{36}$ these are eventually at most $\sqrt m$
and $m^{-N}$ for each fixed $N$. The choice of $N$ precedes the cut,
the center, and the realization of the orbit. At time zero
`LocalDrift.remove_increment` gives exact agreement.

The argument uses the DOV and DV inputs for the reference, two-sided
Brownian motion and domination of the initial lower profile. It uses no
candidate estimate. For the actual subdivision it suffices to treat the
rational orbit clocks. `comparison` preserves the arbitrary polynomial
margin for CMP-16 and separately supplies the exponent 24 for contacts.

A possible simplification in the manuscript is to observe that the same
two far bounds exclude exterior maximizers for both drifts up to ties.
This avoids introducing a second localization error when restoring the
unrestricted output.

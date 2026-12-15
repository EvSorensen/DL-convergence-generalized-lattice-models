# CMP-05 · Localize by comparing neighboring targets

Section 5.2 of `ksz.tex` proves `prop:forward`. In
[CMP05.lean](../../Lean/KSZ/Work/CMP05.lean), `marked_graph` extracts
a limit supported on the variational graph from every subsequence.
Uniqueness of this law gives `joint`, which proves convergence along
the chosen subsequence at each positive rational time.
`forward` gives the finite continuous variational output and its stationary
increments for every real time $h>0$ and slope $m$. The mean is handled
in CMP-06.

## An alternative to the linear envelope

The paper localizes the input maximum by combining a random linear
envelope with a global box bound. A shorter route in Lean starts with
the exact output increment law. This makes the recentered output tight
in the compact-open topology before we localize any maximizing stations.
Retain its value at the rounded origin separately in the compact extended
line. The input and field are independent, whereas the output can depend
on both.

Write $U$ for the limiting recentered output and $K(x,y)$ for the
limiting section. For a fixed $y$, choose $R$ large enough that

$$
 U(y+1)+K(R,y)-K(R,y+1)<U(y),\qquad
 U(y-1)+K(-R,y)-K(-R,y-1)<U(y).
$$

The limiting square tails give both strict inequalities. Monge comparison
with the neighboring targets rules out an approximate maximizing start
past either barrier, since the common cut error vanishes. The grid
comparison uses the original convexity rate throughout the changing
tilts. The interval of admissible differences is unchanged.

This is the argument of `walk_trapped` and `walk_limit`. It identifies
the continuous output up to its additive constant. Applying
`identified_pin` at zero recovers that constant and excludes both
infinities. Tightness already gives locally uniform subsequential limits,
so pointwise identification on one full-measure event suffices.

## Real durations without assuming scale invariance

Let $a=h^{1/3}$ and $D_h K(s,x;t,y)=a^{-1}K(hs,a^2 x;ht,a^2 y)$.
With $h_N=\lfloor Nh\rfloor/N$, the interpolated prelimit satisfies
$D_{h_N}K_N=K_{\lfloor Nh\rfloor}$ on the same noise for large $N$.
This includes the interpolation and the zero values for infeasible pairs.
Consequently the dilation of a subsequential limit is another
subsequential limit. Apply the unit result to that law at drift $am$,
then undo Brownian scaling. The proof does not identify the two laws.

## Scope and manuscript suggestion

The input is `VertexSharp` for the prelimit, used for limiting square
tails and the parabolic upper bound, plus PC, a converging subsequence
and a two-sided Brownian law. LAT-90 supplies `VertexSharp` downstream
of LAT-80. No independent assumption about the output or its pin is used. The envelope proof in
the manuscript is direct for arbitrary real times. The comparison above
is an alternative if the authors want to avoid the prelimit envelope
estimate at this step.

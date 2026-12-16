# REF-10 · Recovering a measurable hypograph from rational values

[Conclusion of Theorem 1.2](../../ksz.tex#L2150-L2174) · [Lean proof](../../Lean/KSZ/Work/REF10.lean) · [State space](../../Lean/KSZ/Work/IN04.lean#L33-L46)

`KSZ.Work.REF10.measurable_profileToState` reconstructs a measurable state from a rational profile. The manuscript tests open sets using rational points. Lean instead approximates the entire hypograph in the distance used by the Dauvergne–Zhang state space.

## The estimate

Suppose continuous profiles $F,G$ satisfy the upper growth condition and differ by at most $\delta$ on $[-R,R]$. Then `edist_stateOfCont_le` gives

$$
d_{\mathrm H}(\operatorname{compress}(\operatorname{hypo} F),
              \operatorname{compress}(\operatorname{hypo} G))
\le \max\{\delta,2e^{-R}\}.
$$

Match each hypograph point to a point at the same horizontal coordinate, lowering its height if necessary. Inside the interval, compression increases no vertical distance. Outside it, the full compressed vertical range is at most $2e^{-R}$. Interchanging the two profiles gives the reverse bound.

## Recovering the state

Interpolate the rational values linearly on $[-n,n]$ at mesh $1/(n+1)$ and extend constantly on either side. Each interpolant defines a state that depends continuously on finitely many values. On `GoodProfile`, the interpolants converge locally uniformly to the continuous extension. Fixing $R$ first and then sending $R$ to infinity in the estimate gives convergence of the compressed hypographs.

Local uniform continuity on the rationals and the upper growth condition are countable tests. This makes `GoodProfile` measurable, so a fixed zero state on its complement gives a measurable map everywhere. Each positive-duration operator uses only its own slab, even on the exceptional set. At equal times the operator returns the seed.

REF-02 gives the needed growth for the reference. Equality of the rational wedge laws transfers the good event to the candidate, simultaneously over the countable family of seeds and time intervals. This needs no separate growth assumption on the candidate.

## Suggestion for the authors

The short argument in the paper can stay. To make measurability in the chosen metric explicit, one could add the following sentence.

> Piecewise linear interpolation of rational samples on expanding intervals converges locally uniformly, hence in compressed hypograph distance by the bound $2e^{-R}$ on the vertical range outside $[-R,R]$.

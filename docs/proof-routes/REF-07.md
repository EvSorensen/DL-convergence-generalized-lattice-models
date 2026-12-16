# REF-07 · Reversing the field and transposing a section

[Manuscript §6.1, `lem:reference`](../../ksz.tex#L1517-L1544) · [Lean proof](../../Lean/KSZ/Work/REF07.lean) · [Forward equilibrium](REF-06.md)

`KSZ.Work.REF07.reversal` proves equality in law of the whole kernel under $(s,x;t,y)\mapsto(-t,-y;-s,-x)$. The theorem `reference` also gives the transposed version of (T3) for every positive duration and every real drift. The manuscript needs only the zero-drift increments. The theorem `transpose` exports that comparison interface.

## Manuscript argument

A half-turn of the exponential lattice exchanges the endpoints. The discrepancy from including a different endpoint is negligible at the height scale. The paper passes this symmetry to the limit and reflects the input and output profiles to obtain the transpose statement.

## Lean argument

**Round once.** Fix a finite list of strictly time-ordered pairs $p_i$. For each pair choose mesh vertices $p_{i,n}\to p_i$. Write $F$ for the exchange and negation of the endpoints, $M_n$ for the exponential field and $\widehat M_n$ for the field built from the rotated marks. The product law of the marks is invariant. REF-04 gives

$$
\max_i \left|\widehat M_n(Fp_{i,n})-M_n(p_{i,n})\right|
\xrightarrow{\mathbb P}0.
$$

Both terms are evaluated at exact lattice vertices. In particular $Fp_{i,n}$ is obtained by reversing the chosen sites. Rounding $Fp_i$ independently could choose neighboring sites because reflection interchanges floor and ceiling.

On any weakly convergent subsequence of exponential fields, joint continuity of evaluation at moving points gives the limiting distributions of both vectors. The vanishing error identifies those distributions. Finite evaluations generate the Borel sigma-algebra on continuous kernels, so this gives the full field symmetry in law. REF-05 identifies the DV limit. No identity between individual samples and their own reversals is asserted.

**Reflect both spatial arguments.** For $h>0$, set $\widetilde K(s,x;t,y)=K(h-t,-y;h-s,-x)$. The field symmetry and time stationarity give $\widetilde K\overset d=K$. For each sample,

$$
\widetilde K(0,-x;h,-y)=K(0,y;h,x).
$$

Consequently the transposed output with input $f$ at $y$ is the forward output in $\widetilde K$ with input $f(-\,\cdot)$ at $-y$. Reflection changes Brownian drift $m$ to $-m$ and the final reflection restores $m$. Both fix the origin, so the unpinned mean is $h(-m)^2/4=hm^2/4$.

## Consequences

The lattice argument proves reversal for every subsequential exponential limit without using the DOV reversal clause. The Brownian conclusion uses forward equilibrium from REF-06, time translation and an independent two-sided Brownian input of variance rate two. The forward proof uses balance of a stationary lattice pair, which is separate from the field reversal proved here. No symmetry assumption is placed on candidate kernels.

## Suggestion for the authors

The two sentences after the rotation argument could be expanded as follows.

> For a fixed finite set of pairs, rotate the rounded lattice sites themselves and exchange their roles. The endpoint error tends to zero in probability, so convergence at moving points gives equality of the finite-dimensional laws and hence of the continuous field laws. For fixed $h>0$, time stationarity then gives $K(0,y;h,x)\overset d=K(0,-x;h,-y)$ jointly in $x,y$. Reflecting the input and output in (T3) proves the same statement for the spatial transpose, since the drift changes sign twice and the origin is fixed.

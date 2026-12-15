# REF-06 · Centering the reference height by comparing two time scales

[Condition (T3)](../../ksz.tex#L236-L240) · [§5, `prop:forward`](../../ksz.tex#L1151-L1222) · [§6.1, `lem:reference`](../../ksz.tex#L1284-L1326) · [Lean proof](../../Lean/KSZ/Work/REF06.lean)

`KSZ.Work.REF06.stationary` gives the law of the whole repinned profile for every $h>0$ and $m\in\mathbb R$. Its input is a two-sided Brownian motion of variance rate two, independent of the reference landscape. `BrownianEvolution.height` gives integrability and the mean of the variational supremum at zero. The proof takes the DOV and DV inputs for the same reference law and uses the box estimate `ReferenceBoxes` supplied by REF-02.

## Manuscript argument

Section 5 starts a lattice walk at tilt $\theta N^{-1/3}$, passes its input and output to a subsequential limit, and uses an $L^2$ bound to pass the unpinned mean to the limit. Section 6.1 invokes this conclusion for the exponential model. The same section also proves a reversal identity for the stationary pair.

## Lean argument

1. **Start at time one with zero drift.** For the symmetric exponential model, lattice reversal and convergence of the pinned pair give balance. Its forward marginal identifies $P_1B-P_1B(0)$ with $B$ in law. This step uses REF-05 and square tails from the box estimate. It needs no prior value for the unpinned mean.
2. **Check integrability before taking expectations.** On $j\le |x|\le j+1$, bound $|B(x)|$ and the absolute value of the parabolically corrected kernel by constant multiples of $k+j$. Brownian maximal estimates and the two unit boxes give an exceptional probability at most $C e^{-c(k+j)}$. Off the union of these events, the score is at most $C'(k+j)-j^2$ and the score at zero is at least $-C'k$. Summing first over $j$ and then over integers $k\ge1$ proves $\mathbb E|P_1B(0)|<\infty$.
3. **Compute the same mean twice.** Write $g(h)=\mathbb E P_hB(0)$. At the unit cut, the second section is independent of the first section and its input. Repinning the first output leaves a Brownian profile. Restoring the pin after composition gives $g(2)=2g(1)$. Brownian and landscape scaling give $g(h)=h^{1/3}g(1)$ for every real $h>0$, including integrability. Since $2^{1/3}\ne2$, the mean vanishes at every duration.
4. **Restore the drift.** Use shear parameter $-m/2$ in the project's convention. If $Y$ denotes the zero-drift output for the sheared landscape, the drifted output at $y$ is
   $$Y(y+hm/2)+my+hm^2/4.$$
   Translating and repinning the Brownian increments gives the full drifted law. At $y=0$ the increment $Y(hm/2)-Y(0)$ is centered. It need not be independent of $Y(0)$.

## Consequences

The reference argument uses exact scaling and shear, so it avoids both a moving-drift limit for the mean and a rational-time approximation. LAT-90 and CMP-06 remain relevant to the general candidate laws. CMP-04 supplies the definition and continuity of adding a slope. Only the reference branch of the work plan changes.

## Suggestion for the authors

Keep §5 for arbitrary subsequential limits. If an independent explanation of the reference centering would be useful, the following observation could follow the proof of balance in §6.1.

> Once unit-time zero-drift invariance is known, the centering follows from scaling. The unit height is integrable by the Brownian maximal bound and (T2), summed over unit intervals against the parabolic penalty. Repinning at time one and composing with an independent section doubles its mean at time two, whereas scaling multiplies it by $2^{1/3}$. Thus the mean vanishes. Scaling and skew stationarity now give (T3) for the reference at every positive duration.

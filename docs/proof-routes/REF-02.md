# REF-02 · Reference tails directly from DOV

[Manuscript (T2)](../../ksz.tex#L475-L479) · [§6.1, `eq:logbound` and `lem:reference`](../../ksz.tex#L1502-L1544) · [Lean proof](../../Lean/KSZ/Work/REF02.lean#L120-L176) · [PR #44](https://github.com/EvSorensen/DL-convergence-generalized-lattice-models/pull/44)

`KSZ.Work.REF02.normalized_boxes` proves (T2) for the law `REF01.DL h` using `h : IN02.Source A`. The manuscript obtains (T1)–(T4) together by passing from exponential last passage to the landscape. For (T2) alone the DOV input suffices.

## From one square to arbitrary sections

On the unit square at duration one the weight in DOV Corollary 10.7 is bounded. Restore the parabola before applying the symmetries in Lemma 10.2. A common spatial shift and a shear then move the two intervals independently. Scaling space by $q^2$, time by $q^3$ and height by $q$ gives the normalized bound $A e^{-da}$ for every duration $q^3>0$, every translated unit square and every $a\ge1$, with the same $A,d$.

[Physical boxes](../../Lean/KSZ/Work/REF02.lean#L201-L283) require another estimate. Fix $T>0$ and write $t-s=q^3\le T$. A physical unit square maps to a square of side $q^{-2}$ and a threshold $Ca$ becomes $Ca/q$. Take $C\ge\max(A,T+1,5/d)$. The union bound gives

$$
(\lfloor q^{-2}\rfloor+1)^2 A e^{-dCa/q}
\le A e^{(4-dCa)/q}\le C e^{-a/(T+1)}.
$$

For each fixed $s<t$, apply this to squares of radius $2^{n+1}$ with thresholds proportional to $n+1$. The exceptional probabilities are summable for a sufficiently large coefficient. [`spatial_growth`](../../Lean/KSZ/Work/REF02.lean#L325-L365) thus gives a finite random logarithmic bound simultaneously in both spatial variables at that pair of times. The full-measure event may depend on the time pair.

## Which endpoint is free

[The localization estimates](../../Lean/KSZ/Work/REF02.lean#L401-L554) extend bounds for positive rational durations to every fixed $u\in(0,T]$. Take positive rationals $u_n$ approaching $u$ from below. Any strict violation at $u$ persists with the same spatial witnesses for all large $n$, by continuity. Hence $E_u\subseteq\bigcup_m\bigcap_{n\ge m} E_{u_n}$. Each intersection has the common probability bound, so the increasing union does too. This preserves a common threshold for the distant-endpoint bound, including at $u=T$.

The original estimates let the ending point vary freely. A time shift followed by DOV reversal reads the original section at $(v,y)$ from the transformed section at $(-y,-v)$. Reflecting the center preserves the distances. This gives `linear_first` and `far_first` for a free starting point. Only the reference law is reversed. These kernel bounds still require additional Brownian estimates to control the maximizers in §6.2.

## Suggestion for the authors

The manuscript could separate (T2) from the exponential argument in `lem:reference` with one sentence.

> Alternatively, (T2) follows from the DOV bound on the unit square at time one, since after restoring the parabola the two intervals can be translated independently by stationarity and shear invariance, and scaling removes the duration.

# CMP-08 · One-site laws from the original kernel

[§6.2, `eq:local`](../../ksz.tex#L1358-L1369) · [Two slopes](../../ksz.tex#L1381-L1393) · [Lean proof](../../Lean/KSZ/Work/CMP08.lean)

`KSZ.Work.CMP08.Estimates.family` gives the two bounds in `eq:local` for every deterministic $K$-Lipschitz drift, with one coupling for the requested family. `Estimates.first` gives the first-radius clause in `Window.FiniteData`. The same draw supplies the true trial input, the localized outputs and the slope samples. `comparison` chooses common constants for both evolutions. On the candidate side it uses the fixed-cut grid estimate, convergence along the subsequence, translation invariance and (T4).

## The moment bound

The manuscript uses the clipping bound on the event that the localized and true changes differ. There is a direct proof from the diagonal and upper bounds in [CMP-07](CMP-07.md).

Write $\widehat D_R f(y)$ for the clipped change computed on the **original** section with $|x-y|\le R/2$. Let $S(x,y)=f(x)+k(x,y)-f(y)$. Outside an event of probability at most $A e^{-ba}$, for $a\ge 0$ we have

$$
-a/4 \le S(y,y) \le \sup_{|x-y|\le R/2} S(x,y) \le a/4.
$$

The first inequality uses the diagonal estimate. The last follows from $S(x,y)\le a/4-(x-y)^2/2$. Clipping can only decrease the absolute value. Thus `restricted_tail` holds uniformly in $R$ without any estimate for the location of the maximizer.

The copy has exactly the original section law and is independent of the Brownian input. Hence $D_R f(y)$ has the same law as $\widehat D_R f(y)$ for any choice of the other centers (`Strips.copied_law`). Summing the tail on unit intervals gives the uniform exponential moment. To compare the copied change to the true one, we still charge the (T4) failure and the original half-window failure (`Strips.agreement_output`).

## Comparing two radii

The proof of the two-slopes lemma couples two copies by conditional laws. Only their individual slope laws and the probability of disagreement enter this step. The Brownian increments and the copied section have a product law at a single site, so we can use the original section at each radius, with the same Brownian input and kernel. For every $1\le R\le T$, `reading_disagreement` gives

$$
\mathbb P\{\widehat D_R B(y)\ne\widehat D_T B(y)\}
\le A e^{-bR/4}+ A e^{-bT/4} \le 2A e^{-bR/4}.
$$

This does not require the conditional coupling, or even (T4) once we work with the original readings. CMP-09 still needs to identify the joint Gaussian law of the extra increments and prove independence from the smaller reading. For separated groups at a fixed radius we **do** need the simultaneous (T4) copies. The section uses radius $R/2$, the neighboring increments have length $R$, and independence uses strict center separation greater than $2R$.

## Suggested replacement in the two-slopes proof

> At one site the joint law of the Brownian input and the copied section is unchanged if we use the original section. Compute both clipped changes on this same kernel and Brownian input. Except on an event of probability $O(e^{-cR})$, both changes agree with the true change.

The argument applies to the single-site comparison only. Keep the finite-family construction for the cycle and switching arguments.

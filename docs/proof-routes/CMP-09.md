# CMP-09 · Two radii on the same input

[Two slopes, §6.2](../../ksz.tex#L1381-L1393) · [Lean proof](../../Lean/KSZ/Work/CMP09.lean) · [One-site identification in CMP-08](CMP-08.md)

The manuscript couples two section copies through conditional laws to compare $J_R$ and $J_T$. At one center, both slope laws can instead be realized directly on the original kernel and Brownian input. `coupling_spec` verifies this for all $1\le R\le T$. `doubling` supplies the exact dyadic sequence and constants used by the finite-family construction.

## Why the larger tilt works

Write $\widehat D_R$ for the clipped change restricted to the original half-window, as in CMP-08. On the common input $(B,k)$ use the reading

$$
X_R=\big(B(0)-B(-R),\ B(R)-B(0),\ \widehat D_R B(0)\big)
$$

and similarly $X_T$. The first two coordinates increase by

$$
U=\big(B(-R)-B(-T),\ B(T)-B(R)\big).
$$

Each coordinate of $U$ is centered Gaussian with variance $2(T-R)$. They are mutually independent and the pair is independent of the **entire** smaller reading. Indeed, $X_R$ is measured by increments on $[-R,R]$ and the kernel section. The section uses only $[-R/2,R/2]$. Brownian increments on the exterior intervals are independent of the interior increments even with shared endpoints. The kernel is independent of the Brownian input. This also covers $T=R$, when $U=0$.

The tilt for $T$ factors into the tilt for $R$ times the normalized tilt of $U$. The latter has expectation one. This proves `extend_tilt` without any independence claim about the larger response. For $R\le T\le 2R$, `decay` uses the Gaussian fourth moment at scale $T/2\le R$ and the disagreement estimate from CMP-08 to give

$$
|J_R(p,q)-J_T(p,q)|\le 2C^2\exp(-3r^2R),\qquad |p|,|q|<r.
$$

## Which assumptions are needed

For the single-site sequence `doubling_of_bound` uses only the variance-two Brownian input and the normalized control estimate from CMP-07. It needs no translation invariance, (T4) or conditional disintegration. `comparison` obtains a common positive radius for the two laws using the fixed-cut grid estimate, subsequential convergence and the DOV source.

For the later mean and cycle experiments use `doubling` with `CMP08.Estimates`, so the constants and site laws match across all experiments. The argument here does not provide simultaneous copies for separated sites. Those still come from (T4).

## Suggested wording

> For a single center we may evaluate both clipped changes on the original kernel with the same independent Brownian input, since this preserves each joint law of increments and change. The two exterior increments are independent of the interior increments and the kernel, so replacing $Z_R$ by $Z_T$ leaves $J_R$ unchanged. Both clipped changes agree with the true change outside an event of probability $O(e^{-cR})$.

# CMP-10 · The diagonal needs only one section

In §6.2, the proof of `lem:slopes` identifies the derivative on the diagonal using
`eq:scaled-mean` and `eq:local`. The checked results in [CMP10](../../Lean/KSZ/Work/CMP10.lean)
are `atSlopes`, `change_mean`, `means` and `Means.dyadic_mean` in the namespace
`KSZ.Work.CMP10`.

## Argument

The paper defines the clipped change with a resampled section. At a single
site its law is unchanged if we use the original section. At zero this is
also the section defining the canonical slope law. Couple the clipped and
actual changes on that same kernel. The half-window estimate alone bounds
their disagreement, and the two exponential tails imply common fourth moments.

For an interval $[a,b]$ write $I=B(b)-B(a)$. Subtract
$I(\min(b,\max(a,x))-\min(b,\max(a,0)))/(b-a)$ from $B(x)$.
The residual path has zero covariance with $I$ and is independent of it
by joint Gaussianity. Shifting $I$ by $p(b-a)$ therefore multiplies the law
of the entire path by $\exp(pI/2-p^2(b-a)/4)$. Consecutive intervals
give the product density, also for zero drift. Project to the response
only after applying that density to the joint reading.

## Scope and suggested text

The argument gives the diagonal for all $R\ge1$ without (T4) or translation
invariance. It still uses the Brownian evolution and uniform envelope.
For the candidate, their construction is separate. The cycles still need
the independent section copies.

A short clarification in the manuscript would suffice. “For the diagonal
expectation one may use the original section at zero, since the one-site
marginal is unchanged. The localization and clipping estimates then apply
directly to the pair of changes.”

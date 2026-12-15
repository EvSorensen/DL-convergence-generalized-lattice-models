# CMP-12 · Three changes on a single coupling

The three-cycle in §6.2, proof of `lem:slopes`, is checked in
[KSZ.Work.CMP12](../../Lean/KSZ/Work/CMP12.lean). The theorems
`triple` and `dyadic_triple` construct the experiment. The theorem
`radius_data` adds all three real experiments to the doubling data.
See [CMP-11](CMP-11.md) for the calculation of the joint likelihood.

## Which independence is used

At $0,L,2L$ with $L=4R$ the neighboring slopes are $(p,q),(q,u),(u,p)$.
Write $X,Y,Z$ for the true changes. The two output increments differ
from the input increments by $Y-X$ and $Z-Y$. The resulting exponent is

$$
\tfrac12\big((q-p)(Y-X)+(u-p)(Z-Y)\big)
=\tfrac12\big((p-q)X+(q-u)Y+(u-p)Z\big).
$$

For the true factors, a union bound suffices. If
$|X|+|Y|+|Z|>a$, one absolute change exceeds $a/3$. Thus a common tail
$A e^{-bt}$ gives $3A e^{-ba/3}$ for the sum. This yields a uniform
fourth moment of the product on a smaller fixed neighborhood, even if
the changes are dependent.

For the copies, use one (T4) coupling at all three sites. Split the
Brownian path into past and future at $R$ to separate the first window
from the **pair** of remaining windows. Splitting at $L+R$ separates
the last two. Pairwise independence alone would not justify factoring
the expectation.

## Scope and suggested text

The construction allows repeated slopes. The site laws are fixed before
choosing the couplings. The candidate still needs the estimates,
translation invariance, (T4) and the Brownian evolution at every positive
duration, as in (T3). The reference uses the DOV and DV inputs.

One could clarify the proof after the change of measure with “The true
product has bounded fourth moment by the marginal exponential tails
and a union bound for the sum of absolute changes. Only after localization
do we use independence of the three factors.”

## Downstream check

The following composition was checked against CMP-09 at `26c7d13` in a
separate Lean import. For a law `ν` in the pair, let `f` be the final
conclusion of `CMP12.comparison`. The two estimates agree on both the
constants and the sequence. Given the window and trial, the following
constructs `Window.FiniteData` when `hR : 1 ≤ slopeRadius h`.

```lean
obtain ⟨E, build⟩ := f ν hν
exact E.finiteData h hR hd t (build h hR (CMP09.doubling hw E h hR))
```

The check used the separate CMP-09 branch. This package imports only
CMP-11 and leaves the finite-data assembly to CMP-13.

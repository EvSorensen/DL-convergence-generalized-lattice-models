# CMP-14 · Uniform exterior control at all cuts

In §6.5, the first part of the proof of `lem:regularity` first bounds
the height changes on unit intervals and then sums over the exterior.
[KSZ.Work.CMP14](../../Lean/KSZ/Work/CMP14.lean) sums on the physical
mesh of the kernel directly. This controls the random heights at zero
and the entire exterior with a single tail estimate.

## Summation at the kernel scale

Write $s=h^{1/3}$ for $0<h\le t$. A box of length $s^2$ carries a
change tail at threshold $a$ bounded by $A\exp(-ba/s)$. In the $n$th
box on either ray use the threshold $a+s^2 n/40$. For $a\ge1$ the cost is

$$
\frac{2A\exp(-ba/s)}{1-\exp(-bs/40)} \le C_t\exp(-c_t a).
$$

Indeed the inverse denominator is at most $1+40/(bs)$, absorbed by half
the exponential. The other half is uniform since $s\le t^{1/3}$.
Together with the Brownian bound this gives an exponentially tailed
intercept and linear allowance $|x|/20$ about the deterministic drift.
The bounds hold in both orientations.

## Applying the estimate

For the lower barrier start at the initial law and apply the reference
transpose for the elapsed cut time. For the upper barrier apply the
candidate transpose for the remaining time and then negate. At a zero
clock use the initial law directly. Domination is transported on the
product space by the invertible drift map. The almost-sure output formula
is used under the actual input law, so it need not hold for an arbitrary
version under a larger dominating measure.

For $r=\log^2(1/\delta)$ choose the intercept $r/20$. Outside the
window, $r/20+|x|/20\le |x|/10$, including the lower bound for the
Brownian input. The deterministic term $2/\delta$ is subtracted before
estimating the tail of the random part of the envelope. Its square costs
order $m^{72}$ for $\delta=t/m^{36}$ and fits the $m^{80}$ budget.

## Scope

`comparison` proves the ten nonlocal test probabilities and the moment
bound for both trials at every subdivision cut, given the candidate grid
bound and convergence, a two-sided Brownian input, DOV, and the specified
orbits and bounded shift. No Brownian output stationarity or independent
copy hypothesis enters this step. The orbit argument uses the rational
clocks required by the comparison. The six local mesh tests belong to
CMP-16 and the lower-barrier transfer belongs to CMP-15.

The displayed geometric sum could replace the two successive covers
in the manuscript. It makes uniformity as a cut time tends to zero
explicit.

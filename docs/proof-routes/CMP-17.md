# CMP-17 · What the pin-length argument needs from regularity

In §6.5, `lem:regularity` gives a negligible exceptional probability.
[CMP17](../../Lean/KSZ/Work/CMP17.lean) checks a fixed quantitative
version sufficient for the subdivision $\delta=t/m^{36}$. The theorem
`comparison` combines [the ten nonlocal tests](CMP-14.md) with
[the six local tests](CMP-16.md), for the same window and both trials.

## Error budget

Each of the sixteen failures costs at most $m^{-180}$, and the squared
envelope has expectation at most $m^{80}$. Taking a measurable cover of
the union and applying Cauchy–Schwarz gives

$$
(m^{80})^{1/2}(16m^{-180})^{1/2}=4m^{-50}\le m^{-48}
$$

for $m\ge16$. The theorem `Uniform.errors` supplies both error controls
on the same range of subdivisions. This leaves a margin after summing
over the $m^{36}$ cuts.

## Scope

The estimates use only bounded support of the shift. The `Window` data
still include an interval bound for the later contact argument. We do
not construct windows for arbitrary singular shifts. There is no
upper-barrier oscillation test.
The bounds are uniform over both barrier orbits, all cuts and trial
versions once the test and bounded shift are fixed. The candidate grid
estimate, convergence, and rational-time zero-drift equilibrium remain
inputs.

The paper can keep the negligible-error formulation. The fixed rates
give an explicit check on how much decay the pin-length step uses.
